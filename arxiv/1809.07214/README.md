# Covering and Packing of Rectilinear Subdivision (`arXiv:1809.07214`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Satyabrata Jana and Supantha Pandit, *"Covering and Packing of
Rectilinear Subdivision"* (`arXiv:1809.07214`). Every compiled theorem, lemma, and extension in
Sections 1–4 is formalized and proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Covering and Packing of Rectilinear Subdivision*
- **Author(s)**: Satyabrata Jana, Supantha Pandit
- **Copyright**: Copyright © 2018 Satyabrata Jana, Supantha Pandit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.07214 (`arXiv:1809.07214v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_1809_07214` and are re-exported from
`Papers/arxiv_1809_07214.lean`. The formalization builds directly on canonical `Mathlib`,
`Cslib` (`Cslib.Orthogonal`, `Cslib.Complexity`), `CslibFrontier` (multi-tape Turing-machine
`ComputableInPolyTime`, `NPOptimizationProblem.PTAS`, greedy Set Cover, `ThreeSAT_npHard`), and
`PaperLib` (`PaperLib.Topology.JordanCurve.PlanarGraph.Basic` topological planarity).

| Module | Role |
| :--- | :--- |
| `Defs.lean` | Rectilinear subdivision faces (`boundedOpenFaces`, `boundedFaces`, `rectFaces`), vertices, predicates (`IsStabbingSet`, `IsIndependentFaces`, `IsDominatingFaces`), and all 6 decision languages |
| `GridBridge.lean` | Exact correspondence between bounded open faces and Hanan-grid connected components (`boundedOpenFaces_eq_image_compRegion`) |
| `GridStabbing.lean` | Corner-point stabbing reduction (`exists_optimal_vertex_stabbing`), degree-4 incidence bound (`card_faces_at_point_le_four`), and `stabbingOptProblem` |
| `GridPolyTime.lean` | Polynomial-time Hanan-grid face-vertex incidence builder |
| `PlanarTriangulate.lean`, `PlanarDualTree.lean`, `PlanarSeparator.lean` | Complete proof of the Lipton–Tarjan-style $O(\sqrt{n})$ planar balanced separator theorem (`exists_planar_balancedSeparator`) |
| `LocalityPlanar.lean` | Mustafa–Ray locality condition, Theorem 3 (`theorem_neighborhood_expansion`), and Lemma 2 (`lemma_planar_local_search`) |
| `SubdivisionPlanar.lean` | Injective piecewise-linear planar red-blue drawing for rectilinear subdivisions (`subdivision_satisfiesLocalityCondition`, `kLocalOptimum_card_le_of_subdivision`) |
| `StabbingApprox.lean` | Section 2.2 greedy $H_4 = 25/12$-approximation, tightness witnesses, literal `2.083`-approximation (`thm_stabbing_2083_approx`), and Section 2.3 PTAS (`stabbingSubdivision_ptas`, `stabbingSubdivision_ptas_real`) |
| `RP3SAT.lean`, `RP3SATGadgets.lean`, `RP3SATSound.lean`, `RP3SATReduce.lean` | Unconditional polynomial-time reduction from `ThreeSAT` establishing NP-hardness of Rectilinear Planar 3SAT (`RP3SAT_npHard`) |
| `HardnessGeom.lean` | Shared integer-coordinate segment/rectangle geometry, Hanan-grid extremal cell lemmas, `portRank`, and polynomial-time subdivision builders |
| `StabbingHardnessGeom.lean`, `StabbingHardnessPoints.lean`, `StabbingHardnessComplete.lean`, `StabbingHardness.lean` | Section 2.1 `Stabbing-Subdivision` NP-hardness: Lemma 1, Theorem 1, and all-rectilinear-faces extension |
| `IndependentHardnessGeom.lean`, `IndependentHardnessOuter.lean`, `IndependentHardness.lean` | Section 3 `Independent-Subdivision` NP-hardness: Lemma 3, Theorem 4, and all-rectilinear-faces extension |
| `DominatingHardnessGeom.lean`, `DominatingHardnessFaces.lean`, `DominatingHardnessNbr.lean`, `DominatingHardnessAdj.lean`, `DominatingHardnessOuter.lean`, `DominatingHardnessVar.lean`, `DominatingHardness.lean` | Section 4 `Dominating-Subdivision` NP-hardness: Lemma 4, Modified Lemma 4, Lemma 5, Theorem 5, and all-rectilinear-faces extension |
| `Witnesses.lean` | Non-degenerate concrete joint-hypothesis witnesses for subdivisions, `RP3SAT`, all 6 decision languages, and Lemma 4 gadgets |

## Correspondence with Source Claims (`arXiv:1809.07214`)

| Source Claim (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Rectilinear Planar 3SAT NP-hardness (Sec. 2.1, `main.tex:151`, Knuth–Raghunathan) | `Papers.arxiv_1809_07214.RP3SAT_npHard` |
| **Lemma 1** (`lemma-stab-np-hard`, `main.tex:233`): `φ` satisfiable iff `rectFaces` stabbed by `n(4m + 2)` points | `Papers.arxiv_1809_07214.lemma_stab_np_hard` |
| **Theorem 1** (`thm-np-hard`, `main.tex:245`): `Stabbing-Subdivision` on rectangular faces is NP-hard | `Papers.arxiv_1809_07214.thm_stab_rect_npHard` |
| Sec. 2.1 extension (`main.tex:248-268`): `Stabbing-Subdivision` on all bounded rectilinear faces is NP-hard | `Papers.arxiv_1809_07214.lemma_stab_all_faces`, `Papers.arxiv_1809_07214.thm_stab_all_npHard` |
| Sec. 2.2 corner-point sufficiency (`main.tex:275-287`) and greedy $H_4 = 25/12$ Set Cover approximation | `Papers.arxiv_1809_07214.exists_optimal_vertex_stabbing`, `Papers.arxiv_1809_07214.card_faces_at_point_le_four`, `Papers.arxiv_1809_07214.greedyStabbing_approx_harmonic_four` |
| **Theorem 2** (`main.tex:289-291`): polynomial-time `2.083`-factor approximation for `Stabbing-Subdivision` (see Formalization Notes) | `Papers.arxiv_1809_07214.thm_stabbing_2083_approx`, `Papers.arxiv_1809_07214.greedyStabbing_approx_harmonic_four` |
| **Theorem 3** (`theorem_neighberwood`, `main.tex:320`, Mustafa–Ray 2010): planar bipartite neighborhood expansion | `Papers.arxiv_1809_07214.theorem_neighborhood_expansion` |
| **Lemma 2** (`lemma_on_ptas`, `main.tex:324`, Mustafa–Ray 2010): `(1 + O(1/√k))` planar local-search bound | `Papers.arxiv_1809_07214.lemma_planar_local_search` |
| Sec. 2.3 PTAS for `Stabbing-Subdivision` (`main.tex:294-328`) | `Papers.arxiv_1809_07214.subdivision_satisfiesLocalityCondition`, `Papers.arxiv_1809_07214.stabbingSubdivision_ptas`, `Papers.arxiv_1809_07214.stabbingSubdivision_ptas_real` |
| **Lemma 3** (`lemma-ind-np-hard`, `main.tex:381`): `φ` satisfiable iff `rectFaces` has `n(4m - 1) + 4m` independent faces | `Papers.arxiv_1809_07214.lemma_ind_np_hard` |
| **Theorem 4** (`thm-np-hard`, `main.tex:400`): `Independent-Subdivision` on rectangular faces is NP-hard | `Papers.arxiv_1809_07214.thm_ind_rect_npHard` |
| Sec. 3 extension (`main.tex:405-407`): `Independent-Subdivision` on all bounded rectilinear faces is NP-hard | `Papers.arxiv_1809_07214.lemma_ind_all_faces`, `Papers.arxiv_1809_07214.thm_ind_all_npHard` |
| **Lemma 4** (`lemma-dom-np-hard`, `main.tex:434`): variable gadget has exactly two optimal dominating sets `D₁, D₂` of size `2m + 2` | `Papers.arxiv_1809_07214.lemma_dom_var_gadget` |
| **Lemma 5** (`lemma-dom-np-hard-1`, `main.tex:477`): `φ` satisfiable iff `rectFaces` has a dominating set of size `≤ n(2m + 2)` | `Papers.arxiv_1809_07214.lemma_dom_np_hard` |
| **Theorem 5** (`thm-dom-np-hard`, `main.tex:489`): `Dominating-Subdivision` on rectangular faces is NP-hard | `Papers.arxiv_1809_07214.thm_dom_rect_npHard` |
| Sec. 4 all-faces extension (`main.tex:495-511`): modified variable gadget (`Modified Lemma 4`) and all-rectilinear-faces NP-hardness | `Papers.arxiv_1809_07214.lemma_dom_mod_var_gadget`, `Papers.arxiv_1809_07214.lemma_dom_all_faces`, `Papers.arxiv_1809_07214.thm_dom_all_npHard` |

## Formalization Notes

- **Decimal truncation of $H_4 = 25/12$ in Section 2.2 (`main.tex:287-291`, `arXiv:1809.07214`)**: Section 2.2 reduces `Stabbing-Subdivision` to Set Cover with sets of size at most $4$ and writes that the greedy Set Cover algorithm gives a $2.083$ ($H_4$) factor approximation. Exactly, $H_4 = 1 + \tfrac{1}{2} + \tfrac{1}{3} + \tfrac{1}{4} = \tfrac{25}{12} = 2.08\overline{3} > 2.083 = \tfrac{2083}{1000}$. We record the exact arithmetic comparison in `Papers.arxiv_1809_07214.harmonic_four_gt_2083` and construct an explicit 48-element Set Cover instance with all sets of size at most $4$ (`OPT = 12`, greedy output size `25`) in `Papers.arxiv_1809_07214.greedy_setCover_four_attains_25_div_12` showing that greedy Set Cover attains ratio $25/12 > 2.083$. For `Stabbing-Subdivision` itself, we formalize both the exact greedy Set Cover bound (`Papers.arxiv_1809_07214.greedyStabbing_approx_harmonic_four`, ratio $H_4 = 25/12$) and the literal `2.083`-factor theorem stated in Theorem 2 (`Papers.arxiv_1809_07214.thm_stabbing_2083_approx`, achieved with factor $2 \le 2.083$ via the Section 2.3 local-search PTAS).
