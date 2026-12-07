# Low Ply Drawings of Trees and 2-Trees (`arXiv:1808.03139`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Michael T. Goodrich** and **Timothy Johnson**,
*Low Ply Drawings of Trees and 2-Trees* (`arXiv:1808.03139v2`).

All definitions, lemmas, corollaries, and theorems in `main.tex`
are formalized unconditionally in `namespace Papers.arxiv_1808_03139` under standard Lean axioms.

## Source & Attribution

- **Title:** *Low Ply Drawings of Trees and 2-Trees*
- **Author(s):** Michael T. Goodrich, Timothy Johnson
- **Copyright:** Copyright © 2018 Michael T. Goodrich, Timothy Johnson (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/1808.03139 (`arXiv:1808.03139`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties under Section 5 of CC BY 4.0;
  see https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice:** This Lean 4 formalization is an AI-generated adaptation
  translating and mechanizing the mathematical statements and proofs of the source preprint into
  Lean 4. No endorsement by the original authors is implied.

## Upstream Carriers Reused

- **`Mathlib`:** `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.maxDegree`,
  `SimpleGraph.pathGraph`, `SimpleGraph.starGraph`, `EuclideanSpace ℝ (Fin 2)`,
  `Complex.orthonormalBasisOneI`, `EuclideanSpace.volume_ball_fin_two`,
  `MeasureTheory.lintegral_finsetSum`, `Asymptotics.IsTheta`, `Real.tendsto_sin_div_nhdsNE_zero`.
- **`PaperLib`:**
  - `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`IsAncestor`, `IsChild`, `treeParent`,
    `vertexLength`, `ancestorFinset`, `disjoint_sector_of_isChild_ne`,
    `mem_sector_ne_iff_existsUnique_child`) for rooted tree traversal and heavy-path decomposition.
  - `PaperLib.Combinatorics.SimpleGraph.KTree` (`SimpleGraph.IsTwoTree`, `isTwoTree_iff`,
    `isKTree_top_of_card`) for the 2-tree lower-bound construction.

## Module Overview

| Module | Contents |
|---|---|
| `Papers.arxiv_1808_03139.Defs` | Straight-line drawing ply primitives (`maxIncidentEdgeLength`, `plyRadius`, `plyDisk`, `plySetAt`, `plyAt`, `plyNumber`) and bounding-box area (`xSpan`, `ySpan`, `drawingArea`). |
| `Papers.arxiv_1808_03139.OnePly` | Section 2 fractal radial drawing `fractalDrawing`, **Theorem 1** (`exists_onePly_drawing`), and **Corollary 1** (`onePlyAlphaBound_isTheta`, `exists_onePly_drawing_theta`). |
| `Papers.arxiv_1808_03139.DegreeFourOnePly` | Section 2 tight degree-4 orthogonal drawing (`main.tex:168-172`, `f = 1 / 2`, `α = 1 / 3`) via `ℓ₁` wedge confinement (`exists_onePly_drawing_degFour`). |
| `Papers.arxiv_1808_03139.TwoDrawing` | Section 3 star layering lemma (`starGraph_disjoint_plyDisk_of_three_mul_le`), path `IsTwoDrawing` ply bound (`plyNumber_le_two_of_isTwoDrawing`), and the decreasing-order `DrawPath` algorithm (`drawPath_isTwoDrawing_and_length_le`). |
| `Papers.arxiv_1808_03139.HeavyPathDecomp` | Sleator–Tarjan heavy-path decomposition (`subtreeSize`, `heavyChild`, `IsHeavyEdge`, `IsLightEdge`, `lightDepth`, `lightDepth_le_log`, `pathHead`, `anchoredWeight`, `heavyPathVert`, `sum_anchoredWeight_heavyPath`). |
| `Papers.arxiv_1808_03139.HeavyPathDrawing` | Recursively scaled layered heavy-path drawing (`levelStepScale`, `levelScale`, `heavyPathDrawing`, `drawingDisk`) and **Lemma `lem:drawinglemma`** (`heavyPathDrawing_drawingDisk_spec`). |
| `Papers.arxiv_1808_03139.HeavyPath` | Logarithmic ply bound (`heavyPathDrawing_plyNumber_le`), unit separation (`heavyPathDrawing_dist_ge_one`), diameter bound (`heavyPathDrawing_dist_zero_le`), and **Theorem `thm:log-drawing`** (`exists_logPly_polyArea_drawing`). |
| `Papers.arxiv_1808_03139.TwoTreeLowerBound` | Section 4 distance-ratio lemma (`mem_plyDisk_of_dist_gt`), 2-tree construction (`twoTreeGraph`, `twoTreeFamily`, `twoTreeFamily_isTwoTree`), Lebesgue volume ratio bound, and **Theorem 3** (`exists_twoTree_plyNumber_lowerBound`). |
| `Papers.arxiv_1808_03139.Witnesses` | Concrete non-degenerate joint-hypothesis witnesses for all main results and `DrawPath` edge-case behavior. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1808_03139`) |
|---|---|
| Theorem 1 (`main.tex:135-142`) | `exists_onePly_drawing` |
| Corollary 1 (`main.tex:144-166`) | `onePlyAlphaBound_isTheta`, `exists_onePly_drawing_theta` |
| Section 2 degree-4 tight remark (`main.tex:168-172`) | `exists_onePly_drawing_degFour` |
| Theorem `thm:log-drawing` (`main.tex:192-194`) | `exists_logPly_polyArea_drawing` |
| Lemma `lemma:layer-size` (`main.tex:201-204`) | `starGraph_disjoint_plyDisk_of_three_mul_le` |
| Lemma (2-drawing ply bound, `main.tex:244-246`) | `plyNumber_le_two_of_isTwoDrawing` |
| Lemma `lem:two-drawing-length` (`main.tex:276-278`) | `drawPath_isTwoDrawing_and_length_le` |
| Lemma `lem:drawinglemma` (`main.tex:296-303`, `main.tex:372-392`) | `heavyPathDrawing_drawingDisk_spec` |
| Lemma (distance-ratio disk inclusion, `main.tex:321-323`) | `mem_plyDisk_of_dist_gt` |
| Theorem (2-tree ply lower bound, `main.tex:346-348`) | `exists_twoTree_plyNumber_lowerBound` |

## Formalization Notes

1. **Injectivity and resolution convention for straight-line drawings:** Straight-line graph
   drawings in the plane place distinct vertices at distinct points (`Function.Injective Γ`), which
   is essential in the lower-bound theorem (`exists_twoTree_plyNumber_lowerBound`, `main.tex:346-348`)
   to prevent all vertices from collapsing to a single point with zero ply radius. All upper-bound
   constructions (`exists_onePly_drawing`, `exists_onePly_drawing_degFour`,
   `exists_logPly_polyArea_drawing`) prove `Function.Injective Γ`, and `exists_logPly_polyArea_drawing`
   additionally proves unit vertex separation (`∀ u v, u ≠ v → 1 ≤ dist (Γ u) (Γ v)`) together with
   the polynomial bounding-box area bound `drawingArea Γ ≤ n ^ (22 * Δ)`.

2. **Anchored weight convention in `DrawPath` (`main.tex:266`, `arXiv:1808.03139`):** At
   `main.tex:266`, $n_i$ is described informally as the total size of the subtrees anchored at
   $v_i$. On a path whose vertices have no anchored subtrees (or at a leaf vertex), taking $n_i = 0$
   sets all initial edge lengths to $0$ in `DrawPath` (witnessed by
   `Papers.arxiv_1808_03139.witness_drawPath_zero_weights_degenerate`), collapsing adjacent
   vertices. Following Angelini et al. (2016) Lemma 6 (cited at `main.tex:281`), we include $v_i$
   itself in `anchoredWeight v = 1 + ∑ c ∈ lightChildren v, subtreeSize c ≥ 1`, so that every weight
   is strictly positive and the weights along any heavy path sum identically to `subtreeSize` of its
   head (`sum_anchoredWeight_heavyPath`).

3. **Minor typographical note in the proof of Lemma 5 (`main.tex:326`, `arXiv:1808.03139`):** The
   statement of the distance-ratio lemma (`main.tex:321-323`) and Figure `fig:triangle`
   (`main.tex:331`) correctly assert that if $d(v, w_1) > (1 + 1/\alpha) d(v, w_2)$ for adjacent
   vertices $w_1, w_2$, then the ply disk of $w_2$ contains $v$. The proof sentence on
   `main.tex:326` momentarily writes "$w_1$" in place of "$w_2$" when applying the edge length
   $d(w_1, w_2) > r / \alpha$; because the edge $(w_1, w_2)$ is also incident to $w_2$, the same
   inequality gives $\alpha \, d(w_1, w_2) > r = d(v, w_2)$ directly for the ply disk of $w_2$
   (`mem_plyDisk_of_dist_gt`).

4. **Explicit constant choices in Section 3 (`main.tex:296-303`, `main.tex:372-392`):** In
   `HeavyPathDrawing`, we take the level scaling factor `levelStepScale Δ = 3^(Δ + 2) = O(3^Δ)` and
   layer distances `3^(j + 1) * 6 * anchoredWeight a`, which guarantees that all vertices of an
   anchored subtree lie inside the open annulus `(d_c / 2, 7 d_c / 5)` and all their `(1 / 2)`-ply
   disks lie inside `(d_c / 2, 3 d_c / 2) ⊆ B(a, (1 / 3) * radius(D_a)) ⊆ D_a`, ensuring strict
   separation both between sibling layers and from all vertices on the parent heavy path.
