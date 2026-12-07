# A Note on a Problem Involving a Square in a Curvilinear Triangle (`arXiv:1802.07288v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies were found in the compiled text of Hiroshi Okumura, *A note on a problem invoving a square in a curvilinear triangle* (`arXiv:1802.07288v1`, `arxiv_square.tex`).

### Conventions Made Explicit

- **Planar ambient space**: The paper works in the Euclidean plane; the formalization states all results in an arbitrary two-dimensional real Euclidean affine space (`[NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]` with `Module.finrank ℝ V = 2`).
- **Chain length in Theorem 2**: By the paper's definition of congruent circles on a line `s` ("such that `γ₁` and `γ₂` touch"), a chain in Theorem 2 has `n ≥ 2` circles; Theorem 1 covers all `n ≥ 1`, specializing at `n = 1` to the incircle of `Δ` and Problem 1.

## Source & Attribution

- **Title**: *A note on a problem invoving a square in a curvilinear triangle*
- **Author(s)**: Hiroshi Okumura
- **Copyright**: Copyright © 2018 Hiroshi Okumura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1802.07288 (`arXiv:1802.07288v1`); Sangaku Journal of Mathematics 2 (2018) 3-5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate proof steps, problem statements, and theorems in Hiroshi Okumura's note (`arXiv:1802.07288v1`, `arxiv_square.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in real two-dimensional Euclidean affine spaces (`[NormedAddTorsor V P]`, `Module.finrank ℝ V = 2`) using `EuclideanGeometry.Sphere P` and `AffineSubspace ℝ P`.

| Source Item | Lean Declaration | Summary |
|:--- |:--- |:--- |
| Congruent circles on a line (lines 183–187) | `Papers.arxiv_1802_07288.CongruentCirclesOnLine` | Chain of congruent circles touching a line from the same side without backtracking |
| Curvilinear triangle & square (lines 150–165, 188–191) | `IsCurvilinearTriangleConfig`, `InCurvilinearTriangle`, `CircleInCurvilinearTriangle`, `IsSquare` | Two externally tangent circles of radius `a` with external common tangent `t`, region `Δ`, and planar square |
| Problem 1 (Figure 1) | `Papers.arxiv_1802_07288.problem_1` | Square `ABCD` in `Δ` with `DA` on `t`, `C ∈ α₁`, `B ∈ α₂` satisfies `2 * a = 5 * dist A B` |
| Incircle radius (lines 188–190, 233–234) | `Papers.arxiv_1802_07288.incircle_curvilinearTriangle_radius` | The incircle `β₀` of `Δ` has radius `a / 4` and satisfies `2 * a = 5 * dist A B` |
| Equation (1) | `Papers.arxiv_1802_07288.curvilinearTriangle_radius_eq` | Radius relation `a = (√n + 1)^2 * b` for `n ≥ 1` congruent circles in `Δ` |
| Equation (2) | `Papers.arxiv_1802_07288.curvilinearTriangle_height_sub_radius_div` | Internal-division ratio `(dist A B - b) / b = (a - b) / (a + b)` |
| Right-triangle identity (lines 217–220) | `Papers.arxiv_1802_07288.curvilinearTriangle_right_triangle` | Chord relation `(a - dist B C / 2)^2 + (a - dist A B)^2 = a^2` |
| Theorem 1 (Figure 2) | `theorem_1_i`, `theorem_1_ii`, `theorem_1` | `n * dist A B = dist B C` and `2 * a = ((√n + 1)^2 + 1) * dist A B` |
| Radius ratio `(n - 1)^2 : 4` (lines 254–256) | `Papers.arxiv_1802_07288.four_mul_radius_eq_sq_mul` | Radius relation `4 * a = (n - 1)^2 * b` for `n ≥ 2` congruent circles on `s` |
| Theorem 2 (Figure 3) | `theorem_2_i`, `theorem_2_ii`, `theorem_2` | `(n - 1) * dist A B = dist B C` and `2 * a = ((n - 1)^2 + 4) * dist A B / 4` |
| Figures 1, 2, 3 non-vacuity witnesses | `exists_problem_1_witness`, `exists_theorem_1_witness_n5`, `exists_theorem_2_witness_n4` | Explicit realizations on `EuclideanSpace ℝ (Fin 2)` |

## Module Layout

- `Papers/arxiv_1802_07288/Defs.lean`: Core Euclidean definitions (`IsLine`, `footOfPerp`, `LineTangentToCircle`, `OnSameSideOfLine`, `ExternallyTangentCircles`, `ExternallyTangentCirclesAt`, `CongruentCirclesOnLine`, `IsCurvilinearTriangleConfig`, `InCurvilinearTriangle`, `CircleInCurvilinearTriangle`, `IsSquare`) and planar coordinate frame construction.
- `Papers/arxiv_1802_07288/CurvilinearTriangle.lean`: Problem 1, the incircle radius specialization, intermediate radius/division/right-triangle identities, and Theorem 1.
- `Papers/arxiv_1802_07288/CongruentCirclesOnLine.lean`: Radius-ratio identity, Theorem 2, and explicit Euclidean plane witnesses for Figures 1, 2, and 3.
