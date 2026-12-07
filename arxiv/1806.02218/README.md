# Formalization of *Another (wrong) construction of $\pi$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Source paper**: Zoltán Kovács, *"Another (wrong) construction of $\pi$"*, `arXiv:1806.02218v1` (2018).
- **Discrepancies**: None. All vertex coordinates, line equations, orthogonality and inscribed-angle steps, intersection coordinates $R = (-2/\sqrt{3}, 0)$ and $S = ((\sqrt{3}-3)/2, (3\sqrt{3}+1)/2)$, exact segment length $|RS| = \sqrt{40/3 - 2\sqrt{3}}$, and four-digit approximation bounds in `pi.tex` (`arXiv:1806.02218v1`) hold verbatim in `EuclideanSpace ℝ (Fin 2)`.

## Source & Attribution

- **Title**: *Another (wrong) construction of $\pi$*
- **Author(s)**: Zoltán Kovács
- **Copyright**: Copyright © 2018 Zoltán Kovács (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.02218 (`arXiv:1806.02218v1`); arXiv math.HO (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the geometric construction and proof
in Zoltán Kovács, *"Another (wrong) construction of $\pi$"* (`arXiv:1806.02218v1`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In a positively oriented regular dodecagon $A_0 A_1 \dots A_{11}$ of unit side length with
$A_0 = (0, 0)$ and $A_1 = (1, 0)$ in `EuclideanSpace ℝ (Fin 2)`:

1. The diagonal line $A_{11} A_6$ intersects the baseline $A_0 A_1$ at $R = (-2/\sqrt{3}, 0)$.
2. The diagonal line $A_3 A_8$ (perpendicular to $A_6 A_{11}$) intersects the diagonal line
   $A_7 A_9$ at $S = ((\sqrt{3}-3)/2, (3\sqrt{3}+1)/2)$.
3. The Euclidean distance between $R$ and $S$ is
   $$|RS| = \sqrt{\frac{40}{3} - 2\sqrt{3}} \approx 3.14153333\ldots,$$
   which matches Kochański's classical four-digit approximation to $\pi$ ($| |RS| - \pi | < 10^{-4}$)
   while satisfying $|RS| < \pi$ (hence $|RS| \ne \pi$).

Contextual historical remarks in Sections 1 and 3 regarding Wantzel–Lindemann impossibility of
exact ruler-and-compass quadrature and external automated discovery tooling (`RegularNGons`) are
prose background and are not formalized as standalone theorems.

## Module Map

- [`Papers/arxiv_1806_02218/Dodecagon.lean`](Papers/arxiv_1806_02218/Dodecagon.lean): defines the canonical unit regular
  dodecagon `dodecagon`, proves its equality with `Polygon.regular 12 dodecagonCenter dodecagonRadius (-7 * Real.pi / 12)`
  (hence `Polygon.IsPosRegular`, `Polygon.IsRegular`, unit edge lengths, and cosphericality), and
  establishes exact Cartesian equations and uniqueness criteria for planar affine lines.
- [`Papers/arxiv_1806_02218/Construction.lean`](Papers/arxiv_1806_02218/Construction.lean): formalizes the exact Cartesian
  equations of lines $A_{11}A_6$, $A_0A_1$, $A_3A_8$, and $A_7A_9$, uniqueness of $R$ and $S$,
  the alternative $30^\circ$-$60^\circ$-$90^\circ$ inscribed-angle proof for $|A_1 R|$, the exact
  length $|RS| = \sqrt{40/3 - 2\sqrt{3}}$, the four-digit $\pi$ approximation bounds
  `3.1415 < dist pointR pointS < 3.14154` and `|dist pointR pointS - Real.pi| < 1e-4`, and
  the coordinate-free similarity generalization `exists_unique_intersections_and_dist_eq` for any
  non-degenerate positively oriented regular dodecagon.
