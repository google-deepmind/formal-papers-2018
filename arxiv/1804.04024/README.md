# Conway's doughnuts (`arXiv:1804.04024v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `dough.tex` and accompanying figure `figures/chopsticks.pdf` of `arXiv:1804.04024v1`.

### 1. Side-Ratio and Labeling Discrepancy in Figure 17 (Section 7, `dough.tex:566–576`)

#### Compiled source statement (`arXiv:1804.04024v1`)

In the caption of Figure 17 (`dough.tex:566–576`, *Cyclic Quadrilateral*), the source sets $\bar{x} = \tau/4 - x = \pi/2 - x$ and $a + b + c + d = \tau/2 = \pi$, and states:

> The diagram here is a doubled quadrilateral, with $A$ glued to $\hat{A}$, etc. Front and back exist individually by EZ Holonomy. The front is inscribable in a circle. Front and back fit together because $B/A = \hat{B}/\hat{A} = \sin(b)/\sin(a)$, etc.

In `figures/chopsticks.pdf`:
- The **front** quadrilateral subdivides into four isosceles triangles around the circumcenter $O$ with base angles $(a, a), (b, b), (c, c), (d, d)$ and central angles $2\bar{a}, 2\bar{b}, 2\bar{c}, 2\bar{d}$ opposite sides $A, B, C, D$.
- The **back** quadrilateral subdivides into four triangles around the diagonal intersection $X$ with shapes $\Delta(d, b, a+c)$ on side $\hat{A}$, $\Delta(a, c, b+d)$ on side $\hat{B}$, $\Delta(b, d, a+c)$ on side $\hat{C}$, and $\Delta(c, a, b+d)$ on side $\hat{D}$.

#### Note

While both front and back exist individually by EZ Holonomy (for $a, b, c, d \in (0, \pi/2)$ with $a + b + c + d = \pi$), neither drawn quadrilateral has side ratio $\sin(b)/\sin(a)$, and the two quadrilaterals are not in general similar:
1. In the drawn front diagram, the chord of central angle $2\bar{a} = \pi - 2a$ has length $A = 2R\sin(\bar{a}) = 2R\cos(a)$, so $B/A = \cos(b)/\cos(a) = \sin(\bar{b})/\sin(\bar{a})$.
2. In the drawn back diagram, the angle subtended by $\hat{A}$ at the opposite vertices is $c$ and the angle subtended by $\hat{B}$ is $d$, so the law of sines yields $\hat{B}/\hat{A} = \sin(d)/\sin(c)$ (the four sides are proportional to $(\sin c, \sin d, \sin a, \sin b)$ rather than $(\sin a, \sin b, \sin c, \sin d)$).

#### Lean counterexample

In `Reflections.lean`, `Papers.arxiv_1804_04024.chopsticks_drawn_counterexample` constructs both drawn diagrams on `ℂ` with $(a, b, c, d) = (\pi/6, \pi/4, \pi/4, \pi/3)$ (satisfying $0 < a, b, c, d < \pi/2$ and $a + b + c + d = \pi$) and proves:
- $B/A = \cos(\pi/4)/\cos(\pi/6) \neq \sin(\pi/4)/\sin(\pi/6)$,
- $\hat{B}/\hat{A} = \sin(\pi/3)/\sin(\pi/4) \neq \sin(\pi/4)/\sin(\pi/6)$, and
- $B/A \neq \hat{B}/\hat{A}$.

#### Amended statement

Swapping $x \leftrightarrow \bar{x}$ in the front isosceles triangles (base angles $\bar{a}, \bar{b}, \bar{c}, \bar{d}$ and central angles $2a, 2b, 2c, 2d$) and cyclically shifting the back angle labels by two steps — giving back triangles $\Delta(b, d, a+c)$ on $\hat{A}$, $\Delta(c, a, b+d)$ on $\hat{B}$, $\Delta(d, b, a+c)$ on $\hat{C}$, and $\Delta(a, c, b+d)$ on $\hat{D}$ — restores exact congruence of front and back on the same four concyclic vertices with $B/A = \hat{B}/\hat{A} = \sin(b)/\sin(a)$, $C/A = \hat{C}/\hat{A} = \sin(c)/\sin(a)$, and $D/A = \hat{D}/\hat{A} = \sin(d)/\sin(a)$, and realizes the stated Inscribed Angle property. This amended theorem is proved in `Papers.arxiv_1804_04024.chopsticks_repaired_cyclic_quadrilateral`.

## Source & Attribution

- **Title**: *Conway's doughnuts*
- **Author(s)**: Peter Doyle, Shikhin Sethi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1804.04024 (`arXiv:1804.04024v1`); arXiv math.HO (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formalizable mathematical definitions, lemmas, propositions, theorems, asymptotics, and geometric diagram constructions in Peter Doyle and Shikhin Sethi, *Conway's doughnuts* (`arXiv:1804.04024v1`, `dough.tex` and `figures/*.pdf`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All planar Euclidean geometry results are stated in general two-dimensional oriented Euclidean affine spaces (`NormedAddTorsor V P`, `InnerProductSpace ℝ V`, `Fact (Module.finrank ℝ V = 2)`, `Module.Oriented ℝ V (Fin 2)`) using Mathlib's oriented angles (`EuclideanGeometry.oangle`), unoriented angles (`EuclideanGeometry.angle`), `Orientation.rotation`, and `Affine.Triangle` centers (`incenter`, `circumcenter`, `orthocenter`). Complex-power asymptotics and concrete non-vacuity checks are stated on `ℂ` with `Complex.orientation`.

Narrative historical commentary in Section 7, open-ended discussion in Section 8, and the flip-book animation frames in Section 9 are non-theorem prose/illustrations and are not formalized. A labeling discrepancy in Figure 17 (Section 7) is documented with a compiling Lean counterexample and amended theorem in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`dough.tex`) | Formalized content | Lean module |
|:--- |:--- |:--- |
| Section 2 (lines 158–165, 214–225) | Triangle similarity classes `\Delta(A, B, C)`, gluing, direct similarities, Smillie holonomy criterion, **Lemma 2 (EZ Holonomy)** | `Holonomy.lean` |
| Section 2 (lines 167–212, Figure 1) | **Theorem 1 (Bisector Theorem)** and incenter identification | `SmallCases.lean` |
| Section 3 (lines 232–248, Figure 2) | **Theorem 3 (Morley's Theorem)** (7-triangle diagram) and equilateral trisector corollary | `SmallCases.lean` |
| Section 4 (lines 250–296, Figures 3–5) | **Theorem 4 (Conway's Theorem)** (13 triangles, Figure 4), Conway's icosahedron (19 triangles, Figure 3), and the 21-triangle angle-bisector variation (`circumcenter = incenter`, Figure 5) | `SmallCases.lean` |
| Section 5 (lines 300–441, Figures 6–8) | **Proposition 7 (Cyclotomic identity)**, **Proposition 6 (Corner fan)** (Figure 8), **Theorem 5 (Conway's doughnuts)** for all `n` (Figures 6–7), and specializations `n = 2, 3, 4, 5` | `Doughnuts.lean` |
| Section 6 (lines 449–468, Figure 9) | Renormalized doughnut-hole boundary convergence to `\mathrm{Im}(z^{\tau/(2A)}) = 1`, right-angle hyperbola `2xy = 1`, and 60-degree curve `3x^2 y - y^3 = 1` | `Asymptotics.lean` |
| Section 7 (lines 497–576, Figures 11–17) | Two-shape 6-triangle holonomy ring and exponential circle packing triangles (Figures 11–14), orthocenter and circumcenter diagrams (Figure 15, with Inscribed Angle Theorem), isogonal conjugate diagrams (Figure 16), and cyclic quadrilateral counterexample + amended theorem (Figure 17) | `Reflections.lean` |
