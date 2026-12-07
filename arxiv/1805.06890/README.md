# Walter Talbot's thesis (`arXiv:1805.06890v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Thomas Hales's note *"Walter Talbot's thesis"* (`arXiv:1805.06890v1`),
proving all mathematical results and proof steps under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: Walter Talbot's thesis
- **Author(s)**: Thomas Hales
- **Copyright**: Copyright © 2018 Thomas Hales (retained by the original author under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/1805.06890> (`arXiv:1805.06890v1`, `math.HO`, submitted
  2018-05-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided
  "as is", without warranties or conditions of any kind, either express or implied (see Section 5
  of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules under
  `Papers/arxiv-1805.06890/`) and its accompanying documentation (`README.md`) are
  an AI-generated mathematical formalization adapted from `arXiv:1805.06890v1`. All mathematical
  statements and proofs have been translated and formalized in Lean 4. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Scope & Summary of Results

All mathematical results in Sections 1 and 2 of `arXiv:1805.06890v1` are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hermitian forms & real-form decomposition (`talbot.tex:22–71`)**:
   - The real vector space $\mathrm{Herm}(V)$ of Hermitian sesquilinear forms on a complex vector
     space $V$, equipped with the representation $(g \cdot h)(u, v) = h(g^{-1} u, g^{-1} v)$ of
     $GL(V)$ and any group representation $\rho : W \to GL(V)$.
   - Splitting into real and imaginary parts over a real form $V_{\mathbb{R}}$:
     $\mathrm{Herm}(V) \cong \mathrm{Sym}^2(V_{\mathbb{R}}) \oplus \Lambda^2(V_{\mathbb{R}})
     \cong \mathrm{Bilin}(V_{\mathbb{R}})$ as $W$-representations, with character identities
     $\chi_{\mathrm{Herm}(V)}(g) = \chi_{V_{\mathbb{R}}}(g)^2$ for finite groups.
   - Irreducible decomposition of $\mathrm{Herm}(V)$ for the $(n - 1)$-dimensional standard
     representation $V = \{z \in \mathbb{C}^n \mid z_1 + \cdots + z_n = 0\}$ of $S_n$:
     $$\mathrm{Herm}(V) \cong 1 \oplus V_{\mathbb{R}} \oplus V_{n-2, 2} \oplus V_{n-2, 1, 1}
     \quad (n \ge 4),$$
     together with the low-rank boundary decompositions $\mathrm{Herm}(V) \cong 1$ ($n = 2$) and
     $\mathrm{Herm}(V) \cong 1 \oplus V_{\mathbb{R}} \oplus V_{1, 1, 1}$ ($n = 3$).
2. **Talbot chambers & Weyl chamber correspondence (`talbot.tex:73–109`)**:
   - Zero sets $Z(h) = \{u \in V \mid h(u, u) = 0\}$, positive/negative regions $h \ge 0$ and
     $h \le 0$, and relative regions $h_i \ge h_j$.
   - The permutation basis $h_i(z, z') = \overline{z_i} z'_i$ ($i = 1, \ldots, n$) spanning
     $1 \oplus V_{\mathbb{R}} \subset \mathrm{Herm}(V)$ (linearly independent for $n \ge 3$),
     with differences $h_i - h_j$ spanning the copy of $V_{\mathbb{R}}$.
   - Talbot chambers $T(g) = \{z \in V \mid |z_{g(1)}|^2 \ge \cdots \ge |z_{g(n)}|^2\}$: covering
     of $V$, transitive $S_n$-action $w \cdot T(g) = T(wg)$, intersections of distinct chambers
     contained in the walls $Z(h_i - h_j)$, pairwise disjointness and nonemptiness of open
     chambers for $n \ge 3$, and the $S_n$-equivariant correspondence with Weyl chambers on
     $V_{\mathbb{R}}$.
3. **Projective invariance & $S_5$ / $A_5$ Sylow-$5$ representations (`talbot.tex:111–124`)**:
   - Scaling invariance of $Z(h)$, sign regions, and Talbot chambers, inducing well-defined
     chambers in $\mathbb{P}(V)$.
   - Proof that $S_5$ has $6$ Sylow $5$-subgroups whose real permutation representation decomposes
     as $1 \oplus V_{2, 2, 1}$, that $V_{3, 2} \otimes \mathrm{sgn} \cong V_{2, 2, 1}$ over
     $\mathbb{R}$, and that upon restriction to $A_5$ the subspace $1 \oplus V_{3, 2} \subset
     \mathrm{Herm}(V)$ is isomorphic to the permutation representation on the six Sylow
     $5$-subgroups of $S_5$.

## Formalization Notes

Three minor rank and sign-twist conventions left implicit in the exposition are recorded explicitly
in the Lean statements:

- **Lemma 1 (`talbot.tex:55–59`)**: The partition $(n - 2, 2)$ requires $n \ge 4$. Accordingly,
  `hermitianFDRep_stdComplex_iso` assumes `4 ≤ n`, while the low-rank boundary decompositions are
  proved separately for $n = 2$ ($\mathrm{Herm}(V) \cong 1$, `hermitianFDRep_stdComplex_iso_two`)
  and $n = 3$ ($\mathrm{Herm}(V) \cong 1 \oplus V_{\mathbb{R}} \oplus V_{1, 1, 1}$,
  `hermitianFDRep_stdComplex_iso_three`).
- **Section 1, permutation basis and Equation (1) (`talbot.tex:81–102`)**: Linear independence of
  $h_1, \ldots, h_n$ (`linearIndependent_talbotForm`) and nonemptiness of the open Talbot chambers
  (`nonempty_talbotOpenChamber`) require $n \ge 3$. When $n = 2$, the relation $z_2 = -z_1$ on $V$
  forces $h_1 = h_2$ (`talbotForm 2 0 = talbotForm 2 1`) and $T^\circ(g) = \emptyset$.
- **Section 2, End notes (`talbot.tex:116–120`)**: Over $S_5$, twisting $1 \oplus V_{3, 2}$
  uniformly by the sign character yields $\mathrm{sgn} \oplus V_{2, 2, 1}$ rather than
  $1 \oplus V_{2, 2, 1}$ (their characters disagree on odd permutations such as $(1\,2)$). The
  formalization proves the componentwise $S_5$ sign twist
  $V_{3, 2} \otimes \mathrm{sgn} \cong V_{2, 2, 1}$ (`nonempty_iso_charTwist_schreyer_five_two`)
  together with the $A_5$-restriction equivalence
  $(1 \oplus V_{3, 2})|_{A_5} \cong \mathbb{R}[\mathrm{Syl}_5(S_5)]|_{A_5}$
  (`nonempty_iso_resAlternating_onePlusV32_sylowFive`).

## Module Map

- [`HermitianForms.lean`](Papers/arxiv_1805_06890/HermitianForms.lean): $\mathrm{Herm}(V)$,
  $GL(V)$- and $W$-actions, real-form splitting into symmetric and alternating bilinear forms,
  character formulas, and standard $S_n$-representation carriers `stdComplexSubmodule` and
  `stdRealSubmodule`.
- [`SpechtPartitions.lean`](Papers/arxiv_1805_06890/SpechtPartitions.lean): Real Specht module carrier `spechtModuleℝ`
  (via scalar extension from `TauCeti`'s rational Specht modules), hook and two-row Schreyer
  partitions `hookPartition` and `schreyerPartition`, conjugation, and hook-length dimensions.
- [`SymmetricDecomposition.lean`](Papers/arxiv_1805_06890/SymmetricDecomposition.lean): Young's-rule Kostka computations
  and the irreducible decomposition `hermitianFDRep_stdComplex_iso` of $\mathrm{Herm}(V)$ for
  $n \ge 4$, boundary cases $n = 2, 3$, and $n = 4$ witnesses.
- [`TalbotChambers.lean`](Papers/arxiv_1805_06890/TalbotChambers.lean): Zero sets $Z(h)$,
  permutation basis `talbotForm`, $1 \oplus V_{\mathbb{R}} \subset \mathrm{Herm}(V)$, Talbot
  chambers `talbotChamber`, wall intersections, open chambers, and Weyl chamber correspondence.
- [`EndNotesSylow.lean`](Papers/arxiv_1805_06890/EndNotesSylow.lean): Projective invariance in
  $\mathbb{P}(V)$, Sylow $5$-subgroups of $S_5$ (`card_sylow_five_perm_five`), the sign twist
  $V_{3, 2} \otimes \mathrm{sgn} \cong V_{2, 2, 1}$, and the $A_5$-equivalence
  `nonempty_iso_resAlternating_onePlusV32_sylowFive`.
