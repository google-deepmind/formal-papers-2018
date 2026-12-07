# The Hessenberg Matrices and Catalan and Its Generalized Numbers (`arXiv:1810.09170`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jishe Feng, *The Hessenberg matrices and Catalan and its generalized
numbers* (`arXiv:1810.09170`), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Hessenberg matrices and Catalan and its generalized numbers*
- **Author(s)**: Jishe Feng
- **Copyright**: Copyright © 2018 Jishe Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.09170 (`arXiv:1810.09170v1`); arXiv math.CO (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, corollaries, algorithmic reductions, and worked numerical examples from
Sections 1--4 of `main.tex` are formalized without `sorry` and
under standard Lean axioms:

- **Background theorems proved in `PaperLib`**:
  - Kreweras's nonlinear-boundary lattice-path determinant theorem (Krattenthaler, *Handbook of
    Enumerative Combinatorics*, Theorem 10.7.1) in `PaperLib.Combinatorics.LatticePath.Kreweras`.
  - Rational-slope Dyck path characterization, Raney's cycle lemma enumerating $k$-Fuss--Catalan
    paths against `Nat.fussCatalan` and `catalan`, and Bizley's (1954) partition-sum formula for
    coprime rational slopes in `PaperLib.Combinatorics.LatticePath.RationalDyck`.
- **Paper-specific results in `namespace Papers.arxiv_1810_09170`**:
  - Normalized upper Hessenberg matrices (`IsNormalizedUpperHessenberg`) and Theorem 1.
  - Theorem 2 (determinantal representation of the $k$-Fuss--Catalan numbers, plus ternary $k = 2$,
    Catalan $k = 1$, and explicit sequence verifications for $k \in \{1, 2, 3\}$).
  - Theorem 3 (determinantal representation of the rational-slope generalized Fuss--Catalan
    numbers $W_n(m, r)$, equivalence with Bizley's formula for coprime $m, r$, and exact
    evaluation at $(m, r, n) = (7, 16, 1)$ giving $10659$).
  - Section 4 iterative forward row-elimination reducing normalized upper Hessenberg matrices with
    non-vanishing leading principal minors to upper triangular form, unconditional strict
    positivity of all pivots on Kreweras and Fuss--Catalan matrices, exact entrywise verification
    of the $4 \times 4$ ($\det = 3$) and $9 \times 9$ ($\det = 43$) worked reductions, and a
    zero-pivot sharpness witness.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (Introduction, Theorem 1) | `Papers/arxiv_1810_09170/Defs.lean` | `IsNormalizedUpperHessenberg`, `theorem1_krattenthaler_lattice_path_det`, `fussCatalanHessenbergMatrix`, `generalizedFussCatalanMatrix` |
| Section 2 ($k$-Fuss--Catalan numbers, Theorem 2) | `Papers/arxiv_1810_09170/FussCatalan.lean` | `FussCatalanPath`, `theorem2_fussCatalan_det`, `theorem2_fussCatalan_det_rat`, `ternary_det`, `catalan_det`, `catalan_det_list`, `ternary_det_list`, `fussCatalan_three_det_list` |
| Section 3 (Generalized Fuss--Catalan numbers, Theorem 3) | `Papers/arxiv_1810_09170/GeneralizedFussCatalan.lean` | `GeneralizedFussCatalanPath`, `theorem3_generalizedFussCatalan_det`, `det_generalizedFussCatalanMatrix_eq_bizleyWeightedSum`, `det_generalizedFussCatalanMatrix_7_16_1` |
| Section 4 (Evaluate the determinants) | `Papers/arxiv_1810_09170/Elimination.lean` | `hessenbergReduce`, `isUpperTriangular_hessenbergReduce`, `det_eq_prod_diag_hessenbergReduce`, `det_krewerasMatrix_eq_prod_diag_hessenbergReduce`, `hessenbergReduce_example4x4`, `hessenbergReduce_example9x9` |
| Top-level export | `Papers/arxiv_1810_09170.lean` | Re-exports all four paper modules |

## Formalization Notes

See `README.md#formalization-notes` (`None.`).
