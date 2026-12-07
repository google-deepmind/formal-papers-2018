# Bimodules over Hom-Jordan and Hom-Alternative Algebras (`arXiv:1804.00835v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Sylvain Attan, *"Bimodules over
Hom-Jordan and Hom-alternative algebras"*, `arXiv:1804.00835v1`.

## Source & Attribution

- **Title**: *Bimodules over Hom-Jordan and Hom-alternative algebras*
- **Author**: Sylvain Attan (Département de Mathématiques, Université d'Abomey-Calavi, Cotonou,
  Bénin)
- **Copyright**: Copyright © 2018 Sylvain Attan (retained under the source license)
- **Source**: [https://arxiv.org/abs/1804.00835](https://arxiv.org/abs/1804.00835) — formalized
  from `arXiv:1804.00835v1` (`2018-04-03`, `math.RA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of
  any kind, as set forth in Section 5 of `CC BY 4.0`
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1804_00835/` (together
  with `README.md`) are an AI-generated formal mathematical adaptation and translation of the
  definitions, propositions, lemmas, theorems, and corollaries of `arXiv:1804.00835v1` into Lean 4.
  No endorsement by, or affiliation with, the original author is implied.

## Scope

- **Coverage & generality**: Covers every formalizable definition, remark, example, lemma,
  proposition, theorem, and corollary of Sections 2, 3, and 4 of `arXiv:1804.00835v1` (all 19
  numbered propositions, lemmas, theorems, and corollaries). Whereas the paper states a standing
  ground-field assumption $\mathrm{char}(\mathbb{K}) = 0$, the Lean development generalizes the
  theory to arbitrary commutative rings $R$, assuming `[Invertible (2 : R)]` or
  `[Invertible (3 : R)]` only on the specific results whose proofs divide by $2$ or $3$ (both hold
  automatically over every field of characteristic $0$).

## Formalization Notes

- **Minor typographical clarifications (Corollary 3.7, Theorem 4.2, Theorem 4.3)**: In the source
  LaTeX, Corollary 3.7 writes $\rho_l \circ (\alpha_V \otimes \alpha_A^{n+1})$ for the right
  action $\tilde{\rho}_r^n$, Theorem 4.2 writes $(a \otimes v \mapsto v \cdot a)$ and
  $\alpha_V \circ \rho_r = \rho_l \circ (\alpha_V \otimes \alpha_A)$, and Theorem 4.3 writes
  $(v \otimes a \mapsto a \cdot v)$. In each case the intended types and proofs are unambiguous,
  and the formalization uses the typed `HomAlgebra.LeftAction` and `HomAlgebra.RightAction`
  structure maps directly.
- **Unconditional strengthening of Corollary 4.15**: Corollary 4.15 states a periodicity assumption
  $\alpha_V^n = \mathrm{Id}_V$ when applying Proposition 4.12 to Theorem 4.14. In Lean,
  `Papers.arxiv_1804_00835.isHomJordanBimodule_yauTwistBimodule_twistPow` is proved directly from
  the underlying ordinary Jordan bimodule unconditionally for every $n \in \mathbb{N}$, without
  requiring $\alpha_V^n = \mathrm{Id}_V$.

## Section-to-Module Mapping

| Paper section (`arXiv:1804.00835v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2: Preliminaries and main results (Definitions 2.1–2.4, 2.8, 2.10; Remarks 2.5, 2.9; Propositions 2.6–2.7) | `PaperLib/Algebra/HomAlgebra/Basic.lean`, `PaperLib/Algebra/HomAlgebra/Bimodule.lean` | `HomModule`, `HomModuleHom`, `HomAlgebra`, `HomAlgebraHom`, `HomAlgebra.homAssociator`, `HomAlgebra.homTeichmuller`, `HomAlgebra.IsHomAssociative`, `HomAlgebra.IsHomAlternative`, `HomAlgebra.IsHomJordan`, `HomAlgebra.plus`, `HomAlgebra.IsHomAlternative.instIsHomJordanPlus`, `HomAlgebra.IsHomAssociative.isHomJordan_plus`, `HomAlgebra.LeftAction`, `HomAlgebra.RightAction`, `HomAlgebra.BimoduleAction`, `HomAlgebra.BimoduleAction.modAssocL`, `HomAlgebra.BimoduleAction.modAssocM`, `HomAlgebra.BimoduleAction.modAssocR`, `HomAlgebra.IsHomAssocLeftModule`, `HomAlgebra.IsHomAssocRightModule`, `HomAlgebra.IsHomAssocBimodule` |
| Section 3: Hom-bimodule over Hom-alternative algebras (Definitions 3.1–3.2; Remark 3.3; Example 3.4; Proposition 3.5; Theorem 3.6; Corollary 3.7; Lemma 3.8; Theorem 3.9) | [`HomAlternativeBimodule.lean`](Papers/arxiv_1804_00835/HomAlternativeBimodule.lean) | `Papers.arxiv_1804_00835.IsHomAltLeftModule`, `Papers.arxiv_1804_00835.IsHomAltRightModule`, `Papers.arxiv_1804_00835.IsHomAltBimodule`, `Papers.arxiv_1804_00835.isHomAltBimodule_iff_skew_and_diag`, `Papers.arxiv_1804_00835.isHomAltBimodule_regular`, `Papers.arxiv_1804_00835.isHomAltBimodule_ofOrdinary`, `Papers.arxiv_1804_00835.isHomAltBimodule_twistPow`, `Papers.arxiv_1804_00835.yauTwistBimodule`, `Papers.arxiv_1804_00835.isHomAltBimodule_yauTwistBimodule`, `Papers.arxiv_1804_00835.isHomAltBimodule_yauTwistBimodule_twistPow`, `Papers.arxiv_1804_00835.IsHomAltBimodule.modAssocR_diag`, `Papers.arxiv_1804_00835.isHomAlternative_splitNullExt` |
| Section 4: Hom-bimodule over Hom-Jordan algebras (Definitions 4.1, 4.5; Theorems 4.2–4.3, 4.8, 4.14, 4.16; Propositions 4.4, 4.10, 4.12; Remarks 4.6; Example 4.7; Lemmas 4.9, 4.11; Corollaries 4.13, 4.15) | [`HomJordanBimodule.lean`](Papers/arxiv_1804_00835/HomJordanBimodule.lean) | `Papers.arxiv_1804_00835.IsHomJordanRightModule`, `Papers.arxiv_1804_00835.IsHomJordanLeftModule`, `Papers.arxiv_1804_00835.IsHomJordanRightSpecial`, `Papers.arxiv_1804_00835.IsHomJordanLeftSpecial`, `Papers.arxiv_1804_00835.IsHomJordanRightSpecial.toIsHomJordanRightModule`, `Papers.arxiv_1804_00835.IsHomJordanLeftSpecial.toIsHomJordanLeftModule`, `Papers.arxiv_1804_00835.IsHomAltRightModule.toPlusRightSpecial`, `Papers.arxiv_1804_00835.IsHomAltLeftModule.toPlusLeftSpecial`, `Papers.arxiv_1804_00835.IsHomJordanBimodule`, `Papers.arxiv_1804_00835.isHomJordanBimodule_iff_modAssoc`, `Papers.arxiv_1804_00835.IsHomJordanBimodule.modAssocM_sq_eq_zero`, `Papers.arxiv_1804_00835.isHomJordanBimodule_regular`, `Papers.arxiv_1804_00835.isHomJordanBimodule_ofOrdinary`, `Papers.arxiv_1804_00835.isHomJordanBimodule_symmetrize`, `Papers.arxiv_1804_00835.isHomAssocRightModule_toPlusRightSpecial`, `Papers.arxiv_1804_00835.isHomAssocLeftModule_toPlusLeftSpecial`, `Papers.arxiv_1804_00835.isHomJordanBimodule_symmetrize_of_homAssoc`, `Papers.arxiv_1804_00835.isHomJordanBimodule_twistPow`, `Papers.arxiv_1804_00835.isHomJordanBimodule_twistPow_two_of_involution`, `Papers.arxiv_1804_00835.isHomJordanBimodule_yauTwistBimodule`, `Papers.arxiv_1804_00835.isHomJordanBimodule_yauTwistBimodule_twistPow`, `Papers.arxiv_1804_00835.isHomJordan_splitNullExt` |
| Concrete characteristic-zero non-vacuity models | [`Witnesses.lean`](Papers/arxiv_1804_00835/Witnesses.lean) | `Papers.arxiv_1804_00835.octonionFlipHom`, `Papers.arxiv_1804_00835.octonionFlipTwist`, `Papers.arxiv_1804_00835.mat2DiagConjHom`, `Papers.arxiv_1804_00835.mat2ConjTwist`, `Papers.arxiv_1804_00835.antiCommMat2ConjHom`, `Papers.arxiv_1804_00835.antiCommMat2ConjHom_involution` |

## Verification

```bash
lake build --no-ansi -q PaperLib.Algebra.HomAlgebra.Basic PaperLib.Algebra.HomAlgebra.Bimodule Papers.arxiv_1804_00835.HomAlternativeBimodule Papers.arxiv_1804_00835.HomJordanBimodule Papers.arxiv_1804_00835.Witnesses
lake exe runLinter --no-build PaperLib.Algebra.HomAlgebra.Basic PaperLib.Algebra.HomAlgebra.Bimodule Papers.arxiv_1804_00835.HomAlternativeBimodule Papers.arxiv_1804_00835.HomJordanBimodule Papers.arxiv_1804_00835.Witnesses
lake exe module-system PaperLib
lake exe axioms --module PaperLib.Algebra.HomAlgebra.Basic
lake exe axioms --module PaperLib.Algebra.HomAlgebra.Bimodule
lake exe axioms --module Papers.arxiv_1804_00835.HomAlternativeBimodule
lake exe axioms --module Papers.arxiv_1804_00835.HomJordanBimodule
lake exe axioms --module Papers.arxiv_1804_00835.Witnesses
```
