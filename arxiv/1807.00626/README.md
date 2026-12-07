# Formalization of `arXiv:1807.00626v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Zilin Jiang and Amir Yehudayoff,
*An isoperimetric inequality for Hamming balls and local expansion in hypercubes*
(`arXiv:1807.00626v3`, `iso_ball.tex`).

All 13 mathematical statements of the paper (Theorems 1 and 4, Propositions 2, 3, 5, 8, and 9,
Lemmas 6 and 7, and the four internal proof claims) are formalized and verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1807_00626`.

## Formalization Notes

Formalized from `iso_ball.tex` (`arXiv:1807.00626v3`, Zilin Jiang and Amir Yehudayoff,
*An isoperimetric inequality for Hamming balls and local expansion in hypercubes*).

### 1. Explicit Interior Domain Guard `0 < r < n` in Proposition 9

- **Exact source location**:
  `iso_ball.tex`, Section 4, Proposition 9 (`iso_ball.tex:712-717`; proof at
  `iso_ball.tex:719-725`).
  The source states:
  > If $H \sim \mathfrak{H}(r; \lfloor n/2 \rfloor, n)$, then for all $k \in \mathbb{N}$,
  > $\Pr(H = k) \le O\left(\sqrt{\frac{n}{r(n-r)}}\right)$.
- **Domain guard**:
  The formula $\sqrt{n / (r(n - r))}$ requires the strict interior condition $0 < r < n$ so that
  the denominator $r(n - r)$ is nonzero. The proof itself divides by $\sqrt{r}$ and
  $\sqrt{n - r}$ (`iso_ball.tex:723`), and both applications in Section 4 lie strictly in the
  interior ($R / 2 \le r \le R \le n / 2$ with $R \ge 3$ at `iso_ball.tex:743`, and
  $r + 1$ / $r - 1$ with $r, s \ge \varepsilon n \ge 2$ at `iso_ball.tex:776-786`). At the
  boundary endpoints $r = 0$ and $r = n$, $H$ is a point mass ($\Pr(H = 0) = 1$ or
  $\Pr(H = \lfloor n/2 \rfloor) = 1$) while $r(n - r) = 0$ (which evaluates to `0` under Lean's
  totalized real division).
- **Lean declarations** (`Sharpness.lean`):
  - `Papers.arxiv_1807_00626.hypergeometricMeasure_half_singleton_le`
    (`Sharpness.lean:95-107`): for all `n r k : ℕ` with `0 < r` and `r < n`,
    `(hypergeometricMeasure n (n / 2) r).real {k} ≤ Real.sqrt 3 * Real.sqrt ((n : ℝ) / ((r : ℝ) * (n - r : ℕ)))`.
  - `Papers.arxiv_1807_00626.hypergeometricMeasure_half_singleton_bound`
    (`Sharpness.lean:111-116`): existential `∃ C > 0, ∀ {n r k : ℕ}, 0 < r → r < n → ...`
    form matching the source's asymptotic constant notation.

### 2. Non-Restrictive Generalizations and Statement Conventions (No Added Hypotheses)

The following formalizations omit unbound or unused hypotheses present in the LaTeX text without
adding any extra hypotheses:

- **Proposition 5 (`iso_ball.tex:160-165`)**:
  Line 161 includes the unbound phrase `"and r, s ≥ r₀"`, which does not appear in the proof
  (`iso_ball.tex:759-792`).
  `Papers.arxiv_1807_00626.exists_subset_card_floor_vertexBoundary_subsetHypercubeGraph_le`
  (`Sharpness.lean:671-772`) omits `r, s ≥ r₀`, absorbing bounded `n < ⌈2 / ε⌉₊` into the
  constant `C(ε)`.
- **Proposition 8 (`iso_ball.tex:426-428`)**:
  Assumes `x₁⁻ < x₂⁻` and `x₁⁺ < x₂⁺`, which hold in the application (Section 3, Claim 2) but are
  unused in the proof (`iso_ball.tex:430-436`).
  `Papers.arxiv_1807_00626.quadratic_root_interlace` (`QuadraticInterlacing.lean:96-138`) omits
  both unused inequalities, strictly generalizing Proposition 8.
- **Proposition 3 (`iso_ball.tex:132-141`)**:
  Assumes `r, s` are positive integers, whereas
  `Papers.arxiv_1807_00626.normalized_matching_hypercube`,
  `Papers.arxiv_1807_00626.card_cubeLowerShadow_mul_ge`, and
  `Papers.arxiv_1807_00626.card_cubeUpperShadow_mul_ge` (`Defs.lean:713-752`) hold for all
  `r, s : ℕ` (including `r = 0` and `s = 0`).

## Source & Attribution

- **Title**: *An isoperimetric inequality for Hamming balls and local expansion in hypercubes*
- **Author(s)**: Zilin Jiang, Amir Yehudayoff
- **Source**: [https://arxiv.org/abs/1807.00626](https://arxiv.org/abs/1807.00626) (formalized arXiv record: [`arXiv:1807.00626v3`](https://arxiv.org/abs/1807.00626v3), 2022-02-08); DOI: [10.37236/9860](https://doi.org/10.37236/9860); Journal reference: The Electronic Journal of Combinatorics, volume 29, issue 1, #P1.15, January 2022
- **Copyright**: Copyright © 2018–2022 Zilin Jiang, Amir Yehudayoff (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1807_00626/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Dependencies

- **`Mathlib`**: `Mathlib.Combinatorics.SetFamily.{Shadow,LYM}`,
  `Mathlib.Algebra.Polynomial.Eval.Defs`, `Mathlib.Analysis.Real.Sqrt`,
  `Mathlib.Analysis.SpecialFunctions.Pow.Real`.
- **`TauCeti`**: `TauCeti.Data.Nat.Choose.Central`,
  `TauCeti.Probability.Distributions.Hypergeometric.{Basic,Symmetry}`.
- **`PaperLib`**: `PaperLib.Combinatorics.Digraph.Isoperimetry`,
  `PaperLib.Combinatorics.SimpleGraph.HammingGraph`,
  `PaperLib.Combinatorics.SetFamily.{Trace,Sperner}`,
  `PaperLib.Analysis.SpecialFunctions.CentralBinom`.

## Module Summary

| Module | Lines | Role |
|:--- |:---: |:--- |
| [`Defs.lean`](Papers/arxiv_1807_00626/Defs.lean) | 756 | Hypercube $Q_n$, Hamming ball $B_n(r)$, shadows, normalized matching (Proposition 3) |
| [`BinomialBounds.lean`](Papers/arxiv_1807_00626/BinomialBounds.lean) | 581 | Density monotonicity (Lemma 6), ball-stepping, tail & central-binomial bounds |
| [`QuadraticInterlacing.lean`](Papers/arxiv_1807_00626/QuadraticInterlacing.lean) | 508 | Quadratic root interlacing (Proposition 8) and Appendix B inequalities (17)–(18) |
| [`LocalExpansion.lean`](Papers/arxiv_1807_00626/LocalExpansion.lean) | 1458 | Local expansion theorem (Theorem 4) and residual shadow-excess bound |
| [`Sharpness.lean`](Papers/arxiv_1807_00626/Sharpness.lean) | 1156 | Hypergeometric middle-layer bound (Proposition 9) and sharpness (Propositions 2 and 5) |
| [`HammingBallIsoperimetry.lean`](Papers/arxiv_1807_00626/HammingBallIsoperimetry.lean) | 1452 | Threshold radius, technical bound (Lemma 7), Hamming-ball isoperimetry (Theorem 1) |
| [`Witnesses.lean`](Papers/arxiv_1807_00626/Witnesses.lean) | 679 | Section 1 half-space benchmark, Proposition 3 sharpness identities, and private non-vacuity checks |

## Source Correspondence

All declarations below live in `namespace Papers.arxiv_1807_00626`.

| Source Item (`iso_ball.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Theorem 1 (`iso_ball.tex:78-87`) | `exists_ncard_vertexBoundary_hammingBallGraph_ge` (`HammingBallIsoperimetry.lean`) | Faithful |
| Proposition 2 (`iso_ball.tex:91-96`) | `exists_subset_card_floor_vertexBoundary_hammingBallGraph_le` (`Sharpness.lean`) | Faithful |
| Half-space benchmark (`iso_ball.tex:118-122`) | `hammingBallGraph_halfSpace_slice_benchmark` (`Witnesses.lean`) | Exact evaluation (`#ℳ = 8`, boundary `2` in `B_4(2)`) |
| Proposition 3 (`iso_ball.tex:132-141`) | `normalized_matching_hypercube`, `card_cubeLowerShadow_mul_ge`, `card_cubeUpperShadow_mul_ge` (`Defs.lean`); sharpness identities `card_cubeLowerShadow_filter_not_mem`, `card_cubeUpperShadow_filter_mem` (`Witnesses.lean`) | Generalizes to all `r, s : ℕ` |
| Theorem 4 (`iso_ball.tex:147-152`, Eq. (1)) | `ncard_vertexBoundary_subsetHypercubeGraph_ge`, `card_cubeLowerShadow_add_card_cubeUpperShadow_sub_ge` (`LocalExpansion.lean`) | Faithful |
| Proposition 5 (`iso_ball.tex:160-165`) | `exists_subset_card_floor_vertexBoundary_subsetHypercubeGraph_le` (`Sharpness.lean`) | Generalizes by omitting unbound `r, s ≥ r₀` |
| Lemma 6 (`iso_ball.tex:173-181`) | `card_powersetCard_div_card_powersetCardLe_ge`, `card_powersetCard_div_card_powersetCardLe_antitone`, `card_powersetCardLe_div_sqrt_le_card_powersetCard` (`BinomialBounds.lean`) | Faithful |
| Lemma 7 (`iso_ball.tex:185-198`), with Claims 1 & 2 (`iso_ball.tex:221-223`, `iso_ball.tex:260-269`) | `hammingBallThreshold`, `ncard_vertexBoundary_hammingBallGraph_ge_of_nonempty` (`HammingBallIsoperimetry.lean`) | Faithful |
| Proposition 8 (`iso_ball.tex:426-428`) | `quadratic_root_interlace` (`QuadraticInterlacing.lean`) | Generalizes by omitting unused `x₁⁻ < x₂⁻`, `x₁⁺ < x₂⁺` |
| Section 3, Claims 1 & 2 (`iso_ball.tex:582-584`, `iso_ball.tex:621-623`) and Appendix B Eqs. (17)–(18) (`iso_ball.tex:840-902`) | `localExpansion_alpha_const_lt`, `localExpansion_discriminant_lt`, `exists_roots_monic_quadratic_neg_pos`, `exists_roots_monic_quadratic_pos_neg` (`QuadraticInterlacing.lean`) and private proof helpers (`LocalExpansion.lean`) | Faithful |
| Proposition 9 (`iso_ball.tex:712-717`) | `hypergeometricMeasure_half_singleton_le`, `hypergeometricMeasure_half_singleton_bound` (`Sharpness.lean`) | Faithful with explicit interior domain guard `0 < r < n` |

## Verification

Build the package with Lake:

```bash
lake build
```
