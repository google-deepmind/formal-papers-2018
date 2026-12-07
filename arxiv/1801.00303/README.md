# Isoperimetric Inequality for Paths with Finite $p$-Variation (`arXiv:1801.00303v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George Galvin's preprint *An elementary proof of an isoperimetric inequality for paths with finite $p$-variation* (`arXiv:1801.00303v1`, `GalvinWindingNumber.tex`).

## Formalization Notes

Notes on compiled statements in George Galvin, *An elementary proof of an isoperimetric inequality for paths with finite $p$-variation* (`arXiv:1801.00303v1`, `GalvinWindingNumber.tex`).

### 1. Statement Discrepancies Requiring Additional Hypotheses or Exponents

#### Lemma 2.1 (Eqs. (2)–(3), `GalvinWindingNumber.tex` lines 117–131, `arXiv:1801.00303v1`)

- **Compiled statement**: Defines the concatenation of continuous closed curves $\beta_1, \beta_2 : [0, 1] \to \mathbb{R}^2$ by
  $$(\beta_1 \star \beta_2)(t) = \begin{cases} \beta_1(2t), & 0 \le t \le \frac{1}{2}, \\ \beta_2(2t - 1) - \beta_2(0) + \beta_1(1), & \frac{1}{2} \le t \le 1, \end{cases}$$
  and states $\eta(\beta_1 \star \beta_2, (x, y)) = \eta(\beta_1, (x, y)) + \eta(\beta_2, (x, y))$ (implicitly for $(x, y)$ outside the traces).
- **Note**: Translating $\beta_2$ by $\beta_1(1) - \beta_2(0)$ ensures continuity at $t = 1/2$ even when $\beta_1(1) \neq \beta_2(0)$, but shifts the winding number of the second loop to $\eta(\beta_2, (x, y) + \beta_2(0) - \beta_1(1))$ (`planarWindingNumber_pathStar` in `WindingAdditivity.lean`). The unshifted identity holds when $\beta_1(1) = \beta_2(0)$ (`planarWindingNumber_pathStar_of_eq`, which covers the polygonal splitting used in Lemma 2.3).
- **Lean counterexample**: `Papers.arxiv_1801_00303.exists_counterexample_planarWindingNumber_pathStar` in `WindingAdditivity.lean` constructs two unit circles $\beta_1(t) = (\cos 2\pi t, \sin 2\pi t)$ and $\beta_2(t) = (4 + \cos 2\pi t, \sin 2\pi t)$ of finite $1$-variation on $[0, 1]$, together with $z = (4, 0)$ outside the traces of $\beta_1$, $\beta_2$, and $\beta_1 \star \beta_2$, where $\eta(\beta_1 \star \beta_2, z) = 0 \neq 0 + 1 = \eta(\beta_1, z) + \eta(\beta_2, z)$.

#### Theorem 3.1 (Eq. (9), `GalvinWindingNumber.tex` lines 274–279, `arXiv:1801.00303v1`)

- **Compiled statement**: States that for any partition $\mathcal{P} = (t_0 < t_1 < \dots < t_k)$ (with $k \ge 2$ so $\{1, \dots, k - 1\}$ is nonempty), there exists $j \in \{1, \dots, k - 1\}$ such that
  $$\|\gamma\|_{p, [t_{j-1}, t_{j+1}]} \le \frac{2}{k - 1} \|\gamma\|_{p, [0, 1]}.$$
- **Note**: The inequality holds in $p$-th-power form (equivalently with $(2 / (k - 1))^{1/p}$ on the right-hand side):
  $$\|\gamma\|_{p, [t_{j-1}, t_{j+1}]}^p \le \frac{2}{k - 1} \|\gamma\|_{p, [0, 1]}^p, \qquad \|\gamma\|_{p, [t_{j-1}, t_{j+1}]} \le \left(\frac{2}{k - 1}\right)^{1/p} \|\gamma\|_{p, [0, 1]},$$
  proved in `exists_mem_fin_pVariationSeminorm_rpow_le` and `exists_mem_fin_pVariationSeminorm_le` (`Variation.lean`). Indeed, lines 284, 291, 296, and 345 of `GalvinWindingNumber.tex` subsequently apply the $p$-th-power form directly. Without the $p$-th power / $(1/p)$ exponent, the literal inequality can fail for $p \in (1, 2)$.
- **Lean counterexample**: `Papers.arxiv_1801_00303.exists_counterexample_partition_selection_without_rpow` in `Variation.lean` exhibits $p = 3/2 \in [1, 2)$, the uniform $8$-cell partition $P$ of $[0, 1]$, and a continuous closed polygonal curve $\gamma$ on $[0, 1]$ with $\|\gamma\|_{3/2, [0, 1]} \le 4$ whose two-cell seminorms satisfy $\|\gamma\|_{3/2, [t_{j-1}, t_{j+1}]} \ge 2^{2/3} > 8/7 \ge \frac{2}{7} \|\gamma\|_{3/2, [0, 1]}$ for every $j \in \{1, \dots, 7\}$.

### 2. Standing Assumptions & Typography

- **Exponent range $q \ge 1$ in Lemma 2.2 (Eq. (4), lines 134–140) and Lemma 3.2 (Eq. (14), lines 332–336)**: Both statements inherit the standing assumption $q \in [1, 2/p)$ from Theorem 1.1 (`GalvinWindingNumber.tex` line 68), which is needed for Minkowski's inequality (`rpow_integral_abs_add_le`, `rpow_integral_abs_planarWindingNumber_interp_le`).
- **Typographical notation in Lemma 3.3 (Eq. (18), lines 385–389)**: The expression $\cup_{n=1}^\infty \gamma^{\mathcal{P}_n} \cup \gamma^n$ writes $\gamma^n$ where the curve trace $\gamma([0, 1])$ is meant (`tendsto_planarWindingNumber_uniformStrictPartition_of_notMem_union` and `liminf_planarWindingNumber_uniformStrictPartition_eq_of_notMem_union` in `Isoperimetric.lean`).
- **Uncompiled draft block (`GalvinWindingNumber.tex` lines 144–197)**: Enclosed in `\iffalse ... \fi` and therefore excluded from the compiled preprint and from formalization.

## Source & Attribution

- **Title**: *An elementary proof of an isoperimetric inequality for paths with finite $p$-variation*
- **Author(s)**: George Galvin
- **Copyright**: Copyright © 2016–2018 George Galvin (August 2016 manuscript, submitted 2017-12-31, announced January 2018 as `arXiv:1801.00303v1`; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1801.00303 (`arXiv:1801.00303v1`, math.CA; August 2016 manuscript, submitted 2017-12-31, announced January 2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and counterexamples are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_1801_00303`.

- **Compiled-source boundary**: Formalizes all compiled definitions, lemmas, and theorems of `GalvinWindingNumber.tex` (`arXiv:1801.00303v1`, lines 1–475). The uncompiled `\iffalse ... \fi` block at lines 144–197 is excluded, and Figure 1 (`phi.png`, absent from the arXiv source archive) illustrates the polygonal vertex-removal difference proved algebraically in `TriangleRemoval.lean`.
- **Canonical carriers & upstream foundations**: Planar curves map into `EuclideanSpace ℝ (Fin 2)` bridged via `planeEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` to `TauCeti`'s topological circle degree (`TauCeti.Topology.Circle.Degree`), piecewise `C¹` / polygonal contour winding weights (`TauCeti.Analysis.Green.Polygonal.Fan`, `TauCeti.Analysis.Green.Affine.Triangle`), and `PaperLib`'s $p$-variation (`HasFinitePVariationOn`, `pVariationSeminorm`), interval subdivisions (`IntervalSubdivision.piecewiseLinear`), uniform polygonal convergence (`tendstoUniformlyOn_piecewiseLinear`), and zero planar area for finite-$p$-variation traces with `0 < p < 2` (`measure_image_Icc_eq_zero_of_hasFinitePVariationOn_euclidean`), together with Mathlib's `riemannZeta` Dirichlet series (`Mathlib.NumberTheory.LSeries.RiemannZeta`).
- **Non-vacuity & regularity**: Theorem 1.1 explicitly proves `Integrable` and `MemLp` regularity for $|\eta(\gamma, z)|^q$ before passing to Bochner and iterated double integrals (`integrable_abs_planarWindingNumber_rpow`, `memLp_planarWindingNumber`), and `exists_nontrivial_isoperimetric_winding_inequality` verifies all hypotheses jointly on the unit circle loop with strictly positive $L^1$ winding integral.

## Module Structure & Source Correspondence

| Module | Source items (`GalvinWindingNumber.tex`) | Key Lean declarations (`Papers.arxiv_1801_00303`) |
|:--- |:--- |:--- |
| `Defs.lean` | Definition 2.1 (L81–83), Definition 2.2 (L86–92), Definition 3.1 (L379–381) | `planeVec`, `planeEquivComplex`, `integral_plane_eq_double_integral`, `StrictPartition`, `StrictPartition.eraseInterior`, `StrictPartition.interp`, `uniformStrictPartition` |
| `Variation.lean` | Definition 2.3 (L96–102), Lemma 2.2 (Eq. (4), L134–140), Theorem 3.1 (Eq. (9), L274–279) | `pVariationSeminorm_eq_sSup_strictPartition`, `eqOn_const_of_hasFinitePVariationOn_lt_one`, `rpow_integral_abs_add_le`, `rpow_integral_abs_finset_sum_le`, `rpow_lintegral_abs_add_le`, `exists_mem_fin_pVariationSeminorm_rpow_le`, `exists_counterexample_partition_selection_without_rpow` |
| `Winding.lean` | Definition 2.4 (L104–113) | `unitDirection`, `IsAngleLift`, `exists_isAngleLift`, `angleLift_sub_div_two_pi_eq`, `planarWindingNumber`, `planarWindingNumber_eq_of_isAngleLift`, `planarWindingNumber_eq_of_norm_sub_lt`, `measurable_planarWindingNumber` |
| `WindingAdditivity.lean` | Lemma 2.1 (Eqs. (2)–(3), L117–131) | `pathStar`, `planarWindingNumber_pathStar`, `planarWindingNumber_pathStar_of_eq`, `exists_counterexample_planarWindingNumber_pathStar` |
| `PolygonalWinding.lean` | Sec 2–3 polygonal winding & two-edge vanishing (Eq. (11), L300–306) | `planarWindingNumber_interp_eq_windingWeight`, `memLp_planarWindingNumber_interp`, `integrable_abs_planarWindingNumber_interp_rpow`, `planarWindingNumber_interp_eq_zero_of_le_two` |
| `TriangleRemoval.lean` | Lemma 2.3 (Eqs. (5)–(8), L199–267) | `volume_standardTriangle`, `volume_convexHull_plane_triangle`, `planarWindingNumber_interp_sub_eraseInterior`, `integral_abs_planarWindingNumber_eraseInterior_rpow_eq`, `integral_abs_planarWindingNumber_eraseInterior_rpow_le`, `double_integral_abs_planarWindingNumber_eraseInterior_rpow_le` |
| `YoungReduction.lean` | Lemma 3.2 (Eq. (14), L332–375) | `riemannZeta_re_eq_tsum_one_div_nat_add_one_rpow`, `sum_one_div_nat_rpow_le_riemannZeta_re_sub_one`, `rpow_integral_abs_planarWindingNumber_interp_le_sum`, `rpow_integral_abs_planarWindingNumber_interp_le`, `rpow_double_integral_abs_planarWindingNumber_interp_le` |
| `Isoperimetric.lean` | Lemma 3.3 (Eq. (18), L385–389), Theorem 1.1 (L63–70, L391–422) | `tendsto_planarWindingNumber_uniformStrictPartition`, `liminf_planarWindingNumber_uniformStrictPartition_eq`, `ae_tendsto_planarWindingNumber_uniformStrictPartition`, `integrable_abs_planarWindingNumber_rpow`, `isoperimetric_winding_inequality`, `isoperimetric_winding_double_integral_inequality`, `exists_nontrivial_isoperimetric_winding_inequality` |

## Statement Notes

Two compiled statements in `arXiv:1801.00303v1` omit hypotheses or exponents used in the paper's own arguments (Lemma 2.1's basepoint matching $\beta_1(1) = \beta_2(0)$ under the shifted concatenation formula, and Theorem 3.1's $p$-th power exponent on the $p$-variation norms in Eq. (9)); both are documented with Lean counterexamples in `## Formalization Notes`, alongside standing-convention notes for Lemma 2.2, Lemma 3.2, and Lemma 3.3.
