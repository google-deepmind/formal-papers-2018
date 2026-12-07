# Extension of the Unit Normal Vector Field from a Hypersurface

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Extension of the unit normal vector field from a hypersurface* by R. Duduchava, E. Shargorodsky, and G. Tephnadze (`arXiv:1802.05560v1`, submitted 2018-02-13).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of `arXiv:1802.05560v1` (*Extension of the unit normal vector field from a hypersurface*, by R. Duduchava, E. Shargorodsky, and G. Tephnadze), using compiled theorem and equation numbering (Definitions 1–3, Remarks 1–2, Lemmas 1–5, Corollary 1, Theorem 1, and eqs. (1)–(19)).

### 1. Global vs. Local Equivalence of Parametric and Implicit Hypersurfaces (Section 1, Lemma 1, `main.tex:209–213`)

- **Source statement**: Lemma 1 (`main.tex:209–213`) states without local or topological qualification that Definition 2 (`main.tex:165–189`, parametric $k$-smooth hypersurface covered by finitely many bounded open charts) and Definition 3 (`main.tex:198–207`, implicit $k$-smooth hypersurface given as the regular zero set of a single function $\Psi_{\mathcal{S}}$ on a bounded domain $\Omega \subset \mathbb{R}^n$) are equivalent.
- **Note**: Globally, a parametric hypersurface need not be an implicit hypersurface in the sense of Definition 3 for two distinct reasons:
  1. *Boundedness of $\Omega$*: an unbounded parametric hypersurface such as the horizontal axis $\mathbb{R} \times \{0\} \subset \mathbb{R}^2$ can be covered by a single bounded open chart $(-1, 1) \to \mathbb{R}^2$, $s \mapsto (s/(1 - s^2), 0)$, yet cannot lie inside any bounded domain $\Omega \subset \mathbb{R}^2$.
  2. *Orientability*: a bounded, connected, real-analytic parametric hypersurface need not admit a single global defining function $\Psi_{\mathcal{S}}$ with nonvanishing gradient, since $\nabla\Psi_{\mathcal{S}} / \|\nabla\Psi_{\mathcal{S}}\|$ would define a continuous nowhere-vanishing unit normal vector field.
- **Formal counterexamples** (in [`MobiusChart.lean`](Papers/arxiv_1802_05560/MobiusChart.lean) and [`GlobalCounterexamples.lean`](Papers/arxiv_1802_05560/GlobalCounterexamples.lean), inside `namespace Papers.arxiv_1802_05560`):
  - `lineAxis_isParametricHypersurface` and `lineAxis_not_isImplicitHypersurface` establish that $\mathbb{R} \times \{0\} \subset \mathbb{R}^2$ is a real-analytic parametric hypersurface that fails `IsImplicitHypersurface`.
  - `mobiusStrip_isParametricHypersurface` and `mobiusStrip_not_isImplicitHypersurface` establish that the open Möbius strip in $\mathbb{R}^3$ is a bounded, connected, real-analytic parametric hypersurface covered by two bounded open charts that fails `IsImplicitHypersurface 3 k` for every $k \ge 1$.
- **Repaired formal statements** (in [`Hypersurface.lean`](Papers/arxiv_1802_05560/Hypersurface.lean) and [`ParametricImplicit.lean`](Papers/arxiv_1802_05560/ParametricImplicit.lean)):
  - `exists_parametric_chart_locally_of_isImplicitHypersurface` and `exists_implicit_locally_of_isParametricHypersurface` prove both directions locally around any point $x_0 \in \mathcal{S}$ without compactness.
  - `isParametricHypersurface_of_isCompact_isImplicitHypersurface` is an auxiliary global sufficient condition showing that a compact implicit $C^k$-hypersurface ($k \ge 1$, $n \ge 1$) is covered by finitely many bounded open parametric charts ($1 \le j \le M$ in Definition 2).

### 2. Regularity ($k \ge 2$) and Compactness Hypotheses in Theorem 1 (Section 3, `main.tex:419–439`)

- **Source statement**: Theorem 1 (`main.tex:419–439`) considers a hypersurface $\mathcal{S} \subset \mathbb{R}^n$ given implicitly by $\Psi_{\mathcal{S}}(\mathcal{X}) = 0$ and asserts that $\Phi_{\mathcal{S}}(\mathcal{X} + t\boldsymbol{\nu}(\mathcal{X})) := t$ (eq. (18)) on $\Omega_{\mathcal{S}} = \{\mathcal{X} + t\boldsymbol{\nu}(\mathcal{X}) : \mathcal{X} \in \mathcal{S},\; -\varepsilon < t < \varepsilon\}$ (eq. (17)) is the unique solution to the eikonal boundary value problem eq. (2) (`main.tex:141–147`) and that $\nabla\Phi_{\mathcal{S}}$ (eq. (19)) is the unique proper extension of $\boldsymbol{\nu}$ on $\Omega_{\mathcal{S}}$.
- **Note**: Two hypotheses implicit in the proof of Theorem 1 are required for the statement to hold:
  1. *$C^2$ regularity ($k \ge 2$)*: Definition 3 (`main.tex:199`) allows $k = 1$, whereas Lemma 2 (`main.tex:231–245`) specifies $k = 2, 3, \dots$ so that $\boldsymbol{\nu} = \nabla\Psi_{\mathcal{S}} / |\nabla\Psi_{\mathcal{S}}|$ is $C^{k-1} \subseteq C^1$. When $k = 1$, $\boldsymbol{\nu}$ need not be differentiable on $\mathcal{S}$ and need not admit any $C^1$ proper extension on any open neighborhood of $\mathcal{S}$.
  2. *Compactness (or localization around a point)*: without compactness of $\mathcal{S}$ (or passing to a neighborhood of a point $x_0 \in \mathcal{S}$), normal rays $x + t\boldsymbol{\nu}(x)$ need not remain in the domain of $\Psi_{\mathcal{S}}$ or remain injective on $\mathcal{S} \times (-\varepsilon, \varepsilon)$ for a uniform radius $\varepsilon > 0$.
- **Formal counterexamples** (in [`Sharpness.lean`](Papers/arxiv_1802_05560/Sharpness.lean) and [`NoncompactSharpness.lean`](Papers/arxiv_1802_05560/NoncompactSharpness.lean), inside `namespace Papers.arxiv_1802_05560`):
  - `cuspC1Surface_isImplicitHypersurface` shows that $\{x \in \mathbb{R}^2 : 1/2 < \|x\| < 2,\; x_1^2 + x_2^2 - 1 - \frac{1}{10}|x_1|^{3/2} = 0\}$ is a compact $C^1$ implicit hypersurface.
  - `cuspC1Surface_no_properExtension` and `cuspC1Surface_no_eikonalBVP` prove that `cuspC1Surface` admits no $C^1$ proper extension and no $C^2$ eikonal solution on any open neighborhood $W \supseteq \mathrm{cuspC1Surface}$.
  - `cubicLoopSurface_isImplicitHypersurface` shows that the smooth cubic loop $\{x \in ((0, 2) \times (-2, 2)) \setminus \{(2/3, 0)\} : x_2^2 - x_1^2(1 - x_1) = 0\}$ is a connected, bounded, non-compact $C^\infty$ implicit hypersurface in $\mathbb{R}^2$.
  - `cubicLoopSurface_normalTube_collision`, `cubicLoopSurface_no_properExtension_on_normalTube`, and `cubicLoopSurface_no_eikonalBVP_on_normalTube` prove that for every $\varepsilon > 0$, normal rays from distinct basepoints of `cubicLoopSurface` with distinct normals intersect inside `normalTube cubicLoopSurface ν ε`, so no open neighborhood $W \supseteq \mathrm{normalTube}\, \mathrm{cubicLoopSurface}\, \nu\, \varepsilon$ supports any $C^1$ proper extension or $C^2$ eikonal BVP solution.
- **Repaired formal statements** (in [`Existence.lean`](Papers/arxiv_1802_05560/Existence.lean)):
  - `exists_eikonalBVP_of_isCompact_isImplicitHypersurface` and `exists_unique_properExtension_of_isCompact_isImplicitHypersurface` establish global existence and uniqueness of a uniform $\varepsilon > 0$, a $C^k$ eikonal solution $\Phi_{\mathcal{S}}$, and a $C^{k-1}$ proper extension $\mathcal{N}$ for every compact $C^k$ ($k \ge 2$, $n \ge 1$) implicit hypersurface.
  - `exists_local_eikonalBVP_of_isImplicitHypersurface` establishes local existence around every point $x_0 \in \mathcal{S}$ without assuming compactness.

## Source & Attribution

- **Title**: *Extension of the unit normal vector field from a hypersurface*
- **Author(s)**: R. Duduchava, E. Shargorodsky, and G. Tephnadze
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1802.05560 (`arXiv:1802.05560v1`, submitted 2018-02-13); arXiv math.DG (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, main theorems, and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- All declarations live in `namespace Papers.arxiv_1802_05560` across the 11 Lean modules listed below.
- Two statement-level discrepancies in the source preprint (Lemma 1 and Theorem 1) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Source section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Introduction (Definition 1, eqs. (1)–(2)) | [`ProperExtension.lean`](Papers/arxiv_1802_05560/ProperExtension.lean) | `IsUnitaryExtensionOn`, `IsProperExtensionOn`, `isProperExtensionOn_iff_symmetric_fderiv`, `IsEikonalBVP`, `gradient_isProperExtensionOn_of_isEikonalBVP` |
| Section 1 (Definitions 2–3, eqs. (3)–(6), Lemma 1, Lemma 2) | [`Hypersurface.lean`](Papers/arxiv_1802_05560/Hypersurface.lean) | `IsParametricHypersurface`, `IsImplicitHypersurface`, `implicitNormal`, `contDiffOn_implicitNormal`, `implicitNormal_orthogonal_ker`, `implicitNormal_orthogonal_tangent_curve`, `implicitNormal_orthogonal_chart`, `implicitNormal_orthogonal_range_mfderiv`, `isParametricHypersurface_of_isCompact_isImplicitHypersurface`, `exists_parametric_chart_locally_of_isImplicitHypersurface` |
| Section 1 (Lemma 1, Remark 1) | [`ParametricImplicit.lean`](Papers/arxiv_1802_05560/ParametricImplicit.lean) | `exists_implicit_locally_of_isParametricHypersurface`, `contDiffAt_transition_of_parametric_charts`, `sphere_isImplicitHypersurface`, `sphere_isParametricHypersurface` |
| Section 2 (eq. (7), ellipse example) | [`ProperExtension.lean`](Papers/arxiv_1802_05560/ProperExtension.lean) | `ellipsePsi`, `ellipseNormal`, `ellipse_isImplicitHypersurface`, `ellipseNormal_partial_derivatives`, `ellipse_not_isProperExtensionOn` |
| Section 2 (eqs. (8)–(15), Lemma 3, Lemma 4, Corollary 1, Lemma 5) | [`GunterCalculus.lean`](Papers/arxiv_1802_05560/GunterCalculus.lean) | `gunterDeriv`, `gunterDeriv_eq_tangentialGrad_coord`, `gunterDeriv_implicitNormal_symm`, `gunterDeriv_eq_of_eqOn_implicitLevel`, `fderiv_self_eq_zero_iff_symmetric_on`, `gunterDeriv_eq_fderiv_symm_on`, `fderiv_self_eq_zero_of_isProperExtensionOn`, `gunterDeriv_isProperExtensionOn`, `gunterDeriv_implicitNormal_symm_of_proper` |
| Section 3 (eqs. (16)–(17), Theorem 1 uniqueness & parallel level sets) | [`TubularUniqueness.lean`](Papers/arxiv_1802_05560/TubularUniqueness.lean) | `normalTube`, `normalTubeMap`, `parallel_levelSet_eq_and_normal_of_eikonalBVP`, `properExtension_eq_on_normalTube`, `eikonalBVP_eqOn_normalTube` |
| Section 3 (Theorem 1, eqs. (18)–(19), local charts & existence) | [`TubularCharts.lean`](Papers/arxiv_1802_05560/TubularCharts.lean), [`Existence.lean`](Papers/arxiv_1802_05560/Existence.lean) | `local_tubular_chart_of_implicit`, `exists_eikonalBVP_of_isCompact_isImplicitHypersurface`, `exists_unique_properExtension_of_isCompact_isImplicitHypersurface`, `exists_local_eikonalBVP_of_isImplicitHypersurface`, `exists_unitCircle_eikonalBVP_and_properExtension` |
| Counterexamples (Lemma 1, Theorem 1) | [`MobiusChart.lean`](Papers/arxiv_1802_05560/MobiusChart.lean), [`GlobalCounterexamples.lean`](Papers/arxiv_1802_05560/GlobalCounterexamples.lean), [`Sharpness.lean`](Papers/arxiv_1802_05560/Sharpness.lean), [`NoncompactSharpness.lean`](Papers/arxiv_1802_05560/NoncompactSharpness.lean) | `mobiusChart`, `lineAxis_isParametricHypersurface`, `lineAxis_not_isImplicitHypersurface`, `mobiusStrip_isParametricHypersurface`, `mobiusStrip_not_isImplicitHypersurface`, `cuspC1Surface_isImplicitHypersurface`, `cuspC1Surface_no_properExtension`, `cuspC1Surface_no_eikonalBVP`, `cubicLoopSurface_isImplicitHypersurface`, `cubicLoopSurface_normalTube_collision`, `cubicLoopSurface_no_properExtension_on_normalTube`, `cubicLoopSurface_no_eikonalBVP_on_normalTube` |
