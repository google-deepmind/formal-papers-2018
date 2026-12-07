# Box Counting Dimensions of Generalised Fractal Nests (`arXiv:1802.00870v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Siniša Miličić, *Box counting dimensions of generalised fractal nests*, `arXiv:1802.00870v1` (`nests1.tex`).

## Formalization Notes

All references below are to the compiled LaTeX source `nests1.tex` of Siniša Miličić, *Box counting dimensions of generalised fractal nests*, `arXiv:1802.00870v1`.

### 1. Swapped $0$ and $+\infty$ Limits in Definition 2

- **Location**: `nests1.tex`, Section 2.1, Definition 2 (lines 179–180).
- **Note**: Definition 2 prints
  $$\overline{\dim}_{MB} S = \inf\bigl\{\delta \mid \lim_{\varepsilon \to 0^+} A_\varepsilon^{n,\delta}(S) = +\infty\bigr\}, \qquad \underline{\dim}_{MB} S = \sup\bigl\{\delta \mid \lim_{\varepsilon \to 0^+} A_\varepsilon^{n,\delta}(S) = 0\bigr\},$$
  swapping the $0$ and $+\infty$ limit conditions (contradicting Definition 1 and the proof of Theorem 1 at lines 886–890, where $\overline{\dim}_{MB}$ requires $\lim = 0$ and $\underline{\dim}_{MB}$ requires $\lim = +\infty$). On the singleton $S = \{0\} \subseteq \mathbb{R}^1$, $A_\varepsilon^{1,\delta}(\{0\}) = \gamma_{1-\delta}^{-1} 2 \varepsilon^\delta$ never tends to $+\infty$ for any $\delta \ge 0$, so the printed formula evaluates to $\inf \emptyset = \infty \ne 0 = \dim_B \{0\}$.
- **Resolution & Counterexample**: `MeasureTheory.upperMinkowskiBouligandDim` and `MeasureTheory.lowerMinkowskiBouligandDim` in `PaperLib.MeasureTheory.Geometric.MinkowskiContent.Basic` use the standard `→ 0` (`⨅`) and `→ ⊤` (`⨆`) limits, and `definition_two_swapped_limits_counterexample` in `Papers.arxiv_1802_00870.NestGeometry` proves `Metric.upperBoxDim {0} = 0` while `minkowskiUnnormRatio δ ε {0}` fails to tend to `⊤` for every $\delta \ge 0$.

### 2. Omitted Subcritical Constraint $\alpha \delta < 1$ in Sections 3.1, 3.2, and 3.3

- **Location**: `nests1.tex`, Section 3.1 (lines 319–320), Section 3.2 (lines 333–334), and Section 3.3 (line 429).
- **Note**: Sections 3.1, 3.2, and 3.3 state the inner nest box-counting dimension formulas
  $$\dim_B \mathcal{F}_\alpha K_m = \frac{m + 1}{\alpha + 1}, \qquad \dim_B \mathcal{F}_\alpha D_\beta = \frac{\beta + 2}{(\beta + 1)(\alpha + 1)}, \qquad \dim_B \mathcal{F}_\alpha \mathcal{C}_N^r = \frac{1 - \log_r N}{1 + \alpha}$$
  for all $\alpha > 0$, omitting the subcritical regime hypothesis $\alpha \delta < 1$ required by Theorem 1 (lines 277–279) and explicitly recalled in Section 5 (lines 940–942). When $\alpha \delta \ge 1$, the box-counting dimension freezes at $\delta$ instead of $(\delta + 1)/(\alpha + 1)$.
- **Resolution & Counterexamples**: The Lean statements add the subcritical hypothesis (`α * (m : ℝ) < 1`, `α * (1 / (1 + β)) < 1`, and `α * (-Real.logb r (N : ℝ)) < 1`) and establish the complementary regimes together with explicit counterexamples when $\alpha \delta \ge 1$ in `Papers.arxiv_1802_00870.Applications`:
  - `innerFractalNest_sphereEmbeddedUnitCube_counterexample` ($n = 2$, $m = 1$, $\alpha = 2$, so $\alpha \delta = 2 > 1$ and $\dim_B \mathcal{F}_2 K_1 = 1 \ne 2/3$),
  - `biFractal_counterexample` ($\alpha = 3$, $\beta = 1$, so $\alpha \delta = 3/2 > 1$ and $\dim_B \mathcal{F}_3 D_1 = 1/2 \ne 3/8$),
  - `innerFractalNest_circleCantorSet_counterexample` ($N = 2$, $r = 1/3$, $\alpha = 2$, so $\alpha \delta = 2 \log 2 / \log 3 > 1$ and $\dim_B \mathcal{F}_2 \mathcal{C}_2^{1/3} = \log 2 / \log 3 \ne (1 + \log_3 2)/3$).

### 3. Spherical Embedding of the Unshifted Unit Cube in Section 3.1

- **Location**: `nests1.tex`, Section 3.1, lines 309–320.
- **Note**: Section 3.1 states that the spherical coordinate chart $\Phi_{n-1}$ is bi-Lipschitz on the unit $m$-cube $K_m = [0, 1]^m \times \{0\}^{n-m}$ for $m < n$. When $m \ge 2$ (e.g. $n = 3$, $m = 2$), the face $\{x_1 = 0\} \times [0, 1]^{m-1} \times \{0\}^{n-m}$ lies in $K_m$, and $\Phi_{n-1}(0, x_2, \ldots, x_{n-1}) = (1, 0, \ldots, 0)$ collapses the entire face to the north pole, so $\Phi_{n-1}$ is neither injective nor bi-Lipschitz on $K_m$.
- **Resolution & Counterexample**: `sphericalChart_three_not_injOn_unitCube` proves that `sphericalChart 3` is not injective on `WithLp.ofLp '' MeasureTheory.embeddedUnitCube 2 2` (since `(0, 0)` and `(0, 1)` have identical image). Shifting the coordinates into the interior slice $[1/2, 3/2]^m \times \{1/2\}^{n-1-m} \subseteq [1/2, 3/2]^{n-1}$ (`shiftedUnitCube` and `sphereEmbeddedUnitCube` in `Papers.arxiv_1802_00870.SphericalEmbedding`) yields a genuine bi-Lipschitz embedding (`sphericalChart_biLipschitzOnWith_Icc`) preserving box-counting dimension and Minkowski non-degeneracy.

### 4. Small-$\varepsilon$ Upper Bound in Lemma 6

- **Location**: `nests1.tex`, Section 4.2, Lemma 6 (lines 787–796).
- **Note**: Lemma 6 asserts that for every $\varepsilon > 0$ there exists a positive integer $m_1(\varepsilon) \ge 1$ satisfying
  $$(m_1 + 1)^{-\alpha} - (m_1 + 2)^{-\alpha} < 2\varepsilon \le m_1^{-\alpha} - (m_1 + 1)^{-\alpha}.$$
  Because $k \mapsto k^{-\alpha} - (k + 1)^{-\alpha}$ is strictly decreasing for $k \ge 1$, its maximum over $k \ge 1$ is $1 - 2^{-\alpha}$, so no $m_1 \ge 1$ exists when $2\varepsilon > 1 - 2^{-\alpha}$ (i.e. $\varepsilon > (1 - 2^{-\alpha})/2$).
- **Resolution & Counterexample**: `not_exists_m1_of_gt_half_gap` in `Papers.arxiv_1802_00870.Asymptotic` proves that no $m_1 \ge 1$ satisfies the upper bound whenever $(1 - 2^{-\alpha})/2 < \varepsilon$. In `nestCutoffM1_spec`, the hypothesis $0 < \varepsilon \le (1 - 2^{-\alpha})/2$ is supplied explicitly, which suffices for all $\varepsilon \to 0^+$ asymptotics.

### 5. Dense Covering Lemma (Lemma 5) Boundedness and $2\varepsilon$ Grid Endpoint

- **Location**: `nests1.tex`, Section 4.2, Lemma 5 (lines 746–785) and Eqs. (4.1)–(4.2) (lines 842–844).
- **Note**:
  1. Lemma 5 omits a boundedness hypothesis on $S$ (e.g. $S \subseteq \overline{B}(0, R)$): if $S$ is unbounded, shifting a scale $x \in I_\varepsilon$ to $a_k^{(\varepsilon)}$ with $|x - a_k^{(\varepsilon)}| \le \varepsilon$ can displace points $x s$ by $|x - a_k^{(\varepsilon)}|\,\|s\| \gg \varepsilon$, breaking the $\varepsilon$-sausage inclusion.
  2. When comparing the continuous core $\bigcup_{k > m_1} (k^{-\alpha}) S$ with the uniform grid $\bigcup_{k=0}^{m_2} (2k\varepsilon) S$ at Eq. (4.1), the interval $(0, (m_1 + 1)^{-\alpha}]$ is covered by $\{2k\varepsilon : 0 \le k \le m_2\}$ only up to radius $2\varepsilon$ (rather than $\varepsilon$), because the top grid point $2m_2\varepsilon$ can exceed $(m_1 + 1)^{-\alpha}$ by up to $2\varepsilon$ (`nestCutoffM2_spec`). Thus the $\varepsilon$-sausage of the core is contained in the $3\varepsilon$-sausage of the discrete grid, giving constant $3^n$ (rather than $2^n$) via Corollary 1 (`MeasureTheory.volume_cthickening_mul_le`).
- **Resolution & Counterexample**: In `Papers.arxiv_1802_00870.NestGeometry`, `asympEquivOnENN_volume_cthickening_biUnion_smul` establishes the general two-sided dense covering equivalence for every bounded set $S \subseteq \mathbb{R}^n$, `dense_covering_unbounded_counterexample` proves that the equivalence fails on the unbounded closed Borel set $S = \mathbb{R}^1$ ($I_\varepsilon = (0, \varepsilon]$, $A^\varepsilon = \{0\}$), and `volume_cthickening_innerNestCore_asymp` / `volume_cthickening_outerNestCore_asymp` establish the exact $3^n$ covering equivalence on $S \subseteq \mathbb{S}^{n-1}$.

### 6. Minor Notation and Indexing Notes in Compiled TeX

- **Theorem 1 core `k = 0` term and unused Borel hypothesis** (`nests1.tex`, lines 270, 843–844): In Eqs. (4.1)–(4.2), the $k = 0$ summand $(2 \cdot 0 \cdot \varepsilon) S = \{0\}$ has $\varepsilon$-sausage $\overline{B}(0, \varepsilon)$ of volume $\gamma_n \varepsilon^n$, which is absorbed into $\Theta(\varepsilon^n \sum_{k=1}^{m_2} k^\delta)$ (`volume_cthickening_innerNestCore_rpow_asymp`). Additionally, `Metric.cthickening ε S` is closed and hence Lebesgue measurable for every `S : Set (EuclideanSpace ℝ (Fin n))`, so no separate `MeasurableSet S` hypothesis is needed in Lean.
- **Theorem 2 `k = 1` summand** (`nests1.tex`, line 911): In Eq. (4.7), the $k = 1$ summand of $\mathcal{O}_\alpha S$ is $(1 - 1^{-\alpha}) S = \{0\}$ (for $S \neq \emptyset$), whose $\varepsilon$-sausage is $\overline{B}(0, \varepsilon)$ rather than $(1 - 1^{-\alpha})^n \lambda(S)_{\varepsilon (1 - 1^{-\alpha})^{-1}}$. Separating $k = 1$ from $2 \le k \le m_1$ (`volume_cthickening_outerNestTail_asymp`) handles this term cleanly.
- **Section 3.3 typography** (`nests1.tex`, lines 394, 422): Definition 5 prints $\mathcal{C}_n^r$ instead of $\mathcal{C}_N^r$ in its first sentence, and Proposition 1 (line 422) uses the gap parameter $s$ without defining $s = (1 - N r) / (N - 1)$ (`MeasureTheory.uniformCantorGap N r`).
- **Lemma 1 variable typo** (`nests1.tex`, line 677): Lemma 1 assumes $f(x) \sim_{x \in I} g(x)$ and prints $\sum (g \circ \phi) \sim \sum (h \circ \phi)$ in the display, whereas the proof immediately below (lines 681–686) proves $\sum (f \circ \phi) \sim \sum (g \circ \phi)$.

## Source & Attribution

- **Title**: *Box counting dimensions of generalised fractal nests*
- **Author(s)**: Siniša Miličić
- **Copyright**: Copyright © 2018 Siniša Miličić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1802.00870 (`arXiv:1802.00870v1`); DOI: https://doi.org/10.1016/j.chaos.2018.05.025; arXiv math.MG (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific definitions, lemmas, and theorems are isolated inside `namespace Papers.arxiv_1802_00870` across the modules under `Papers/arxiv_1802_00870/`.
- **Canonical carriers**: Minkowski sausages (`Metric.cthickening`), normalized Minkowski contents, Minkowski non-degeneracy (`MeasureTheory.IsMinkowskiNonDegenerate`), upper/lower box-counting dimensions (`Metric.upperBoxDim`, `Metric.lowerBoxDim`), unit cubes (`MeasureTheory.embeddedUnitCube`), power sequences (`MeasureTheory.powerSeqSet`), and uniform Cantor sets (`MeasureTheory.uniformCantorSet`) are defined in `PaperLib.Topology.MetricSpace.*` and `PaperLib.MeasureTheory.Geometric.MinkowskiContent.*`.
- **Scope note on Section 3.4**: The algebraic parameter identities relating $d$, $\alpha$, $\beta$, $\delta$, and $r$ (Eqs. (3.1)–(3.5)) are formalized in `Papers.arxiv_1802_00870.Applications`; the empirical PostScript/scikit-learn regression plots (Figures 8–11) are numerical experiments rather than mathematical theorems.

## Module Structure

- `Papers/arxiv_1802_00870/Asymptotic.lean`: Definition 6 (`AsympEquivOn`, `AsympEquivSeq`, `AsympEquivOnENN`), Lemma 1 (`asympEquivOn_sum_comp`, `asympEquivOnENN_sum_comp`), Lemma 6 (`nestCutoffM1`, `nestCutoffM2`, `nestCutoffM1_spec`, `nestCutoffM2_spec`, `nestCutoffM1_asympEquivOn`, `nestCutoffM2_asympEquivOn`), and power-sum/logarithmic asymptotic estimates.
- `Papers/arxiv_1802_00870/NestGeometry.lean`: Definition 4 (`innerFractalNest`, `outerFractalNest`), $\varepsilon$-tail and $\varepsilon$-core decompositions (`innerNestTail`, `innerNestCore`, `outerNestTail`, `outerNestCore`), Lemma 2 (`volume_cthickening_rpow_asymp_of_isMinkowskiNonDegenerate`, `volume_cthickening_rpow_asympENN_of_isMinkowskiNonDegenerate`), Lemma 3 (`volume_cthickening_smul_of_pos`), Corollary 1 (`volume_cthickening_mul_le`, `volume_cthickening_mul_ge`), Lemma 4 (`asympEquivSeq_sum_volume_cthickening_mul`), Lemma 5 (`asympEquivOnENN_volume_cthickening_biUnion_smul`, `volume_cthickening_innerNestCore_asymp`, `volume_cthickening_outerNestCore_asymp`), and counterexamples (`dense_covering_unbounded_counterexample`, `definition_two_swapped_limits_counterexample`).
- `Papers/arxiv_1802_00870/SphericalEmbedding.lean`: Spherical coordinate charts (`sphericalChart`, `circleChart`), bi-Lipschitz estimates (`sphericalChart_biLipschitzOnWith_Icc`, `circleChart_biLipschitzOnWith_Icc_zero_pi_div_two`), and shifted unit $m$-cube spherical embeddings (`shiftedUnitCube`, `sphereEmbeddedUnitCube`).
- `Papers/arxiv_1802_00870/MainTheorems.lean`: Complete proof of Theorem 1 (`theorem_one_innerFractalNest`, plus case theorems for $\alpha\delta < 1$, $\alpha\delta = 1$, and $\alpha\delta > 1$) and Theorem 2 (`theorem_two_outerFractalNest`).
- `Papers/arxiv_1802_00870/Applications.lean`: Section 3.1 $m$-cube nests, Section 3.2 $(\alpha,\beta)$-bi-fractals (`biFractal`), Section 3.3 uniform Cantor sets on the circle (`circleCantorSet`) and the Minkowski content Proposition 1 (`uniformCantor_proposition`), Section 3.4 parameter relations (`numerical_parameter_relations`, `varying_alpha_parameter_relations`), Section 5 hyper-sphere formulas, and counterexamples at $\alpha\delta \ge 1$.
- `## Formalization Notes`: Formalization notes and compiled-source discrepancies in `arXiv:1802.00870v1`.

## Source Correspondence

| Source (`nests1.tex`, `arXiv:1802.00870v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1, Definitions 1–3 | `Metric.upperBoxDim`, `Metric.lowerBoxDim`, `MeasureTheory.upperMinkowskiContent`, `MeasureTheory.lowerMinkowskiContent`, `MeasureTheory.IsMinkowskiNonDegenerate` |
| Section 2.1, Examples 1–2 | `MeasureTheory.isMinkowskiNonDegenerate_embeddedUnitCube`, `MeasureTheory.upperBoxDim_embeddedUnitCube`, `MeasureTheory.lowerBoxDim_embeddedUnitCube`, `MeasureTheory.volume_cthickening_embeddedUnitCube`, `MeasureTheory.volume_cthickening_embeddedUnitCube_two_two` |
| Section 2.1, Example 3 | `MeasureTheory.hasMinkowskiContent_powerSeqSet`, `MeasureTheory.isMinkowskiNonDegenerate_powerSeqSet`, `MeasureTheory.upperBoxDim_powerSeqSet`, `MeasureTheory.lowerBoxDim_powerSeqSet` |
| Section 2.2, Definition 4 | `Papers.arxiv_1802_00870.innerFractalNest`, `Papers.arxiv_1802_00870.outerFractalNest` |
| Section 2.2, Theorem 1 | `Papers.arxiv_1802_00870.theorem_one_innerFractalNest` |
| Section 2.2, Theorem 2 | `Papers.arxiv_1802_00870.theorem_two_outerFractalNest` |
| Section 3.1 ($m$-cubes in $\mathbb{S}^{n-1}$) | `Papers.arxiv_1802_00870.sphereEmbeddedUnitCube`, `upperBoxDim_innerFractalNest_sphereEmbeddedUnitCube`, `upperBoxDim_innerFractalNest_sphereEmbeddedUnitCube_zero`, `upperBoxDim_outerFractalNest_sphereEmbeddedUnitCube` |
| Section 3.2 ($(\alpha,\beta)$-bi-fractals) | `Papers.arxiv_1802_00870.biFractalBase`, `Papers.arxiv_1802_00870.biFractal`, `upperBoxDim_biFractal`, `lowerBoxDim_biFractal` |
| Section 3.3, Definition 5 & Proposition 1 | `MeasureTheory.uniformCantorSet`, `MeasureTheory.uniformCantorSet_two_one_third_eq_cantorSet`, `Papers.arxiv_1802_00870.cantorSet_minkowski_contents`, `Papers.arxiv_1802_00870.uniformCantor_proposition`, `upperBoxDim_innerFractalNest_circleCantorSet`, `upperBoxDim_outerFractalNest_circleCantorSet` |
| Section 3.4, Eqs. (3.1)–(3.5) | `Papers.arxiv_1802_00870.numerical_parameter_relations`, `Papers.arxiv_1802_00870.varying_alpha_parameter_relations` |
| Section 4.1, Definition 6 | `Papers.arxiv_1802_00870.AsympEquivOn`, `Papers.arxiv_1802_00870.AsympEquivSeq`, `Papers.arxiv_1802_00870.AsympEquivOnENN` |
| Section 4.2, Lemma 1 | `Papers.arxiv_1802_00870.asympEquivOn_sum_comp`, `Papers.arxiv_1802_00870.asympEquivOnENN_sum_comp` |
| Section 4.2, Lemma 2 | `Papers.arxiv_1802_00870.volume_cthickening_rpow_asymp_of_isMinkowskiNonDegenerate`, `Papers.arxiv_1802_00870.volume_cthickening_rpow_asympENN_of_isMinkowskiNonDegenerate` |
| Section 4.2, Lemma 3 & Corollary 1 | `MeasureTheory.cthickening_smul_of_pos`, `MeasureTheory.volume_cthickening_smul_of_pos`, `MeasureTheory.volume_cthickening_mul_le`, `MeasureTheory.volume_cthickening_mul_ge` |
| Section 4.2, Lemma 4 | `Papers.arxiv_1802_00870.asympEquivSeq_sum_volume_cthickening_mul` |
| Section 4.2, Lemma 5 | `Papers.arxiv_1802_00870.asympEquivOnENN_volume_cthickening_biUnion_smul`, `Papers.arxiv_1802_00870.volume_cthickening_innerNestCore_asymp`, `Papers.arxiv_1802_00870.volume_cthickening_outerNestCore_asymp`, `Papers.arxiv_1802_00870.dense_covering_unbounded_counterexample` |
| Section 4.2, Lemma 6 | `Papers.arxiv_1802_00870.nestCutoffM1`, `Papers.arxiv_1802_00870.nestCutoffM2`, `nestCutoffM1_spec`, `nestCutoffM2_spec`, `nestCutoffM1_asympEquivOn`, `nestCutoffM2_asympEquivOn` |
| Section 5 (hyper-spheres $\mathbb{S}^{n-1}$) | `Papers.arxiv_1802_00870.isMinkowskiNonDegenerate_unitSphere`, `upperBoxDim_innerFractalNest_unitSphere`, `upperBoxDim_outerFractalNest_unitSphere` |
