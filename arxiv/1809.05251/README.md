# A Subclass of Harmonic Univalent Mappings with a Restricted Analytic Part (`arXiv:1809.05251v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of B. K. Chinhara, P. Gochhayat, and S. Maharana, *"A subclass of harmonic univalent mappings with a restricted analytic part"*, [`arXiv:1809.05251v1`](https://arxiv.org/abs/1809.05251) (2018-09-14), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and `PaperLib`.

All compiled definitions, propositions, lemmas, theorems, and corollaries of the paper (`main.tex`) are formalized in Lean 4, including formal counterexamples and sharp repairs for every statement discrepancy identified during formalization (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *A subclass of harmonic univalent mappings with a restricted analytic part*
- **Author(s)**: B. K. Chinahara, P. Gochhayat, S. Maharana (typeset as B. K. Chinhara, P. Gochhayat, S. Maharana in `main.tex`)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1809.05251 (`arXiv:1809.05251v1`); arXiv math.CV (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their documented [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

Every declaration in `Papers/arxiv_1809_05251/` lives in `namespace Papers.arxiv_1809_05251` across the ten modules below:

| Module | Coverage in `main.tex` | Main Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1809_05251/Defs.lean) | Section 1, Eq. (1.1) | `IsKumarStarlike`, `IsSensePreservingHarmonic`, `harmonicAnalyticPart`, `harmonicCoanalyticPart`, `secondDilatation`, `IsHarmonicSchlicht`, `IsHarmonicSchlichtZero` |
| [`RestrictedClass.lean`](Papers/arxiv_1809_05251/RestrictedClass.lean) | Definition 1.1, Facts (i)--(iii), Eq. (1.3) | `IsHarmonicRestrictedAnalytic`, `IsHarmonicBlochMapping`, `harmonicBlochNorm`, `harmonicBlochSeminorm_eq_sup_add_conj`, `harmonicBlochSeminorm_eq_sup_dilatation` |
| [`CoeffBounds.lean`](Papers/arxiv_1809_05251/CoeffBounds.lean) | Lemmas 1.1--1.2, Theorem 2.1, Corollary 2.1 | `norm_taylorCoeffZero_secondDilatation_le`, `IsKumarStarlike.norm_taylorCoeffZero_le`, `IsKumarStarlike.norm_taylorCoeffZero_eq_iff`, `norm_taylorCoeffZero_coanalyticPart_two_le`, `norm_taylorCoeffZero_coanalyticPart_le`, `norm_taylorCoeffZero_coanalyticPart_digamma_le` |
| [`GrowthDistortion.lean`](Papers/arxiv_1809_05251/GrowthDistortion.lean) | Theorems 2.2--2.3, Eq. (2.8), Eq. (2.10), Eq. (2.23), Eq. (2.19) | `norm_deriv_analyticPart_bounds`, `norm_deriv_coanalyticPart_le`, `max_zero_le_norm_deriv_coanalyticPart`, `integral_coanalyticUpperIntegrand_eq_E`, `norm_coanalyticPart_le_E`, `norm_le_integral`, `norm_le_uniform` |
| [`Vincent.lean`](Papers/arxiv_1809_05251/Vincent.lean) | Lemma 1.3 | `vincentTransform`, `vincent_exists_delta`, `vincent_signVariations_eq_countP_roots`, `vincent_exists_delta_rat`, `not_vincent_without_squarefree`, `not_vincent_without_lt` |
| [`AreaEstimation.lean`](Papers/arxiv_1809_05251/AreaEstimation.lean) | Theorem 2.4, Eq. (2.17) | `area_lower_bound`, `area_upper_bound_uncond`, `area_upper_bound_split`, `area_upper_bound_of_dilatation_lower`, `exists_isHarmonicRestrictedAnalytic_dilatation_lower` |
| [`CoveringNormal.lean`](Papers/arxiv_1809_05251/CoveringNormal.lean) | Theorems 2.5--2.6, Corollary 2.2 | `ball_coveringRadius_subset_image`, `integral_harmonicLowerIntegrand_le_norm_of_injOn`, `integral_harmonicLowerIntegrand_le_norm_of_one_le`, `isCompact_closure_range`, `exists_subseq_tendstoLocallyUniformlyOn` |
| [`BlochEstimate.lean`](Papers/arxiv_1809_05251/BlochEstimate.lean) | Theorem 2.7 | `blochQuarticPoly`, `blochObjectiveG`, `blochQuarticDerivInBeta_signVariations`, `existsUnique_root_blochQuarticPoly`, `blochCriticalPoint`, `harmonicBlochSeminorm_le`, `existsUnique_root_and_harmonicBlochSeminorm_le` |
| [`ErrataConvexityArea.lean`](Papers/arxiv_1809_05251/ErrataConvexityArea.lean) | Line 73 slip, Proposition 1.1, Theorem 2.4 (Eq. (2.17)) | `not_convex_isHarmonicRestrictedAnalytic_zero`, `isHarmonicRestrictedAnalytic_convex_*`, `not_Veq10a_lhs`, `not_Veq10a_rhs`, `not_Veq10a_repaired_rhs_without_dilatation_lower` |
| [`ErrataGrowthCovering.lean`](Papers/arxiv_1809_05251/ErrataGrowthCovering.lean) | Eq. (2.7), Theorem 2.3, Eq. (2.18), Theorem 2.6 | `exists_isHarmonicRestrictedAnalytic_not_Veq7bar_lower`, `exists_isHarmonicRestrictedAnalytic_not_Vthem3_lower`, `abs_coanalyticLowerF_le_norm_coanalyticPart`, `exists_isHarmonicRestrictedAnalytic_not_Veq10bar`, `exists_isHarmonicRestrictedAnalytic_not_Vthem6` |

## Upstream Reusable Infrastructure

Paper-independent harmonic-mapping foundations (Clunie--Sheil-Small convexity univalence `Complex.injOn_add_conj_ball_of_isConvexOfOrder`, Colonna's hyperbolic Lipschitz characterization of the harmonic Bloch seminorm `Complex.harmonicBlochSeminorm_eq_hyperbolicLipschitzSeminorm`, harmonic Montel compactness `Complex.isCompact_closure_range_of_isLocallyBoundedOn_harmonicOnNhd`, and polar Jacobian area integrals `Complex.setIntegral_complexJacobian_ball`) reside in `PaperLib.Analysis.HarmonicMapping.Normal`, alongside existing `PaperLib` starlike/convex, boundary-disc, and Bohr-phenomenon modules and `TauCeti` hyperbolic-geometry, Schwarz--Pick, ODE, and digamma libraries.

## Summary of Statement Repairs

Formal counterexamples and sharp repairs are proved under standard Lean axioms for seven statement discrepancies in `main.tex` (details in [Formalization Notes](#formalization-notes)):

1. Line 73: $a_1 = 1$ rather than $a_1 = 0$ in $\mathcal{S}_{\mathcal{H}}^0$.
2. Proposition 1.1: $\mathcal{S}_H^\delta[\alpha, 0]$ is not convex due to failure of sense-preservation; sharp repairs cover the analytic part, sense-preserving combinations, and fixed-analytic-part fibers.
3. Lemma 1.3: Vincent's theorem requires simple positive roots and $a < b$.
4. Theorem 2.2 (Eq. (2.7)): the co-analytic derivative lower bound holds with $\max(0, (\beta - |z|)/(1 - \beta |z|))$ unconditionally and with $|\beta - |z||$ on $|z| \le \beta$.
5. Theorem 2.3: the co-analytic lower growth bound fails for $|z| > \beta$ and is repaired for $|z| \le \beta$ under injectivity of $g$ on $\overline{B}(0, |z|)$ (with $\beta > 0$ and the $\beta = 0$ limit handled separately in the upper bound).
6. Theorem 2.4 (Eq. (2.17)): corrects the squared $(2-\alpha)^2 2^{2(\delta-1)}$ numerator factors and incorporates the sharp $\max(0, (\beta - r)/(1 - \beta r))$ dilatation lower bound.
7. Theorems 2.5--2.6 (Eq. (2.18)): corrects the `+` sign typo to `(2 - α)2^{δ - 1} - (1 - α)ξ`, proves the repaired covering theorem for all $\delta \ge 0$ via ODE ray-lifting, and proves the repaired lower growth bound for univalent mappings ($\delta \ge 1$ unconditionally).

## Formalization Notes

Source: B. K. Chinhara, P. Gochhayat, and S. Maharana (arXiv metadata: B. K. Chinahara, P. Gochhayat, S. Maharana), *"A subclass of harmonic univalent mappings with a restricted analytic part"*, [`arXiv:1809.05251v1`](https://arxiv.org/abs/1809.05251) (2018-09-14), `main.tex`.

Every counterexample, disproof, and repaired theorem below is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Line 73 Coefficient Slip for $\mathcal{S}_{\mathcal{H}}^0$ (`main.tex:73`)

- **Compiled statement**: Restating the Taylor coefficients of $f = h + \overline{g} \in \mathcal{S}_{\mathcal{H}}^0$, `main.tex:73` prints $a_0 = 0, a_1 = 0, b_1 = 0$, whereas `main.tex:72` defines $\mathcal{S}_{\mathcal{H}}^0$ as the subclass of $\mathcal{S}_{\mathcal{H}}$ (where $h'(0) = a_1 = 1$) with $g'(0) = 0$.
- **Lean verification** (`Papers/arxiv_1809_05251/ErrataConvexityArea.lean`):
  - `Papers.arxiv_1809_05251.isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one` proves $a_1 = 1$ for every $f \in \mathcal{S}_{\mathcal{H}}^0$.
  - `Papers.arxiv_1809_05251.exists_isHarmonicSchlichtZero_taylorCoeffZero_analyticPart_one_ne_zero` exhibits `id` in $\mathcal{S}_{\mathcal{H}}^0$ with $a_1 \neq 0$.

### 2. Convexity of $\mathcal{S}_H^\delta[\alpha, 0]$ (Proposition 1.1, `main.tex:86-88`)

- **Compiled statement**: Proposition 1.1 states that for $\beta = 0$, $\delta \ge 0$, and $0 \le \alpha < 1$, the class $\mathcal{S}_H^\delta[\alpha, \beta]$ is a convex set. While the analytic part $h \in \mathcal{S}^\delta[\alpha]$ is preserved under convex combinations and $|b_1| = 0$ is preserved, the sense-preserving condition $|g'(z)| < |h'(z)|$ throughout $\mathbb{D}$ is not preserved under convex combinations.
- **Disproof** (`Papers/arxiv_1809_05251/ErrataConvexityArea.lean`):
  - `Papers.arxiv_1809_05251.not_convex_isHarmonicRestrictedAnalytic_zero` proves $\neg\,\mathrm{Convex}\,\mathbb{R}\,\{f \mid f \in \mathcal{S}_H^\delta[\alpha, 0]\}$ for every $\delta \ge 0$ and $0 \le \alpha < 1$, using $h_{1,2}(z) = z \pm a_2 z^2$ ($a_2 = \frac{1-\alpha}{2^\delta(2-\alpha)}$) paired with rotated dilatations $\mu_{1,2} z$ whose midpoint fails sense-preservation at $z_0 = ir$ near $|z| = 1$.
- **Sharp repairs** (`Papers/arxiv_1809_05251/ErrataConvexityArea.lean`):
  - `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_convex_analyticPart`: convex combinations remain harmonic on $\mathbb{D}$ with analytic part in $\mathcal{S}^\delta[\alpha]$ and $g'(0) = 0$.
  - `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_convex_of_sensePreserving`: convexity holds under the additional hypothesis that the convex combination is sense-preserving on $\mathbb{D}$.
  - `Papers.arxiv_1809_05251.isHarmonicRestrictedAnalytic_convex_of_eqOn_analyticPart`: convexity holds unconditionally along any fiber of fixed analytic part on $\mathbb{D}$.

### 3. Vincent's Theorem (Lemma 1.3, `main.tex:155-159`)

- **Compiled statement**: Lemma 1.3 omits the hypotheses that the positive roots of $p$ are simple (or $p$ is nonzero and squarefree) and that the endpoints satisfy $a < b$ (writing only $|b - a| < \delta$).
- **Counterexamples** (`Papers/arxiv_1809_05251/Vincent.lean`):
  - `Papers.arxiv_1809_05251.not_vincent_without_squarefree`: for $p(x) = (x - 1)^2$ and any $\delta > 0$, choosing $0 < a < 1 < b$ with $|b - a| < \delta$ produces `signVariations = 2`.
  - `Papers.arxiv_1809_05251.not_vincent_without_lt`: for $p(x) = x - 1$ and any $\delta > 0$, choosing $0 < b < 1 < a$ with $|b - a| < \delta$ produces `signVariations = 1` even though $(a, b) = \emptyset$.
- **Sharp repairs** (`Papers/arxiv_1809_05251/Vincent.lean`):
  - `Papers.arxiv_1809_05251.vincent_exists_delta`, `vincent_signVariations_eq_countP_roots`, `vincent_exists_delta_of_squarefree`, and `vincent_exists_delta_rat` formalize Vincent's theorem for nonzero real polynomials with simple positive roots and $0 < a < b$ with $b - a < \delta$.

### 4. Lower Bound in Distortion Estimates (Theorem 2.2, Eq. (2.10), Eq. (2.7), `main.tex:241, 265, 314`)

- **Compiled statement**: Theorem 2.2 (Eq. (2.7)) and intermediate bound Eq. (2.10) claim $|\beta - r| / (1 - \beta r) \le |w(z)|$ and $\frac{|\beta - r|}{1 - \beta r}\left(1 - \frac{(1-\alpha)r}{(2-\alpha)2^{\delta - 1}}\right) \le |g'(z)|$ for all $|z| = r < 1$. While valid for $r \le \beta$, both lower bounds fail for $\beta < r < 1$ because $w$ can vanish inside $\mathbb{D}$ at $|z| = r$. (Line 314 also omits absolute value bars around $h'(z)$.)
- **Counterexamples** (`Papers/arxiv_1809_05251/GrowthDistortion.lean`, `Papers/arxiv_1809_05251/ErrataGrowthCovering.lean`):
  - `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_secondDilatation_eq_zero` and `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_not_Veq7bar_lower` construct, for every $\delta \ge 0$, $0 \le \alpha < 1$, and $0 \le \beta < r < 1$, a mapping $f \in \mathcal{S}_H^\delta[\alpha, \beta]$ with $w(r) = g'(r) = 0$.
- **Sharp repairs** (`Papers/arxiv_1809_05251/GrowthDistortion.lean`):
  - `max_zero_sub_div_le_norm_secondDilatation` and `max_zero_le_norm_deriv_coanalyticPart` replace $|\beta - r|$ by $\max(0, \beta - r)$ unconditionally for all $z \in \mathbb{D}$.
  - `abs_sub_div_le_norm_secondDilatation_of_norm_le` and `abs_le_norm_deriv_coanalyticPart_of_norm_le` prove the printed $|\beta - r|$ lower bounds for $|z| \le \beta$.

### 5. Co-Analytic Lower Growth Bound (Theorem 2.3, `main.tex:327, 336`)

- **Compiled statement**: Theorem 2.3 states $|F / (2^\delta(2-\alpha)\beta^3)| \le |g(z)| \le E / (2^\delta(2-\alpha)\beta^3)$ for all $z \in \mathbb{D}$. Because the distortion lower bound on $|g'|$ vanishes for $|z| > \beta$ and $g$ need not be injective on $\mathbb{D}$ (so the shortest-image-segment inversion argument at line 346 requires local invertibility and radial positivity), the lower bound fails when $|z| > \beta$. Moreover, the closed-form division by $\beta^3$ assumes $\beta > 0$ (the $\beta = 0$ upper bound is the polynomial limit $r^2/2 + (1-\alpha)r^3/(3(2-\alpha)2^{\delta-1})$).
- **Counterexample** (`Papers/arxiv_1809_05251/ErrataGrowthCovering.lean`):
  - `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_not_Vthem3_lower` exhibits, for $\beta = 1/4$ and all $\delta \ge 0$, $0 \le \alpha < 1$, a mapping $f \in \mathcal{S}_H^\delta[\alpha, 1/4]$ and $z \in \mathbb{D}$ with $g(z) = 0$ while $|F / (2^\delta(2-\alpha)\beta^3)| > 0$.
- **Sharp repairs** (`Papers/arxiv_1809_05251/GrowthDistortion.lean`, `Papers/arxiv_1809_05251/ErrataGrowthCovering.lean`):
  - `norm_coanalyticPart_le_integral`, `norm_coanalyticPart_le_E` ($\beta > 0$), and `norm_coanalyticPart_le_zero` ($\beta = 0$) prove the sharp upper bound.
  - `IsHarmonicRestrictedAnalytic.abs_coanalyticLowerF_le_norm_coanalyticPart` proves the lower bound for $\beta > 0$ and $|z| \le \beta$ under injectivity of $g$ on $\overline{B}(0, |z|)$.

### 6. Area Estimates (Theorem 2.4, Eq. (2.17), `main.tex:364-367, 378, 383-384`)

- **Compiled statement**: Theorem 2.4 contains two distinct discrepancies:
  1. When clearing denominators from $\bigl(1 \mp \frac{(1-\alpha)r}{(2-\alpha)2^{\delta-1}}\bigr)^2$, `main.tex:365-366, 378, 384` write $\bigl((2-\alpha)^2 2^{2(\delta-1)} \mp r(1-\alpha)\bigr)^2$ inside the numerator instead of $\bigl((2-\alpha)2^{\delta-1} \mp r(1-\alpha)\bigr)^2$.
  2. Line 383 applies $|\beta - r|/(1 - \beta r) \le |w(z)|$ over the full interval $r \in (0, 1)$, which is valid only for $r \le \beta$.
- **Counterexamples** (`Papers/arxiv_1809_05251/ErrataConvexityArea.lean`):
  - `Papers.arxiv_1809_05251.not_Veq10a_lhs` refutes the literal lower bound at $(\delta, \alpha, \beta) = (1, 0, 0)$ using $f(z) = z$ (area $\pi < \frac{181}{120}\pi$).
  - `Papers.arxiv_1809_05251.not_Veq10a_rhs` refutes the literal upper bound at $(\delta, \alpha, \beta) = (0, 1/2, 0)$ using $f(z) = z$ ($\frac{2687}{4320}\pi < \pi$).
  - `Papers.arxiv_1809_05251.not_Veq10a_repaired_rhs_without_dilatation_lower` shows that even after fixing the numerator squaring error, the upper bound with $((1-\beta^2)(1-r^2))/(1-\beta r)^2$ still fails unconditionally at $(\delta, \alpha, \beta) = (2, 0, 0)$ using $f(z) = z$ ($\frac{103}{160}\pi < \pi$).
- **Sharp repairs** (`Papers/arxiv_1809_05251/AreaEstimation.lean`):
  - `IsHarmonicRestrictedAnalytic.area_lower_bound` proves the repaired lower bound for all $\delta \ge 0$.
  - `IsHarmonicRestrictedAnalytic.area_upper_bound_uncond` (with `area_upper_bound_split`) proves the sharp unconditional upper bound incorporating $\max(0, (\beta - r)/(1 - \beta r))$ on $[0, 1]$.
  - `IsHarmonicRestrictedAnalytic.area_upper_bound_of_dilatation_lower` (paired with the non-vacuity witness `exists_isHarmonicRestrictedAnalytic_dilatation_lower`) proves the conditional upper bound under $| \beta - |z| | / (1 - \beta |z|) \le |w(z)|$.

### 7. Lower Growth Estimate and Covering Theorem (Theorems 2.5--2.6, Eq. (2.18), `main.tex:395, 416, 420, 422, 451-454`)

- **Compiled statement**: When substituting the lower distortion bound Eq. (2.6) into $|h'(\eta)| - |g'(\eta)|$, `main.tex:416` writes $1 + \frac{(1-\alpha)|\eta|}{(2-\alpha)2^{\delta-1}}$ instead of $1 - \frac{(1-\alpha)|\eta|}{(2-\alpha)2^{\delta-1}}$. This `+` sign propagates into the lower growth bound Eq. (2.18) (`main.tex:395`) and the covering radius $k$ in Theorem 2.6 (`main.tex:453`). In addition, `main.tex:407` forms $l(t) := f^{-1}(L(t))$ without global univalence for $0 \le \delta < 1$.
- **Counterexamples** (`Papers/arxiv_1809_05251/ErrataGrowthCovering.lean`):
  - `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_not_Veq10bar` constructs an explicit extremal mapping in $\mathcal{S}_H^\delta[\alpha, \beta]$ (globally univalent for $\delta \ge 1$) whose modulus on $(0, 1)$ is strictly smaller than the printed `+` integral for every $\delta \ge 0$, $0 \le \alpha < 1$, $0 \le \beta < 1$.
  - `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_not_Vthem6` constructs a univalent mapping in $\mathcal{S}_H^1[0, 0]$ omitting $1/2$, whereas the printed `+` covering radius evaluates to $7/12 > 1/2$.
- **Sharp repairs** (`Papers/arxiv_1809_05251/CoveringNormal.lean`):
  - `IsHarmonicRestrictedAnalytic.ball_coveringRadius_subset_image` proves the repaired covering theorem (with minus sign `(2 - α)2^{δ - 1} - (1 - α)ξ`) unconditionally for **all** $\delta \ge 0$ via ODE ray-lifting.
  - `IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_injOn` and `integral_harmonicLowerIntegrand_le_norm_of_one_le` prove the repaired lower growth bound whenever $f$ is univalent on $\mathbb{D}$ (in particular, unconditionally for all $\delta \ge 1$).

### Formalization Notes (Minor Typographic Slips)

- `main.tex:214` prints `(p + 1)` for `(k + 1)` inside the intermediate display of the proof of Theorem 2.1; the simplified inequality on line 217 is unaffected.
- `main.tex:471` omits `= 0` at the end of the quartic display in the statement of Theorem 2.7, while `= 0` is present on line 490 in the proof.
- `main.tex:496` states $\beta \in (0, 1)$ in the uniqueness step of Theorem 2.7, whereas the Descartes sign-variation argument ($a_0 < 0, a_1 < 0$) holds uniformly for $\beta \in [0, 1)$.
