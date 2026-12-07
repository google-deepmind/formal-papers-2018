# On a New Generalization of Metric Spaces (`arXiv:1803.00240v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Mohamed Jleli and Bessem Samet, *"On a new generalization of metric spaces"* (`arXiv:1803.00240v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Mohamed Jleli and Bessem Samet, *"On a new generalization of metric spaces"* (`arXiv:1803.00240v1`, `main.tex`), two statements were found to rely on an unstated strict-monotonicity inversion step under axiom ($\mathcal{F}_1$).

### 1. Converse Direction of Theorem 3.1 and Remark 3.1

- **Source location**: `main.tex` (`arXiv:1803.00240v1`), Theorem 3.1 (lines 329–335), proof of `(ii) → (i)` (lines 426–433, Eqs. (3.6)–(3.7)), and Remark 3.1 (lines 453–455).
- **Note**: Condition ($\mathcal{F}_1$) (`main.tex:87-88`) only requires $f \colon (0, +\infty) \to \mathbb{R}$ to be nondecreasing ($0 < s < t \implies f(s) \le f(t)$). In the proof of `(ii) → (i)` (`main.tex:426-433`), the implication
  $$f(d(u, v)) \le f(D(u, v)) \implies d(u, v) \le D(u, v)$$
  is deduced from ($\mathcal{F}_1$). When $f$ is nondecreasing but constant on a nondegenerate subinterval $[a, b] \subset (0, +\infty)$, $f(d(u, v)) \le f(D(u, v))$ can hold with $D(u, v) < d(u, v)$, and (D3) can fail for $(f, \alpha)$ even when $f$ is continuous on $(0, +\infty)$ and $\alpha = 0$. Similarly, Remark 3.1 (`main.tex:453-455`) states that `(ii) → (i)` holds for any $f \in \mathcal{F}$ without right-continuity, which likewise omits strict monotonicity.
- **Counterexample (`Papers/arxiv_1803_00240/Characterization.lean`)**: On the nonempty three-point set `Fin 3`, define the continuous control function
  $$f(t) = \min\!\left(1 - \frac{1}{2t}, 0\right) + \max\!\left(t - \frac{5}{4}, 0\right)$$
  (which vanishes identically on $[1/2, 5/4]$), set $\alpha = 0$, define $D(0, 1) = D(1, 2) = 1/2$, $D(0, 2) = 3/2$ (symmetric, zero on the diagonal), and equip `Fin 3` with the metric $d(0, 1) = d(1, 2) = 3/4$, $d(0, 2) = 3/2$. Then $(X, D)$ satisfies (D1), (D2), and $\mathcal{F}$-metric boundedness (Eq. (3.1)) with respect to $(f, 0)$ via $d$ (since $f(d(x, y)) = f(D(x, y))$ on all distinct pairs: $0$ on $\{0, 1\}$ and $\{1, 2\}$, and $1/4$ on $\{0, 2\}$), yet (D3) fails along $(0, 1, 2)$ because $f(D(0, 2)) = 1/4 > 0 = f(D(0, 1) + D(1, 2)) + 0$. Formalized by `Papers.arxiv_1803_00240.erratum_thm31_counterexample` and `Papers.arxiv_1803_00240.not_thm31_unamended` (and `FMetric.exists_isFMetricBounded_not_isFMetricWith`).
- **Formalized statement**: Assuming additionally `StrictMonoOn f (Ioi 0)` restores `(ii) → (i)` without requiring right-continuity (`Papers.arxiv_1803_00240.remark31_converse_of_strictMonoOn`) and gives the full equivalence `(i) ↔ (ii)` when $f$ is strictly increasing and right-continuous (`Papers.arxiv_1803_00240.thm31_equiv_of_strictMonoOn`).

### 2. Local Ball Contraction Theorem (Corollary 5.1)

- **Source location**: `main.tex` (`arXiv:1803.00240v1`), Corollary 5.1 (lines 973–988) and its proof (lines 990–1011, Eq. (5.6)).
- **Note**: At lines 1009–1010, after showing $f(D(g(x), x_0)) \le f(\varepsilon)$ for $x \in \mathbf{B}(x_0, \varepsilon)$, the proof deduces $D(g(x), x_0) \le \varepsilon$ using only ($\mathcal{F}_1$). If $f$ has a plateau containing $[\varepsilon, b]$ for some $b > \varepsilon$, then $f(D(g(x), x_0)) \le f(\varepsilon)$ does not force $g(x) \in \mathbf{B}(x_0, \varepsilon)$, so neither Eq. (5.6) nor existence of a fixed point in $B(x_0, r)$ follows without an additional hypothesis.
- **Counterexample (`Papers/arxiv_1803_00240/BanachContraction.lean`)**: On $(\mathbb{R}, |x - y|)$ with $x_0 = 0$, $r = 2$, $\varepsilon = 1$, $k = 1/2$, and $\alpha = 0$, take the continuous control function
  $$f(t) = \min\!\left(1 - \frac{1}{t}, 0\right) + \max(t - 2, 0)$$
  (which vanishes identically on $[1, 2]$) and $g \colon B(0, 2) \to \mathbb{R}$ given by $g(x) = x/2 + 1$. Then $(\mathbb{R}, |x - y|)$ is a complete metric space (hence satisfies Eq. (4.2) and is an $\mathcal{F}$-metric space with $(f, 0)$), $g$ is a $1/2$-contraction on $(-2, 2)$, and
  $$f(k\varepsilon + |x_0 - g(x_0)|) = f(3/2) = 0 \le 0 = f(1) - 0,$$
  yet $g(1) = 3/2 \notin [-1, 1]$ (violating Eq. (5.6)) and $g$ has no fixed point in $(-2, 2)$ since $x/2 + 1 = x \iff x = 2$. Formalized by `Papers.arxiv_1803_00240.erratum_cor51_explicit` and `Papers.arxiv_1803_00240.erratum_cor51_counterexample` (and `FMetric.exists_contraction_on_ball_no_fixedPt`).
- **Amended theorems**: Corollary 5.1 holds under either (a) strict monotonicity `StrictMonoOn f (Ioi 0)` (`Papers.arxiv_1803_00240.cor51_strictMonoOn`), or (b) a strict step inequality $f(k\varepsilon + D(x_0, g(x_0))) < f(\varepsilon) - \alpha$ in condition (iv) (`Papers.arxiv_1803_00240.cor51_strict_ineq`).

## Source & Attribution

- **Title**: *On a new generalization of metric spaces*
- **Author(s)**: Mohamed Jleli, Bessem Samet
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1803.00240 (`arXiv:1803.00240v1`); arXiv math.GN (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All sections of `main.tex` (Sections 2–5) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms. All shared carrier definitions and general background theorems live in `PaperLib.Topology.FMetricSpace.{Basic,InducedTopology,Contraction}` and `PaperLib.Topology.BMetricSpace.Basic`; paper-specific examples, comparisons, topological specializations, contraction theorems, and counterexamples live in `Papers/arxiv_1803_00240/` inside `namespace Papers.arxiv_1803_00240`.

Two statements in the source manuscript—the converse `(ii) → (i)` of Theorem 3.1 together with Remark 3.1, and Corollary 5.1—deduce $a \le b$ from $f(a) \le f(b)$ using only the nondecreasing axiom ($\mathcal{F}_1$). Both unamended claims fail when $f \in \mathcal{F}$ has a flat plateau. Each is documented with a Lean counterexample in `## Formalization Notes`, and proved in sharpened form (requiring `StrictMonoOn f (Ioi 0)` in Theorem 3.1 / Remark 3.1 and either `StrictMonoOn f (Ioi 0)` or a strict step inequality `<` in Corollary 5.1).

## Module Map

| Source section | Contents | Lean module |
|:--- |:--- |:--- |
| §2 | Control functions $\mathcal{F}$, $\mathcal{F}$-metric spaces, metric embedding, Example 2.1 (`ex1Dist`), Example 2.2 & Remark 2.1 ($s$-relaxed$_p$ metrics), Example 2.3 (bounded $2$-metrics), Example 2.4 & Remark 2.2 (`ex2Dist`), Proposition 2.1 (`unitIntervalSqDist`) | `Papers/arxiv_1803_00240/ExamplesAndComparisons.lean` |
| §3 | Definition 3.1 ($\mathcal{F}$-metric boundedness, Eq. (3.1)), chain-infimal metric construction, Theorem 3.1 forward & repaired equivalence, Remark 3.1, `Fin 3` counterexample | `Papers/arxiv_1803_00240/Characterization.lean` |
| §4 | Open balls & topology $\tau_{\mathcal{F}}$ (Def. 4.1, Prop. 4.1), sequential closedness (Prop. 4.2), closed balls under Eq. (4.2) (Prop. 4.3, Rem. 4.1), closure & neighborhoods (Def. 4.2, Prop. 4.4), convergence & Hausdorff uniqueness (Def. 4.3, Props. 4.5–4.6), Cauchy & completeness (Def. 4.4, Ex. 4.1, Prop. 4.7), compactness & total boundedness (Defs. 4.5–4.7, Props. 4.8–4.9) | `Papers/arxiv_1803_00240/TopologicalProperties.lean` |
| §5 | Picard iterates (Eq. (5.1)), Banach contraction principle (Theorem 5.1), repaired local ball contraction theorems (Corollary 5.1, Eq. (5.6)), $(\mathbb{R}, \lvert \cdot \rvert)$ counterexample, and non-metric contraction witness | `Papers/arxiv_1803_00240/BanachContraction.lean` |
