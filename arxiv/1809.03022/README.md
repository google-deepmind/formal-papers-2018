# Some New Inequalities for Univalent Functions (`arXiv:1809.03022`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified statement discrepancies and proof-step notes observed when formalizing `main.tex` (*Some new inequalities for univalent functions*, M. M. Motamedinezhad and R. Kargar, `arXiv:1809.03022v2`, submitted `2018-09-09`, updated `2018-12-19`).

### 1. Non-univalence of $\mathcal{M}(3/2)$ (Section 1, line 57)

- **Source location:** `main.tex`, Section 1, line 57 (`arXiv:1809.03022`): *"Thus, $\mathcal{M}(3/2)$ and $\mathcal{N}(3/2)$ are a subclass of univalent functions."*
- **Statement discrepancy:** While $\mathcal{N}(3/2) \subset \mathcal{S}$ holds (via Theorem 2.3 and Kaplan's/Noshiro–Warschawski's criterion), the inclusion $\mathcal{M}(3/2) \subset \mathcal{S}$ does not hold.
- **Counterexample in Lean (on genuine normalized analytic functions on `Metric.ball (0 : ℂ) 1`):** `Papers.arxiv_1809_03022.erratum_class_m_three_halves_not_schlicht` (`Papers/arxiv_1809_03022/NunokawaAppl.lean`) proves:
  - $f(z) = z + z^2$ belongs to $\mathcal{M}(3/2)$ (`Papers.arxiv_1809_03022.IsUralegaddiStarlike (3 / 2)`): $f$ is normalized analytic on `Metric.ball (0 : ℂ) 1`, $f(z)/z = 1 + z$ has no zeros on `Metric.ball (0 : ℂ) 1`, and $\mathrm{Re}(z f'(z) / f(z)) = 2 - \mathrm{Re}((1 + z)^{-1}) < 3/2$ throughout `Metric.ball (0 : ℂ) 1` (`Papers.arxiv_1809_03022.isUralegaddiStarlike_add_sq`).
  - Yet $f(-2/5) = -6/25 = f(-3/5)$ with $-2/5, -3/5 \in \text{Metric.ball } (0 : \mathbb{C})\ 1$ and $-2/5 \ne -3/5$ (and $f'(-1/2) = 0$), so `¬ Complex.IsSchlicht (fun z : ℂ ↦ z + z ^ 2)`.
- **Verified amended statements:**
  - `Papers.arxiv_1809_03022.IsUralegaddiConvex.isSchlicht`: $\mathcal{N}(3/2) \subset \mathcal{CK} \subset \mathcal{S}$.
  - `Papers.arxiv_1809_03022.theorem_2_2` and `Papers.arxiv_1809_03022.theorem_2_2_sharp`: functions in $\mathcal{M}(3/2)$ satisfy the sharp bounds $|f(z)/z - 1| < 1$ and $\mathrm{Re}(z / f(z)) > 1/2$ on `Metric.ball (0 : ℂ) 1`, attained in the limit by $z \mapsto z + z^2 \in \mathcal{M}(3/2) \setminus \mathcal{S}$.

### 2. Theorem 2.1 hypotheses and proof-step mismatch (Section 2, lines 119–210)

- **Source location:** `main.tex`, Section 2, Theorem 2.1 (lines 119–127) and proof (lines 188–209) (`arXiv:1809.03022`).
- **Discrepancy:** Theorem 2.1 assumes the disjunction `(2.1) Re{f'(z) + z f''(z)} ≤ 1` *or* `(2.2) Re{f'(z) + z f''(z)} > 1` for $z \in \Delta$. In the proof, Case 1 ($0 < a < 1$, lines 189–197) derives a contradiction only against `(2.1)`, while Case 2 ($a \ge 1$, line 209) explicitly writes *"This contradicts the hypothesis (2.2)"*, which is unavailable when only `(2.1)` is assumed.
- **Formal verification:**
  - `Papers.arxiv_1809_03022.theorem_2_1_second_disjunct_false` proves that no `f` satisfying `Complex.IsNormalizedAnalytic f` obeys `(2.2)` on `Metric.ball (0 : ℂ) 1`, because at $z = 0$ one has $f'(0) + 0 \cdot f''(0) = 1$ (`1 < 1` is false).
  - `Papers.arxiv_1809_03022.theorem_2_1_first_disjunct_eq_id` proves via harmonic maximum principle rigidity (`Complex.eqOn_const_of_differentiableOn_re_le`) that any `f` satisfying `Complex.IsNormalizedAnalytic f` and `(2.1)` satisfies `Set.EqOn f id (Metric.ball 0 1)`.
  - Consequently, the exact statement of Theorem 2.1 remains unconditionally true (`Papers.arxiv_1809_03022.theorem_2_1`), proved directly from those two structural facts without invoking Case 2 against `(2.1)`.

### 3. Boundary zero case $p(z_0) = 0$ in the proof of Theorems 2.1–2.2 (lines 166, 245)

- **Source location:** `main.tex`, Section 2, line 166 (proof of Theorem 2.1) and line 245 (proof of Theorem 2.2) (`arXiv:1809.03022`).
- **Discrepancy:** Line 245 asserts that if $|f(z)/z - 1| < 1$ for $|z| < |z_0|$ and $|f(z_0)/z_0 - 1| = 1$, then $p(z) = 2 z / f(z) - 1$ satisfies $\mathrm{Re}\, p(z_0) = 0$ and $p(z_0) \ne 0$. However, when $f(z_0)/z_0 = 2$ (which lies on the circle $|w - 1| = 1$), $p(z_0) = 0$.
- **Counterexample in Lean (on genuine normalized analytic functions):** `Papers.arxiv_1809_03022.erratum_boundary_quotient_p_eq_zero` (`Papers/arxiv_1809_03022/NunokawaAppl.lean`) verifies that the starlike function $f(z) = z / (1 - z)$ (`Complex.IsNormalizedAnalytic f`) satisfies `‖dslope f 0 z - 1‖ < 1` for all `z ∈ Metric.ball (0 : ℂ) (1 / 2)` and `‖dslope f 0 (1 / 2) - 1‖ = 1`, yet `2 * (1 / 2) / f (1 / 2) - 1 = 0`.
- **Repaired proof in Lean:** `Papers.arxiv_1809_03022.theorem_2_2` establishes `dslope f 0 z ≠ 0` on `Metric.ball (0 : ℂ) 1` via pole exclusion (`Complex.IsNormalizedAnalytic.dslope_ne_zero_of_re_mul_deriv_div_lt`) and applies `Complex.jacks_lemma_of_order` directly to `dslope f 0 z - 1`, which handles every boundary point on $|w - 1| = 1$ (including $f(z_0)/z_0 = 2$) uniformly without dividing by `p(z₀)`.

*(Minor typographical notes in Lemma 1.1: in `main.tex` lines 95 and 99, the expressions $\mathrm{Re}\{p(z)\} = 0$ and $z_0 p'(z_0)/p(z)$ denote $p(z_0)$, and $m \ge 1$ is made explicit in the lower bound $k \ge \frac{m}{2}(a + \frac{1}{a}) \ge m \ge 1$.)*

## Source & Attribution

- **Title:** Some new inequalities for univalent functions
- **Authors:** M. M. Motamedinezhad and R. Kargar
- **Copyright:** Copyright © 2018 M. M. Motamedinezhad and R. Kargar (retained under the Creative Commons Attribution 4.0 International license; no explicit `\Copyright` notice appears in the compiled preprint source).
- **Source:** https://arxiv.org/abs/1809.03022 (`arXiv:1809.03022`, submitted `2018-09-09`, updated `2018-12-19`).
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties:** The source work and this formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** This Lean 4 formalization (`Papers/arxiv_1809_03022/Defs.lean`, `Papers/arxiv_1809_03022/NunokawaAppl.lean`, `README.md`, and accompanying general complex-analysis modules in `PaperLib/Analysis/UnivalentFunctions/`) is an AI-generated adaptation translated from the source LaTeX preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This project formalizes the compiled mathematical content of `main.tex` in Lean 4 (`v4.36.0`, `module` system). Every theorem, lemma, subclass definition, sharpness example, and formalization notes diagnostic is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no extra axioms, and no open-conjecture hypotheses.

## Module Overview & Source Correspondence

| Source location (`main.tex`) | Mathematical content | Lean module & declarations |
|:--- |:--- |:--- |
| Section 1 (lines 44–68) | Unit disc $\Delta$, Schwarz maps $\mathfrak{B}$, $\mathcal{A}$, $\mathcal{S}$, $\mathcal{S}^*(\mu)$, $\mathcal{K}(\mu)$, $\mathcal{K}$, $\mathcal{CK}$, Noshiro–Warschawski class | `PaperLib.Analysis.UnivalentFunctions`, `PaperLib.Analysis.Prestarlike.Basic` (`Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsStarlikeOfOrder`, `Complex.IsConvexOfOrder`, `Complex.IsConvexAnalytic`, `Complex.IsCloseToConvex`, `Complex.IsNoshiroWarschawski`) |
| Section 1 (lines 52–57, 70–77) | Classes $\mathcal{M}(\delta)$, $\mathcal{N}(\delta)$, $\mathcal{F}_\gamma$, $R(\beta, \gamma)$ and characterizations | [`Defs.lean`](Papers/arxiv_1809_03022/Defs.lean) (`Papers.arxiv_1809_03022.IsUralegaddiStarlike`, `Papers.arxiv_1809_03022.IsUralegaddiConvex`, `Papers.arxiv_1809_03022.IsChichra`, `Papers.arxiv_1809_03022.IsGaoZhou`) |
| Section 1, line 57 | $\mathcal{N}(3/2) \subset \mathcal{S}$ and counterexample to $\mathcal{M}(3/2) \subset \mathcal{S}$ | [`NunokawaAppl.lean`](Papers/arxiv_1809_03022/NunokawaAppl.lean) (`Papers.arxiv_1809_03022.IsUralegaddiConvex.isSchlicht`, `Papers.arxiv_1809_03022.erratum_class_m_three_halves_not_schlicht`) |
| Section 1, lines 70–74 | Chichra's derivative positivity and univalence for $\mathcal{F}_\gamma$ ($\gamma \ge 0$) | [`NunokawaAppl.lean`](Papers/arxiv_1809_03022/NunokawaAppl.lean) (`Papers.arxiv_1809_03022.IsChichra.re_deriv_pos`, `Papers.arxiv_1809_03022.IsChichra.isNoshiroWarschawski`, `Papers.arxiv_1809_03022.IsChichra.isSchlicht`) |
| Lemma 1.1 (lines 84–109) | Generalized Nunokawa's lemma | `PaperLib.Analysis.UnivalentFunctions.Nunokawa` (`Complex.nunokawa_lemma`, `Complex.nunokawa_lemma_of_hasSum`), [`NunokawaAppl.lean`](Papers/arxiv_1809_03022/NunokawaAppl.lean) (`Papers.arxiv_1809_03022.lemma_1_1_nunokawa`) |
| Theorem 2.1 (lines 119–210) | Close-to-convexity/univalence from $\mathrm{Re}(f' + z f'') \le 1$ or $> 1$, plus disjunct diagnostics | [`NunokawaAppl.lean`](Papers/arxiv_1809_03022/NunokawaAppl.lean) (`Papers.arxiv_1809_03022.theorem_2_1`, `Papers.arxiv_1809_03022.theorem_2_1_first_disjunct_eq_id`, `Papers.arxiv_1809_03022.theorem_2_1_second_disjunct_false`) |
| Theorem 2.2 (lines 212–278) | Half-plane reciprocal & disc bounds for $\mathcal{M}(3/2)$ and sharpness for $z + z^2$ | [`NunokawaAppl.lean`](Papers/arxiv_1809_03022/NunokawaAppl.lean) (`Papers.arxiv_1809_03022.theorem_2_2`, `Papers.arxiv_1809_03022.IsUralegaddiStarlike.re_inv_dslope_gt_half_and_norm_dslope_sub_one_lt_one`, `Papers.arxiv_1809_03022.theorem_2_2_sharp`) |
| Theorem 2.3 (lines 285–299) | Derivative bounds for $\mathcal{N}(3/2)$ via Alexander's duality and sharpness for $z + z^2/2$ | [`NunokawaAppl.lean`](Papers/arxiv_1809_03022/NunokawaAppl.lean) (`Papers.arxiv_1809_03022.theorem_2_3`, `Papers.arxiv_1809_03022.IsUralegaddiConvex.re_inv_deriv_gt_half_and_norm_deriv_sub_one_lt_one`, `Papers.arxiv_1809_03022.theorem_2_3_sharp`) |
| Theorem 2.4 (lines 302–317) | Marx–Strohhäcker bounds for $\mathcal{S}^*(1/2)$ and sharpness for $z / (1 + z)$ | [`NunokawaAppl.lean`](Papers/arxiv_1809_03022/NunokawaAppl.lean) (`Papers.arxiv_1809_03022.theorem_2_4`, `Papers.arxiv_1809_03022.theorem_2_4_sharp`) |

## Verification

```bash
lake build --no-ansi -q
```
