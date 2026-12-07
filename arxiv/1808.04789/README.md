# Formalization of `arXiv:1808.04789v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Absos Ali Shaikh and Chandan Kumar Mondal, *"Some results on $\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton in a complete Riemannian manifold"* (`arXiv:1808.04789v2`, `2018-08-14`). All definitions, theorems, repairs, non-vacuity witnesses, and statement-discrepancy counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or megatheorems, strictly inside `namespace Papers.arxiv_1808_04789`.

## Source & Attribution

- **Title**: *Some results on $\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton in a complete Riemannian manifold*
- **Author(s)**: Absos Ali Shaikh, Chandan Kumar Mondal
- **Copyright**: Copyright © 2018 Absos Ali Shaikh, Chandan Kumar Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1808.04789 (`arXiv:1808.04789v2`); arXiv math.DG (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage & Repairs**: Every compiled definition, lemma, proposition, and theorem in `arXiv:1808.04789v2` is formalized on canonical Riemannian geometry carriers from `Mathlib`, `TauCeti`, and `PaperLib`. Three compiled claims admit counterexamples as literally stated (`Definition 2.2`, `Theorem 2(i)` / `Eq. (6)`, and `Theorem 6`); all three are formally disproved under standard Lean axioms in `Papers.arxiv_1808_04789.ErrataCounterexamples` and proved with repaired hypotheses (see [Formalization Notes](#formalization-notes)).
- **Mathematical Notes on Sections 3 and 4**:
  1. **Section 4 Conformal Rigidity ($\sigma = 0$ for $n \ge 3$)**: `Papers.arxiv_1808_04789.conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton` proves via Schur's lemma ($n \ge 3$) and Yano's divergence integral identity (`Theorem 5`) that on a compact connected boundaryless gradient $\rho$-Einstein soliton of dimension $n \ge 3$, any conformal gradient field $\nabla f$ has vanishing conformal factor $\sigma = 0$ ($\nabla f$ is Killing). Thus the non-triviality hypothesis $\sigma \neq 0$ in `Theorem 4`, repaired `Theorem 6`, and `Proposition 10` holds vacuously for $n \ge 3$; moreover, the informal derivation $R > 0 \Rightarrow n\lambda > 1 - n\rho$ preceding `Proposition 10` fails algebraically when $0 < 1 - n\rho$ and $0 < n\lambda \le 1 - n\rho$ (e.g., $n = 3$, $\lambda = 1/10$, $\rho = 1/6$). Yano's conformal sphere theorem (`Theorem 3`) and integral identity (`Theorem 5`) are genuinely non-vacuous in every dimension $n \ge 2$ (witnessed on $S^2$ and $S^3$), as are the scalar curvature bounds (`Propositions 8 and 9`, witnessed on $S^3$ and $\mathbb{R}^3$).
  2. **Section 3 Theorem 1**: Formalized without requiring orientability (unneeded for the Riemannian divergence theorem on compact manifolds) and using `IsAlmostEtaRicciSoliton` matching the proof of `Theorem 1`.

## Module Inventory

| Module | Contents | Source Correspondence |
| :--- | :--- | :--- |
| [Definitions.lean](Papers/arxiv_1808_04789/Definitions.lean) | Soliton definitions (`IsAlmostRicciSoliton`, `IsGeneralizedQuasiEinstein`, `IsAlmostEtaRicciSoliton`, `IsGradientAlmostEtaRicciSoliton`, `IsGradientEinsteinSoliton`, `IsGradientRhoEinsteinSoliton`, `IsExpanding`/`IsSteady`/`IsShrinking`), harmonic/sub-/superharmonic functions, Hodge–de Rham decomposition, `C²`/geodesic Lie derivative lemmas, `ℝ³` witness | Sections 1–3 (`Eqs. (1)–(4)`, `Definitions 1.1–1.3`, `Definition 2.1`, Hodge–de Rham) |
| [AlmostEtaRicci.lean](Papers/arxiv_1808_04789/AlmostEtaRicci.lean) | Scalar trace identities, `Δ(f - h) = 0`, `Theorem 1` (`f = h + c`), geodesic Ricci integral bound, `Theorem 2(ii)`, repaired `Theorem 2(i)` (`compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_mu_tendsto`), `S²` witness | Section 3 (`Theorem 1`, `Theorem 2` and `Eq. (6)`) |
| [RhoEinstein.lean](Papers/arxiv_1808_04789/RhoEinstein.lean) | Conformal integral vanishing (`Theorem 5`), 2D Ricci identity, Yano's conformal sphere rigidity (`Theorem 3`), `Theorem 4`, `σ = 0` rigidity (`n ≥ 3`), repaired `Theorem 6`, `Proposition 10`, Laplacian identity (`Lemma 7`, `Eq. (10)`), scalar curvature bounds (`Propositions 8 and 9`) | Section 4 (`Theorems 3–6`, `Lemma 7` / `Eq. (10)`, `Propositions 8–10`) |
| [RhoEinsteinWitnesses.lean](Papers/arxiv_1808_04789/RhoEinsteinWitnesses.lean) | Concrete non-vacuity witnesses on $S^2$ (`Theorems 3 and 5`), $S^3$ (`Theorems 3 and 5`, `IsExpanding` scalar curvature for `Proposition 8`), and $\mathbb{R}^3$ (non-constant harmonic convex potential for `Propositions 8 and 9`) | Section 4 non-vacuity |
| [ErrataCounterexamples.lean](Papers/arxiv_1808_04789/ErrataCounterexamples.lean) | Counterexamples under standard Lean axioms to `Definition 2.2`'s `exp_x(∇u)` typo, unamended `Theorem 2(i)` (`ℝ²`), and unamended `Theorem 6` (`Σ₂ × Σ₂`), plus repaired `Definition 2.2` equivalence | `Definition 2.2`, `Theorem 2(i)` (`Eq. (6)`), `Theorem 6` (see [Formalization Notes](#formalization-notes)) |

## Formalization Notes

This section documents three compiled statement discrepancies in Absos Ali Shaikh and Chandan Kumar Mondal, *"Some results on $\eta$-Ricci Soliton and gradient $\rho$-Einstein soliton in a complete Riemannian manifold"* (`arXiv:1808.04789v2`, `2018-08-14`), together with the corresponding counterexamples and repaired theorems formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_1808_04789`.

### 1. Tangent-Vector Argument in Definition 2.2

- **Compiled source claim (`Definition 2.2`, Section 2)**:
  > "And in case of $u$ is differentiable, then $u$ is convex if and only if $u$ satisfies
  > $$g(\nabla u, X)_x \le u(\exp_x \nabla u) - u(x), \ \forall X \in T_x M.$$"
- **Discrepancy**: The argument of $\exp_x$ is written as $\nabla u$ rather than $X$. Because the right-hand side is independent of $X \in T_x M$ while the left-hand side scales linearly with $X$, the displayed inequality fails whenever $\nabla u(x) \neq 0$ by rescaling $X$.
- **Lean counterexample**: `Papers.arxiv_1808_04789.not_geodesicConvexity_gradExpGrad_counterexample` (`ErrataCounterexamples.lean`) exhibits `u(x) = ‖x‖²` on `EuclideanSpace ℝ (Fin 2)` (smooth and geodesically convex) with `x = e₀` and `X = 10 • e₀`, where `u(exp_x(∇u(x))) - u(x) = 8 < 20 = ⟪∇u(x), X⟫`.
- **Repaired theorem**: `Papers.arxiv_1808_04789.geodesicConvexity_inner_mgradient_le_exp` proves the standard complete-manifold characterization `IsGeodesicallyConvex I M u ↔ ∀ x X, ⟪mgradient I u x, X⟫_ℝ ≤ u (riemannianExp I M x X) - u x`.

### 2. Missing Divergence Hypothesis in Theorem 2, Condition (i) (`Eq. (6)`)

- **Compiled source claim (`Theorem 2`, Condition (i), `Eq. (6)`, Section 3)**:
  A complete Riemannian manifold `(M, g)` satisfying `Ric + (1/2) ℒ_X g ≥ λ g + μ η ⊗ η` (`Eq. (6)`) with `‖X‖` bounded, `λ ≥ 0`, and `μ > c > 0` for a constant `c > 0` is claimed to be compact.
- **Discrepancy**: The proof of `Theorem 2` applies Ambrose's compactness theorem (W. Ambrose, *A Theorem of Myers*, Duke Math. J. 24 (1957), 345–348), which requires $\int_0^\infty \mathrm{Ric}(\gamma', \gamma')\,dt = \infty$ along unit-speed geodesic rays $\gamma$. When $\lambda = 0$, the lower bound $\mu > c > 0$ does not control unit-speed geodesics along which $\eta(\gamma')$ vanishes or is square-integrable.
- **Lean counterexample**: `Papers.arxiv_1808_04789.not_compactSpace_counterexample_theorem2_i` (`ErrataCounterexamples.lean`) exhibits the complete non-compact plane `M = EuclideanSpace ℝ (Fin 2)` with `X(x) = Real.arctan (x 0) • e₀` (`‖X x‖ ≤ π / 2`), `λ = 0`, `μ = 1 > 1 / 2`, and `η_x(v) = v 0 / √(1 + (x 0)²)`, where `Ric + (1/2) ℒ_X g = η ⊗ η` identically.
- **Repaired theorem**: `Papers.arxiv_1808_04789.compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_mu_tendsto` (`AlmostEtaRicci.lean`) adds the hypothesis that $\int_0^T \eta(\gamma'(t))^2\,dt \to +\infty$ as $T \to +\infty$ along every all-time unit-speed geodesic $\gamma$ (while `Theorem 2`, Condition (ii), `compactSpace_of_completeSpace_of_lieDerivativeMetric_ge_of_pos_lambda`, holds verbatim without extra assumptions).

### 3. Omitted Non-Triviality Hypothesis in Theorem 6 and Section 4 Rigidity / Proposition 10

- **Compiled source claim (`Theorem 6`, Section 4)**:
  > "Let $(M,g)$ be a compact gradient $\rho$-Einstein soliton with Einstein potential $f$ and $\rho\le 0$. If $\nabla f$ is conformal vector field then $M$ is shrinking or steady gradient $\rho$-Einstein soliton."
- **Discrepancy**: Unlike `Theorems 3, 4, and 5`, `Theorem 6` omits *"non-trivial"* ($\sigma \neq 0$) on the conformal vector field $\nabla f$, even though its derivation invokes `Theorem 4`. Any compact Einstein manifold of negative scalar curvature with constant potential $f = 0$ has $\nabla f = 0$ (trivially conformal with factor $\sigma = 0$) and solves the gradient $\rho$-Einstein soliton equation with $\rho \le 0$ and expanding $\lambda < 0$.
- **Lean counterexample**: `Papers.arxiv_1808_04789.not_isShrinking_or_isSteady_counterexample_theorem_main201` (`ErrataCounterexamples.lean`) constructs the compact connected 4-dimensional Riemannian product `Σ₂ × Σ₂` of two closed genus-`2` hyperbolic surfaces (`Ric = -g`, `R = -4`) with `f = 0`, `ρ = -1 ≤ 0`, `σ = 0`, and `λ = -5 < 0` (`IsExpanding lam`, `¬ (IsShrinking lam ∨ IsSteady lam)`).
- **Repaired theorems**: `Papers.arxiv_1808_04789.isShrinking_or_isSteady_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal` and `Papers.arxiv_1808_04789.not_isExpanding_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal` (`RhoEinstein.lean`) reinstate the non-triviality assumption `σ ≠ 0`.
- **Remark on Section 4 Rigidity (`σ = 0` for `n ≥ 3`) and `Proposition 10`**: As shown in `Papers.arxiv_1808_04789.conformalFactor_eq_zero_of_isGradientRhoEinsteinSoliton`, Schur's lemma (`n ≥ 3`) and Yano's integral identity (`Theorem 5`) together force $\sigma = 0$ on any compact connected boundaryless gradient $\rho$-Einstein soliton of dimension $n \ge 3$, so hypotheses assuming $\sigma \neq 0$ (`Theorem 4`, repaired `Theorem 6`, and `Proposition 10`) are vacuously satisfied in dimension $n \ge 3$. In addition, the intermediate step $R > 0 \Rightarrow n\lambda > 1 - n\rho$ preceding `Proposition 10` does not follow algebraically from $R = n\lambda / (1 - n\rho)$ when $0 < 1 - n\rho$ and $0 < n\lambda \le 1 - n\rho$ (e.g., $n = 3$, $\lambda = 1/10$, $\rho = 1/6$ yields $R = 3/5 > 0$ yet $n\lambda = 3/10 < 1/2 = 1 - n\rho$), though `Proposition 10` (`rho_gt_of_isGradientRhoEinsteinSoliton_of_nontrivial_conformal`) still holds formally because $\sigma = 0$ contradicts $\sigma \neq 0$.
