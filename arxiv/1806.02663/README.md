# Partial $b_v(s)$ and $b_v(\theta)$ Metric Spaces and Related Fixed Point Theorems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ibrahim Karahan and Irfan Isik, *Partial $b_v(s)$ and $b_v(\theta)$ metric spaces and related fixed point theorems* (`arXiv:1806.02663v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:1806.02663v1` (*Partial $b_v(s)$ and $b_v(\theta)$ metric spaces and related fixed point theorems*, Ibrahim Karahan and Irfan Isik). Each statement discrepancy is documented alongside compiling Lean 4 counterexamples on genuine spaces satisfying all standing assumptions of the preprint, together with sharp amended statements.

### 1. Inclusion of $b_v(s)$ metric spaces in partial $b_v(s)$ metric spaces and Proposition 1

- **Source location**: `arXiv:1806.02663v1`, Section 2.1, remark immediately after Definition 6 (lines 239–240) and Proposition 1 (lines 266–293).
- **Note**: Definition 5 (lines 177–197) defines a $b_v(s)$ metric by requiring the $s$-weighted polygon inequality only for pairwise distinct intermediate points $z_1, \dots, z_v \in E \setminus \{u, w\}$. By contrast, Definition 6 (lines 216–237) defines a partial $b_v(s)$ metric by quantifying the polygon inequality over *all* $u, w, z_1, \dots, z_v \in E$ without distinctness. For $v \ge 2$, this unrestricted quantifier strictly strengthens the inequality when intermediate points coincide ($z_1 = \dots = z_v$), so a general $b_v(s)$ metric need not satisfy Definition 6, nor need the sum $d_1 + d_2$ of a partial metric $d_1$ and a $b_v(s)$ metric $d_2$ satisfy Definition 6 (the proof of Proposition 1 on lines 277–282 applies the polygon bound of $d_2$ to arbitrary, not necessarily distinct, points $z_1, \dots, z_v \in E$).
- **Counterexamples (`Papers/arxiv_1806_02663/Defs.lean`)**:
  - `Papers.arxiv_1806_02663.isBvSMetric_two_one_finThreeDist` and `Papers.arxiv_1806_02663.not_isPartialBvSMetric_finThreeDist`: on $E = \mathrm{Fin}\,3$ (nonempty), `RectangularMetric.finThreeDist` is a $b_2(1)$ metric (a rectangular metric), yet fails the Definition 6 polygon inequality at $u = 0, w = 2$ with repeated intermediate points $z_1 = z_2 = 1$ ($d_2(0, 2) = 3 > 1 + 0 + 1 - 0 - 0 = 2$).
  - `Papers.arxiv_1806_02663.isPartialMetric_prop1CounterPartial`, `Papers.arxiv_1806_02663.prop1CounterPartial_self_pos`, and `Papers.arxiv_1806_02663.not_isPartialBvSMetric_prop1Counter`: taking the genuine partial metric $d_1(a, b) = \frac{1}{10}(\max\{a, b\} + 1)$ (with strictly positive self-distances) and the $b_2(1)$ metric $d_2 = \mathrm{RectangularMetric.finThreeDist}$ on $\mathrm{Fin}\,3$, the sum $d_1 + d_2$ fails `IsPartialBvSMetric 2 1` at $u = 0, w = 2, z = ![1, 1]$ ($(d_1 + d_2)(0, 2) = 3.3 > 1.2 + 0.2 + 1.3 - 0.2 - 0.2 = 2.3$).
- **Adjusted formulations (`Papers/arxiv_1806_02663/Defs.lean`)**:
  - Under the unrestricted Definition 6 (`IsPartialBvSMetric`), both claims hold whenever $d_2$ satisfies the unrestricted polygon inequality (`IsUnrestrictedBvSMetric`, in particular for every $b$-metric `BMetric.IsBMetric`): `Papers.arxiv_1806_02663.IsUnrestrictedBvSMetric.isPartialBvSMetric`, `Papers.arxiv_1806_02663.isPartialBvSMetric_add_of_isPartialMetric_of_isUnrestrictedBvSMetric`, and `Papers.arxiv_1806_02663.isPartialBvSMetric_add_of_isPartialMetric_of_isBMetric`.
  - Under the distinct-intermediary variant (`IsDistinctPartialBvSMetric`, matching Shukla's partial rectangular $b$-metric at $v = 2$), both claims hold for every $b_v(s)$ metric without extra restrictions: `Papers.arxiv_1806_02663.IsBvSMetric.isDistinctPartialBvSMetric` and `Papers.arxiv_1806_02663.isDistinctPartialBvSMetric_add_of_isPartialMetric_of_isBvSMetric`.

### 2. Parameter condition $\lambda \ne 1/s$ vs. $\lambda < 1/s$ in Theorem 2

- **Source location**: `arXiv:1806.02663v1`, Section 2.1, Theorem 2 (lines 473–483; proof step at line 549).
- **Note**: Theorem 2 assumes a Kannan-type contraction $\rho(Su, Sw) \le \lambda[\rho(u, Su) + \rho(w, Sw)]$ on a complete partial $b_v(s)$ metric space with $\lambda \in [0, 1/2)$ and $\lambda \ne 1/s$. On line 549, the proof divides $(1 - s\lambda)\,\rho(b, Sb) \le s[\cdots]$ by $1 - s\lambda$ while preserving the inequality direction. This step requires $1 - s\lambda > 0$ (i.e., $\lambda < 1/s$); when $s > 2$ and $1/s < \lambda < 1/2$, the factor $1 - s\lambda$ is negative and the fixed point conclusion can fail.
- **Counterexample (`Papers/arxiv_1806_02663/PartialBvS.lean`)**:
  - `Papers.arxiv_1806_02663.kannanCounterDist`, `Papers.arxiv_1806_02663.kannanCounterMap`, `Papers.arxiv_1806_02663.isPartialBvSMetric_kannanCounterDist`, `Papers.arxiv_1806_02663.isMetricLikeComplete_kannanCounterDist`, `Papers.arxiv_1806_02663.kannanCounterMap_ineq`, `Papers.arxiv_1806_02663.not_exists_fixedPt_kannanCounterMap`, and `Papers.arxiv_1806_02663.exists_counterexample_kannan_partialBvS`: on $E = \mathrm{Option}\,\mathbb{N}$ with $s = 5$ and $\lambda = 2/5 \in [0, 1/2)$ ($\lambda = 2/5 \ne 1/5 = 1/s$), `kannanCounterDist` is a complete partial $b_v(5)$ metric for every $v \ge 1$ and the shift map `some n ↦ some (n + 1)`, `none ↦ some 0` satisfies the Kannan inequality for all $u, w \in E$ yet admits no fixed point.
- **Adjusted formulation (`Papers/arxiv_1806_02663/PartialBvS.lean`)**:
  - Replacing $\lambda \ne 1/s$ by $\lambda < 1/s$ (equivalently $\lambda \in [0, \min\{1/2, 1/s\})$) yields a unique fixed point $b$ with $\rho(b, b) = 0$ for every $v \ge 1$: `Papers.arxiv_1806_02663.existsUnique_fixedPt_kannan_partialBvS`. Corollary 2 ($s = 1$, lines 750–758) holds without modification since $\lambda < 1/2$ already implies $\lambda < 1$ (`Papers.arxiv_1806_02663.existsUnique_fixedPt_kannan_partialVGen`).

### 3. Missing positivity and $\theta$-boundedness hypotheses in Theorem 5

- **Source location**: `arXiv:1806.02663v1`, Section 2.2, definition of weakly contractive mappings (lines 1150–1163) and Theorem 5 (lines 1168–1253; proof steps at lines 1212 and 1220).
- **Note**: Theorem 5 states that any weakly contractive mapping $S$ on a complete $b_v(\theta)$ metric space $(E, \rho_\theta)$ has a unique fixed point, where $\psi : [0, \infty) \to [0, \infty)$ is continuous, nondecreasing, surjective, satisfies $\psi(0) = 0$ and $\lim_{t \to \infty} \psi(t) = \infty$, and $\rho_\theta(Su, Sw) \le \rho_\theta(u, w) - \psi(\rho_\theta(u, w))$. Two independent hypotheses are missing from this statement:
  1. **Strict positivity $\psi(t) > 0$ for all $t > 0$**: The proof asserts $\psi(\alpha) > 0$ for $\alpha > 0$ on line 1212, but the stated conditions allow $\psi$ to vanish on an interval $[0, c]$.
  2. **Boundedness of $\theta$**: Unlike Theorems 4 and 6, Theorem 5 does not assume that $\theta$ is bounded. In addition, lines 1192–1220 prove only the fixed-lag limit $\lim_{n \to \infty} \rho_\theta(u_n, u_{n+p}) = 0$ for each fixed $p \in \mathbb{N}$ and conclude that $(u_n)$ is Cauchy, whereas Definition 11(b) requires uniformity in $p > 0$. Without boundedness of $\theta$, even a linear contraction with $\psi(t) = t/2$ need not have a fixed point.
- **Counterexamples (`Papers/arxiv_1806_02663/BvTheta.lean`)**:
  - `Papers.arxiv_1806_02663.counterexample_weakContractive_missing_pos`: for every $v \ge 1$, `Bool` with the discrete metric (`boolDiscreteDist`) and constant $\theta \equiv 1$ (bounded) is a complete $b_v(\theta)$ metric space; the map `Bool.not` with $\psi(t) = \max(0, t - 1)$ satisfies continuity, monotonicity on $[0, \infty)$, surjectivity $[0, \infty) \to [0, \infty)$, $\psi(0) = 0$, $\lim_{t \to \infty} \psi(t) = \infty$, and the weak-contraction inequality, yet has no fixed point.
  - `Papers.arxiv_1806_02663.counterexample_weakContractive_unbounded_theta`: for every $v \ge 1$, $\mathbb{N}$ equipped with $\theta(u, w) = 4^{\max(u, w)}$ (`unboundedTheta`, unbounded) and $\rho_\theta(u, w) = 4^{\max(u, w)} / 8^{\min(u, w)}$ for $u \ne w$ (`unboundedDist`) is a complete $b_v(\theta)$ metric space on which $S(n) = n + 1$ satisfies $\rho_\theta(Su, Sw) = \frac{1}{2}\rho_\theta(u, w) = \rho_\theta(u, w) - \psi(\rho_\theta(u, w))$ with $\psi(t) = t/2$ (continuous, strictly increasing, surjective, $\psi(0) = 0$, $\psi(t) > 0$ for all $t > 0$, $\lim_{t \to \infty} \psi(t) = \infty$), yet has no fixed point.
- **Adjusted formulation (`Papers/arxiv_1806_02663/BvTheta.lean`)**:
  - Assuming both `IsThetaBounded θ` and `∀ t > 0, 0 < ψ t` (together with `MonotoneOn ψ (Set.Ici 0)` and `ψ 0 = 0`, without even needing continuity, surjectivity, or coercivity of $\psi$), every weakly contractive mapping on a nonempty complete $b_v(\theta)$ metric space has a unique fixed point for all $v \ge 1$: `Papers.arxiv_1806_02663.existsUnique_fixedPt_weakContractive_bvTheta`. All constant-$\theta$ specializations in Remark 6 follow directly (`existsUnique_fixedPt_weakContractive_bMetric`, `existsUnique_fixedPt_weakContractive_metric`).

### Minor typographical notes in `arXiv:1806.02663v1` (not altering mathematical statements)

- In Definition 6 (line 236) and Definition 8 (line 734), the final term $\rho(z_v, y)$ stands for $\rho(z_v, w)$.
- In Proposition 1 (line 270), $\rho(u, w) = p(u, w) + d(u, w)$ stands for $d_1(u, w) + d_2(u, w)$ (used in the proof at line 279).
- In Theorem 1 (line 334) and Corollary 1 (line 747), $b \in S$ stands for $b \in E$.
- In Theorem 2 (line 478) and Corollary 2 (line 754), $\rho(Su, Sy)$ stands for $\rho(Su, Sw)$.
- In Lemma 2 (line 979), the final term $k_2 c^m$ stands for $k_2 c^n$ (as used throughout lines 1004–1056 and in the proof of Theorem 6 at lines 1348–1350).

## Source & Attribution

- **Title**: Partial $b_v(s)$ and $b_v(\theta)$ metric spaces and related fixed point theorems
- **Author(s)**: Ibrahim Karahan, Irfan Isik
- **Copyright**: Copyright © 2018 Ibrahim Karahan and Irfan Isik (retained under the source license)
- **Source**: [https://arxiv.org/abs/1806.02663v1](https://arxiv.org/abs/1806.02663v1) (`arXiv:1806.02663v1`; published in *Facta Universitatis (Niš), Ser. Math. Inform.*, Vol. 35, No. 3 (2020), 621–640; DOI: `10.22190/FUMI2003621K`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1806_02663/`, together with this `README.md`, are an AI-generated formalization adapted from `arXiv:1806.02663v1`, translating the mathematical definitions, examples, remarks, lemmas, theorems, and corollaries into Lean 4 and documenting three statement discrepancies with compiling counterexamples and repaired statements. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, remarks, examples, propositions, lemmas, theorems, and corollaries in the compiled source of `arXiv:1806.02663v1` (Sections 1 and 2) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Unmodified results**: Definitions 1–11, Remarks 1–8, Example 1, Theorem 1, Theorem 3, Corollaries 1–3, Lemmas 1–2, Theorem 4, Theorem 6, and Theorem 7 (proved without assuming $\theta$ bounded).
- **Statement discrepancies with counterexamples and adjusted formulations**: Three compiled statements in `arXiv:1806.02663v1` require additional hypotheses as written—(1) the inclusion of $b_v(s)$ metric spaces in partial $b_v(s)$ metric spaces and Proposition 1 under Definition 6, (2) the parameter condition $\lambda \ne 1/s$ vs. $\lambda < 1/s$ in Theorem 2, and (3) the missing positivity ($\psi(t) > 0$ for $t > 0$) and $\theta$-boundedness assumptions in Theorem 5. Each discrepancy is accompanied by compiling counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:1806.02663v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Defs. 1–5, Remark 1) | `Papers/arxiv_1806_02663/Defs.lean` | `Papers.arxiv_1806_02663.IsPartialBMetric`, `partialBMetricEx`, `IsBvSMetric`, `IsVGeneralizedMetric`, `IsRectangularBMetric`, specialization equivalences to `BMetric.IsBMetric`, `Metric.IsPartialMetric`, `RectangularMetric.IsRectangularMetric` |
| Section 2.1 (Def. 6, Remarks 2–3, Prop. 1, Defs. 7–8) | `Papers/arxiv_1806_02663/Defs.lean` | `Papers.arxiv_1806_02663.IsPartialBvSMetric`, `IsDistinctPartialBvSMetric`, `IsUnrestrictedBvSMetric`, `IsPartialVGeneralizedMetric`, `not_isPartialBvSMetric_finThreeDist`, `not_isPartialBvSMetric_prop1Counter`, `isPartialBvSMetric_add_of_isPartialMetric_of_isUnrestrictedBvSMetric`, `isDistinctPartialBvSMetric_add_of_isPartialMetric_of_isBvSMetric`, `exists_nonunique_limit_partialBvSMetric` |
| Section 2.1 (Theorems 1–3, Corollaries 1–3) | `Papers/arxiv_1806_02663/PartialBvS.lean` | `Papers.arxiv_1806_02663.existsUnique_fixedPt_banach_partialBvS`, `existsUnique_fixedPt_kannan_partialBvS`, `exists_counterexample_kannan_partialBvS`, `existsUnique_fixedPt_max_partialBvS`, `existsUnique_fixedPt_banach_partialVGen`, `existsUnique_fixedPt_kannan_partialVGen`, `existsUnique_fixedPt_max_partialVGen`, `nonvacuity_partialBvS_contractions` |
| Section 2.2 (Defs. 9–11, Remark 4, Example 1) | `Papers/arxiv_1806_02663/Defs.lean` | `Papers.arxiv_1806_02663.IsExtendedBMetric`, `IsBvThetaMetric`, `IsThetaBounded`, Remark 4 reductions, `example1Theta`, `example1Dist`, `isBvThetaMetric_example1Dist`, `isBvThetaMetric_example1Dist_posNat`, `BvThetaConvergesTo`, `IsBvThetaCauchy`, `IsBvThetaComplete` |
| Section 2.2 (Lemmas 1–2, Theorems 4–7, Remarks 5–8) | `Papers/arxiv_1806_02663/BvTheta.lean` | `Papers.arxiv_1806_02663.orbit_injective_of_step_contraction`, `isBvThetaCauchy_of_recurrence`, `existsUnique_fixedPt_banach_bvTheta`, `counterexample_weakContractive_missing_pos`, `counterexample_weakContractive_unbounded_theta`, `existsUnique_fixedPt_weakContractive_bvTheta`, `existsUnique_fixedPt_reich_bvTheta`, `existsUnique_fixedPt_kannan_bvTheta`, `intended_domain_witness_bvTheta` |

## Building

```bash
lake build Papers_arxiv_1806_02663
```
