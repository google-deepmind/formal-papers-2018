# Formalization of `arXiv:1803.02867v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Golibjon Botirov and Benedikt Jahnel, *"Phase transitions for a model with uncountable spin space on the Cayley tree: the general case"* (`arXiv:1803.02867v1`, submitted 2018-03-07).

All definitions, intermediate lemmas, propositions, and theorems are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Phase transitions for a model with uncountable spin space on the Cayley tree: the general case*
- **Author(s)**: Golibjon Botirov, Benedikt Jahnel
- **Copyright**: Copyright © 2018 Golibjon Botirov, Benedikt Jahnel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.02867v1 (`arXiv:1803.02867v1`, submitted 2018-03-07); arXiv math.PR (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Canonical mathematical carriers**:
  - The Cayley tree $\Gamma^k$ of order $k$ (regular tree of degree $k+1$) is realized via `SimpleGraph.involutionCayleyTree (Fin (k + 1))` on `Group.InvolutionFreeProduct (Fin (k + 1))`.
  - Spin space $[0, 1]$ (`Set.Icc (0 : ℝ) 1`), infinite-volume configuration space $[0, 1]^V$, Lebesgue product prior $\lambda_\Lambda$, and finite-volume Gibbs measures `MeasureTheory.gibbsMeasure` are constructed using Mathlib measure theory, `ProbabilityTheory.spliceConfig`, and Kolmogorov projective limits `MeasureTheory.projectiveLimit`.
  - Root counting in Section 4 uses Descartes' rule of signs (`Polynomial.descartes_rule_of_signs_of_isRealClosed`).
- **Minor repaired discrepancy in Table 1 (Proposition 3.3)**: When $k \ge 3$ is odd and $0 < \theta < 1$, dividing by $x$ in $z = \theta y / x$ (`main.tex:371`) overlooks the $x = 0$ fixed-point branch $(0, \pm y_*)$ of $V_{k,n}$. Because $\varphi_{0,\pm y_*}(1/2) = 0$, these points never yield positive Hammerstein solutions, so Proposition 3.3's positive-solution count (`1` for $0 \le \theta \le \theta_{\rm c}$, `3` for $\theta_{\rm c} < \theta < 1$) and Theorem 3.1 hold as stated (with the standing model assumption $0 \le \theta < 1$). See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs`](Papers/arxiv_1803_02867/Defs.lean) | Odd roots $\sqrt[2n+1]{x}$, $\Gamma^k$, $W_n$, $V_n$, $S(x)$, $[0,1]^V$, potential $\xi$, $H_k$, $V_{k,n}$, DLR specification, and splitting Gibbs measures |
| [`HammersteinReduction`](Papers/arxiv_1803_02867/HammersteinReduction.lean) | Odd-root moment integrals and Hammerstein–2D reduction (Proposition 3.2) |
| [`BifurcationAnalysis`](Papers/arxiv_1803_02867/BifurcationAnalysis.lean) | Critical thresholds $\theta_{k,i}$, polynomial $P(z) = z Q(z^2)$ (Eq. (4.6)), Descartes root uniqueness, positivity criterion $z_0 < 2^{-1/(2n+1)}$ (Eq. (4.7)) |
| [`FixedPointClassification`](Papers/arxiv_1803_02867/FixedPointClassification.lean) | Complete fixed-point classification of $V_{k,n}$ (including odd-$k$ $x = 0$ branch), positive Hammerstein solutions (Proposition 3.3), and counterexample $(0, \sqrt{10})$ |
| [`SubtreeGibbsWeights`](Papers/arxiv_1803_02867/SubtreeGibbsWeights.lean) | Boundary-law disk marginals $\mu_\varphi^{(m)}$, subtree Boltzmann weights, partition functions, and volume splitting |
| [`BoundaryLawExtension`](Papers/arxiv_1803_02867/BoundaryLawExtension.lean) | Leaf-peeling consistency $\mu_\varphi^{(m+1)}|_{V_m} = \mu_\varphi^{(m)}$ and Kolmogorov projective limit $\mu_\varphi$ |
| [`DiskDLRProperty`](Papers/arxiv_1803_02867/DiskDLRProperty.lean) | Finite-volume DLR equation (Eq. (2.2)) on every disk $V_m$ for $\mu_\varphi$ |
| [`TreeInvariance`](Papers/arxiv_1803_02867/TreeInvariance.lean) | Invariance of $\mu_\varphi$ under all graph automorphisms $\Gamma^k \simeq_g \Gamma^k$ |
| [`SplittingGibbsBijection`](Papers/arxiv_1803_02867/SplittingGibbsBijection.lean) | Bijection between positive Hammerstein fixed points and translation-invariant splitting Gibbs measures |
| [`PhaseTransition`](Papers/arxiv_1803_02867/PhaseTransition.lean) | Potential range and ground states, $C^+$ strict positivity, Table 1 refinements, Theorem 3.1, and joint non-vacuity witnesses |

## Source-to-Lean Correspondence (`namespace Papers.arxiv_1803_02867`)

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Model potential & threshold (Eq. (1.1), L132–137) | `interactionPotential`, `criticalTheta`, `interactionPotential_symm`, `interactionPotential_mem_Icc`, `interactionPotential_ground_states` |
| Cayley tree, spheres, disks, successors (Section 2, L163–171) | `CayleyVertex`, `cayleyTree`, `rootVertex`, `sphereSet`, `diskFinset`, `successorsFinset`, `isTree_cayleyTree`, `degree_cayleyTree`, `card_successorsFinset_root`, `card_successorsFinset_of_ne_root` |
| Configurations, prior, Hamiltonian, DLR equation (Eq. (2.1)–(2.2), L173–185) | `Spin`, `Config`, `spinPrior`, `volPrior`, `finiteVolBoltzmannWeight`, `finiteVolGibbsMeasure`, `IsDiskDLRGibbsMeasure`, `IsTreeTranslationInvariant`, `IsTranslationInvariantSplittingGibbsMeasure` |
| Hammerstein operator $H_k$ (Eq. (2.3), L188–195) | `hammersteinKernel`, `hammersteinOp`, `IsPositiveHammersteinFixedPoint`, `isPositiveHammersteinFixedPoint_of_nonneg_ne_zero` |
| 2D reduced operator $V_{k,n}$ (Eq. (3.1), L208–219) | `reducedOp`, `reducedOp_fst`, `reducedOp_snd`, `reducedOp_eq_eval_of_ne_zero` |
| Proposition 3.2 (Eq. (3.2), Eq. (4.1)–(4.5), L221–355) | `ansatzFun`, `integral_oddRoot_pow_odd`, `integral_oddRoot_pow_even`, `hammersteinOp_ansatzFun`, `proposition1_hammerstein_iff` |
| Proposition 3.3 & Table 1 (Eq. (4.6)–(4.7), L242–258, L358–477) | `critThetaCoeff`, `reducedPolyP`, `reducedPolyQ`, `existsUnique_pos_root_reducedPolyP`, `proposition2_fixedPoints_even`, `proposition2_fixedPoints_odd`, `proposition2_table1_even`, `proposition2_table1_odd`, `proposition2_positive_fixedPoints` |
| Odd-$k$ Table 1 $x = 0$ discrepancy (L249–253, L371) | `oddAxisY`, `erratum_odd_k_zero_x_counterexample`, `erratum_table1_odd_literal_counterexample`, `erratum_odd_k_branch_not_in_table1` |
| Splitting Gibbs–Hammerstein bijection (Section 2.2 & L199–205) | `splittingGibbsMeasureOfBoundaryLaw`, `isTranslationInvariantSplittingGibbsMeasure_of_positiveFixedPoint`, `splittingGibbsMeasureOfBoundaryLaw_injective`, `exists_positiveFixedPoint_of_isTranslationInvariantSplittingGibbsMeasure` |
| Theorem 3.1 (L199–205) | `theorem1_splittingGibbs_uniqueness`, `theorem1_splittingGibbs_phaseTransition`, `theorem1_splittingGibbs` |
| Joint non-vacuity & prior-case regimes (L260–264) | `nonvacuity_uniqueness_regime`, `nonvacuity_phaseTransition_even`, `nonvacuity_phaseTransition_odd`, `nonvacuity_phaseTransition_binary`, `prior_literature_phaseTransition_nonempty` |

## Building and Checking

```bash
lake build Papers_arxiv_1803_02867
```

## Formalization Notes

Notes on statement discrepancies and notational clarifications encountered while formalizing Golibjon Botirov and Benedikt Jahnel, *"Phase transitions for a model with uncountable spin space on the Cayley tree: the general case"* (`main.tex`, `arXiv:1803.02867v1`, submitted 2018-03-07). All counterexamples, repairs, and downstream proofs below are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted $x = 0$ Fixed-Point Branch in Table 1 for Odd $k \ge 3$ (Repaired)

- **Source location**: `main.tex` (`arXiv:1803.02867v1`), Proposition 3.3 and Table 1 (lines 242–253) and its proof (`main.tex:371`, `main.tex:442–444`).
- **Discrepancy**: In the proof of Proposition 3.3, the substitution $z = \theta y / x$ (`main.tex:371`) implicitly assumes $x \neq 0$.
  - When $k \ge 2$ is **even**, setting $x = 0$ in $V_{k,n}(x, y)$ forces $y' = 0$, so $(0, 0)$ is indeed the only fixed point on the $x = 0$ axis.
  - When $k \ge 3$ is **odd** and $0 < \theta < 1$, only the $j = (k-1)/2$ term in the second component of $V_{k,n}(0, y)$ survives, yielding
    $$x' = 0, \qquad y' = \frac{2n + 1}{2n + 2 + k} \cdot 2^{\frac{k - 1}{2n + 1}} \theta^k y^k.$$
    Consequently, $V_{k,n}$ possesses two additional nonzero fixed points $(0, \pm y_*)$ on the $y$-axis, where
    $$y_* = \left(\frac{2n + 1}{2n + 2 + k} \cdot 2^{\frac{k - 1}{2n + 1}} \theta^k\right)^{\frac{1}{1 - k}} > 0,$$
    for **all** $0 < \theta < 1$ (both $0 < \theta \le \theta_{\rm c}$ and $\theta_{\rm c} < \theta < 1$). Table 1 lists only `{(0,0), (1,0), (-1,0)}` for $0 \le \theta \le \theta_{\rm c}$ and 7 points for $\theta_{\rm c} < \theta < 1$.
- **Concrete counterexample and verification**:
  - For $(k, n, \theta) = (3, 0, \tfrac{1}{2})$, $k = 3$ is odd and $0 < \tfrac{1}{2} \le \theta_{\rm c}(3, 0) = 1$, yet $y_* = \sqrt{10}$ gives $V_{3,0}(0, \sqrt{10}) = (0, \sqrt{10}) \notin \{(0,0), (1,0), (-1,0)\}$.
  - Verified in Lean 4 by `Papers.arxiv_1803_02867.erratum_odd_k_zero_x_counterexample` (`FixedPointClassification.lean`) and `Papers.arxiv_1803_02867.erratum_table1_odd_literal_counterexample`, `erratum_odd_k_branch_not_in_table1` (`PhaseTransition.lean`).
- **Repair and downstream impact**:
  - `proposition2_fixedPoints_odd` and `proposition2_table1_odd` formalize the exact repaired classification: 3 fixed points at $\theta = 0$, 5 fixed points `{(0,0), (1,0), (-1,0), (0, y_*), (0, -y_*)}` for $0 < \theta \le \theta_{\rm c}$, and 9 fixed points (adding `(0, ±y_*)` to the 7 listed points) for $\theta_{\rm c} < \theta < 1$.
  - Because the associated Hammerstein ansatz $\varphi_{0, \pm y_*}(t) = \pm y_* \theta \sqrt[2n+1]{4(t - \tfrac{1}{2})}$ vanishes at $t = \tfrac{1}{2}$ (and takes negative values on $[0, \tfrac{1}{2})$ or $(\tfrac{1}{2}, 1]$), $(0, \pm y_*)$ never generates a positive fixed point of $H_k$. Thus the positive-solution count in Proposition 3.3 (`1` for $0 \le \theta \le \theta_{\rm c}$ and `3` for $\theta_{\rm c} < \theta < 1$) and Theorem 3.1 remain completely unaffected.

### 2. Notational Clarifications

- **Index parameter `m` vs `n`**: Eq. (1.1) (`main.tex:133`) denotes the odd-root exponent parameter by $m \in \mathbb{N} \cup \{0\}$ (writing $\sqrt[2m+1]{\cdot}$ and $\theta_{\rm c} = (2m+3)/(k(2m+1))$ at `main.tex:136`), whereas Section 3 (`main.tex:200`, `208`, `228`, `243`) denotes the same parameter by $n \in \mathbb{N} \cup \{0\}$. The formalization uses `n : ℕ` uniformly.
- **Standing bound $0 \le \theta < 1$**: Eq. (1.1) (`main.tex:135`) and Theorem 3.1 (`main.tex:203`) specify $0 \le \theta < 1$ as the standing domain of the model; in the abstract (`main.tex:116`), "For $\theta_{\rm c} < \theta$ there is a phase transition..." relies on the same standing upper bound $\theta < 1$ so that $K(t, u) > 0$. All theorems keep `(hθ0 : 0 ≤ θ)` and `(hθ1 : θ < 1)` explicit.
