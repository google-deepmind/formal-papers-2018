# Lean 4 Formalization of `arXiv:1810.09359`

Formalization of Weiwei Zhang, *Weighted Super Poincare Inequalities for Infinite-Dimensional Extension of the Dirichlet Distribution* (`arXiv:1810.09359v2`, arXiv math.PR, submitted 2018-10-22, updated 2019-05-16; source file `main.tex`).

**Scope and axioms**: All verified results, disproofs, and non-vacuity witnesses compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture axioms. All sound definitions and constructions from §§1–2 and Proposition 2.1 are proved in full, while Theorems 3.1 and 4.1 do not hold as stated and are formally disproved under all standing hypotheses (no conditional proofs assuming the refuted theorems are included).

## Refuted Key Results

* **Theorem 3.1** (`main.tex:180-237`, `arXiv:1810.09359v2`): Formally refuted under all standing hypotheses by `Papers.arxiv_1810_09359.theorem_3_1_weight_disproof`, `Papers.arxiv_1810_09359.theorem_3_1_weight_disproof_unbounded_gamma`, `Papers.arxiv_1810_09359.theorem_3_1_weight_disproof_superPoincare`, `Papers.arxiv_1810_09359.thm3_1_disproof_fixed_r_any_beta`, and `Papers.arxiv_1810_09359.thm3_1_threshold_uninhabited_small_r`, paired with the joint standing-hypothesis non-vacuity witness `Papers.arxiv_1810_09359.standingHypotheses_nonempty_thm3_1` (downstream dependent claims: none, as Section 4 states Theorem 4.1 analogously and Theorem 4.1 is itself independently refuted). See `## Formalization Notes`.
* **Theorem 4.1** (`main.tex:245-300`, `arXiv:1810.09359v2`): Formally refuted under all standing hypotheses (under both the literal threshold $\inf_{i > 1} \gamma_i$ and the proof threshold $\inf_{i > n} \gamma_i$) by `Papers.arxiv_1810_09359.theorem_4_1_weight2_disproof_literal`, `Papers.arxiv_1810_09359.theorem_4_1_weight2_disproof_proof_variant`, `Papers.arxiv_1810_09359.thm4_1_disproof_small_r_any_beta`, and `Papers.arxiv_1810_09359.thm4_1_threshold_uninhabited_small_r`, paired with the joint standing-hypothesis non-vacuity witness `Papers.arxiv_1810_09359.standingHypotheses_nonempty_thm4_1` (downstream dependent claims: none). See `## Formalization Notes`.

## Module Structure

* [`Papers/arxiv_1810_09359.lean`](Papers/arxiv_1810_09359/): Public root module exporting all formalization modules below.
* [`FiniteDirichlet.lean`](Papers/arxiv_1810_09359/FiniteDirichlet.lean): Finite-dimensional simplex `finiteSimplex`, Dirichlet density Eq. (1.1) (`finiteDirichletDensity`, `finiteDirichletMeasure`), first- and second-type finite-dimensional generators and Dirichlet forms (Eqs. (1.2)–(1.3)), partition property (`dirichletPartitionProperty`), concatenation-scaling `TFin`, and finite disintegration Eq. (2.1) (`TFin_disintegration`).
* [`InfiniteSimplex.lean`](Papers/arxiv_1810_09359/InfiniteSimplex.lean): Infinite-dimensional simplex `InfiniteSimplex` embedded in `lp (fun _ : ℕ ↦ ℝ) 1` with its `ℓ¹` metric, completeness, second-countability, Borel space, and `clipSeq`, `truncCoord`, `padZero`, `lumpTail`, and `ext_measure_of_map_truncCoord`.
* [`InfiniteDirichlet.lean`](Papers/arxiv_1810_09359/InfiniteDirichlet.lean): Kolmogorov extension construction of `infiniteDirichletMeasure` ($\mu_{\alpha,\alpha_\infty}^{(\infty)}$), prefix projections (`map_truncCoord_infiniteDirichletMeasure`), weak-limit criterion (`dirichlet_weak_limit_eq`), and full-measure support on `openInfiniteSimplex`.
* [`WeakApproximation.lean`](Papers/arxiv_1810_09359/WeakApproximation.lean): Zero-padded finite-dimensional measures `finiteSimplexDirichlet` ($\mu_{\alpha,\alpha_\infty}^{(m)}$), tail-lumping pushforward (`map_lumpTail_infiniteDirichletMeasure`), and weak convergence (`finiteSimplexDirichlet_tendsto`).
* [`CylindricalForms.lean`](Papers/arxiv_1810_09359/CylindricalForms.lean): Smooth cylindrical functions `IsCylindricalC` ($\mathcal{F}C^p(\Delta^{(\infty)})$), directional partial derivatives (`shiftCoord`, `partialDerivInf`, `secondPartialDerivInf`), and infinite-dimensional weighted and unweighted first- and second-type Dirichlet forms and generators.
* [`Disintegration.lean`](Papers/arxiv_1810_09359/Disintegration.lean): Infinite-dimensional concatenation-scaling `T_map`, component measures `mu1`, `mu2Fin`, and `mu2Inf`, exact product pushforward (`map_T_map_prod_infiniteDirichletMeasure`), and Proposition 2.1 (`proposition_2_1_projection_boundedContinuous`, `proposition_2_1_projection`).
* [`MomentsAndDisproof.lean`](Papers/arxiv_1810_09359/MomentsAndDisproof.lean): 3-block marginal laws (`map_coordBlock3_infiniteDirichletMeasure`, `map_tailBlock3_infiniteDirichletMeasure`), closed-form coordinate moments and Dirichlet form evaluations (with explicit `Integrable` proofs for $c > 1$), non-vacuity witnesses, and formal refutations of Theorems 3.1 and 4.1.
* `## Formalization Notes`: Detailed formalization notes for Theorems 3.1 and 4.1 and §§1–2 typographical slips.

## Formalization Notes

Formalization notes identified during Lean 4 formalization of Weiwei Zhang, *Weighted Super Poincare Inequalities for Infinite-Dimensional Extension of the Dirichlet Distribution* (`arXiv:1810.09359v2`, `main.tex`). All formal refutations and non-vacuity witnesses below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 3.1 (`main.tex:180-237`) — False Main Theorem

The claimed weighted super-Poincaré inequality for the first-type Dirichlet form $\widetilde{\mathcal{E}}_{\alpha,1}^{(\infty)}$ (`main.tex:180-190`) is false under the paper's standing assumptions ($\alpha_i > 0$, $\sum_{i=1}^\infty \alpha_i < \infty$, $\alpha_\infty > 0$, $\gamma_i \ge 1$):

1. **Failure of the super-Poincaré inequality at a finite minimal threshold index ($\gamma \equiv 1$)**:
   Taking $\alpha_i = 2^{-i}$ (0-indexed `witnessAlpha i = 2^(-(i + 1))`, so $\sum \alpha_i = 1$), $\alpha_\infty = 1/4$ (total parameter $A = 5/4$), $\gamma_i \equiv 1$, and $r = 1$, the unique minimal threshold index satisfying $\frac{1}{(\sum_{i=1}^n \alpha_i + \alpha_\infty) \inf_{i>n} \gamma_i} \le r$ (`main.tex:189`) is $n = 2$. Testing along the cylindrical coordinate functions $f_k(x) = x_k \in \mathcal{F}C^1(\Delta^{(\infty)})$ yields
   $$\frac{\mu_{\alpha,\alpha_\infty}^{(\infty)}(f_k^2)}{\alpha_k} = \frac{\alpha_k + 1}{A(A+1)} \to \frac{1}{A(A+1)}, \qquad \frac{\widetilde{\mathcal{E}}_{\alpha,1}^{(\infty)}(f_k,f_k)}{\alpha_k} = \frac{\alpha_\infty}{A(A+1)}, \qquad \frac{\mu_{\alpha,\alpha_\infty}^{(\infty)}(|f_k|)^2}{\alpha_k} = \frac{\alpha_k}{A^2} \to 0,$$
   so $r \alpha_\infty = 1/4 < 1$ implies that **no** function $\beta^{(1)} : \mathbb{R} \to \mathbb{R}$ can satisfy the inequality at $r = 1$.
2. **Threshold condition uninhabited for small $r$**:
   For $\alpha_i = 2^{-i}$, $\alpha_\infty = 1/4$, $\gamma_i \equiv 1$, and $r = 1/2 < 4/5 = 1/A$, no $n \in \mathbb{N}$ satisfies $\frac{1}{(\sum_{i=1}^n \alpha_i + \alpha_\infty)\inf_{i>n}\gamma_i} \le r$.
3. **Contradiction for $\beta^{(1)}(r)$ as $r \to \infty$ even when $\gamma_i \to \infty$**:
   With $\alpha_i = 2^{-i}$, $\alpha_\infty = 2$, and unbounded weights $\gamma_i = i + 1 \ge 1$, testing constant $f \equiv 1 \in \mathcal{F}C^1(\Delta^{(\infty)})$ gives $\widetilde{\mathcal{E}}_{\alpha,1}^{(\infty)}(1,1) = 0$ and $\beta^{(1)}(r) \ge 1$ for all $r > 0$. Since $n = 1$ is minimal for all $r \ge 1$, the claimed bound $\beta^{(1)}(r) \le c_n (r/3)^{-[\sum_{i=1}^n 1 \lor (2\alpha_i) + (\alpha_\infty - 1)^+]}$ (`main.tex:187`, with $c_n$ independent of $r$) tends to $0$ as $r \to \infty$ and contradicts $\beta^{(1)}(r) \ge 1$.
4. **Proof issues (`main.tex:211-236`)**:
   In `main.tex:213` and `main.tex:217`, the chain rule for $\partial_i(f \circ T)$ mishandles the scaling factor $(1 - \sum_{k>n} x_k)$ and conditional expectation $\mu_2^{(\infty)}(|f \circ T|)^2$ (`main.tex:212-214`), `main.tex:225` replaces $\inf_{i>n}\gamma_i$ by $\inf_{i\ge 1}\gamma_i$, and `main.tex:235` replaces $r$ by $r/3$ only inside $\beta_n(r/3)$ rather than in the threshold.

**Formal Lean witnesses & disproofs**:
- `Papers.arxiv_1810_09359.standingHypotheses_nonempty_thm3_1`
- `Papers.arxiv_1810_09359.thm3_1_disproof_fixed_r_any_beta`
- `Papers.arxiv_1810_09359.thm3_1_threshold_uninhabited_small_r`
- `Papers.arxiv_1810_09359.theorem_3_1_weight_disproof_unbounded_gamma`
- `Papers.arxiv_1810_09359.theorem_3_1_weight_disproof`
- `Papers.arxiv_1810_09359.theorem_3_1_weight_disproof_superPoincare`

### 2. Theorem 4.1 (`main.tex:245-300`) — False Main Theorem

The claimed weighted super-Poincaré inequality for the weighted second-type Dirichlet form $\widetilde{\mathcal{E}}_{\alpha,2}^{(\infty)}$ (`main.tex:245-253`) also does not hold as written:

1. **Contradiction for $\beta^{(2)}(r)$ as $r \to \infty$ (both threshold variants)**:
   For any $\alpha$, $\alpha_\infty = 2$, and $\gamma_i = i + 1 \to \infty$, constant $f \equiv 1 \in \mathcal{F}C^1(\Delta^{(\infty)})$ has $\widetilde{\mathcal{E}}_{\alpha,2}^{(\infty)}(1,1) = 0$ and forces $\beta^{(2)}(r) \ge 1$ for all $r > 0$. Both under the literal threshold condition $\frac{1}{(\sum_{i=1}^n \alpha_i + \alpha_\infty)\inf_{i>1}\gamma_i} \le r$ (`main.tex:252`) and the proof's variant $\inf_{i>n}\gamma_i$ (`main.tex:299`), $n = 1$ satisfies the minimal positive-index threshold for all $r \ge 1$, giving $\beta^{(2)}(r) \le c_1 (r/2)^{-[1 \lor (2\alpha_1) + (\alpha_\infty - 1)^+]} \to 0$ as $r \to \infty$, contradicting $\beta^{(2)}(r) \ge 1$.
2. **Failure of the super-Poincaré inequality at small $r$ ($\gamma \equiv 1$, fixed $n$)**:
   At $n = 1$, $\alpha_i = 2^{-i}$, $\alpha_\infty = 2$ (where $c = \alpha_1 + \alpha_\infty = 5/2 > 1$ guarantees $\mu$-integrability of the weight $(1 - \sum_{i>n} y_i)^{-1}$, $A = 3$), $\gamma_i \equiv 1$, and $r = 1/8$, evaluating $\widetilde{\mathcal{E}}_{\alpha,2}^{(\infty)}(f_k,f_k)$ on $f_k(y) = y_k$ ($k \ge 1$) via the 3-block marginal shows no function $\beta^{(2)} : \mathbb{R} \to \mathbb{R}$ satisfies the inequality at $r = 1/8$.
3. **Threshold uninhabited and non-integrability regimes**:
   For $\alpha_i = 2^{-i}$, $\alpha_\infty = 2$, $\gamma_i \equiv 1$, and $r = 1/6$, no $n \in \mathbb{N}$ satisfies either threshold condition. Moreover, whenever $\sum_{i=1}^n \alpha_i + \alpha_\infty \le 1$, the weight $(1 - \sum_{i>n} y_i)^{-1}$ is not $\mu_{\alpha,\alpha_\infty}^{(\infty)}$-integrable on general $f \in \mathcal{F}C^1(\Delta^{(\infty)})$ (the formal counterexamples above use $\alpha_\infty = 2$ so integrability holds).
4. **Proof issues (`main.tex:272-299`)**:
   Mismatch between the Poincaré constant $(\sum_{i=n+1}^\infty \alpha_i + \alpha_\infty)^{-1}$ in `main.tex:266, 274` and $(\sum_{i=1}^n \alpha_i + \alpha_\infty)^{-1}$ in `main.tex:280`, faulty chain-rule and cross-term bounds in `main.tex:276-286`, inconsistent $\inf_{i>1}\gamma_i$ (`main.tex:252`) vs. $\inf_{i>n}\gamma_i$ (`main.tex:287, 299`), and $r/2$ vs. $r$ scaling in `main.tex:298`.

**Formal Lean witnesses & disproofs**:
- `Papers.arxiv_1810_09359.standingHypotheses_nonempty_thm4_1`
- `Papers.arxiv_1810_09359.thm4_1_disproof_small_r_any_beta`
- `Papers.arxiv_1810_09359.thm4_1_threshold_uninhabited_small_r`
- `Papers.arxiv_1810_09359.theorem_4_1_weight2_disproof_literal`
- `Papers.arxiv_1810_09359.theorem_4_1_weight2_disproof_proof_variant`

### 3. Typographical Discrepancies in Sections 1 and 2

1. **First-type finite-dimensional Dirichlet form (Eq. (1.2), `main.tex:85`)**:
   `main.tex:85` prints $\partial_n g$ in $\mathcal{E}_{\alpha,1}^{(n)}(f,g) := \mu_{\alpha,\alpha_\infty}^{(n)}((1-|x|_1)\sum_{i=1}^n x_i \partial_i f \partial_n g)$, which is a typographical slip for the symmetric diagonal term $\partial_i g$ (as written in the infinite-dimensional analogue at `main.tex:108`). `Papers.arxiv_1810_09359.firstTypeDirichletFormFin` formalizes the intended symmetric diagonal form.
2. **Bilinear form argument typos (`main.tex:108, 115`)**:
   `main.tex:108` writes $\mathcal{E}_{\alpha,1}^{(\infty)}(f,f)$ on the left-hand side while the integrand depends on $f, g$; `main.tex:115` omits $(f,g)$ on the left-hand side of $\mathcal{E}_{\alpha,2}^{(\infty)}$. Both are formalized as symmetric bilinear forms (`firstTypeFormInf`, `secondTypeFormInf`).
3. **Index typos (`main.tex:102, 134, 141, 153`)**:
   `main.tex:102` mixes superscripts $m$ and $n$, `main.tex:141` writes $dx_1\cdots dx_m$ in the definition of $\mu_{2,\infty}^{(m)}$, and `main.tex:153` prints $x_{m-1}^{\alpha_m-1}$ instead of $x_{m-1}^{\alpha_{m-1}-1}$. The formalization aligns all indices cleanly (`FiniteDirichlet.TFin_disintegration` and `Disintegration.proposition_2_1_projection`).

## Source & Attribution

- **Title**: *Weighted Super Poincare Inequalities for Infinite-Dimensional Extension of the Dirichlet Distribution*
- **Author(s)**: Weiwei Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1810.09359v2 (`arXiv:1810.09359v2`); arXiv math.PR (submitted 2018-10-22, updated 2019-05-16)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
