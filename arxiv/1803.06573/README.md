# Formalization of *On the Fenchel Duality between Strong Convexity and Lipschitz Continuous Gradient* (`arXiv:1803.06573v1`)

## Formalization Notes

The notes below record minor implicit hypotheses and domain scope choices in Xingyu Zhou, *On the Fenchel Duality between Strong Convexity and Lipschitz Continuous Gradient* (`ms.tex`, `arXiv:1803.06573v1`), as formalized in Lean 4.

### 1. Nonemptiness of the Subdifferential in Lemmas 1 and 2

- **Source location**: `ms.tex`, Section 3, Lemma 1 (*Equivalence for Convexity*, lines 100–107), and Section 4, Lemma 2 (*Equivalence for Strong Convexity*, lines 149–158).
- **Note**: Both lemmas state that for an arbitrary function $f : \mathbb{R}^n \to \mathbb{R}$, Jensen's inequality `(i)`, the first-order subgradient inequality, and monotonicity of the subdifferential are equivalent, quantifying over "any $s_x \in \partial f(x)$" without assuming $\partial f(x) \ne \emptyset$ (which is used implicitly on line 130 of the proof when selecting $s_\alpha \in \partial f(x_\alpha)$). If $\partial f(x) = \emptyset$ everywhere, the universal quantifiers over $s_x \in \partial f(x)$ hold vacuously for non-convex functions.
- **Formalization & counterexample**:
  - `Papers.arxiv_1803_06573.convexity_conditions_tfae` and `Papers.arxiv_1803_06573.strong_convexity_conditions_tfae` explicitly include `hsub : ∀ z, (subdifferential (innerₗ H) (fun w ↦ (f w : EReal)) z).Nonempty` (which holds automatically for every real-valued convex function on $\mathbb{R}^n$).
  - `Papers.arxiv_1803_06573.not_convexOn_neg_sq` and `Papers.arxiv_1803_06573.not_strongConvexOn_neg_sq` verify on $f(x) = -x^2$ ($x \in \mathbb{R}$) that $\partial f(x) = \emptyset$ everywhere, so the first-order and monotonicity conditions hold vacuously while $f$ is neither convex nor $1$-strongly convex.

### 2. Interior Domain / Attainment Hypothesis in Lemma 6

- **Source location**: `ms.tex`, Section 6, Lemma 6 (*Differentiability*, lines 323–336).
- **Note**: Lemma 6 states that for a closed and strictly convex $f$, $\nabla f^*(s) = \operatorname{argmax}_x (s^T x - f(x))$ for every $s$. Without coercivity of $f$ (or restricting $s$ to $\operatorname{int}(\operatorname{dom}(f^*))$), the supremum defining $f^*(s)$ may fail to be attained on the boundary of $\operatorname{dom}(f^*)$ (for instance, $f(x) = e^x$ on $\mathbb{R}$ is closed and strictly convex, while at $s = 0$, $\sup_x (0 \cdot x - e^x) = 0$ has no maximizer and $\partial f^*(0) = \emptyset$).
- **Formalization**:
  - `Papers.arxiv_1803_06573.hasGradientAt_toReal_fenchelConjugate_of_continuous_argmax` establishes differentiability and $\nabla f^*(s) = \operatorname{argmax}_x (\langle s, x \rangle - f(x))$ across all $s \in H$ whenever a continuous maximizer selector exists (in particular, globally when $f$ is closed and $\mu$-strongly convex with $\mu > 0$, as used in Theorem 1(i)).
  - `Papers.arxiv_1803_06573.differentiableAt_toReal_fenchelConjugate_of_mem_interior` establishes differentiability and the unique $\operatorname{argmax}$ formula at every $s \in \operatorname{int}\{y \mid f^*(y) \ne \top\}$ in finite dimensions.

### 3. Real-Valued Domain Scope for Primal Functions in Theorem 1(i), Lemmas 1–3, and Lemma 6

- **Source location**: `ms.tex`, Section 2, Theorem 1 (lines 86–93), Section 3, Lemma 1 (line 101), Section 4, Lemmas 2–3 (lines 151, 172), and Section 6, Lemma 6 (lines 323–336).
- **Note**: The source paper writes $f : \mathbb{R}^n \to \mathbb{R}$ and passes to an extended-value extension where needed. Following this primary real-valued setting, the formalizations of Theorem 1(i) (`Papers.arxiv_1803_06573.fenchel_conjugate_hasLipschitzGrad_of_strongConvexOn`), Lemmas 1–3, and Lemma 6 model primal functions as globally finite-valued maps `f : H → ℝ` rather than extended-real proper closed functions `f : H → EReal` with strict effective domain $\operatorname{dom} f \subsetneq H$ (such as quadratic-plus-indicator functions). Meanwhile, Lemma 5 (`Papers.arxiv_1803_06573.fenchel_conjugate_reciprocity_tfae`) and the Fenchel conjugate $f^*$ in Theorem 1(ii) (`Papers.arxiv_1803_06573.fenchel_conjugate_strongConvexOn_of_hasLipschitzGrad`) handle general `EReal` domains `{s : H | f*(s) ≠ ⊤}`.

## Source & Attribution

- **Title**: *On the Fenchel Duality between Strong Convexity and Lipschitz Continuous Gradient*
- **Author(s)**: Xingyu Zhou
- **Copyright**: Copyright © 2018 Xingyu Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.06573 (`arXiv:1803.06573v1`); arXiv math.OC (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Mathematical Overview

This development formalizes all mathematical definitions, intermediate lemmas, and main duality theorems in Xingyu Zhou's preprint (`ms.tex`, `arXiv:1803.06573v1`) in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

While the preprint works on $\mathbb{R}^n$, the formalization carries out the proofs on any real Hilbert space $H$ (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`), using canonical shared definitions for the Legendre–Fenchel conjugate (`TauCeti.fenchelConjugate`), subdifferential (`TauCeti.subdifferential`), strong convexity (`StrongConvexOn`), and coordinate-free $L$-smoothness (`TauCeti.HasLipschitzGrad`).

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-1803.06573/Convexity.lean` | Section 3 (Lemma 1) | `ConvexityFirstOrder`, `ConvexityMonotoneSubgrad`, `convexity_conditions_tfae`, `smooth_convexity_conditions_tfae`, `not_convexOn_neg_sq` |
| `Papers/arxiv-1803.06573/StrongConvexity.lean` | Section 4 (Lemmas 2–3) | `StrongConvexJensen`, `StrongConvexFirstOrder`, `StrongConvexMonotoneSubgrad`, `strong_convexity_conditions_tfae`, `sc_implies_pl_ineq`, `sc_implies_norm_sub_le`, `sc_implies_upper_quad_bound`, `sc_implies_cocoercive`, `pl_not_implies_strongConvexOn` |
| `Papers/arxiv-1803.06573/LipschitzGradient.lean` | Section 5 (Lemma 4) | `LCGCond0`–`LCGCond7`, `lcg_cond1_to_4_tfae`, `lcg_cond5_iff_cond7`, `lcg_cond5_implies_cond6`, `lcg_cond6_implies_cond0`, `lcg_cond0_implies_cond3`, `lcg_cond3_implies_cond5_of_convexOn`, `lcg_conditions_tfae_of_convexOn`, `lcg_cond0_not_implies_cond5_of_nonconvex` |
| `Papers/arxiv-1803.06573/FenchelConjugate.lean` | Section 6 (Lemmas 5–6) | `fenchel_young_eq_iff_mem_subdifferential`, `mem_subdifferential_fenchelConjugate_of_mem`, `fenchel_conjugate_reciprocity_tfae`, `fenchel_conjugate_coe_reciprocity_tfae`, `eq_of_mem_subdifferential_fenchelConjugate_of_strictConvexOn`, `hasGradientAt_toReal_fenchelConjugate_of_continuous_argmax`, `differentiableAt_toReal_fenchelConjugate_of_mem_interior` |
| `Papers/arxiv-1803.06573/FenchelDuality.lean` | Sections 2 & 7 (Theorem 1) | `fenchel_conjugate_hasLipschitzGrad_of_strongConvexOn`, `subdifferential_fenchelConjugate_strongMonotone_of_hasLipschitzGrad`, `fenchel_conjugate_strongConvexOn_of_hasLipschitzGrad`, `fenchel_duality_strongConvex_lipschitzGrad`, `fenchel_duality_quadratic_witness`, `fenchel_duality_quadratic_sharpness` |
