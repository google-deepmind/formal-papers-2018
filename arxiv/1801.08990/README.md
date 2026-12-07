# Existence of Positive Solutions for a Nonlinear Third-order Integral Boundary Value Problem (`arxiv-1801.08990`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `0`-`sorry` Lean 4 (`v4.36.0`, `module` system) formalization in Lean with standard
axioms of the nonlinear third-order integral boundary value problem and superlinear/sublinear
existence results from:

> Cheikh Guendouz, Faouzi Haddouchi, and Slimane Benaicha,
> *Existence of Positive Solutions for a Nonlinear Third-order Integral Boundary Value Problem*,
> *Ann. Acad. Rom. Sci. Ser. Math. Appl.*, Vol. 10, No. 2/2018 (`arXiv:1801.08990v1`).

## Formalization Notes

### 1. Bounded Outer Set and Nontrivial Cone Hypotheses in Theorem 2.4

1. **Exact source location**:
   - `main.tex` (`arXiv:1801.08990v1`), Section 2, Theorem 2.4 (lines 188–211).

2. **Note**:
   Theorem 2.4 states Krasnosel'skii's cone expansion and compression fixed-point theorem for open
   subsets $0 \in \Omega_1 \subset \Omega_2$ of a real Banach space $E$ and a cone $K \subset E$
   without explicitly listing the two standard hypotheses that $\Omega_2$ is bounded and $K$ is
   nontrivial ($K \neq \{0\}$). Both hypotheses are necessary in general: if $\Omega_2$ is
   unbounded (e.g., $\Omega_2 = \mathbb{R}$) or $K = \{0\}$, the boundary inequalities on
   $K \cap \partial\Omega_1$ and $K \cap \partial\Omega_2$ can hold vacuously while $A$ has no
   fixed point in $K \cap (\overline{\Omega_2} \setminus \Omega_1)$. Both hypotheses hold
   automatically in the paper's applications (Theorems 3.1 and 3.2), where $\Omega_2$ is an open
   ball of finite radius and the cone $K$ contains the nonzero constant function $1$.

3. **Formalized statement and sharpness counterexamples**
   (`PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen`):
   - `krasnoselskii_cone_fixedPoint_open` (and its corollaries
     `exists_fixedPoint_of_isCompletelyContinuousOn_cone_expansion` and
     `exists_fixedPoint_of_isCompletelyContinuousOn_cone_compression`) restores both
     `Bornology.IsBounded Ω₂` and `∃ v ∈ K, v ≠ 0`.
   - `exists_counterexample_krasnoselskii_unbounded_open` ($E = \mathbb{R}$, $K = [0, \infty)$,
     $\Omega_1 = (-1, 1)$, $\Omega_2 = \mathbb{R}$, $A \equiv 0$) and
     `exists_counterexample_krasnoselskii_trivial_cone` ($E = \mathbb{R}$, $K = \{0\}$,
     $\Omega_1 = (-1, 1)$, $\Omega_2 = (-2, 2)$, $A \equiv 0$) verify that neither hypothesis can
     be omitted.

---

### 2. Zero Fixed Point in Remark 2.8 (`f(0) = 0`)

1. **Exact source location**:
   - `main.tex` (`arXiv:1801.08990v1`), Section 2, Remark 2.8 (lines 366–368):
     > *"By Lemma 2.5, problem (1.1)–(1.2) has a positive solution $u(t)$ if and only if $u$ is a
     > fixed point of $A$."*

2. **Note**:
   By Lemma 2.5 and the definition of $A$, every fixed point $u \in K$ of $A$ is a nonnegative
   classical solution of the nonlinear boundary value problem. However, when $f(0) = 0$—for
   instance in the superlinear example $f(u) = u^2 e^u$ of Section 4—the zero function
   $u \equiv 0$ belongs to the cone $K$ and satisfies $A(0) = 0$, yet $u(t) = 0$ fails the
   positivity requirement $u(t) > 0$ for $t \in (0, 1)$ of Definition 2.3. The exact equivalence
   therefore requires $u \in K$, $A(u) = u$, and $u \neq 0$ (which indeed suffices to guarantee
   strict positivity on $(0, 1)$ via the Green's-function lower bound $\rho(t) s(1 - s)^2 \le
   G(t, s)$).

3. **Compiling counterexample in Lean** (`Papers/arxiv_1801_08990/GreenFunction.lean`):
   - `Papers.arxiv_1801_08990.zero_fixedPt_bvpOperator_not_positive`: proves that for
     $f(u) = u^2 e^u$ and $g(t) = t^4$ (which satisfy `(H1)` and `(H2)` with $\mu = 1/7$) and
     $\theta = 1/4$, the zero function $0 \in C([0, 1], \mathbb{R})$ satisfies `0 ∈ bvpCone g (1/4)`
     and `bvpOperator f g 0 = 0`, yet `¬ IsPositiveSolutionC f g 0`.

4. **Sharp repaired equivalence in Lean** (`Papers/arxiv_1801_08990/GreenFunction.lean`):
   - `Papers.arxiv_1801_08990.exists_isPositiveBVPSolution_of_fixedPt_bvpOperator`,
     `Papers.arxiv_1801_08990.isPositiveSolutionC_iff_mem_bvpCone_fixedPt_ne_zero`, and
     `Papers.arxiv_1801_08990.exists_isPositiveBVPSolution_iff_exists_mem_bvpCone_fixedPt_ne_zero`
     establish that under `(H1)`, `(H2)`, and $\theta \in (0, 1/2)$, $u \in C([0, 1], \mathbb{R})$
     restricts from a positive classical solution if and only if $u \in K$, $A(u) = u$, and
     $u \neq 0$.

---

### 3. Operator Domain Extension in Section 2 (`(H1)`)

- `main.tex` (`arXiv:1801.08990v1`), Section 2 (line 362) defines
  $A : K \to C([0, 1])$, whereas condition `(H1)` only prescribes continuity of $f$ on
  $[0, \infty)$. In `GreenFunction.lean`, `Papers.arxiv_1801_08990.bvpOperator` extends $A$ to all
  of $C([0, 1], \mathbb{R})$ by evaluating $f(\max(0, u(s)))$, which agrees identically with the
  original integral formula on $K$ and all nonnegative functions without requiring $f$ to be
  continuous on $(-\infty, 0)$.

## Source & Attribution

- **Title**: *Existence of Positive Solutions for a Nonlinear Third-order Integral Boundary Value
  Problem*
- **Authors**: Cheikh Guendouz, Faouzi Haddouchi, and Slimane Benaicha
- **Copyright**: Copyright © 2018 Cheikh Guendouz, Faouzi Haddouchi, and Slimane Benaicha
  (retained under the source license)
- **Source**: <https://arxiv.org/abs/1801.08990> (`arXiv:1801.08990v1`, published in
  *Ann. Acad. Rom. Sci. Ser. Math. Appl.*, Vol. 10, No. 2/2018)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>). As stated in Section 5 of the CC BY 4.0
  legal code, the source work is provided without warranties.
- **Adaptation & Modification Notice**: The Lean 4 modules in `Papers/arxiv_1801_08990/` together
  with `README.md` are an AI-generated formalization adapted from the source preprint
  (`arXiv:1801.08990v1`), licensed under Apache-2.0.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is
  implied.

## Scope

Covers the complete mathematical content of Sections 1–4 of `main.tex` (`arXiv:1801.08990v1`),
reusing `PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen` and
`PaperLib.Analysis.FixedPoint.KrasnoselskiiCone` (with Theorem 2.4, Krasnosel'skii's open-set cone
expansion and compression fixed-point theorem in Banach spaces, proved in
`PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen`). All paper-specific declarations live in
`namespace Papers.arxiv_1801_08990`.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_1801_08990/GreenFunction.lean` | Conditions `(H1)`–`(H2)`, classical/positive BVP solution predicates, Green's function $G(t, s)$ and lower profile $\rho(t)$, linear BVP representation and uniqueness, cone $K$, integral operator $A$, continuity and Arzelà–Ascoli compactness, and sharp nonzero fixed-point equivalence. |
| `Papers/arxiv_1801_08990/Existence.lean` | Global complete continuity of $A$, exact integrals of $s(1 - s)^2$, and the superlinear ($f_0 = 0, f_\infty = \infty$) and sublinear ($f_0 = \infty, f_\infty = 0$) positive-solution existence theorems. |
| `Papers/arxiv_1801_08990/Examples.lean` | Concrete superlinear ($f(u) = u^2 e^u$, $g(t) = t^4$, $\mu = 1/7$) and sublinear ($f(u) = \sqrt{u} + \ln(1 + u)$, $g(t) = t^6$, $\mu = 1/9$) examples. |

## Source-to-Lean Correspondence

All declarations in `GreenFunction.lean`, `Existence.lean`, and `Examples.lean` are qualified under
`Papers.arxiv_1801_08990`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. 1 (eqs. (1.1)–(1.2), `(H1)`–`(H2)`, lines 74–85) | `GreenFunction.lean` | `IsNonnegContinuousNonlinear`, `IsAdmissibleBoundaryWeight`, `weightMoment`, `IsNonlinearBVPSolution` |
| Sec. 2, Def. 2.1 (lines 165–174): proper closed convex cone $K \subset E$ | `PaperLib.Analysis.FixedPoint.KrasnoselskiiCone` | `IsProperConvexCone` |
| Sec. 2, Def. 2.2 (lines 176–179): completely continuous operators | `PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen` | `IsCompletelyContinuousOn`, `IsCompletelyContinuousMap` |
| Sec. 2, Def. 2.3 (lines 180–183): positive solution $u(t) > 0$ on $(0, 1)$ | `GreenFunction.lean` | `IsPositiveBVPSolution`, `IsPositiveSolutionC` |
| Sec. 2, Thm. 2.4 (lines 188–211): Krasnosel'skii cone expansion/compression on open sets $\Omega_1 \subseteq \Omega_2$ | `PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen` | `krasnoselskii_cone_fixedPoint_open`, `exists_fixedPoint_of_isCompletelyContinuousOn_cone_expansion`, `exists_fixedPoint_of_isCompletelyContinuousOn_cone_compression` |
| Sec. 2, Lem. 2.5 (eqs. (2.1)–(2.4), lines 215–266): Green's function and unique linear BVP solution | `GreenFunction.lean` | `greenFun`, `IsLinearBVPSolution`, `linearBVPSolutionFun`, `isLinearBVPSolution_linearBVPSolutionFun`, `eqOn_linearBVPSolutionFun_of_isLinearBVPSolution`, `isLinearBVPSolution_iff_eqOn_linearBVPSolutionFun` |
| Sec. 2, Lem. 2.6 (eqs. (2.5)–(2.10), lines 268–327): nonnegativity and upper/lower Green's bounds | `GreenFunction.lean` | `greenLowerProfile`, `greenFun_nonneg`, `greenFun_le`, `greenLowerProfile_mul_le_greenFun`, `half_theta_sq_mul_le_greenFun` |
| Sec. 2, Lem. 2.7 (eqs. (2.11)–(2.13), lines 329–360): a priori cone bound on linear BVP solutions | `GreenFunction.lean` | `weightIntegral`, `weightTruncMoment`, `coneFactor`, `linearBVPSolutionFun_nonneg`, `linearBVPSolutionFun_le`, `norm_le_of_isLinearBVPSolution`, `coneFactor_mul_norm_le_of_isLinearBVPSolution`, `coneFactor_mul_norm_le_sInf_of_isLinearBVPSolution` |
| Sec. 2, cone $K$, operator $A$ (eq. (2.14)), Rem. 2.8 (lines 361–368) | `GreenFunction.lean` | `bvpCone`, `isProperConvexCone_bvpCone`, `bvpOperator`, `isPositiveSolutionC_iff_mem_bvpCone_fixedPt_ne_zero`, `exists_isPositiveBVPSolution_iff_exists_mem_bvpCone_fixedPt_ne_zero`, `zero_fixedPt_bvpOperator_not_positive` |
| Sec. 2, Lem. 2.9 (lines 369–374): complete continuity of $A$ and $AK \subseteq K$ | `GreenFunction.lean`, `Existence.lean` | `mapsTo_bvpOperator_bvpCone`, `continuous_bvpOperator`, `isCompact_closure_image_bvpOperator`, `isCompletelyContinuousMap_bvpOperator`, `isCompletelyContinuousOn_bvpOperator` |
| Sec. 3, eqs. (3.1)–(3.2): moment integrals of $s(1 - s)^2$ | `Existence.lean` | `integral_s_mul_one_sub_sq`, `integral_s_mul_one_sub_sq_Icc` |
| Sec. 3, Thm. 3.1 (lines 381–420): superlinear existence ($f_0 = 0, f_\infty = \infty$) | `Existence.lean` | `exists_isPositiveBVPSolution_superlinear` |
| Sec. 3, Thm. 3.2 (lines 422–472): sublinear existence ($f_0 = \infty, f_\infty = 0$) | `Existence.lean` | `exists_isPositiveBVPSolution_sublinear` |
| Sec. 4, Ex. 4.1 (eqs. (4.1)–(4.2), lines 476–491): $f(u) = u^2 e^u$, $g(t) = t^4$ | `Examples.lean` | `exampleSuperlinearF`, `exampleSuperlinearG`, `weightMoment_exampleSuperlinearG`, `isNonnegContinuousNonlinear_exampleSuperlinearF`, `isAdmissibleBoundaryWeight_exampleSuperlinearG`, `tendsto_exampleSuperlinearF_div_zero`, `tendsto_exampleSuperlinearF_div_atTop`, `exists_isPositiveBVPSolution_exampleSuperlinear` |
| Sec. 4, Ex. 4.2 (eqs. (4.3)–(4.4), lines 493–507): $f(u) = \sqrt{u} + \ln(1 + u)$, $g(t) = t^6$ | `Examples.lean` | `exampleSublinearF`, `exampleSublinearG`, `weightMoment_exampleSublinearG`, `isNonnegContinuousNonlinear_exampleSublinearF`, `isAdmissibleBoundaryWeight_exampleSublinearG`, `tendsto_exampleSublinearF_div_zero`, `tendsto_exampleSublinearF_div_atTop`, `exists_isPositiveBVPSolution_exampleSublinear` |
