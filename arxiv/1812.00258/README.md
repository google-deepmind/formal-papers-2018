# Formalization of *A New Approach for Large Scale Multiple Testing with Application to FDR Control for Graphically Structured Hypotheses* (`arXiv:1812.00258v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Wenge Guo, Gavin Lynch, and Joseph P. Romano,
*"A New Approach for Large Scale Multiple Testing with Application to FDR Control for Graphically
Structured Hypotheses"* (`arXiv:1812.00258v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four mathematical formalization notes identified while formalizing
Wenge Guo, Gavin Lynch, and Joseph P. Romano, *"A New Approach for Large Scale Multiple Testing
with Application to FDR Control for Graphically Structured Hypotheses"* (`arXiv:1812.00258v1`,
compiled from `Lynch_Guo_Romano_2017_rev1.tex`), together with the verified Lean 4 counterexamples
in `Papers.arxiv_1812_00258` (`GELSCounterexamples.lean`) and the amended formulations proved
under standard Lean axioms.

---

### 1. Example 3.2 (`Lynch_Guo_Romano_2017_rev1.tex` L261–275): Condition C3 for Leave-One-Out Adaptive Bonferroni

#### Compiled source statement
In Example 3.2 (`arXiv:1812.00258v1`, lines 263–270), the preprint defines the leave-one-out
adaptive Bonferroni error indicator
$$L_i(\alpha) = I\!\left\{P_i \le \alpha / \widehat{m}_0^{(-i)},\; H_i \text{ is true}\right\},
\qquad
\widehat{m}_0^{(-i)} = \frac{\sum_{j \ne i} I\{P_j > \gamma\} + 1}{1 - \gamma},$$
verifies Conditions C1 and C2, and states at line 270:
> *"Finally, by Lemma 3.1 and the double expectation theorem,
> it is easy to see that condition C3 is satisfied under independence."*

#### Note
Condition C3 (Assumption 3.1, `IsPositiveDependentError`) requires that for every
coordinatewise non-decreasing function $\psi(P)$, the conditional expectation
$$E\!\left[\psi(P) \;\middle|\; P_i \le \frac{\beta}{\widehat{m}_0^{(-i)}}\right]$$
is non-decreasing in $\beta > 0$ over $\{\beta > 0 : \Pr(L_i(\beta) > 0) > 0\}$. Conditional on
$P^{(-i)} = p^{(-i)}$, the slice expectation $E[\psi(P_i, p^{(-i)}) \mid P_i \le \beta / \widehat{m}_0^{(-i)}(p^{(-i)})]$
is indeed non-decreasing in $\beta$ by Lemma 3.1. However, in the unconditional conditional
expectation, the posterior weights
$$w_k(\beta) \propto \Pr\!\left(\widehat{m}_0^{(-i)} = \frac{k + 1}{1 - \gamma}\right)
\cdot \Pr\!\left(P_i \le \frac{\beta (1 - \gamma)}{k + 1}\right)$$
depend on $\beta$ and need not shift monotonically toward larger values of $k$ as $\beta$
increases:

1. **Super-uniform independent product measure within $(0, 1)$
   (`Papers.arxiv_1812_00258.example32_c3_counterexample`)**:
   Take $m = 2$, $\gamma = 1/2$, both $H_1, H_2$ true nulls, $P_2 \sim \mathrm{Unif}[0, 1]$, and
   independent $P_1 = 0.1 \delta_{0.1} + 0.2 \delta_{0.3} + 0.7 \delta_1$ (satisfying marginal
   super-uniformity $\Pr(P_1 \le u) \le u$ for all $u \in (0, 1)$). Here
   $\widehat{m}_0^{(-1)} = 2$ when $P_2 \le 1/2$ and $\widehat{m}_0^{(-1)} = 4$ when $P_2 > 1/2$.
   For the coordinatewise non-decreasing function $\psi(p_1, p_2) = I\{p_2 > 1/2\}$, moving from
   $\beta_1 = 2/5$ to $\beta_2 = 4/5$ drops the conditional expectation from
   $$E\!\left[\psi(P) \;\middle|\; P_1 \le \frac{2/5}{\widehat{m}_0^{(-1)}}\right] = \frac{1}{2}
   \quad\text{to}\quad
   E\!\left[\psi(P) \;\middle|\; P_1 \le \frac{4/5}{\widehat{m}_0^{(-1)}}\right] = \frac{1}{4}.$$
2. **Exact i.i.d. $\mathrm{Unif}[0, 1]$ $p$-values
   (`Papers.arxiv_1812_00258.example32_c3_uniform_counterexample`)**:
   On `Statistics.bhUniformWitnessMeasure` ($P_1, P_2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}[0, 1]$,
   $\gamma = 1/2$), for $\psi(p_1, p_2) = I\{p_1 > 99/100\}$, moving from $\beta_1 = 2$ to
   $\beta_2 = 101/50$ drops the conditional expectation from $1/150$ to $2/301 < 1/150$ because
   the $P_2 \le 1/2$ branch saturates at $\min(\beta / 2, 1) = 1$ while the $P_2 > 1/2$ branch
   continues growing with $\psi = 0$.

#### Resolution in formalization
Although the intermediate Condition C3 claim fails, the main conclusion of Example 3.2 — strong
FDR control at level $\alpha$ for Storey's adaptive BH procedure (`adaptiveBHRejectionSet`) and
its GELS formulation (`gelsRejectionSet (adaptiveBonferroniRejectionSet γ)`) under mutual
independence and marginal super-uniformity — holds unconditionally without extra hypotheses. In
`GELSApplications.lean`, we prove Conditions C1 and C2 (`adaptiveBonferroni_c1`,
`adaptiveBonferroni_c2`), the GELS-to-adaptive-BH equivalence
(`gelsRejectionSet_adaptiveBonferroni_eq_adaptiveBH`), and unconditional FDR control
(`adaptiveBH_fdr_le`, `gels_adaptiveBonferroni_fdr_le`) directly by conditioning on $P^{(-i)}$,
evaluating the conditional step-up cutoffs, and applying the binomial inverse-moment bound
(`integral_inv_storeyLeaveOneOutNullCount_le` in `BaseProcedures.lean`, following Storey, Taylor,
and Siegmund 2004 / Benjamini, Krieger, and Yekutieli 2006 / Sarkar 2008).

---

### 2. Example 3.4 & Section 9.3 (`Lynch_Guo_Romano_2017_rev1.tex` L290–303 & L655–676): Subset-Multiplicity Factor in $k$-FDR

#### Compiled source statement
In Example 3.4 (`arXiv:1812.00258v1`, lines 291–301) and its proof in Section 9.3 (lines
656–675), for a positive integer $k$ and $L = V I\{V \ge k\}$, $W(R) = 1 / \max(R, k)$, the
preprint sets
$$t = \left[\frac{(k - 1)!\,\alpha}{\binom{m}{k}}\right]^{1/k},
\qquad
L_{\mathcal{J}} = \frac{I\{\max_{j \in \mathcal{J}} P_j \le t\}}{(k - 1)!}
\quad (\mathcal{J} \in \mathcal{C}_k^0),$$
claims in Eq. (7) that $\sum_{\mathcal{J} \in \mathcal{C}_k^0} L_{\mathcal{J}} \ge L$,
and derives in Eq. (8) the step-up critical constants
$\alpha_i = \left[(k - 1)!\,\max(k, i)\,\alpha / \binom{m}{k}\right]^{1/k}$.

#### Note
In Section 9.3 (lines 661–662), passing from ordered pairs $(\mathcal{J}, i)$ with
$\mathcal{J} \in \mathcal{C}_1^0$ and $i \in I_0 \setminus \mathcal{J}$ to unordered 2-element
subsets $\mathcal{J}' \in \mathcal{C}_2^0$ double-counts every 2-element subset (and at step $r$,
each $r$-element subset is counted $r$ times). Omitting the $1/r$ multiplicity factors across
$r = 2, \dots, k$ inflates the right-hand side by $k!$:

1. **Failure of Eq. (7) (`Papers.arxiv_1812_00258.example34_eq7_counterexample`)**:
   Whenever $V = k \ge 2$ true nulls have $P_j \le t$, there is a single $k$-subset
   $\mathcal{J} \subseteq I_0$ rejected, so the paper's sum equals
   $\sum_{\mathcal{J} \in \mathcal{C}_k^0} L_{\mathcal{J}} = \frac{1}{(k - 1)!} \le 1 < k = V I\{V \ge k\}$.
   Concretely, for $m = 2$, $k = 2$, $I_0 = \{1, 2\}$, and $P_1 = P_2 = 0 \le t$, the sum equals
   $1$ while $L = 2$.
2. **Failure of $k$-FDR control for Eq. (8) (`Papers.arxiv_1812_00258.example34_eq8_kfdr_counterexample`)**:
   On `Statistics.bhUniformWitnessMeasure` ($m = 2$, $k = 2$, both hypotheses true nulls i.i.d.
   $\mathrm{Unif}[0, 1]$), the unadjusted Eq. (8) critical constants equal
   $\alpha_1 = \alpha_2 = \sqrt{2\alpha}$, giving exact $2$-FDR equal to $2\alpha > \alpha$ for
   every $\alpha \in (0, 1/2)$.

#### Resolution in formalization
Accounting for the $1/r$ unordered-subset multiplicity at each step $r = 2, \dots, k$ replaces
$1 / (k - 1)!$ with $k$: since $k \binom{V}{k} = V \binom{V - 1}{k - 1} \ge V$ for every
$V \ge k \ge 1$ (with equality at $V = k$), the sharp repaired decomposition in
`GeneralizedFDR.lean` sets
$$L_{\mathcal{J}}(\beta) = k \, I\{\max_{j \in \mathcal{J}} P_j \le t(\beta)\},
\qquad
t(\beta) = \left[\frac{\max(\beta, 0)}{k \binom{m}{k}}\right]^{1/k},
\qquad
\alpha_r = \left[\frac{\max(r, k)\,\alpha}{k \binom{m}{k}}\right]^{1/k},$$
which coincides with Example 3.4 at $k = 1$ and satisfies Conditions C1–C3 (`repaired_kfdr_c1`,
`repaired_kfdr_c2`, `kFdr_gelsDecomposition`), step-up equivalence
(`gelsRejectionSet_kFdrSingleStep_eq_stepUpSet`), and $k$-FDR control at level $\alpha$ under
mutual independence (`kFdr_le`).

---

### 3. Remark 3.6 (`Lynch_Guo_Romano_2017_rev1.tex` L305–331): Range of $\alpha$ in the Condition C2 Necessity Discussion

#### Compiled source statement
In Remark 3.6 (`arXiv:1812.00258v1`, lines 308–330; two true nulls $P_1, P_2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(0, 1)$,
rejecting $H_1$ if $P_1 \le \alpha / (1 + \alpha)$ and $H_2$ if $P_1 \le \alpha / (1 + \alpha)$
and $P_2 \le \alpha$), after computing $\mathrm{FDR} = \frac{\alpha(4\alpha + 1)}{(1 + 2\alpha)(1 + \alpha)} > \alpha$
for $0 < \alpha < 1/2$, line 330 states:
> *"The above base procedure controls $E(L_1)$ at $\alpha/(1+\alpha)$ and $E(L_2)$ at
> $\alpha^2/(1+\alpha)$. However, $c_1 = c_2 = 1$ are the only constants such that
> $E(L_1(\alpha)) \le c_1 \alpha$ and $E(L_2(\alpha)) \le c_2 \alpha$ for every $\alpha > 0$.
> Thus, the procedure does not satisfy condition C2."*

#### Note
Because $P_2 \sim \mathrm{Unif}(0, 1)$, $\Pr(P_2 \le \alpha) = \min(\alpha, 1)$ rather than
$\alpha$ when $\alpha > 1$ (note that Condition C2 quantifies over all $\beta > 0$, because GELS
evaluates the base procedure at $\beta = R \alpha$, which can exceed $1$). Consequently, for all
$\alpha > 0$,
$$E[L_2(\alpha)] = \frac{\alpha}{1 + \alpha}\min(\alpha, 1) \le \frac{1}{2}\alpha$$
(attained at $\alpha = 1$; e.g. at $\alpha = 2$, $E[L_2(2)] = 2/3 \ne 4/3 = 2^2 / (1 + 2)$), so
$(c_1, c_2) = (1, 1/2)$ also satisfies $E[L_i(\alpha)] \le c_i \alpha$ for all $\alpha > 0$, and
$c_1 = c_2 = 1$ are not the unique valid constants (`Papers.arxiv_1812_00258.remLoseFdr_c2_erratum`).

#### Resolution in formalization
The main mathematical point of Remark 3.6 — that the sequential base procedure controls PFER,
satisfies Conditions C1 and C3, yet violates Condition C2 and loses FDR control for
$0 < \alpha < 1/2$ — remains completely valid: in `GELSCounterexamples.lean`, we prove
`remLoseFdrBase_pfer_le`, `remLoseFdr_c1_c3`, `remLoseFdr_fdr_eq`, the sharp lower bounds
$c_1 \ge 1$ (from $\alpha \to 0^+$) and $c_2 \ge 1/2$ (at $\alpha = 1$) implying
$c_1 + c_2 \ge 3/2 > 1$ (`remLoseFdr_c2_erratum`), and the impossibility of any
`GELSDecomposition` (`remLoseFdr_no_gelsDecomposition`).

---

### 4. Theorem 3.1 (`Lynch_Guo_Romano_2017_rev1.tex` L221–246 & Section 9.2): Explicit Regularity Hypotheses in `gels_error_control`

#### Compiled source statement
Theorem 3.1 states that if a GELS procedure is constructed from a base procedure satisfying
Conditions C1–C3 and a non-increasing weight function $W(r)$, then $E[W(R) L(\alpha / W(R))] \le \alpha$.

#### Note
The Section 9.2 telescoping proof applies Assumption 3.1 (Condition C3) to the indicator
$\psi_r(P) = I\{R(P) < r\}$, which requires $R(P)$ to be coordinatewise non-increasing in the
$p$-value vector $P$ so that $\psi_r(P)$ is coordinatewise non-decreasing. It also divides by
$W(r)$ in $\alpha / W(r)$ (requiring $0 < W(r)$ on $\{0, \dots, m\}$) and takes nested
conditional expectations along increasing thresholds $\alpha / W(r)$ (requiring the binary
component error events $E_i(\beta)$ in `GELSDecomposition` to be monotone in $\beta > 0$).
While Section 3 assumes monotonicity of the base procedure in $\alpha$, coordinatewise
$p$-value antitonicity is left implicit; without it, Theorem 3.1 fails even on a two-hypothesis
independent $\mathrm{Unif}[0, 1]$ example where the base procedure is monotone in $\alpha$ and
satisfies Conditions C1–C3 (yielding $\mathrm{FDR} = 3/8 > 1/4 = \alpha$).

#### Resolution in formalization
In `GELSControl.lean`, `gels_error_control`, `gels_penalized_fdr_le`, and `gels_fdr_le` state
explicitly the hypotheses `hR_anti` / `hS_anti` (coordinatewise $p$-value antitonicity of the
base rejection count), `hW_pos` (`0 < W r` on `{0, ..., m}`), and `GELSDecomposition.hE_mono`
(monotonicity of `E i β` in `β > 0`), alongside standard measurability and integrability
hypotheses. Every concrete multiple-testing base procedure in the paper (Bonferroni, weighted
Bonferroni, oracle Bonferroni, repaired $k$-FDR single-step, and the DAG testing procedure of
Theorems 4.1 and 5.1) satisfies these hypotheses unconditionally, so all downstream applications
require no extra assumptions.

## Source & Attribution

- **Title**: *A New Approach for Large Scale Multiple Testing with Application to FDR Control for Graphically Structured Hypotheses*
- **Author(s)**: Wenge Guo, Gavin Lynch, Joseph P. Romano
- **Copyright**: Copyright © 2018 Wenge Guo, Gavin Lynch, Joseph P. Romano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.00258 (`arXiv:1812.00258v1`); arXiv stat.ME (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, examples,
and remarks in Sections 2–5 and Section 9 of `arXiv:1812.00258v1` (including the nine-hypothesis
directed acyclic graph benchmark of Figure 1) are formalized inside `namespace Papers.arxiv_1812_00258`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external `megatheorem` axioms and zero open-conjecture hypotheses:

- **Canonical carriers**: multiple-testing error rates and step-up / Benjamini–Hochberg procedures
  are stated directly on `PaperLib.Statistics.MultipleTesting` (`Statistics.trueNulls`,
  `Statistics.falseNulls`, `Statistics.falseDiscoveries`, `Statistics.fdp`, `Statistics.fdr`,
  `Statistics.stepUpCount`, `Statistics.stepUpSet`, `Statistics.bhRejectionSet`,
  `Statistics.bhUniformWitnessMeasure`), directed acyclic graphs on
  `PaperLib.Combinatorics.Digraph` (`Digraph`, `Digraph.IsAcyclic`, `Digraph.IsSource`,
  `Digraph.IsSink`), and probability / independence on `Mathlib.Probability.Independence.Basic`
  (`ProbabilityTheory.iIndepFun`).
- **Empirical sections**: Sections 6 and 7 report Monte Carlo simulation plots and leukemia
  microarray summary tables with no mathematical theorems or proofs, and are outside formalization
  scope.
- **Formalization notes & statement discrepancies**: Four notes covering `arXiv:1812.00258v1`
  (Example 3.2 Condition C3 for leave-one-out adaptive Bonferroni, the unordered-subset
  multiplicity factor in Example 3.4 / Section 9.3 $k$-FDR, the $\alpha > 1$ constant discussion
  in Remark 3.6, and the explicit $p$-value antitonicity / weight positivity / error-event
  monotonicity hypotheses in Theorem 3.1) are documented with Lean counterexamples and amended
  theorems in `## Formalization Notes`.

## Module Overview

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `PositiveDependence.lean` | §§2–3, §9.1 | `IsSuperUniformOn`, `isPRDS` (Assumption 2.1), `IsPositiveDependentError` (Assumption 3.1), `isPRDS_iff_forall_isPositiveDependentError`, `isPositiveDependentError_iInter_of_iIndepFun` (Lemma 3.1), `isPRDS_of_iIndepFun` |
| `BaseProcedures.lean` | §2 | `pfer`, `fwer`, `fwer_le_pfer`, `bonferroniRejectionSet`, `weightedBonferroniRejectionSet`, `oracleBonferroniRejectionSet`, `bonferroni_pfer_le`, `weightedBonferroni_pfer_le`, `oracleBonferroni_pfer_le` (Example 2.1), `storeyNullCount`, `storeyLeaveOneOutNullCount`, `integral_inv_storeyLeaveOneOutNullCount_le`, `adaptiveBonferroni_pfer_le` (Example 2.2) |
| `GELS.lean` | §3 | `gelsCount`, `gelsRejectionSet` (Definition 3.1), `gelsCount_self_consistent`, `card_gelsRejectionSet_eq_gelsCount` (Remark 3.1), `gelsRejectionSet_singleStep_eq_stepUpSet` (Remark 3.2), `gelsRejectionSet_bonferroni_eq_bh` (Example 3.1), `gelsIter`, `gelsIter_converges` (Remark 3.3) |
| `GELSControl.lean` | §3, §9.2 | `GELSDecomposition` (Conditions C1–C3), `gelsBase_error_control` (Remark 3.5), `gels_error_control` (Theorem 3.1), `gels_penalized_fdr_le` (Remark 3.7), `gels_fdr_le`, `bh_fdr_le_of_isPRDS` |
| `GELSApplications.lean` | §3 (Ex. 3.2–3.3) | `adaptiveBHRejectionSet`, `gelsRejectionSet_adaptiveBonferroni_eq_adaptiveBH`, `adaptiveBH_fdr_le`, `gels_adaptiveBonferroni_fdr_le`, `weightedBHRejectionSet`, `weightedBH_fdr_le_of_isPRDS`, `oracleBHRejectionSet`, `oracleBH_fdr_le_of_isPRDS` |
| `GeneralizedFDR.lean` | §3 (Ex. 3.4), §9.3 | `kFdr`, `kFdrBaseThreshold`, `kFdrStepUpThreshold`, `kFdrStepUpRejectionSet`, `gelsRejectionSet_kFdrSingleStep_eq_stepUpSet`, `repaired_kfdr_c1`, `repaired_kfdr_c2`, `kFdr_gelsDecomposition`, `kFdr_le` |
| `GELSCounterexamples.lean` | §3 (Rem. 3.6, Ex. 3.2, Ex. 3.4) | `remLoseFdrBase`, `remLoseFdr_c1_c3`, `remLoseFdr_fdr_eq`, `remLoseFdr_c2_erratum`, `remLoseFdr_no_gelsDecomposition`, `example32_c3_counterexample`, `example32_c3_uniform_counterexample`, `example34_eq7_counterexample`, `example34_eq8_kfdr_counterexample` |
| `DAGFlow.lean` | §4, §9.4, Fig. 1 | `dagParents`, `dagAncestors`, `dagDescendants`, `dagLeaves`, `dagLayer`, `dagFlowWeight` (Eq. (9)), `dagNodeWeight` (Eq. (10)), `sum_roots_dagFlowWeight_eq_one`, `dagFlowWeight_eq_sum_children` (Lemma 4.1), `dagNodeWeight_of_card_parents_le_one` (Remark 4.1), `fig1Digraph`, `fig1_node_weights` |
| `DAGTesting.lean` | §§4–5, §§9.5–9.7 | `dagRejectionSet`, `dagTestingRound_eq_dagRejectionSet` (Definition 4.1), `dagThreshold`, `dagTesting_pfer_le` (Theorem 4.1), `dagTesting_pfer_le_self_tuned` (Corollary 4.1), `dagGELS_error_control`, `dagGELS_fdr_le` (Theorem 5.1), `fixedSequenceDigraph` (Remark 4.3), `dagGELS_bot_eq_bh`, `dagBH_fdr_le_of_isPRDS` (Proposition 5.1), `fig1_nonvacuity_witness` |
