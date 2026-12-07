# Delta-Decision Procedures for Exists-Forall Problems over the Reals (`arXiv:1807.08137`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of $\delta$-complete decision procedures for
$\exists\forall$-formulas in $\mathcal{L}_{\mathbb{R}_{\mathcal{F}}}$ from Soonho Kong,
Armando Solar-Lezama, and Sicun Gao (`arXiv:1807.08137`), verified completely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Delta-Decision Procedures for Exists-Forall Problems over the Reals*
- **Author(s)**: Soonho Kong, Armando Solar-Lezama, Sicun Gao
- **Copyright**: Copyright © 2018 Soonho Kong, Armando Solar-Lezama, Sicun Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.08137 (`arXiv:1807.08137v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formal definitions, propositions, examples, algorithms, lemmas, and theorems in Sections 2–4
(plus the global optimization $\exists\forall$-encoding in Section 5.1) of `arXiv:1807.08137`
are formalized inside `namespace Papers.arxiv_1807_08137` on top of Mathlib's
`FirstOrder.Language` (`Mathlib.ModelTheory.Semantics`) and `Interval (Fin n → ℝ)`
(`Mathlib.Order.Interval.Basic`). The experimental runtime benchmarks and empirical Lyapunov
case studies in Section 5 (`main.tex:569-849`) are computational evaluations rather than proved
mathematical theorems and are not formalized beyond the exact optimization encoding
(`main.tex:666-670`).

The paper invokes Theorem 4.2 of Gao–Avigad–Clarke (CADE 2012) for the $\delta$-completeness
of branch-and-prune; this formalization proves that theorem directly from first principles
under standard Lean axioms, together with unconditional termination of the stack-based
branch-and-prune loop. Several statement clarifications regarding Lemma 1 and the stopping
thresholds of Algorithms 1 and 2 are documented with compiling counterexamples and sharp
repairs under **Formalization Notes** below.

## Module Layout

- [Papers/arxiv_1807_08137.lean](Papers/arxiv_1807_08137/): top-level re-export umbrella.
- [Language.lean](Papers/arxiv_1807_08137/Language.lean): $\mathcal{L}_{\mathbb{R}_{\mathcal{F}}}$ syntax and
  continuous real semantics (`def:lrf_language`), arithmetic negation/equality remark,
  $\text{CNF}^\forall$ normal form (`def:cnf_forall_formula`), $\delta$-weakening and
  $\delta$-strengthening (`def:delta_weakening`), Proposition (`main.tex:229-231`),
  Example (`example:delta-weakening`), global optimization encoding (`main.tex:666-670`),
  and $\delta$-completeness (`def:delta-completeness`).
- [Box.lean](Papers/arxiv_1807_08137/Box.lean): closed boxes `Interval (Fin n → ℝ)`, exact box intersections,
  Cartesian products and projections, $\ell_\infty$ box width `boxNorm` (proved equal to
  `Metric.diam`), compactness, coordinate bisection `branchBox`, and the exact stack
  termination measure `stackMeasure`.
- [BranchAndPrune.lean](Papers/arxiv_1807_08137/BranchAndPrune.lean): Definition 5 (`welldefined`), fixed-$\delta$
  well-definedness `IsDeltaWellDefinedPruningOp`, uniform base pruner families and
  $(x, y)$-slice bridge `isUniformBasePruningOp_of_xy`, Algorithm 1 (`algo:icp`), a
  self-contained proof of Theorem 4.2 of Gao–Avigad–Clarke (2012), and the constructive
  Lipschitz interval-midpoint pruner `lipschitzPrune`.
- [ForallPruning.lean](Papers/arxiv_1807_08137/ForallPruning.lean): double-sided error control (Section 3.2),
  Algorithm 2 (`algo:generic`), Lemma 1 (`lem:welldefined-forall-pruning`) in both fixed-$\delta$
  and adaptive scale-free forms, and Theorem 1 ($\delta$-completeness for $\text{CNF}^\forall$
  formulas in $\mathcal{L}_{\mathbb{R}_{\mathcal{F}}}$), including an end-to-end
  self-contained Lipschitz instantiation.
- [CounterexamplesAndWitnesses.lean](Papers/arxiv_1807_08137/CounterexamplesAndWitnesses.lean): compiling
  counterexamples for the formalization notes below and non-degenerate joint-hypothesis
  witnesses on a nonlinear trigonometric $\text{CNF}^\forall$ formula in $\mathbb{R}^2 \times \mathbb{R}^2$.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1807_08137` | Status |
| :--- | :--- | :--- |
| Definition 1 (`def:lrf_language`, `main.tex:191-197`) | `ContinuousRealStructure`, `LRFFormula`, `LRFFormula.Realize`, `continuous_term_realize` | Formalized |
| Remark (`main.tex:198-200`) | `not_gt_zero_iff_neg_ge_zero`, `eq_zero_iff_ge_zero_and_neg_ge_zero`, `realize_neg_geZero_iff_not_gtZero`, `realize_eqZero_iff_and_geZero` | Formalized |
| Definition 2 (`def:cnf_forall_formula`, `main.tex:204-212`) | `CompOp`, `AtomicConstraint`, `ForallClause`, `CNFForall`, `CNFForall.IsGroundSMT`, `CNFForall.forall_conj_iff_cnfForall`, `CNFForall.toLRFFormula`, `CNFForall.realize_toLRFFormula` | Formalized |
| Definition 3 (`def:delta_weakening`, `main.tex:214-227`) | `AtomicConstraint.HoldsWeakening`, `AtomicConstraint.HoldsStrengthening`, `ForallClause.HoldsWeakening`, `CNFForall.HoldsWeakening`, `CNFForall.HoldsStrengthening` (and bounded `*On` forms) | Formalized |
| Proposition (`main.tex:229-231`) | `cnfForall_imp_weakening`, `cnfForall_isSat_imp_deltaSat`, `not_weakening_imp_cnfForall` (plus strengthening duals) | Formalized |
| Example (`example:delta-weakening`, `main.tex:233-243`) | `example_eq_zero_iff_cnfForall`, `example_delta_weakening_iff_abs_le`, `example_delta_weakening_on_iff_abs_le` | Formalized |
| Definition 4 (`def:delta-completeness`, `main.tex:245-252`) | `DecisionResult`, `IsDeltaCompleteFor`, `IsDeltaCompleteCNFForall`, `isDeltaCompleteFor_overlap` | Formalized |
| Algorithm 1 (`algo:icp`, `main.tex:262-282`) | `branchAndPruneWitnessLoop`, `branchAndPruneWitness`, `branchAndPrune`, `branchAndPrune_deltaComplete`, `branchAndPrune_deltaComplete_of_wellDefined` | Formalized (see Formalization Notes §2) |
| Algorithm 2 (`algo:generic`, `main.tex:323-347`) | `forallPruneStep`, `forallPruneLoop` | Formalized (see Formalization Notes §4) |
| Section 3.2 Double-Sided Error Control (`main.tex:361-440`) | `IsDeltaCompleteCESolver`, `double_sided_sat_case`, `double_sided_unsat_case`, `isDeltaCompleteCESolver_of_groundPrune` | Formalized |
| Definition 5 (`welldefined`, `main.tex:532-539`) | `IsWellDefinedPruningOp`, `IsDeltaWellDefinedPruningOp`, `IsUniformBasePruningOp`, `isUniformBasePruningOp_of_xy` | Formalized |
| Lemma 1 (`lem:welldefined-forall-pruning`, `main.tex:541-555`) | `forallPruneLoop_le`, `forallPruneLoop_sound`, `forallPruneStep_small_dichotomy`, `forallPruneStep_fixedPoint_faithful`, `forallPruneLoop_isDeltaWellDefined`, `adaptiveForallPrune_scaleFree` | Sharply repaired (see Formalization Notes §1 & §3) |
| Theorem 1 ($\delta$-Completeness, `main.tex:557-561`) | `existsForallSolve`, `theorem_delta_completeness`, `theorem_delta_completeness_of_xyBasePruners`, `theorem_delta_completeness_lipschitz_endToEnd` | Formalized (see Formalization Notes §1 & §2) |
| Optimization encoding (`main.tex:666-670`) | `isGlobalMinimizer_iff_existsForall` | Formalized |

## Formalization Notes

During formal verification of `arXiv:1807.08137`, four minor statement and proof discrepancies
in the compiled LaTeX source (`main.tex`) were identified,
witnessed by compiling counterexamples under standard Lean axioms, and sharply repaired so that
the main $\delta$-completeness theorem holds in full:

1. **Scale-free Definition 5(3) vs. fixed-parameter Algorithm 2 in Lemma 1 (`lem:welldefined-forall-pruning`, `main.tex:532-555`):**
   Definition 5(3) (`main.tex:537`) requires a scale-free constant $c \in \mathbb{Q}^+$ such that
   for *every* $\varepsilon_{\mathrm{box}} \in \mathbb{Q}^+$, whenever $B' = \mathrm{Prune}(B, \phi) \neq \emptyset$
   and $\|B'\| < \varepsilon_{\mathrm{box}}$, every $a \in B'$ satisfies $\phi^{-c\varepsilon_{\mathrm{box}}}(a)$.
   However, Algorithm 2 (`main.tex:327-345`) fixes parameters $0 < \delta' < \varepsilon < \delta$
   in advance. When $f(x, y) = -(\varepsilon - \delta')/2$ is constant, the exact base pruning
   operator returning $\emptyset$ is well-defined, while the $\delta'$-weakened counterexample query
   $f(x, y) \le -(\varepsilon - \delta')$ is unsatisfiable on every box, so Algorithm 2 returns
   $B_x$ unchanged. Choosing $\varepsilon_{\mathrm{box}} = (\varepsilon - \delta') / (4 c)$ and a
   positive-width box $B_x = [0, \varepsilon_{\mathrm{box}}/2]$ violates Definition 5(3) for every
   $c \in \mathbb{Q}^+$. This is formalized in
   `Papers.arxiv_1807_08137.counterexample_lemma1_scale_free`.
   - **Sharp repairs:**
     - *Fixed-$\delta$ well-definedness (`forallPruneLoop_isDeltaWellDefined`):* Using uniform
       continuity of the continuous (`ContinuousRealStructure`) base functions on compact
       $B_{x,0} \times B_y$ together with the uniform base-pruner constants, there exists a
       positive threshold $\eta \in \mathbb{Q}^+$ such that on every subbox $B_x \subseteq B_{x,0}$
       with $\|B_x\| < \eta$, any $\delta'$-sat counterexample forces every pruned box $B_i$ to be
       empty (so Algorithm 2 returns $\emptyset$ in one step), while `unsat` yields $c^{-\varepsilon}$
       and hence $c^{-\delta}$ on all of $B_x$. This suffices directly for Theorem 1
       (`theorem_delta_completeness`).
     - *Adaptive-parameter scale-free well-definedness (`adaptiveForallPrune_scaleFree`):* For
       $L$-Lipschitz constraints with uniform base-pruner constant $C$, scaling $\varepsilon(B_x)$
       and $\delta'(B_x)$ proportionally to $\|B_x\|$ (with factor $c_0 > 2(L + C)$) recovers
       literal scale-free Definition 5(3) with constant $2 c_0$ on all positive-width boxes.

2. **Branching width threshold in Algorithm 1 (`main.tex:271, 298, 392`):**
   While the prose at `main.tex:298` and `main.tex:392` refers to stopping once $\|B'\| \le \delta$,
   stopping at the literal threshold $\eta = \delta$ without accounting for the faithfulness
   modulus can return $\delta$-sat on an unsatisfiable $\delta$-weakening. On the smooth cubic
   polynomial $f(x, y) = (1 - y) \cdot 10 x (x - 1) - 2 y$ over $[0, 1] \times [0, 1]$ with the
   paper's own parameter ratio $\delta = 1$, $\varepsilon = 0.99$, $\delta' = 0.98$, *every*
   reductive, sound base pruning operator (including the exact box-hull pruner) preserves $[0, 1]$
   on the genuine counterexample $b = 0$ (since $f(0, 0) = f(1, 0) = 0$), so stopping at
   $\|B'\| \le \delta = 1$ returns $\delta$-sat even though $f(x, 1) = -2 < -\delta$ everywhere.
   This is formalized in
   `Papers.arxiv_1807_08137.counterexample_algo1_literal_delta_threshold`.
   In line with Theorem 4.2 of Gao–Avigad–Clarke (2012) cited at `main.tex:560`, Algorithm 1
   branches until $\|B'\| \le \eta$ for a positive rational threshold $\eta$ strictly below the
   faithfulness threshold (`branchAndPrune_deltaComplete`, `theorem_delta_completeness`).

3. **Constant aggregation sign in the proof of Lemma 1 (`main.tex:554`):**
   Line 554 of `main.tex` writes $c = \min_i c_i$ (and $< -c\varepsilon$ in the displayed
   disjunction) when combining faithfulness constants across literals $i = 0, \dots, k$.
   Bounding $-c_i \varepsilon \ge -c \varepsilon$ for all $i$ requires $c = \max_i c_i$, not
   $\min_i c_i$. A concrete witness is given in
   `Papers.arxiv_1807_08137.counterexample_proof_min_constant`, and the formalization uses
   `max` in `exists_common_base_constant`.

4. **Loop termination condition in Algorithm 2 (`main.tex:343`):**
   Line 343 of `main.tex` prints `\Until{$B_{x} \neq B_x^{\mathrm{prev}}$}`, inverting the
   fixed-point exit condition described in the surrounding text (`main.tex:385-387`), which stops
   once $B_x = B_x^{\mathrm{prev}}$. In addition, over arbitrary real intervals an unbounded
   reductive sequence can shrink strictly without terminating in finitely many steps.
   `forallPruneLoop` implements the corrected fixed-point exit check `B_next = B_x` with any
   positive iteration bound `k + 1 ≥ 1`; by `forallPruneStep_small_dichotomy`, on all small boxes
   $\|B_x\| < \eta$ a single iteration already reaches an exact fixed point (either $B_x$ itself
   or $\emptyset$).
