# Weak Partial $b$-Metric Space and Nadler's Theorem (`arXiv:1811.07313v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *"Weak partial $b$-metric space and Nadler's theorem"* by
Tanzeela Kanwal and Azhar Hussain (`arXiv:1811.07313v1`).

## Source & Attribution

- **Title**: Weak partial $b$-metric space and Nadler's theorem
- **Authors**: Tanzeela Kanwal, Azhar Hussain
- **Copyright**: Copyright © 2018 Tanzeela Kanwal, Azhar Hussain (retained under the source paper
  license below)
- **Source**: <https://arxiv.org/abs/1811.07313> (formalized version: `arXiv:1811.07313v1`,
  submitted 2018-11-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary <https://creativecommons.org/licenses/by/4.0/> and full legal code
  <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as
  set forth in Section 5 of `CC BY 4.0` (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  (`Papers/arxiv_1811_07313/Defs.lean`, `Spaces.lean`, `Hyperspace.lean`, `NadlerTheorem.lean`,
  and `Examples.lean`) together with `README.md` constitute an AI-generated formalization adapted
  from `arXiv:1811.07313v1`, translating its definitions, propositions, examples, and fixed-point
  theorems into machine-checked Lean 4 code and recording statement discrepancies with
  counterexamples and repaired formulations. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Formalization Notes

The notes below record mathematical statement discrepancies and minor typographical slips
encountered while formalizing `arXiv:1811.07313v1` (*"Weak partial $b$-metric space and Nadler's
theorem"* by Tanzeela Kanwal and Azhar Hussain, `main.tex`), together with the corresponding Lean 4
counterexamples and amended theorems.

---

### 1. Example 2.1 — One-Sided vs. Two-Sided Separation on Closed Intervals

- **Source location**: Section 2, Example 2.1 (`main.tex`, lines 80–83, `arXiv:1811.07313v1`),
  referencing Definition 2.1 (`(WP1)`, line 73).
- **Note**: Definition 2.1 specifies one-sided diagonal separation
  `(WP1)` $q(x, x) = q(x, y) \iff x = y$, strengthening Matthews's and Heckmann's classical
  two-sided partial-metric separation $q(x, x) = q(x, y) = q(y, y) \iff x = y$. Example 2.1 states
  that on $X = \{[a, b] : a, b \in \mathbb{R}, a \le b\}$, $q([a, b], [c, d]) = \max[b, d] -
  \min[a, c]$ is a weak partial metric. Whenever $[c, d] \subsetneq [a, b]$ (for instance
  $I = [0, 3]$ and $J = [1, 2]$), one has $q(I, I) = 3 = \max(3, 2) - \min(0, 1) = q(I, J)$ while
  $I \ne J$, so `(WP1)` does not hold on all of $X$.
- **Counterexample & amended statements (`Spaces.lean`)**:
  - Counterexample: `Papers.arxiv_1811_07313.not_isWeakPartialMetric_intervalMaxMinDist` disproves
    `Papers.arxiv_1811_07313.IsWeakPartialMetric Papers.arxiv_1811_07313.intervalMaxMinDist` on
    `NonemptyInterval ℝ`.
  - Amended statements: `Papers.arxiv_1811_07313.isStrongPartialMetric_intervalMaxMinDist` and
    `Papers.arxiv_1811_07313.intervalMaxMinDist_triangle` prove that $q$ is a Matthews strong
    partial metric (satisfying nonnegativity, `(WP2)`, `(WP3)`, `(WP4)`, the strong partial-metric
    triangle inequality, and two-sided separation), and
    `Papers.arxiv_1811_07313.isWeakPartialMetric_intervalMaxMinDist_constLength` proves `(WP1)` on
    every subfamily of intervals of fixed length $L \ge 0$.

---

### 2. Example 3.1(ii) — Variable Name Typo in the Second Formula

- **Source location**: Section 3, Example 3.1(ii) (`main.tex`, lines 147–148, `arXiv:1811.07313v1`).
- **Note**: Example 3.1(ii) writes $\sigma(x, y) = \frac{1}{2}|x - y|^2 + \max\{a, b\}$ for
  $x, y \in \mathbb{R}^+$, where $\{a, b\}$ is a typographical slip for $\{x, y\}$.
- **Formalized statement (`Spaces.lean`)**: `Papers.arxiv_1811_07313.halfSqAddMaxDist` formalizes
  $\sigma(x, y) = \frac{1}{2}|x - y|^2 + \max\{x, y\}$ on $\{r : \mathbb{R} // 0 \le r\}$,
  proving `IsWeakPartialBMetric 2` (`isWeakPartialBMetric_two_halfSqAddMaxDist`), failure of
  `IsWeakPartialBMetric 1` (`not_isWeakPartialBMetric_one_halfSqAddMaxDist`), `IsBMetric 2` for
  its symmetrization (`isBMetric_two_symmDist_halfSqAddMaxDist`), and completeness
  (`isWeakPartialBComplete_halfSqAddMaxDist`).

---

### 3. Remark 3.1 and Eq. (1) — Symmetrization $\sigma^s$ and Double-Limit Identity

- **Source location**: Section 3, Remark 3.1 and Eq. (1) (`main.tex`, lines 156–163,
  `arXiv:1811.07313v1`).
- **Note**: Remark 3.1 states that for every weak partial $b$-metric $\sigma$ on $X$,
  $\sigma^s(x, y) = \sigma(x, y) - \frac{1}{2}[\sigma(x, x) + \sigma(y, y)]$ defines a $b$-metric
  on $X$, and Eq. (1) states that $\lim_{n\to\infty} \sigma^s(x_n, x) = 0$ if and only if
  $\lim_{n,m\to\infty} \sigma(x_n, x_m) = \lim_{n\to\infty} \sigma(x_n, x) = \sigma(x, x)$. Because
  `(WPB4)` ($\sigma(x, y) \le s[\sigma(x, z) + \sigma(z, y)]$) omits the $-\sigma(z, z)$ subtraction
  present in strong partial ($b$-)metrics, positive self-distances at intermediate points are not
  canceled in $\sigma^s(x, z) + \sigma^s(z, y)$: consequently $\sigma^s$ need not satisfy a
  $b$-metric triangle inequality for any constant $s' \ge 1$, and $\sigma^s(x_n, x) \to 0$ need not
  imply $\lim_{n,m\to\infty} \sigma(x_n, x_m) = \sigma(x, x)$ when $\sigma(x, x) > 0$.
- **Counterexample & amended statements (`Defs.lean`, `Spaces.lean`)**:
  - Counterexamples on a complete weak partial ($b$-)metric space:
    `Papers.arxiv_1811_07313.hubWeakPartialMetric` on $\mathbb{N}$ satisfies
    `IsWeakPartialMetric` (hence `IsWeakPartialBMetric s` for every $s \ge 1$) and
    `IsWeakPartialBComplete`, yet
    `Papers.arxiv_1811_07313.not_isBMetric_symmDist_hubWeakPartialMetric` proves
    `¬ IsBMetric s' (symmDist hubWeakPartialMetric)` for all $s' \in \mathbb{R}$, and
    `Papers.arxiv_1811_07313.convergesTo_symmDist_succ_hubWeakPartialMetric` together with
    `Papers.arxiv_1811_07313.not_tendsto_pair_succ_hubWeakPartialMetric` shows that $x_n = n + 1$
    converges to $0$ in $\sigma^s$ while $\sigma(n + 1, n + 2) = 2 \ne 1 = \sigma(0, 0)$.
  - Amended statements: `Papers.arxiv_1811_07313.IsWeakPartialBMetric.convergesTo_symmDist_iff`
    proves the exact general equivalence $\sigma^s(x_n, x) \to 0 \iff \sigma(x_n, x) \to
    \sigma(x, x) \wedge \sigma(x_n, x_n) \to \sigma(x, x)$;
    `Papers.arxiv_1811_07313.IsWeakPartialBMetric.tendsto_pair_of_convergesTo_symmDist_of_self_zero`
    proves that $\sigma(x_n, x_m) \to 0 = \sigma(x, x)$ holds whenever $\sigma(x, x) = 0$ (which
    suffices for the limit step on line 277 of Theorem 4.1);
    `Papers.arxiv_1811_07313.IsBMetric.isBMetric_symmDist_add_const` and
    `Papers.arxiv_1811_07313.isBMetric_two_symmDist_halfSqAddMaxDist` verify `IsBMetric` for
    Examples 3.1(i)–(ii); and
    `Papers.arxiv_1811_07313.IsStrongPartialMetric.isBMetric_one_symmDist` and
    `Papers.arxiv_1811_07313.IsStrongPartialMetric.convergesTo_symmDist_iff_pair` establish both
    claims of Remark 3.1 and Eq. (1) under the strong partial-metric inequality.

---

### 4. Remark 2.1 and Remark 3.2 — Topological Closure vs. Point-to-Set Distance

- **Source location**: Section 2, Remark 2.1 (`main.tex`, lines 90–93) and Section 3, Remark 3.2
  (`main.tex`, lines 175–178, `arXiv:1811.07313v1`).
- **Note**: Both remarks state that for any nonempty subset $U \subseteq X$,
  $u \in \overline{U} \iff \sigma(u, U) = \sigma(u, u)$. In the ball-neighborhood topology
  `Papers.arxiv_1811_07313.wpbTopology σ` generated by $B_\sigma(x, r) = \{y \in X: \sigma(x, y) <
  \sigma(x, x) + r\}$, the implication $\sigma(u, U) = \sigma(u, u) \implies u \in \overline{U}$
  holds for every nonempty $U$, and for every nonempty closed set $V$ one has $u \in V \iff
  u \in \overline{V} \iff \sigma(u, V) = \sigma(u, u)$ (which validates every application of
  Remark 3.2 in Proposition 3.1, Theorem 4.1, and Example 4.1). For a non-closed subset $U$,
  however, $\{u \in X: \sigma(u, U) = \sigma(u, u)\}$ need not be closed without $-\sigma(z, z)$
  in `(WPB4)`.
- **Counterexample & amended statements (`Defs.lean`, `Spaces.lean`)**:
  - Counterexample on a complete weak partial ($b$-)metric space:
    `Papers.arxiv_1811_07313.treeWeakPartialMetric` on `Option (ℕ × ℕ)` satisfies
    `IsWeakPartialMetric` and `IsWeakPartialBComplete`, and for
    `Papers.arxiv_1811_07313.treeLeafSet` (`nonempty_treeLeafSet`) one has
    `none ∈ closure treeLeafSet` (`mem_closure_wpbTopology_none_treeLeafSet`) while
    `ptSetDist treeWeakPartialMetric none treeLeafSet = 2 ≠ 1 = treeWeakPartialMetric none none`
    (`ptSetDist_none_treeLeafSet_ne_self`).
  - Amended statements:
    `Papers.arxiv_1811_07313.IsWeakPartialBMetric.mem_closure_wpbTopology_of_ptSetDist_eq_self`,
    `Papers.arxiv_1811_07313.IsWeakPartialBMetric.isWPBClosed_iff_ptSetDist_eq_self`,
    `Papers.arxiv_1811_07313.IsWPBClosed.mem_iff_ptSetDist_eq_self`, and
    `Papers.arxiv_1811_07313.IsStrongPartialMetric.mem_closure_wpbTopology_iff_ptSetDist_eq_self`.

---

### 5. Proposition 2.2 `(wh1)` and Proposition 3.2 `(whb1)` — Self-Distance Bound for $\mathcal{H}_{\sigma_b}^+$

- **Source location**: Section 2, Proposition 2.2 `(wh1)` (`main.tex`, line 112) and Section 3,
  Proposition 3.2 `(whb1)` (`main.tex`, lines 217 and 222, `arXiv:1811.07313v1`).
- **Note**: Propositions 2.2 `(wh1)` and 3.2 `(whb1)` state $\mathcal{H}_{\sigma_b}^+(U, U)
  \le \mathcal{H}_{\sigma_b}^+(U, V)$ for all $U, V \in CB^\sigma(X)$, arguing on line 222 that
  $\delta_\sigma(U, U) \le \delta_\sigma(U, V) \le \mathcal{H}_{\sigma_b}^+(U, V)$. Because
  $\mathcal{H}_{\sigma_b}^+(U, V) = \frac{1}{2}\{\delta_\sigma(U, V) + \delta_\sigma(V, U)\}$ is the
  arithmetic mean rather than $\max\{\delta_\sigma(U, V), \delta_\sigma(V, U)\}$, the second
  inequality does not hold when $\delta_\sigma(V, U) < \delta_\sigma(U, U)$. In particular, in
  Example 4.1 of the paper itself (lines 373 and 375), $U = T(\frac{1}{2}) = \{0, \frac{1}{2}\}$ and
  $V = T(0) = \{0\}$ satisfy $\mathcal{H}_{\sigma_b}^+(U, V) = \frac{3}{16} < \frac{1}{4} =
  \mathcal{H}_{\sigma_b}^+(U, U)$.
- **Counterexamples & amended statements (`Hyperspace.lean`, `Examples.lean`)**:
  - Counterexamples: `Papers.arxiv_1811_07313.hausdorffPlusDist_threePointMap_lt_self` (on
    Example 4.1's own closed bounded sets),
    `Papers.arxiv_1811_07313.exists_isWeakPartialMetric_hausdorffPlusDist_lt_self_real`, and
    `Papers.arxiv_1811_07313.exists_isWeakPartialBMetric_hausdorffPlusDist_lt_self_real`.
  - Amended statements:
    `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_self_add_self_div_two_le`
    proves the symmetric lower bound $\frac{1}{2}(\mathcal{H}_{\sigma_b}^+(U, U) +
    \mathcal{H}_{\sigma_b}^+(V, V)) \le \mathcal{H}_{\sigma_b}^+(U, V)$;
    `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_self_le_two_mul` proves the
    sharp unconditional bound $\mathcal{H}_{\sigma_b}^+(U, U) \le 2 \mathcal{H}_{\sigma_b}^+(U, V)$;
    and `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_self_le`,
    `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_const_self`, and
    `Papers.arxiv_1811_07313.IsBMetric.hausdorffPlusDist_self_le` prove `(whb1)` under ordered
    self-excess, constant self-distance, and $b$-metrics.

---

### 6. Definition 3.5 `(1')` and Proof of Theorem 4.1 — Uniform Contraction Constant and Unconditional Cauchy Estimate

- **Source location**: Section 3, Definition 3.5 `(1')` (`main.tex`, line 235) and Section 4,
  Theorem 4.1 (`main.tex`, lines 241–305, `arXiv:1811.07313v1`).
- **Note**:
  1. Definition 3.5 `(1')` places the existential quantifier inside the universal quantifiers
     ("for every $x, y \in X$, there exists $k \in (0, 1)$ such that $\mathcal{H}_{\sigma_b}^+(Tx
     \setminus \{x\}, Ty \setminus \{y\}) \le k \sigma(x, y)$"), whereas Definition 2.3 `(1^o)`
     (line 120), Theorem 2.1 (line 127), and the proof of Theorem 4.1 (lines 251–261) require a
     single uniform Lipschitz constant $k \in (0, 1)$. Under a pointwise constant $k(x, y) \in
     (0, 1)$, Theorem 4.1 does not hold even on a complete metric space ($s = 1$).
  2. In the proof of Theorem 4.1 (lines 263–271), $\sigma(u_n, u_{n+m})$ is bounded via the infinite
     series $\sum_{i=n}^\infty (s\sqrt{k})^i \sigma(u_0, u_1)$, which converges only when
     $s\sqrt{k} < 1$ (and line 295 omits the $b$-metric factor $s$ in $\sigma(u^*, T u^*) \le
     s[\sigma(u_{n+1}, u^*) + \delta_\sigma(T u_n, T u^*)]$). The theorem statement itself, however,
     requires no restriction $s\sqrt{k} < 1$.
- **Counterexample & amended statements (`Hyperspace.lean`, `NadlerTheorem.lean`, `Examples.lean`)**:
  - Counterexample to pointwise $k$: on $[2, \infty)$ equipped with $|x - y|$ ($s = 1$, complete),
    $T(x) = \{x + 1/x\}$ satisfies
    `Papers.arxiv_1811_07313.isPointwiseHausdorffPlusContraction_addInvSingletonMap` with
    $k(x, y) = 1 - 1/(xy) \in [\frac{3}{4}, 1)$ for $x \ne y$, yet has no fixed point
    (`Papers.arxiv_1811_07313.not_exists_fixedPt_addInvSingletonMap`).
  - Amended definition & unconditional main theorem:
    `Papers.arxiv_1811_07313.IsHausdorffPlusContraction` uses the intended uniform constant
    $\exists k \in (0, 1)$, and
    `Papers.arxiv_1811_07313.IsHausdorffPlusContractionWith.exists_fixedPt` and
    `Papers.arxiv_1811_07313.IsHausdorffPlusContraction.exists_fixedPt` prove Theorem 4.1 in full
    generality for all $s \ge 1$ and all $k \in (0, 1)$ using the multi-block geometric decay
    estimate `Papers.arxiv_1811_07313.IsWeakPartialBMetric.forall_eps_dist_lt_of_ratio_lt_one`
    (verified in the $s\sqrt{k} > 1$ regime by
    `Papers.arxiv_1811_07313.isHausdorffPlusContractionWith_threeQuartersSingletonMap` and
    `Papers.arxiv_1811_07313.isHausdorffPlusContractionWith_symmPairContractionMap`).

---

### 7. Example 4.1 — Intermediate Set-Difference and Arithmetic Slips

- **Source location**: Section 4, Example 4.1 (`main.tex`, lines 351, 357, and 377,
  `arXiv:1811.07313v1`).
- **Note**: Lines 351 and 357 contain minor typographical slips in intermediate set-difference
  expressions ($T(0) \setminus \{1\}$, $\{0, 1\} \setminus \{0\}$, and
  $\{0, \frac{1}{2}\} \setminus \{0\}$), while the resulting sets $\emptyset$ and $\{0\}$ and zero
  $\mathcal{H}_{\sigma_b}^+$-values are unaffected. In item (d) (line 377), for $u = 1$ and
  $v = 0$, the exact value is $\mathcal{H}_{\sigma_b}^+(T(1), T(0)) = \frac{1}{2}$ (rather than
  $\frac{3}{4}$ as written in $0 = \sigma(v, w) < \frac{3}{4} + \varepsilon \le
  \mathcal{H}_{\sigma_b}^+(T(0), T(1)) + \varepsilon$); condition `(2')` holds nonetheless since
  $0 < \frac{1}{2} + \varepsilon$.
- **Verified statements (`Examples.lean`)**:
  `Papers.arxiv_1811_07313.isHausdorffPlusContractionWith_threePointMap` verifies both `(1')` and
  `(2')` for all $k \in (0, 1)$, and
  `Papers.arxiv_1811_07313.hausdorffPlusDist_threePointMap_one_zero` proves
  $\mathcal{H}_{\sigma_b}^+(T(1), T(0)) = \frac{1}{2}$.

## Mathematical Scope

Every definition, proposition, example, counterexample, and fixed-point theorem in this package is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero custom axioms, and zero external megatheorems:

- **Weak partial metrics and weak partial $b$-metrics**:
  `Papers.arxiv_1811_07313.IsWeakPartialMetric` ($s = 1$) and
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric` ($s \ge 1$), sequential convergence
  (`Papers.arxiv_1811_07313.WeakPartialBConvergesTo`), the symmetrized separation function
  $\sigma^s$ (`Papers.arxiv_1811_07313.symmDist`), Cauchy sequences
  (`Papers.arxiv_1811_07313.IsWeakPartialBCauchy`), completeness
  (`Papers.arxiv_1811_07313.IsWeakPartialBComplete`), open balls and the ball-generated topology
  (`Papers.arxiv_1811_07313.wpbBall`, `Papers.arxiv_1811_07313.wpbTopology`,
  `Papers.arxiv_1811_07313.IsWPBClosed`), and the closed-bounded hyperspace $CB^\sigma(X)$
  (`Papers.arxiv_1811_07313.IsWPBClosedBoundedSet`, `Papers.arxiv_1811_07313.WPBClosedBoundeds`).
- **Excess functional and $\mathcal{H}_{\sigma_b}^+$-type Hausdorff distance**: guarded excess
  $\delta_\sigma(U, V)$ (`Papers.arxiv_1811_07313.excessDist`) and arithmetic-mean Hausdorff
  distance $\mathcal{H}_{\sigma_b}^+(U, V) = \frac{1}{2}(\delta_\sigma(U, V) +
  \delta_\sigma(V, U))$ (`Papers.arxiv_1811_07313.hausdorffPlusDist`), all four parts of
  Propositions 2.1 and 3.1, Propositions 2.2 and 3.2 on $CB^\sigma(X)$ (with sharp self-distance
  bounds), and multivalued $\mathcal{H}_{\sigma_b}^+$-contractions
  (`Papers.arxiv_1811_07313.IsHausdorffPlusContractionWith`,
  `Papers.arxiv_1811_07313.IsHausdorffPlusContraction`).
- **Main fixed-point theorem (Theorem 4.1)**: Nadler's fixed-point theorem on nonempty complete
  weak partial $b$-metric spaces
  (`Papers.arxiv_1811_07313.IsHausdorffPlusContractionWith.exists_fixedPt`,
  `Papers.arxiv_1811_07313.IsHausdorffPlusContraction.exists_fixedPt`), proved unconditionally for
  *all* $s \ge 1$ and *all* contraction constants $k \in (0, 1)$ via a multi-block geometric decay
  estimate (`Papers.arxiv_1811_07313.IsWeakPartialBMetric.forall_eps_dist_lt_of_ratio_lt_one`) that
  removes the $s\sqrt{k} < 1$ convergence restriction of the paper's series argument and avoids
  assuming a $b$-triangle inequality for $\sigma^s$. The Beg–Pathak theorem on complete weak
  partial metric spaces (Section 2, Theorem 2.1) follows as the $s = 1$ specialization.
- **Concrete examples and supercritical witnesses**: closed bounded intervals
  (`Papers.arxiv_1811_07313.intervalMaxMinDist`), the $s = 2$ spaces
  $\sigma(x, y) = |x - y|^2 + 1$ (`sqAddOneDist`) and
  $\sigma(x, y) = \frac{1}{2}|x - y|^2 + \max\{x, y\}$ (`halfSqAddMaxDist`) on $[0, \infty)$,
  Example 4.1 on $X = \{0, \frac{1}{2}, 1\}$ (`threePointDist`, `threePointMap`), and infinite
  non-metric ($s = 2 > 1$, $s\sqrt{k} > 1$) contractions on
  $([0, \infty), \mathrm{halfSqAddMaxDist})$ and $(\mathbb{R}, \mathrm{sqDist})$.

## Section-to-Module Mapping

| Source item (`arXiv:1811.07313v1`, `main.tex`) | Lean module(s) | Declarations (`Papers.arxiv_1811_07313.*`) |
|:--- |:--- |:--- |
| Definition 2.1 (`main.tex:69-79`) | `Defs.lean` | `IsWeakPartialMetric` |
| Example 2.1 (`main.tex:80-83`) | `Spaces.lean` | `intervalMaxMinDist`, `not_isWeakPartialMetric_intervalMaxMinDist`, `isStrongPartialMetric_intervalMaxMinDist`, `isWeakPartialMetric_intervalMaxMinDist_constLength` |
| Remark 2.1 (`main.tex:90-93`) | `Defs.lean`, `Spaces.lean` | `IsWeakPartialBMetric.mem_closure_wpbTopology_of_ptSetDist_eq_self`, `IsWPBClosed.mem_iff_ptSetDist_eq_self`, `IsStrongPartialMetric.mem_closure_wpbTopology_iff_ptSetDist_eq_self`, `ptSetDist_none_treeLeafSet_ne_self` |
| Proposition 2.1 (`main.tex:94-102`) | `Hyperspace.lean` | `IsWeakPartialMetric.excessDist_self_eq_sSup`, `IsWeakPartialMetric.excessDist_self_le`, `IsWeakPartialMetric.subset_of_excessDist_eq_zero`, `IsWeakPartialMetric.excessDist_triangle` |
| Definition 2.2 (`main.tex:103-107`) | `Hyperspace.lean` | `excessDist`, `hausdorffPlusDist` |
| Proposition 2.2 (`main.tex:109-116`) | `Hyperspace.lean` | `hausdorffPlusDist_comm`, `IsWeakPartialMetric.hausdorffPlusDist_self_add_self_div_two_le`, `IsWeakPartialMetric.hausdorffPlusDist_self_le_two_mul`, `IsWeakPartialMetric.hausdorffPlusDist_self_le_of_const_self`, `IsWeakPartialMetric.hausdorffPlusDist_triangle`, `exists_isWeakPartialMetric_hausdorffPlusDist_lt_self_real` |
| Definition 2.3 (`main.tex:117-123`) | `Hyperspace.lean` | `IsHausdorffPlusContractionWith`, `IsHausdorffPlusContraction` |
| Theorem 2.1 (`main.tex:125-128`) | `NadlerTheorem.lean` | `IsHausdorffPlusContractionWith.exists_fixedPt_of_isWeakPartialMetric`, `IsHausdorffPlusContraction.exists_fixedPt_of_isWeakPartialMetric` |
| Definition 3.1 (`main.tex:131-142`) | `Defs.lean` | `IsWeakPartialBMetric` |
| Example 3.1 (`main.tex:143-150`) | `Spaces.lean` | `sqAddOneDist`, `isWeakPartialBMetric_two_sqAddOneDist`, `isWeakPartialBComplete_sqAddOneDist`, `halfSqAddMaxDist`, `isWeakPartialBMetric_two_halfSqAddMaxDist`, `isWeakPartialBComplete_halfSqAddMaxDist` |
| Definition 3.2 (`main.tex:151-155`) | `Defs.lean` | `WeakPartialBConvergesTo` |
| Remark 3.1 & Eq. (1) (`main.tex:156-163`) | `Defs.lean`, `Spaces.lean` | `symmDist`, `IsWeakPartialBMetric.convergesTo_symmDist_iff`, `IsWeakPartialBMetric.tendsto_pair_of_convergesTo_symmDist_of_self_zero`, `IsStrongPartialMetric.isBMetric_one_symmDist`, `IsStrongPartialMetric.convergesTo_symmDist_iff_pair`, `hubWeakPartialMetric`, `not_isBMetric_symmDist_hubWeakPartialMetric`, `not_tendsto_pair_succ_hubWeakPartialMetric` |
| Definition 3.3 (`main.tex:164-170`) | `Defs.lean` | `IsWeakPartialBCauchy`, `IsWeakPartialBComplete` |
| Remark 3.2 (`main.tex:175-178`) | `Defs.lean`, `Spaces.lean` | `wpbBall`, `wpbTopology`, `IsWPBClosed`, `IsWeakPartialBMetric.isWPBClosed_iff_ptSetDist_eq_self`, `IsWPBClosedBoundedSet.mem_iff_ptSetDist_eq_self`, `treeWeakPartialMetric`, `mem_closure_wpbTopology_none_treeLeafSet`, `ptSetDist_none_treeLeafSet_ne_self` |
| Proposition 3.1 (`main.tex:179-206`) | `Hyperspace.lean` | `IsWeakPartialBMetric.excessDist_self_eq_sSup`, `IsWeakPartialBMetric.excessDist_self_le`, `IsWeakPartialBMetric.subset_of_excessDist_eq_zero`, `IsWeakPartialBMetric.excessDist_triangle`, `WPBClosedBoundeds.excessDist_self_eq_sSup`, `WPBClosedBoundeds.excessDist_self_le`, `WPBClosedBoundeds.subset_of_excessDist_eq_zero`, `WPBClosedBoundeds.excessDist_triangle` |
| Definition 3.4 (`main.tex:207-212`) | `Hyperspace.lean` | `excessDist`, `hausdorffPlusDist`, `WPBClosedBoundeds` |
| Proposition 3.2 (`main.tex:214-231`) | `Hyperspace.lean`, `Examples.lean` | `hausdorffPlusDist_comm`, `IsWeakPartialBMetric.hausdorffPlusDist_self_add_self_div_two_le`, `IsWeakPartialBMetric.hausdorffPlusDist_self_le_two_mul`, `IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_self_le`, `IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_const_self`, `IsBMetric.hausdorffPlusDist_self_le`, `IsWeakPartialBMetric.hausdorffPlusDist_triangle`, `exists_isWeakPartialBMetric_hausdorffPlusDist_lt_self_real`, `hausdorffPlusDist_threePointMap_lt_self` |
| Definition 3.5 (`main.tex:232-238`) | `Hyperspace.lean`, `Examples.lean` | `IsHausdorffPlusContractionWith`, `IsHausdorffPlusContraction`, `IsPointwiseHausdorffPlusContraction`, `isPointwiseHausdorffPlusContraction_addInvSingletonMap` |
| Theorem 4.1 (`main.tex:241-305`) | `NadlerTheorem.lean`, `Examples.lean` | `IsWeakPartialBMetric.isWeakPartialBCauchy_of_ratio_lt_one`, `IsHausdorffPlusContractionWith.exists_fixedPt`, `IsHausdorffPlusContraction.exists_fixedPt`, `WPBClosedBoundeds.exists_fixedPt_of_isHausdorffPlusContraction`, `IsWeakPartialBMetric.exists_fixedPt_of_contraction`, `not_exists_fixedPt_addInvSingletonMap` |
| Example 4.1 (`main.tex:306-384`) | `Examples.lean` | `threePointDist`, `threePointMap`, `isHausdorffPlusContractionWith_threePointMap`, `isHausdorffPlusContraction_threePointMap`, `isMultivaluedFixedPt_threePointMap`, `threeQuartersSingletonMap`, `symmPairContractionMap` |

