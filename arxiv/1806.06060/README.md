# Lipschitz Interpolative Nonlinear Ideal Procedure (`arXiv:1806.06060v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. A. S. Saleh, *"Lipschitz interpolative nonlinear ideal procedure"*
(`arXiv:1806.06060v1`, 2018).

## Formalization Notes

The notes below record the statement adjustments and clarifications encountered while formalizing
`main.tex` (`arXiv:1806.06060v1`, M. A. S. Saleh, *"Lipschitz interpolative nonlinear ideal
procedure"*, 2018). All theorem, proposition, definition, remark, and corollary numbers match the
compiled counters of `main.tex`. For each mathematical discrepancy beyond typographical repairs,
the Lean 4 formalization provides both a compiling counterexample to the unadjusted statement on
spaces and operators satisfying all standing assumptions of the paper and a proof of the amended
statement under standard Lean axioms.

---

### 1. Propositions 1 and 20 — Completeness Requires Base-Ideal Completeness

- **Source locations (`arXiv:1806.06060v1`)**:
  - Section 2, Proposition 1 (`main.tex:130–132`, citing U. Matter, *Math. Nachr.* **130** (1987),
    193–216, Theorem 3.1).
  - Subsection 3.3, Proposition 20 (`main.tex:769–771`, with proof at `main.tex:797–833`).
- **Note**: In Section 2 (`main.tex:118`) and Definition 3 (`main.tex:753–766`),
  $[\mathfrak{A}, \mathbf{A}]$ and $[\mathfrak{A}^L, \mathbf{A}^L]$ are introduced as normed (not
  necessarily complete) ideals, while Proposition 1 and Proposition 20 state that
  $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$ and $[\mathfrak{A}^L_\theta, \mathbf{A}^L_\theta]$
  are complete (Banach) ideals. Lines `main.tex:822–825` of the proof of Proposition 20 use
  absolute convergence of $\sum_{n=1}^\infty J_n S_n$ in
  $[\mathfrak{A}^L(X, \ell_1(G_n)), \mathbf{A}^L]$ to conclude $S \in \mathfrak{A}^L(X, G)$, which
  holds precisely when the base ideal is complete (as assumed in Matter 1987, Theorem 3.1). At
  $\theta = 0$ on the incomplete finite-rank normed ideals $[\mathfrak{F}, \|\cdot\|]$ and
  $[\mathfrak{F}^L, \mathrm{Lip}]$, the partial-sum operators of the compact diagonal map
  $(x_k)_{k \ge 0} \mapsto (2^{-k} x_k)_{k \ge 0}$ on $\ell_2(\mathbb{N})$ form a Cauchy sequence
  in the $\theta = 0$ interpolative norm whose limit is not dominated by any finite-rank operator.
- **Lean counterexamples**:
  - `Papers.arxiv_1806_06060.not_isComplete_finiteRankLinearIdeal_interp_zero`
    ([`LinearInterpolative.lean`](Papers/arxiv_1806_06060/LinearInterpolative.lean))
  - `Papers.arxiv_1806_06060.not_isComplete_finiteRankNonlinearIdeal_interp_zero`
    ([`InterpolativeProps.lean`](Papers/arxiv_1806_06060/InterpolativeProps.lean))
- **Amended Lean declarations**:
  - Algebraic, normed, and injective properties on arbitrary normed ideals:
    `Papers.arxiv_1806_06060.NormedOperatorIdeal.interp`,
    `Papers.arxiv_1806_06060.NormedOperatorIdeal.isInjective_interp`
    ([`LinearInterpolative.lean`](Papers/arxiv_1806_06060/LinearInterpolative.lean)), and
    `Papers.arxiv_1806_06060.NormedNonlinearIdeal.interp`,
    `Papers.arxiv_1806_06060.NormedNonlinearIdeal.isInjective_interp`
    ([`Interpolative.lean`](Papers/arxiv_1806_06060/Interpolative.lean)).
  - Completeness on Banach ideals:
    `Papers.arxiv_1806_06060.BanachOperatorIdeal.isComplete_interp`,
    `Papers.arxiv_1806_06060.BanachOperatorIdeal.interp`
    ([`LinearInterpolative.lean`](Papers/arxiv_1806_06060/LinearInterpolative.lean)), and
    `Papers.arxiv_1806_06060.BanachNonlinearIdeal.isComplete_interp`,
    `Papers.arxiv_1806_06060.BanachNonlinearIdeal.interp`
    ([`Interpolative.lean`](Papers/arxiv_1806_06060/Interpolative.lean)).

---

### 2. Proposition 2 — Norm vs. $r$-Norm for $\mathfrak{P}_{(r, p, q)}$

- **Source location (`arXiv:1806.06060v1`)**: Section 2, Proposition 2 (`main.tex:151–160`,
  citing A. Pietsch, *Operator Ideals*, 1980, Section 17.1.2; normed ideal convention in Remark 1,
  `main.tex:100–102`).
- **Note**: Line `main.tex:151` allows $0 < r, p, q \le \infty$ with
  $\frac{1}{r} \le \frac{1}{p} + \frac{1}{q}$, and Proposition 2 (`main.tex:158–160`) states that
  $[\mathfrak{P}_{(r, p, q)}, \mathbf{P}_{(r, p, q)}]$ is a normed operator ideal (where normed
  operator ideals satisfy the $1$-norm triangle inequality
  $\mathbf{A}(S + T) \le \mathbf{A}(S) + \mathbf{A}(T)$). As shown in Pietsch (*Operator Ideals*,
  Theorem 17.1.2), $\mathbf{P}_{(r, p, q)}$ is a $1$-norm when $1 \le r \le \infty$ and an $r$-norm
  ($\mathbf{P}_{(r,p,q)}(S + T)^r \le \mathbf{P}_{(r,p,q)}(S)^r + \mathbf{P}_{(r,p,q)}(T)^r$)
  when $0 < r < 1$. At $(r, p, q) = (1/2, 1, 1)$ on $\ell_\infty(\mathrm{Fin}\,2) \to
  \ell_1(\mathrm{Fin}\,2)$, the coordinate projections $S(x_0, x_1) = (x_0, 0)$ and
  $T(x_0, x_1) = (0, x_1)$ satisfy $\mathbf{P}_{(1/2,1,1)}(S) \le 1$ and
  $\mathbf{P}_{(1/2,1,1)}(T) \le 1$, whereas $\mathbf{P}_{(1/2,1,1)}(S + T) \ge 4 > 1 + 1$.
- **Lean counterexample**: `Papers.arxiv_1806_06060.not_rpqSummingNorm_add_le_half`
  ([`LinearSumming.lean`](Papers/arxiv_1806_06060/LinearSumming.lean)).
- **Amended Lean declarations**:
  - `Papers.arxiv_1806_06060.rpqSummingLinearIdeal` (`NormedOperatorIdeal` for $1 \le r \le \infty$,
    $0 < p, q \le \infty$, $r^{-1} \le p^{-1} + q^{-1}$),
  - `Papers.arxiv_1806_06060.isRPQSumming_add` and
    `Papers.arxiv_1806_06060.rpqSummingNorm_add_rpow_le` ($r$-triangle inequality for
    $0 < r \le 1$) in [`LinearSumming.lean`](Papers/arxiv_1806_06060/LinearSumming.lean).

---

### 3. Proposition 3 — Misprint $\|S_2 x\|$ for $\|S_2 b\|$

- **Source location (`arXiv:1806.06060v1`)**: Section 2, Proposition 3 (`main.tex:168–179`,
  display `main.tex:176`, citing J. A. López Molina and E. A. Sánchez Pérez,
  *Ideales de operadores absolutamente continuos*, *Rev. Real Acad. Cienc. Exact. Fís. Natur.
  Madrid* **87** (1993), 349–378).
- **Note**: Condition `(2)` introduces $S_1 \in \Pi_p(E, G)$ and $S_2 \in \Pi_q(F^*, H)$,
  and display `main.tex:176` writes $|\langle Tx, b\rangle| \le C \|S_1 x\| \|S_2 x\|$ for all
  $x \in E$ and $b \in F^*$. For general Banach spaces $E$ and $F$, $x \in E$ is not in the domain
  $F^*$ of $S_2$; moreover, even when $E = F^* = \mathbb{R}$, the right-hand side
  $C \|S_1 x\| \|S_2 x\|$ is independent of $b \in \mathbb{R}^*$, whereas $|\langle Tx, b\rangle|$
  grows linearly with $|b|$ for $T = \mathrm{id}_{\mathbb{R}}$ and $x = 1$. The intended factor is
  $\|S_2 b\|$, matching Eq. (7) (`main.tex:183`) and Eq. (18) (`main.tex:904`).
- **Lean counterexample**: `Papers.arxiv_1806_06060.not_pqDominated_literal_typo`
  ([`LinearSumming.lean`](Papers/arxiv_1806_06060/LinearSumming.lean)).
- **Amended Lean declaration**: `Papers.arxiv_1806_06060.pqDominated_iff_factor` (for all
  $0 < p, q \le \infty$) in [`LinearSumming.lean`](Papers/arxiv_1806_06060/LinearSumming.lean).

---

### 4. Theorem 2 Item (4) — Domain and Adjoint Typos in the Factorization Characterization

- **Source location (`arXiv:1806.06060v1`)**: Section 2, Theorem 2 (`main.tex:191–211`, item `(4)`
  at `main.tex:206`).
- **Note**: Item `(4)` of Theorem 2 states that there exist a Banach space $G$, a bounded operator
  $A \in (\Pi_p)_\theta(X, G)$, and a bounded operator $B \in \mathfrak{L}(E, F)$ such that
  $B^* \in (\Pi_q)_\nu^{\mathrm{dual}}(F^*, G^*)$ and $T = BA$ (with $X$ also written for the
  Banach domain $E$ at `main.tex:185`, `197`, `201`, and `206`). For $T = BA$ and
  $B^* : F^* \to G^*$ to type-check, the domains must be $A \in (\Pi_p)_\theta(E, G)$ and
  $B \in \mathfrak{L}(G, F)$. Furthermore, applying the dual superscript to $B^*$ rather than to
  $B$ would impose a double-dual condition on $B^{**}$; the intended factorization matching
  López Molina and Sánchez Pérez (1993) and conditions `(1)`–`(3)` of Theorem 2 is
  $B^* \in (\Pi_q)_\nu(F^*, G^*)$ (equivalently $B \in (\Pi_q)_\nu^{\mathrm{dual}}(G, F)$).
- **Amended Lean declarations**: `Papers.arxiv_1806_06060.IsLinearDominatedFactorization` and
  `Papers.arxiv_1806_06060.linearDominated_tfae` in [`LinearDominated.lean`](Papers/arxiv_1806_06060/LinearDominated.lean).

---

### 5. Remark 5 — Endpoint Claim $\mathfrak{A}^L_0 = \mathfrak{A}^L_{\mathrm{inj}}$ at $\theta = 0$

- **Source location (`arXiv:1806.06060v1`)**: Subsection 3.3, Remark 5 (`main.tex:834–836`,
  referencing Definition 1 at `main.tex:312–332`, Definition 3 at `main.tex:753–766`, and
  Proposition 8 at `main.tex:468–475`).
- **Note**: Remark 5 states that when $\theta = 0$, the nonlinear ideal $\mathfrak{A}^L_\theta$
  coincides with the injective hull $\mathfrak{A}^L_{\mathrm{inj}}$ of $\mathfrak{A}^L$ with equal
  norms. In Definition 1, postcomposition $(\widetilde{PNOI_2})$ in a nonlinear ideal requires a
  *linear* bounded operator $B \in \mathfrak{L}(G, F)$, whereas a $\theta = 0$ domination
  $\|T x' - T x''\| \le \|S x' - S x''\|$ only yields a well-defined $1$-Lipschitz map
  $R : \overline{S(X)} \to F$ (extending via McShane's theorem to a $1$-Lipschitz map
  $\widetilde{R} : G \to F^{\mathrm{inj}}$ that need not be linear). Consequently, while the
  inclusion $\mathfrak{A}^L_{\mathrm{inj}} \subseteq \mathfrak{A}^L_0$ with
  $\mathbf{A}^L_0(T) \le \mathbf{A}^L_{\mathrm{inj}}(T)$ holds for every normed nonlinear ideal,
  the reverse inclusion fails even on the Banach nonlinear ideal $[\mathfrak{G}^L, \mathrm{Lip}]$
  of Lipschitz approximable operators (Proposition 8):
  - Take the pointed metric space $X = (\mathbb{N}, 0)$ with metric $d(m, n) = |m - n|$, Banach
    space $F = \ell_2(\mathbb{N})$, and $T : \mathbb{N} \to \ell_2(\mathbb{N})$ defined by
    $T(n) = \sum_{k=0}^{n-1} e_k$. For $a \le b$,
    $\|T(b) - T(a)\|_{\ell_2} = \sqrt{b - a} \le b - a = d(a, b)$ (since $b - a \in \mathbb{N}$),
    so $T$ is $1$-Lipschitz and dominated by the rank-one $1$-Lipschitz map
    $S : \mathbb{N} \to \mathbb{R}$, $S(n) = n$, which belongs to
    $\mathfrak{F}^L(\mathbb{N}, \mathbb{R}) \subseteq \mathfrak{G}^L(\mathbb{N}, \mathbb{R})$ and
    satisfies $|S(m) - S(n)| = |m - n| \ge \|T(m) - T(n)\|_{\ell_2}$. Hence
    $T \in \mathfrak{G}^L_0(\mathbb{N}, \ell_2(\mathbb{N}))$.
  - On the other hand, every finite-rank map $U \in \mathfrak{F}^L(\mathbb{N}, E)$ has totally
    bounded unit-step increments $\{U(n+1) - U(n) : n \in \mathbb{N}\}$ (as a continuous image of a
    compact box), and uniform Lipschitz approximation transfers this property to every
    $U \in \mathfrak{G}^L(\mathbb{N}, E)$. For $J_{\ell_2} \circ T$, the unit-step increments
    $J_{\ell_2}(T(n+1) - T(n)) = J_{\ell_2}(e_n)$ satisfy
    $\|J_{\ell_2}(e_m) - J_{\ell_2}(e_n)\| = \|e_m - e_n\|_{\ell_2} = \sqrt{2}$ for all
    $m \neq n$, so the set of unit-step increments is not totally bounded. Therefore
    $J_{\ell_2} \circ T \notin \mathfrak{G}^L(\mathbb{N}, \ell_2(\mathbb{N})^{\mathrm{inj}})$,
    i.e., $T \notin \mathfrak{G}^L_{\mathrm{inj}}(\mathbb{N}, \ell_2(\mathbb{N}))$.
  - Equality $\mathfrak{A}^L_0 = \mathfrak{A}^L_{\mathrm{inj}}$ with equal norms holds whenever
    $[\mathfrak{A}^L, \mathbf{A}^L]$ is stable under left composition with pointed Lipschitz
    operators between Banach spaces (`NormedNonlinearIdeal.HasLipLeftIdeal`, satisfied for example
    by $\mathrm{Lip}_0$ and $\Pi_p^L$).
- **Lean counterexample**: `Papers.arxiv_1806_06060.not_interp_zero_le_inj_approximable`
  ([`InterpolativeProps.lean`](Papers/arxiv_1806_06060/InterpolativeProps.lean)).
- **Amended Lean declarations**:
  - General inclusion: `Papers.arxiv_1806_06060.NormedNonlinearIdeal.inj_le_interp_zero` and
    `Papers.arxiv_1806_06060.NormedNonlinearIdeal.interp_zero_pnorm_le_inj`,
  - Sharp equality under left-Lipschitz stability (`NormedNonlinearIdeal.HasLipLeftIdeal`):
    `Papers.arxiv_1806_06060.NormedNonlinearIdeal.interp_zero_mem_iff_of_hasLipLeftIdeal` and
    `Papers.arxiv_1806_06060.NormedNonlinearIdeal.interp_zero_pnorm_eq_of_hasLipLeftIdeal` in
    [`InterpolativeProps.lean`](Papers/arxiv_1806_06060/InterpolativeProps.lean).

---

### 6. Proposition 24 — Domain Typo $T \in \mathscr{A}^L(X, Y)$ for $T \in \mathscr{A}^L_\theta(X, Y)$

- **Source location (`arXiv:1806.06060v1`)**: Subsection 4.1, Proposition 24 (`main.tex:1245–1247`,
  proof at `main.tex:1250`).
- **Note**: The statement of Proposition 24 writes the ideal norm inequality
  $\mathbf{A}^L_\theta(BTA) \le \mathrm{Lip}(B) \cdot \mathbf{A}^L_\theta(T) \cdot \mathrm{Lip}(A)$
  for $T \in \mathscr{A}^L(X, Y)$ instead of $T \in \mathscr{A}^L_\theta(X, Y)$; the proof immediately
  below (`main.tex:1250`) already takes $T \in \mathscr{A}^L_\theta(X, Y)$, which is what the
  formalization proves.
- **Amended Lean declaration**: `Papers.arxiv_1806_06060.NormedMetricNonlinearIdeal.interp` in
  [`MetricIdeals.lean`](Papers/arxiv_1806_06060/MetricIdeals.lean).

---

### 7. Proposition 25 — Exponent Ordering $s \le p$ for $\Pi^L_{(p, s, \theta)}$

- **Source location (`arXiv:1806.06060v1`)**: Subsection 4.2, Example `(1)` and Proposition 25
  (`main.tex:1273–1286`), and Corollary 2 (`main.tex:1302–1304`).
- **Note**: Lines `main.tex:1273–1286` introduce $\Pi^L_{(p, s, \theta)}(X, Y)$ and
  $\pi^L_{(p, s, \theta)}$ without restricting the relative order of $p$ and $s$, and
  Proposition 25 (`main.tex:1284–1286`) states that
  $[\Pi^L_{(p, s, \theta)}, \pi^L_{(p, s, \theta)}]$ is a nonlinear ideal between metric spaces.
  Condition $(\widetilde{\widetilde{NOI_0}})$ in Definition 5 (`main.tex:1220`) requires every
  elementary rank-one Lipschitz map $g \boxdot e$ to belong to the ideal, which compares an
  $\ell_{p/(1-\theta)}$ sum on the left against an $\ell_{s/(1-\theta)}$ supremum on the right and
  therefore requires $s \le p$ (matching classical linear $(p, s)$-summing operator ideals, which
  are nontrivial iff $s \le p$). Whenever $0 < p < s$ and $0 \le \theta < 1$, on $\mathbb{N}$
  (basepoint $0$) the $1$-Lipschitz functional $g(n) = n \bmod 2$ produces an elementary rank-one
  map $g \boxdot 1: \mathbb{N} \to \mathbb{R}$ whose evaluation on $m$ disjoint unit-distance pairs
  $(2j+1, 2j)$ has left-hand side $m^{(1-\theta)/p}$ and right-hand side at most
  $m^{(1-\theta)/s}$, violating the $(p, s, \theta)$ inequality as $m \to \infty$. (Corollary 2 at
  `main.tex:1302–1304` specializes to $p = s$, where $s \le p$ holds automatically.)
- **Lean counterexample**: `Papers.arxiv_1806_06060.not_isLipPSThetaSumming_rankOne_nat_of_lt`
  ([`MetricIdeals.lean`](Papers/arxiv_1806_06060/MetricIdeals.lean)).
- **Amended Lean declaration**: `Papers.arxiv_1806_06060.lipPSThetaSummingIdeal` (for
  $0 < s \le p$ and $0 \le \theta < 1$) in [`MetricIdeals.lean`](Papers/arxiv_1806_06060/MetricIdeals.lean).

## Source & Attribution

- **Title**: *Lipschitz interpolative nonlinear ideal procedure*
- **Author(s)**: M. A. S. Saleh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1806.06060 (`arXiv:1806.06060v1`); arXiv math.FA (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Sections 1–4 of `arXiv:1806.06060v1` inside
`namespace Papers.arxiv_1806_06060` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or open-conjecture
hypotheses:

- **Scalar field convention**: Matching Section 1 (`main.tex:56`), linear Banach spaces
  (`BanachSpace 𝕜`), dual unit balls (`DualUnitBall`), sequence norms, and Section 2 linear
  operator-ideal theory (`OperatorIdeal`, `NormedOperatorIdeal`, `BanachOperatorIdeal`,
  Propositions 1–3, Theorems 1–2) are formalized over a generic scalar field `𝕜`
  (`[NontriviallyNormedField 𝕜]` / `[RCLike 𝕜]`, covering $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$).
  Sections 3–4 formalize the nonlinear Lipschitz operator-ideal theory over $\mathbb{R}$
  (`RealBanachSpace := BanachSpace ℝ`, real-valued Lipschitz duals
  $X^\# = \mathrm{Lip}_0(X, \mathbb{R})$, and pointed metric spaces `PointedMetricSpace`).
- **Measure regularity convention**: Following the source statements, Theorem 1 (`main.tex:141`)
  does not require Borel regularity on the probability measure on $B_{E^*}$, whereas Theorems 2–4
  (`main.tex:197`, `1001`, `1318`) include `Measure.Regular` on the weak-* compact unit balls.
- **Statement adjustments**: Seven statement adjustments in `arXiv:1806.06060v1` (base-ideal
  completeness in Propositions 1 and 20, $1 \le r$ for the $1$-norm triangle inequality in
  Proposition 2, $\|S_2 b\|$ for the misprint $\|S_2 x\|$ in Proposition 3, domain and adjoint
  typos in Theorem 2 item `(4)`, left-Lipschitz stability for Remark 5 at $\theta = 0$,
  $T \in \mathscr{A}^L_\theta(X, Y)$ in Proposition 24, and $s \le p$ in Proposition 25) are
  documented in `## Formalization Notes` alongside compiling counterexamples and amended theorems.

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Principal declarations |
|:--- |:--- |:--- |
| Section 1: Notations and Preliminaries (`main.tex:53-104`, Remark 1) | [`Defs.lean`](Papers/arxiv_1806_06060/Defs.lean), [`InjectiveHull.lean`](Papers/arxiv_1806_06060/InjectiveHull.lean), [`LipschitzSumming.lean`](Papers/arxiv_1806_06060/LipschitzSumming.lean) | `PointedMetricSpace`, `BanachSpace`, `scalarBanach`, `RealBanachSpace`, `LipMap`, `LipOp`, `LipDual`, `rankOne`, `lipTranspose`, `banachInj`, `injEmb`, `HasExtensionProperty`, `LipUnitBall`, `DualUnitBall`, `lipLpNorm`, `lipWeakLpNorm`, `linearDeltaNorm`, `lipDeltaNorm`, `IsLipPSumming`, `lipPSummingNorm` |
| Section 2: Introduction — linear interpolative and summing ideals (`main.tex:105-148`, Proposition 1, Theorem 1) | [`LinearInterpolative.lean`](Papers/arxiv_1806_06060/LinearInterpolative.lean) | `NormedOperatorIdeal`, `BanachOperatorIdeal`, `NormedOperatorIdeal.interp`, `NormedOperatorIdeal.isInjective_interp`, `BanachOperatorIdeal.interp`, `not_isComplete_finiteRankLinearIdeal_interp_zero`, `pSummingLinearIdeal`, `linearPThetaSumming_iff`, `linearPThetaSumming_norm_eq_sInf_measure`, `linearPThetaSumming_norm_eq_sInf_seq` |
| Section 2: Introduction — linear $(r,p,q)$-summing and $(p,\theta,q,\nu)$-dominated operators (`main.tex:150-211`, Propositions 2–3, Theorem 2) | [`LinearSumming.lean`](Papers/arxiv_1806_06060/LinearSumming.lean), [`LinearDominated.lean`](Papers/arxiv_1806_06060/LinearDominated.lean) | `IsPSummingLinear`, `pSummingLinearNorm`, `IsRPQSumming`, `rpqSummingNorm`, `rpqSummingLinearIdeal`, `rpqSummingNorm_add_rpow_le`, `not_rpqSummingNorm_add_le_half`, `IsPQDominated`, `isPQDominated_top_iff`, `pqDominatedNorm_top_eq`, `pqDominated_iff_factor`, `not_pqDominated_literal_typo`, `IsLinearDominated`, `linearDominatedNorm`, `IsLinearDominatedFactorization`, `linearDominated_tfae`, `linearDominatedNorm_eq_sInf_measure`, `linearDominatedNorm_eq_sInf_seq` |
| Section 3 & Subsection 3.1: Nonlinear ideals, $p$-norms, and hull/dual procedures (`main.tex:228-654, 730-748`, Definitions 1–2, Remarks 2–3, Lemmas 1–3, Propositions 4–14, Proposition 19) | [`Procedures.lean`](Papers/arxiv_1806_06060/Procedures.lean), [`InjectiveHull.lean`](Papers/arxiv_1806_06060/InjectiveHull.lean) | `OperatorIdeal`, `OperatorIdeal.exists_ne_zero`, `NonlinearIdeal`, `PNormedNonlinearIdeal`, `NormedNonlinearIdeal`, `BanachNonlinearIdeal`, `LipProcedure`, `LipSemiProcedure`, `IsHullProcedure`, `NonlinearIdeal.clos`, `isClosed_approximableNonlinearIdeal`, `lipTranspose_rankOne`, `lipTranspose_add`, `lipTranspose_comp`, `OperatorIdeal.dual`, `finiteRankNonlinearIdeal_eq_dual`, `NonlinearIdeal.inj`, `NonlinearIdeal.inj_mem_iff_of_hasExtensionProperty`, `PNormedNonlinearIdeal.inj` |
| Subsection 3.2: Minimal nonlinear ideals (`main.tex:655-724`, Propositions 15–18, Remark 4) | [`MinimalIdeals.lean`](Papers/arxiv_1806_06060/MinimalIdeals.lean) | `IdealProduct`, `OperatorIdeal.min`, `isMonotoneSemiProcedure_min`, `exists_finiteRank_factorization_of_finiteRankLip`, `idealProduct_finiteRank_iff`, `idealProduct_approximable_iff`, `exists_finiteRankLinear_factorization`, `exists_approximableLinear_factorization`, `min_eq_approximableNonlinearIdeal_of_isClosed`, `approximableLinearIdeal_min_eq` |
| Subsection 3.3: Lipschitz interpolative ideal procedure (`main.tex:725-894, 1140-1152`, Definition 3, Propositions 20–21, Remarks 5 and 7) | [`Interpolative.lean`](Papers/arxiv_1806_06060/Interpolative.lean), [`InterpolativeProps.lean`](Papers/arxiv_1806_06060/InterpolativeProps.lean) | `IsInterpolativeFactor`, `interpMem`, `interpNorm`, `NormedNonlinearIdeal.interp`, `NormedNonlinearIdeal.isInjective_interp`, `BanachNonlinearIdeal.interp`, `not_isComplete_finiteRankNonlinearIdeal_interp_zero`, `NormedNonlinearIdeal.interp_mono`, `NormedNonlinearIdeal.inj_le_interp`, `NormedNonlinearIdeal.interp_interp_le`, `not_interp_zero_le_inj_approximable`, `NormedNonlinearIdeal.HasLipLeftIdeal`, `twoIdealInterpMem`, `twoIdealInterp_allLip_mem_iff` |
| Subsection 3.4: Lipschitz $(p, \theta, q, \nu)$-dominated operators (`main.tex:895-1139`, Definition 4, Propositions 22–23, Remark 6, Theorem 3, Corollary 1) | [`Dominated.lean`](Papers/arxiv_1806_06060/Dominated.lean), [`DominatedPietsch.lean`](Papers/arxiv_1806_06060/DominatedPietsch.lean) | `IsLipDominatedFactor`, `IsLipDominated`, `lipDominatedNorm`, `lipDominatedNormedIdeal`, `LipDominatedSpace`, `isLipDominated_zero_iff`, `lipDominated_iff_measure_iff_seq`, `lipDominatedNorm_eq_sInf_measure`, `lipDominatedNorm_eq_sInf_seq`, `isComplete_lipDominated`, `instCompleteSpaceLipDominatedSpace`, `lipDominatedIdeal` |
| Section 4 (Subsections 4.1–4.2): Nonlinear operator ideals between metric spaces and examples (`main.tex:1211-1416`, Definitions 5–6, Propositions 24–26, Remarks 8–9, Corollary 2, Theorem 4) | [`MetricIdeals.lean`](Papers/arxiv_1806_06060/MetricIdeals.lean), [`MetricExamples.lean`](Papers/arxiv_1806_06060/MetricExamples.lean) | `MetricNonlinearIdeal`, `NormedMetricNonlinearIdeal`, `NormedMetricNonlinearIdeal.interp`, `NormedMetricNonlinearIdeal.le_interp`, `lipPSThetaSummingIdeal`, `not_isLipPSThetaSumming_rankOne_nat_of_lt`, `lipPThetaSummingIdeal`, `lipDomSpace`, `lipPThetaSumming_tfae`, `lipMixingIdeal`, `NormedMetricNonlinearIdeal.twoIdealInterp`, `metricTwoIdealInterp_allMetricLip_mem_iff` |
