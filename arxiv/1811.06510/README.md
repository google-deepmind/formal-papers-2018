# Anti-concentration in most directions

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anup Rao and Amir Yehudayoff, *"Anti-concentration in most
directions"* (`arXiv:1811.06510v4`).

## Formalization Notes

The following formalization notes document three statement/proof discrepancies and two explicit
domain-guard clarifications identified in `main.tex` (`arXiv:1811.06510v4`, revised `2019-03-04`,
first submitted `2018-11-15`) during formalization. The three source discrepancies are verified via
compiling Lean 4 counterexamples on intended-domain objects in `Papers/arxiv_1811_06510/Errata.lean`
and resolved in the main formalization modules.

1. **Theorem 3 inequality direction (`main.tex` line 608)**:
   - *Source text*: Theorem 3 states that for every $\beta > 0$, $\delta > 0$,
     $B \subseteq \{\pm 1\}^n$ of size $2^{\beta n}$, and $\theta \in [0, 1]$, for all but
     $2^{n(1 - \beta + \delta)}$ directions $x \in \{\pm 1\}^n$,
     $$|\mathbb{E}_Y[\exp(2\pi i \theta \langle x, Y\rangle)]| > 2 \exp(-c n \sin^2(4\pi \theta)).$$
   - *Discrepancy*: Both the Proof of Theorem 1 (line 622, defining the bad set $A_\theta$
     with $>$) and the Proof of Theorem 3 (line 1006) establish the reverse inequality
     $\leq$ on all but $2^{n(1 - \beta + \delta)}$ directions. As written, the strict $>$ lower bound
     fails on every direction at $\theta = 0$ and $\theta = 1/4$ (where the right-hand side is $2$
     while the left-hand side is at most $1$).
   - *Counterexample (`Papers.arxiv_1811_06510.thm_tech_literal_counterexample`)*: with
     $\beta = 1/2$, $\delta = 1/4$, $n = 4$, and $B = \{y \in \{\pm 1\}^4 : y_1 = y_2 = 1\}$ of exact
     cardinality $4 = 2^{\beta n}$, for both $\theta = 0$ and $\theta = 1/4$ and every $c > 0$, all
     $16 > 8 = 2^{4(1 - \beta + \delta)}$ directions fail the literal $>$ inequality.
   - *Amended theorem*: `Papers.arxiv_1811_06510.thm_tech_repaired`
     (`Papers/arxiv_1811_06510/Hypercube.lean`) proves the intended $\leq$ bound on all but at most
     $2^{n(1 - \beta + \delta)}$ directions.

2. **Appendix A proof of Claim 9 (`main.tex` lines 2215–2224)**:
   - *Source text*: In Appendix A, line 2221 bounds
     $\frac{\partial \Phi}{\partial p} \geq 1 - \xi^{1+\nu} - (1+\nu)(1-\xi)$ by
     $\xi(1 + \nu - \xi^\nu) > 0$, and lines 2215–2224 conclude that $\frac{\partial \Phi}{\partial p} > 0$
     and that $\Phi(\xi, p, \nu) = (p + (1 - p)\xi^{1+\nu}) - (p + (1 - p)\xi)^{1+\nu}$ is
     minimized at $p = \kappa$.
   - *Discrepancy*: Expanding $1 - \xi^{1+\nu} - (1+\nu)(1-\xi)$ yields $(1+\nu)\xi - \xi^{1+\nu} - \nu$,
     omitting $-\nu$ on line 2221. Consequently, $\frac{\partial \Phi}{\partial p}$ can be strictly
     negative on $[\kappa, 1 - \kappa]$, and $\Phi(\xi, p, \nu)$ is not minimized at $p = \kappa$ in
     general.
   - *Counterexamples (`Papers.arxiv_1811_06510.clm_minPhi_proof_deriv_counterexample`,
     `Papers.arxiv_1811_06510.clm_minPhi_proof_min_counterexample`)*: for $\kappa = 1/4$
     (which satisfies Appendix A's condition $4^\kappa > \exp(\kappa + \kappa^2)$):
     - at $(\xi, p, \nu) = (1/2, 3/4, 1) \in [0, 1/2] \times [\kappa, 1-\kappa] \times (0, 1]$, we have
       $1 - \xi^{1+\nu} - (1+\nu)(1-\xi) = -1/4 < 3/4 = \xi(1 + \nu - \xi^\nu)$ and
       $\frac{\partial \Phi}{\partial p}(1/2, 3/4, 1) = -1/8 < 0$;
     - at $(\xi, p, \nu) = (1/4, 1 - \kappa, 1/2)$, we have
       $\Phi(1/4, 3/4, 1/2) < \Phi(1/4, 1/4, 1/2)$.
   - *Repaired proof*: The statement of Claim 9 itself holds for all $\kappa > 0$ and is
     proved in `Papers.arxiv_1811_06510.clm_minPhi` and `Papers.arxiv_1811_06510.clm_minPhi_prob`
     (`Papers/arxiv_1811_06510/StrictConvexity.lean`) by concavity of $p \mapsto \Phi(\xi, p, \nu)$,
     which reduces the minimum on $[\kappa, 1 - \kappa]$ to checking both endpoints $p = \kappa$ and
     $p = 1 - \kappa$ via strict convexity of $t \mapsto t \ln t$.

3. **Proof of Lemma 5 encoding set $S$ (`main.tex` lines 820 and 825–830)**:
   - *Source text*: Lines 825–826 define the subset $S \subseteq [n]$ by
     $j \in S \iff \gamma_j(y) < \kappa$, and lines 820 and 828–830 deduce
     $|S| \leq n / \log_2(1/\kappa)$ and $\kappa^{|S|} \geq 2^{-n}$, whereas the decoding step
     on lines 836–839 uses $S$ to distinguish the least likely coordinate value from the more
     likely one when $j \notin J(y)$ (corresponding to
     $\Pr[Y_j = y_j \mid Y_{<j} = y_{<j}] < \kappa$).
   - *Discrepancy*: Since $\gamma_j(y) = \min_{\epsilon \in \{\pm 1\}} \Pr[Y_j = \epsilon \mid Y_{<j} = y_{<j}]$,
     a string $y \in B$ can take the more likely branch at coordinates $j > 1$ (having conditional
     probability $\geq 1/2 > \kappa$) while still having $\gamma_j(y) = 0 < \kappa$. In that case,
     $S = [n]$ can have cardinality $n > n / \log_2(1/\kappa)$ and $\kappa^{|S|} = \kappa^n < 2^{-n}$.
   - *Counterexample (`Papers.arxiv_1811_06510.lemma_encoding1_proof_S_counterexample`)*: for
     $n = 24$, $\beta = 23/24$, $\lambda = 23/72$ ($1/n < \lambda \leq 1$ and $3\lambda = \beta$),
     and $\kappa \in (0, 1/2)$ solving equation `(1)`, the set
     $B = (\{y \in \{\pm 1\}^{24} : y_1 = 1\} \setminus \{(1,\dots,1)\}) \cup \{(-1,\dots,-1)\}$
     has exact cardinality $2^{23} = 2^{\beta n}$, and $y_0 = (-1,\dots,-1) \in B$ satisfies
     $|J(y_0)| = 0 \leq n(\beta - 3\lambda)$ while $S = \{j \in [24] : \gamma_j(y_0) < \kappa\}$ has
     $|S| = 24 > 24 / \log_2(1/\kappa)$ and $\kappa^{24} < 2^{-24}$.
   - *Repaired proof*: `Papers.arxiv_1811_06510.card_badJ_le`
     (`Papers/arxiv_1811_06510/HypercubeEncoding.lean`) proves Lemma 5 by setting
     $S = \{j \in [n] : \Pr[Y_j = y_j \mid Y_{<j} = y_{<j}] < \kappa\}$ and using the prefix
     chain rule (`prod_condProb_eq_toReal`).

4. **Left-branch equation `(1)` guards on Lemma 5 and Lemma 6 (`main.tex` lines 790–795, 809–858)**:
   - *Source text*: Equation `(1)` defines $\kappa, \tau \in (0, 1)$ by
     $H_2(1/\log_2(1/\kappa)) = \tau + H_2(\tau) = \lambda$, and Lemma 5 and Lemma 6 apply the
     binary-entropy binomial tail bound $\sum_{k \leq p n} \binom{n}{k} \leq 2^{n H_2(p)}$ with
     $p = 1/\log_2(1/\kappa)$ and $p = \tau$.
   - *Clarified hypotheses*: Because $\sum_{k \leq p n} \binom{n}{k} \leq 2^{n H_2(p)}$ applies on
     the left branch $p \leq 1/2$ (and at $\lambda = 1$ the equation $\tau + H_2(\tau) = 1$ also has
     the degenerate root $\tau = 1$), the Lean statements of Lemma 5
     (`Papers.arxiv_1811_06510.card_badJ_le`, `HypercubeEncoding.lean`), the symmetric reverse-order
     encoding bound (`Papers.arxiv_1811_06510.card_badRevJ_le`, `TwoCubeConditioning.lean`), and
     Lemma 6 (`Papers.arxiv_1811_06510.card_badX_le`, `HypercubeEncoding.lean`) include the explicit
     left-branch guard `1 / Real.logb 2 (1 / κ) ≤ 1 / 2` (equivalently $\kappa \leq 1/4$), and
     Lemma 6 additionally includes `τ < 1 / 2`. Both guards are satisfied simultaneously for every
     $\lambda \in (0, 1]$ by `Papers.arxiv_1811_06510.exists_kappa_tau_of_lambda`
     (`EntropyCounting.lean`).

5. **Dimension boundary guard `2 ≤ n` on Theorem 2 and the Section 1 real two-cube Remark (`main.tex` lines 320–340 and 423–426)**:
   - *Source text*: Theorem 2 and the Section 1 real two-cube Remark state anti-concentration bounds
     $C \sqrt{\ln n}\, n^{-p}$ ($p \in \{0.5, 1.5, 2.5\}$) for two-cubes in $\mathbb{Z}^n$
     (respectively $\mathbb{R}^n$) without explicitly stating $n \geq 2$.
   - *Clarified hypothesis*: At $n = 1$, $\ln 1 = 0$ makes $C \sqrt{\ln 1}\, 1^{-p} = 0$ for every
     $C > 0$, whereas every direction $x$ in a non-degenerate two-cube has strictly positive maximum
     concentration probability for any nonempty $B \subseteq \{\pm 1\}^1$ (so all
     $2 > 2^{1(1 - \beta + \delta)}$ directions violate the bound at $\beta = 1, \delta = 1/2$). Both
     `Papers.arxiv_1811_06510.thm_main1` (`GeneralTwoCube.lean`) and
     `Papers.arxiv_1811_06510.real_twoCube_remark` (`RealTwoCube.lean`) therefore include the
     explicit boundary guard `2 ≤ n` (while Theorem 1, `Papers.arxiv_1811_06510.thm_main`, includes
     the routine totalization guard `1 ≤ n` for $1/\sqrt{n}$).

## Source & Attribution

- **Title**: *Anti-concentration in most directions*
- **Author(s)**: Anup Rao, Amir Yehudayoff
- **Copyright**: Copyright © 2018 Anup Rao, Amir Yehudayoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.06510 (`arXiv:1811.06510v4`, submitted `2018-11-15`, revised `2019-03-04`); arXiv math.PR (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, claims, lemmas, theorems, sharpness constructions, and
the real two-cube extension in `main.tex` (`arXiv:1811.06510v4`,
revised `2019-03-04`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no custom axioms or external `megatheorem` axioms.

Formalization scope notes:
- **Domain guards**: `thm_main` (Theorem 1) includes the routine index guard `1 ≤ n` (preventing
  division by `√0 = 0`); `thm_main1` (Theorem 2) and `real_twoCube_remark` (Section 1 Remark) include
  `2 ≤ n` (preventing `ln 1 = 0`); and `card_badJ_le` (Lemma 5), `card_badRevJ_le`, and
  `card_badX_le` (Lemma 6) include the equation `(1)` left-branch guards `1 / log₂(1 / κ) ≤ 1 / 2`
  and (for Lemma 6) `τ < 1 / 2`, as detailed in `## Formalization Notes`. All of `thm_main`,
  `thm_tech_repaired`, `thm_mainTechU`, `thm_main1`, and `real_twoCube_remark` generalize `β > 0` to
  arbitrary `β : ℝ`.
- **Source discrepancies**: Three statement/proof discrepancies in `main.tex` (Theorem 3 inequality
  direction on line 608, the Appendix A derivative/minimizer step for Claim 9 on lines 2215–2224,
  and the encoding subset `S` in Lemma 5 on lines 820 and 825–830) are verified via compiling
  counterexamples on intended-domain witnesses in `Papers/arxiv_1811_06510/Errata.lean` and detailed
  with their amended theorems in `## Formalization Notes`.
- **Additive-combinatorics and information-theory carriers**: Canonical definitions and theorems
  (`InformationTheory.binEntropyBase2`, `Set.IsAddSidon`, `Finset.erdosParabolaSidon`, and the
  Raikov–Kemperman sumset bound `AddCircle.haarAddCircle_real_iterAdd_ge_of_ne_univ`) are imported
  from `PaperLib`.

## Section-to-Module Mapping

| Source location (`main.tex`) | Key results | Lean module |
|:--- |:--- |:--- |
| Sec. 1 (ll. 197–204), Sec. 3.3 | Theorem 3 (repaired), Theorem 1 | `Hypercube.lean` |
| Sec. 1 (ll. 206–212) | Sharpness blocks (`⟨x, y⟩ = 0`) & witness | `HypercubeSharpness.lean` |
| Sec. 1 (ll. 226–230), Sec. 1 (ll. 549–557), Sec. 2 (ll. 572–580), Sec. 3.2 (ll. 790–795, 800, 844, 846, 928–956) | Two-cubes, Hamming identity, `(⋆)`, entropy counting, `(1)`, Claim 7 | `EntropyCounting.lean` |
| Sec. 1 (ll. 252–258), Sec. 4 (ll. 1022–1044) | `r_ℓ(A)`, `R_{C,ℓ}(A)`, `R_C(A)`, `μ_C(A)`, `IsWeakSidon`, `Set.IsAddSidon` transfer | `TwoCubeRates.lean` |
| Sec. 1 (ll. 320–340), Sec. 4 (ll. 1045–1069) | Theorem 2 (all 3 regimes) & witness | `GeneralTwoCube.lean` |
| Sec. 1 (ll. 423–426) | Real two-cube `Remark`, `IsRealWeakSidon`, witness | `RealTwoCube.lean` |
| Sec. 3.1–3.2 (ll. 688–775, 803, 980–985) | `γ_j`, `φ_j`, `J(y)`, Lemma 4 | `HypercubeFourier.lean` |
| Sec. 3.2 (ll. 805, 809–971) | `G(x, y)`, Lemma 5, Lemma 6 | `HypercubeEncoding.lean` |
| Sec. 4 (ll. 1099–1125, 1779–1880) | Theorem 8 | `GeneralTwoCubeFourier.lean` |
| Sec. 4 (ll. 1157–1166), App. A (ll. 2193–2262) | Claim 9 (concavity proof at both endpoints) | `StrictConvexity.lean` |
| Sec. 4.1 (ll. 1184–1341) | Lemma 10 | `TwoCubeFourier.lean` |
| Sec. 4.2 (ll. 1355–1366, 1821) | `μ_j`, `J'(x)`, reverse encoding bound | `TwoCubeConditioning.lean` |
| Sec. 4.2 (ll. 1375–1450) | Lemma 11 | `TwoCubeAverage.lean` |
| Sec. 4.3 (ll. 1837–1842, 1958–2029) | Torus sublevel `Claim` via `AddCircle.haarAddCircle_real_iterAdd_ge_of_ne_univ` | `TwoCubeClaim.lean` |
| Sec. 4.3 (ll. 1843–1870) | Layer-cake integration of `exp(-c ν D(θ))` | `TwoCubeLayerCake.lean` |
| Lines 608, 820, 825–830, 2215–2224 | Counterexamples for Theorem 3, Appendix A (Claim 9), Lemma 5 | `Errata.lean` |

## Intended-Domain Non-Vacuity Witnesses

- `Papers.arxiv_1811_06510.thm_main_nonvacuous_witness` (`HypercubeSharpness.lean`): constructs
  a proper subset `B ⊂ pmOneFinset n` satisfying the hypotheses of `thm_main` and exhibits a good
  direction.
- `Papers.arxiv_1811_06510.thm_main1_nonvacuous_witness` (`GeneralTwoCube.lean`): constructs a
  5-dimensional non-degenerate integer two-cube from `Finset.erdosParabolaSidon 5` (`Set.IsAddSidon`)
  together with `B ⊆ pmOneFinset 5` of size `16 ≥ 2^{5/2}`, jointly satisfying all three regimes of
  `thm_main1`.
- `Papers.arxiv_1811_06510.real_twoCube_remark_nonvacuous_witness` (`RealTwoCube.lean`): scales the
  5-dimensional parabola construction by `√2` to jointly satisfy all three regimes of
  `real_twoCube_remark` on an irrational real two-cube.
