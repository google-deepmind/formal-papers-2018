# On Weakly Distinguishing Graph Polynomials

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On Weakly Distinguishing Graph Polynomials* by Johann A. Makowsky and Vsevolod Rakita.

## Formalization Notes

Records verified statement discrepancies in the compiled source text `DP3polFinal.tex` (lines 77–595; Johann A. Makowsky and Vsevolod Rakita, *On Weakly Distinguishing Graph Polynomials*, Discrete Mathematics & Theoretical Computer Science **21**(1), 2019, updated 2019-03-31), together with Lean 4 counterexamples and amended statements.

### Verified Statement Discrepancies

#### 1. Independence Number Constant in $G(n, 1/2)$ (Section 4, Theorem 8, `DP3polFinal.tex`, lines 342–346)

- **Source statement**: Theorem 8 states that for almost all graphs of order $n$, $\alpha(G) \approx 4 \log \frac{n}{2}$, citing Frieze (1990).
- **Note**: In the uniform random graph model $G(n, 1/2)$ (which corresponds to asymptotic density across all labeled—and hence unlabeled—graphs on $n$ vertices), complement symmetry $G \mapsto \overline{G}$ preserves the distribution and gives $\alpha(G) = \omega(\overline{G}) \sim \frac{2}{\ln 2} \ln n \approx 2.885 \ln n$ (matching Bollobás–Erdős's clique-number asymptotic in Theorem 9). The coefficient $4$ comes from substituting $p = 1/2$ into the sparse-$p$ asymptotic $\frac{2}{p} \ln(np)$, whereas at constant edge probability $p = 1/2$ the exact denominator is $-\ln(1 - p) = \ln 2$. Since $\frac{2}{\ln 2} < 4$ (and also $\frac{2}{\ln 2} \ln n < 4 \log_2(n/2)$), the two-sided concentration around $4 \log(n/2)$ fails asymptotically almost surely under either base $e$ or base $2$. However, the upper-bound half $\alpha(G) \le 4 \ln(n/2) + 1/10$ used in the proof of Theorem 3 (lines 360–364) still holds asymptotically almost surely.
- **Lean refutations**:
  - `Papers.arxiv_1810_13300.erratum_frieze_not_almostAll_natLog` and `Papers.arxiv_1810_13300.erratum_frieze_not_almostAllUnlabeled_natLog` in `Errata.lean` (natural logarithm).
  - `Papers.arxiv_1810_13300.erratum_frieze_not_almostAll_log2` and `Papers.arxiv_1810_13300.erratum_frieze_not_almostAllUnlabeled_log2` in `Errata.lean` (base-2 logarithm).
- **Amended theorems**: `Papers.arxiv_1810_13300.theorem_frieze_repaired`, `Papers.arxiv_1810_13300.theorem_frieze_repaired_unlabeled`, and `Papers.arxiv_1810_13300.almostAll_indepNum_le_four_log_half` in `DegreeAndMethod.lean` (summarized in `Papers.arxiv_1810_13300.erratum_frieze_repaired_statement` in `Errata.lean`).

#### 2. Independence and Clique Function Rate under $\mathcal{C}$-Colorings (Section 1, Bullet 4, `DP3polFinal.tex`, lines 183–189)

- **Source statement**: Bullet 4 of Section 1 claims that if a graph property $\mathcal{C}$ has an independence (respectively, clique) function $g(n)$, then the class of graphs that are $\mathcal{C}$-colorable with at most $k$ colors has an independence (respectively, clique) function $f(n) = \lceil g(n) / k \rceil$.
- **Note**: In any $k$-$\mathcal{C}$-coloring of an $n$-vertex graph $G$, pigeonhole guarantees a color class $V_i$ of size $m \ge \lceil n / k \rceil$ inducing a subgraph in $\mathcal{C}$, which yields an independent set (or clique) of size $g(m)$, not $\lceil g(n) / k \rceil$. Without a linear lower bound (or subadditivity/concavity hypothesis) on $g$, the ratio $\lceil g(n)/k \rceil$ can exceed $g(\lceil n/k \rceil)$ and even $\alpha(G)$.
- **Counterexamples** (`Errata.lean`):
  - Let $\mathcal{C} = \mathrm{smallOrEdgelessClass}$ be the hereditary graph class consisting of all finite graphs on at most $2$ vertices together with all edgeless graphs, and let $g(0)=0, g(1)=g(2)=1$, $g(n)=n$ for $n \ge 3$. Then $g$ is monotone, satisfies $g(n) \ge n / 2$ for all $n$, and is an independence function for $\mathcal{C}$. Taking $k = 2$, $K_4$ is $\mathcal{C}$-$2$-colorable (partitioning its four vertices into two pairs), yet $\alpha(K_4) = 1 < \lceil g(4) / 2 \rceil = 2$ (`Papers.arxiv_1810_13300.erratum_cColorable_indep_counterexample`).
  - Dually, for the complement hereditary class `smallOrCompleteClass` and $k = 2$, $g$ is a clique function, $I_4$ is `smallOrCompleteClass`-$2$-colorable, yet $\omega(I_4) = 1 < \lceil g(4) / 2 \rceil = 2$ (`Papers.arxiv_1810_13300.erratum_cColorable_clique_counterexample`).
- **Amended theorems**: Under the linear lower-bound hypothesis $g(m) \ge m / a$ ($a > 0$), $k$-$\mathcal{C}$-colorable graphs admit the independence (respectively, clique) function $n \mapsto \lceil n / (k a) \rceil$ (`Papers.arxiv_1810_13300.isIndepFunc_cColorableClass_repaired`, `Papers.arxiv_1810_13300.isCliqueFunc_cColorableClass_repaired`), which suffices for `Papers.arxiv_1810_13300.cor_cColorable_weaklyDistinguishing` in `Applications.lean` (and `Papers.arxiv_1810_13300.erratum_cColorable_repaired` in `Errata.lean`).

### Routine Formalization Notes

- In Section 3 (`DP3polFinal.tex`, line 249), the intermediate counting bound $\beta_{\mathrm{Deg}}(n) \le (n + 1)^{n - 1} \le (n + 1)^n$ has a minor off-by-one exponent at $n = 1, 2$ (counting the $n$ degree exponents $0, \dots, n - 1$ gives $(n + 1)^n$ directly); `Papers.arxiv_1810_13300.polyImageCount_degPoly_le` proves $\beta_{\mathrm{Deg}}(n) \le (n + 1)^n$ for all $n \in \mathbb{N}$.
- In Section 4 (Lemma 7, `DP3polFinal.tex`, lines 295–323), `Papers.arxiv_1810_13300.lemma_2` and `Papers.arxiv_1810_13300.lemma_2_nat` make explicit $1 \le f(n)$ (and floor $\lfloor f(n) \rfloor_+$ for real-valued $f$). In the proof of Theorem 3 (`DP3polFinal.tex`, lines 364–368), restoring the factor $a$ in $|V(H)| \le a \cdot \alpha(G) = O(\log n)$ validates the application of Lemma 7.
- In Section 6 (Theorem 13, `DP3polFinal.tex`, line 567), the theorem for $h_k$ includes the routine guard $1 \le k$, since $k = 0$ gives the chromatic polynomial $\chi(G, \lambda)$ (explicitly listed open in Sections 1 and 7). In addition, `Papers.arxiv_1810_13300.isKHarmoniousColoring_injective_of_hasCommonCliqueExt` takes `HasCommonCliqueExt (k - 1)` directly (and `Papers.arxiv_1810_13300.theorem_kHarmonious` invokes `lemma_commonCliqueExt_almostAll (k - 1)`), matching the $k$-clique size $\{u, w_1, \dots, w_{k-1}\}$ used in the proof of Theorem 13.

## Source & Attribution

- **Title**: On Weakly Distinguishing Graph Polynomials
- **Authors**: Johann A. Makowsky, Vsevolod Rakita
- **Journal**: *Discrete Mathematics & Theoretical Computer Science*, vol. 21 no. 1 (ICGT 2018), April 2, 2019, `dmtcs:4949`
- **DOI**: `10.23638/DMTCS-21-1-4`
- **Source**: <https://arxiv.org/abs/1810.13300> (`arXiv:1810.13300v3`, submitted 2018-10-31, updated 2019-03-31; compiled from `DP3polFinal.tex`, lines 77–595)
- **Source Paper Dedication / License**: CC0 1.0 Universal (Public Domain Dedication), <https://creativecommons.org/publicdomain/zero/1.0/> (legal text: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Status / Copyright Provenance**: Dedicated to the public domain under CC0 1.0 by the authors/uploaders. Per Section 4(b) of CC0 1.0, the source work is provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source article (`DP3polFinal.tex`). Statements have been translated into Lean 4, two statement discrepancies were corrected (documented in `## Formalization Notes`), and all proofs have been machine-checked. No endorsement by or affiliation with the original authors is implied.

## Scope

- Every theorem and supporting mathematical prerequisite is proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- In particular, the cited external ingredients used in the paper's proofs—the Harary–Palmer asymptotic formula for unlabeled graphs (Fact 5), clique/independence number concentration in $G(n, 1/2)$ (Theorems 8 and 9), common-neighbor $k$-clique extensions in $G(n, p)$ (Lemmas 11 and 12), Stirling's factorial inequality, Euler's $5$-degeneracy bound for planar graphs, treewidth–degeneracy inequalities (Proposition 9.1, Lemma 10, Proposition 10.1), and polynomiality of the harmonious and $k$-harmonious chromatic counting functions over $\mathbb{Z}$—are all derived from first principles under standard Lean axioms.
- Two statement discrepancies in the compiled source text (`DP3polFinal.tex`, lines 342–346 and lines 183–189) are documented in `## Formalization Notes` alongside compiling counterexamples and amended theorems. Routine positivity and finiteness guards (`0 < a` in `theorem_classes`, `1 ≤ f n` in `lemma_2`, `[Nonempty V]` in `lemma_11` for Lemma 10, `∀ᶠ n, 0 < unlabeledCount (liftUnlabeled C) n` in `WeaklyDistinguishingOn`, `[Fintype V]` / `[Finite V]` on graph-counting invariants, and `1 ≤ k` for $h_k$ in Theorem 13 since $k = 0$ reduces to the chromatic polynomial listed open in Sections 1 and 7) are added explicitly in the Lean signatures.
- The open questions noted in Section 1 (line 205) and Section 7 (lines 583–591)—whether the Tutte, chromatic, matching, and characteristic polynomials are almost complete or weakly distinguishing, together with Problems 1 and 2—are stated as open in the source and are left as prose notes rather than formalized theorems.

## Module Structure

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [`Papers.arxiv_1810_13300.Defs`](Papers/arxiv_1810_13300/Defs.lean) | `IsGraphPolynomial`, `IsPMate`, `IsPUnique`, `WeaklyDistinguishing`, `WeaklyDistinguishingOn`, counting bounds, Harary–Palmer asymptotic (Fact 5, `fact_harary_palmer`), complement classes (`graphComplClass`), generating polynomials (`propPoly`), trivial witnesses (`1`, $X^{\lvert V\rvert}$) | Sections 1–2 |
| [`Papers.arxiv_1810_13300.DegreeAndMethod`](Papers/arxiv_1810_13300/DegreeAndMethod.lean) | Degree polynomial (`degPoly`), Theorem 1 (`theorem_deg`), general counting lemmas (Lemma 6 `lemma_1`, Lemma 7 `lemma_2`, `lemma_2_nat`), `IsIndepFunc`, `IsCliqueFunc`, Bollobás–Erdős (Theorem 9) & repaired Frieze (Theorem 8) asymptotics, Theorem 3 (`theorem_classes`) | Sections 1, 3, 4 |
| [`Papers.arxiv_1810_13300.Applications`](Papers/arxiv_1810_13300/Applications.lean) | `cliquePoly`, `indepPoly`, Theorem 2 (`theorem_clique_ind`), degeneracy characterization (Proposition 9.1 `proposition_10`), treewidth–degeneracy bounds (Lemma 10 `lemma_11`, Proposition 10.1 `proposition_12`, Proposition 10.2 `prop_degenerate_indep`), Corollaries 10.1–10.2 and Section 1 bullets for bounded degeneracy, treewidth, max degree, planar, $k$-colorable, and repaired $\mathcal{C}$-colorable classes | Sections 1, 5 |
| [`Papers.arxiv_1810_13300.Harmonious`](Papers/arxiv_1810_13300/Harmonious.lean) | `IsHarmoniousColoring`, `harmoniousPoly`, Theorem 4 (`theorem_harmonious`), `IsKHarmoniousColoring`, `kHarmoniousPoly`, common-neighbor $k$-clique extensions (Lemmas 11–12, `lemma_commonCliqueExt_almostAll`, `lemma_commonCliqueExt_erdosRenyi`), Theorem 13 (`theorem_kHarmonious`, $1 \le k$) | Sections 1, 6 |
| [`Papers.arxiv_1810_13300.Errata`](Papers/arxiv_1810_13300/Errata.lean) | Counterexamples and repairs for the two statement discrepancies (Theorem 8 and Section 1 Bullet 4), weak distinguishability of `numEdgesPoly` ($X^{\lvert E\rvert}$), and concrete mate pairs for `cliquePoly`, `indepPoly`, and `numEdgesPoly` | Sections 1, 4 & Formalization Notes |

## Key Formalized Results

All declarations live in `namespace Papers.arxiv_1810_13300`.

- **Degree polynomial (Theorem 1)**: `theorem_deg` establishes that `degPoly` is weakly distinguishing, with an explicit mate pair on 5 vertices (`isPMate_degPoly_pathGraph_five`).
- **General counting method (Lemmas 6–7, Theorem 3)**: `lemma_1`, `lemma_2`, `lemma_2_nat`, and `theorem_classes` show that if an isomorphism-closed graph class $Q$ has an independence or clique function satisfying $f(n) \ge n / a$ for some fixed integer $a > 0$, then $P_Q$ is weakly distinguishing.
- **Applications to generating functions (Theorem 2, Propositions 9.1, 10.1–10.2, Lemma 10, Corollaries 10.1–10.2)**: `theorem_clique_ind`, `cor_degenerate_weaklyDistinguishing`, `cor_treewidth_weaklyDistinguishing`, `cor_maxDegree_weaklyDistinguishing`, `cor_planar_weaklyDistinguishing`, `cor_colorable_weaklyDistinguishing`, and `cor_cColorable_weaklyDistinguishing`.
- **Harmonious and $k$-harmonious polynomials (Theorem 4, Lemmas 11–12, Theorem 13)**: Explicit integral falling-factorial expansions `harmoniousPoly` and `kHarmoniousPoly` satisfying `harmoniousPoly_eval_nat` and `kHarmoniousPoly_eval_nat`, together with `theorem_harmonious` and `theorem_kHarmonious` (`1 ≤ k`).
