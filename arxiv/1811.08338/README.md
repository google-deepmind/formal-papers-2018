# Causal Inference by String Diagram Surgery (`arXiv:1811.08338v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Causal Inference by String Diagram Surgery* by Bart Jacobs, Aleks
Kissinger, and Fabio Zanasi (`arXiv:1811.08338v2`), formalized in `namespace Papers.arxiv_1811_08338`
under standard Lean axioms.

## Source & Attribution

- **Title**: *Causal Inference by String Diagram Surgery*
- **Author(s)**: Bart Jacobs, Aleks Kissinger, and Fabio Zanasi
- **Copyright**: Copyright © 2018 Bart Jacobs, Aleks Kissinger, and Fabio Zanasi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.08338 (`arXiv:1811.08338v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All core definitions, lemmas, propositions, theorems, and algebraic derivations in
`arXiv:1811.08338v2` are formalized in `namespace Papers.arxiv_1811_08338` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Below we record three clarifications and
statement notes encountered during formalization, each accompanied by formal Lean witnesses.

---

### 1. Two-Decimal Rounding of the First Entry of $\omega'$ (Section 7, p. 13, Eq. (14), `arXiv:1811.08338v2`)

- **Location**: Section 7, p. 13 (`causal-strings.tex:1185-1239`, `arXiv:1811.08338v2`).
- **Source statement**: Starting from the observational joint distribution on $(S, T, C)$
  $$\omega = (0.5, 0.1, 0.01, 0.02, 0.1, 0.05, 0.02, 0.2)^\top,$$
  computing the comb disintegration `(f, g)` and applying Eq. (14) displays the two-decimal vector
  $$\omega' \approx (0.38, 0.11, 0.01, 0.02, 0.16, 0.05, 0.07, 0.22)^\top,$$
  whose printed entries sum to $1.02$.
- **Exact evaluation**: For $(S, T, C) = (0, 0, 0)$, the exact rational probabilities are
  $g(T=0 \mid S=0) = \frac{20}{21}$, $f(S=0, C=0 \mid T=0) = \frac{21}{40}$, and
  $f(S=1, C=0 \mid T=0) = \frac{37}{150}$, yielding
  $$\omega'(0, 0, 0) = \frac{1}{2}\left(\frac{21}{40} + \frac{37}{150}\right)\frac{20}{21}
    = \frac{463}{1260} \approx 0.3674603\ldots,$$
  which rounds to `0.37` rather than `0.38` ($\left|\frac{463}{1260} - \frac{38}{100}\right| =
  \frac{79}{6300} > \frac{1}{100}$). All remaining seven entries of $\omega'$ (`137/1260 ≈ 0.11`,
  `67/11550 ≈ 0.01`, `104/5775 ≈ 0.02`, `463/2960 ≈ 0.16`, `137/2960 ≈ 0.05`, `67/925 ≈ 0.07`,
  `208/925 ≈ 0.22`) and the downstream interventional conditional matrix
  $c' = \begin{pmatrix} 25867/34650 & 3387/7400 \\ 8783/34650 & 4013/7400 \end{pmatrix} \approx
  \begin{pmatrix} 0.75 & 0.46 \\ 0.25 & 0.54 \end{pmatrix}$ (`causal-strings.tex:1235`) agree with
  the manuscript's two-decimal figures within $0.005$.
- **Lean declarations**:
  - Formal verification that the `0.01` rounding bound fails on the first entry for every Bayesian
    network realizing $\omega$: `Papers.arxiv_1811_08338.smokingOmega1Cut_first_entry_erratum`.
  - Exact rational evaluations and verified $0.005$ rounding bounds for $c_{\mathrm{obs}}$, $g$,
    $f$, $\omega'$, and $c'$: `Papers.arxiv_1811_08338.smokingOmega1_obsC_exact`,
    `Papers.arxiv_1811_08338.smokingOmega1_g_exact`,
    `Papers.arxiv_1811_08338.smokingOmega1_f_exact`,
    `Papers.arxiv_1811_08338.smokingOmega1_cut_exact`,
    `Papers.arxiv_1811_08338.smokingOmega1_cutC_exact`.

---

### 2. Full-Support Positivity Hypothesis in Theorem 8.1 (Section 8, p. 15, Eq. (15), `arXiv:1811.08338v2`)

- **Location**: Section 8, p. 15 (`causal-strings.tex:1259-1275`, `arXiv:1811.08338v2`).
- **Source statement**: Theorem 8.1 states that whenever a morphism $\omega$ in $\mathsf{Syn}_G$
  factors as in Eq. (15) with $f_1, f_2, g$ avoiding generator $x$, the interventional distribution
  $\omega' = \mathcal{F}(\mathrm{cut}_X(\omega))$ is computable from the observational distribution
  $\mathcal{F}(\omega)$. Unlike Proposition 2.3 and Theorem 6.3, the statement of Theorem 8.1 does
  not repeat the positivity (full-support) condition on $\mathcal{F}(\omega)$.
- **Clarification and sharpness**: The proof applies 2-comb disintegration (Theorem 6.3) to
  $\mathcal{F}(\omega)$, which requires full support (`FinStoch.FullSupport`) to uniquely extract
  conditional channels. Without full support, identifiability fails already on the 2-node DAG
  $X \to B$ (`posSharpDAG`) with binary state spaces: two Bayesian networks `posSharpBN 0` and
  `posSharpBN 1` sharing the deterministic prior $P(X = 0) = 1$, $P(X = 1) = 0$ and the same
  conditional $P(B \mid X = 0) = (\frac{1}{2}, \frac{1}{2})$, while differing on the zero-mass
  branch $P(B = b \mid X = 1) = 1$ ($b \in \{0, 1\}$), yield identical observational states on
  Eq. (15) but distinct post-cut states at $(X, B) = (1, 1)$ ($0$ vs. $\frac{1}{2}$).
- **Formalization**: Theorem 8.1 is formalized with the explicit hypothesis `FinStoch.FullSupport`
  on the observational state, matching Proposition 2.3 and Theorem 6.3, together with the sharpness
  witness on `posSharpDAG`.
- **Lean declarations**:
  - Theorem 8.1 for concrete Bayesian networks and general CDU functors in `BN G`:
    `Papers.arxiv_1811_08338.thm_single_intervention_bn`,
    `Papers.arxiv_1811_08338.thm_single_intervention_identifiable`,
    `Papers.arxiv_1811_08338.thm_single_intervention`.
  - Sharpness witness showing positivity cannot be omitted:
    `Papers.arxiv_1811_08338.thm_single_intervention_requires_positivity`.

---

### 3. Causal-Convexity Condition in the Semi-Markovian Converse Remark (Section 8, p. 15, `arXiv:1811.08338v2`)

- **Location**: Section 8, p. 15 (`causal-strings.tex:1294-1304`, `arXiv:1811.08338v2`).
- **Source statement**: After proving Theorem 8.1 and observing the forward implication that any
  semi-Markovian diagram of the form Eq. (15) has no confounding path between $X$ and any child of
  $X$, the prose remarks that conversely, if there is no confounding path between $X$ and any child
  of $X$, one can pull $X$'s children and all variables on confounding paths with them into the
  middle morphism $g$ to obtain the form Eq. (15).
- **Counterexample**: Consider the 4-vertex semi-Markovian DAG (`ceDAG`) with unobserved root $U$,
  observed vertices $\{Z, X, Y\}$, and directed edges
  $$U \to Z, \qquad U \to Y, \qquad Z \to X, \qquad X \to Y.$$
  Here $U$ has zero parents and two observed children $\{Z, Y\}$, $X$ has sole child $Y$, and $X$
  has no unobserved parent, so `NoConfoundingPathToChild` holds at $X$. However, $Y$ is confounded
  with $Z$ via $U$, while $Z$ is a direct parent of $X$: placing $U$ and $Z$ inside $g$ violates the
  requirement that $X$'s parents exit $f_1$ before $X$, whereas keeping $U$ in $f_1$ cannot route
  $U$ into $g : A \otimes X \to B$ because $A$ carries only observed wires. Moreover, on the
  explicit full-support binary Bayesian network `ceBN`, naturality with respect to collapsing $Z$ to
  the monoidal unit shows that no morphism $g : Z \otimes X \to Y$ in $\mathsf{Syn}_{G}$ avoiding
  coupon $X$ can depend on $Z$, whereas comb disintegration of the observed state `ceObsState`
  yields distinct conditional probabilities $P(Y=1 \mid Z=0, X=0) = \frac{11}{50}$ and
  $P(Y=1 \mid Z=1, X=0) = \frac{29}{50}$.
- **Formalization**: On a semi-Markovian DAG $(G, \mathrm{Obs})$ with $X$ observed, a combinatorial
  Eq. (15) box partition (`SynXObsPartition`) exists if and only if there is a c-closed vertex
  subset $M$ containing all observed children of $X$ (and excluding $X$) that is **disjoint from
  directed ancestors of $X$** and **causally convex** in $G$.
- **Lean declarations**:
  - Forward implication (Eq. (15) partition $\implies$ no confounding path to a child of $X$):
    `Papers.arxiv_1811_08338.noConfoundingPathToChild_of_synXObsPartition`.
  - Counterexample (both combinatorial `SynXObsPartition` and categorical `synXDiagram` on `ceBN`):
    `Papers.arxiv_1811_08338.semiMarkovian_noConfoundingPath_counterexample`.
  - Necessary and sufficient repaired characterization and non-vacuity witness:
    `Papers.arxiv_1811_08338.synXObsPartition_iff_exists_convex_cClosed`,
    `Papers.arxiv_1811_08338.semiMarkovian_convex_witness`.

## Overview & Module Layout

The formalization develops CDU (copy-discard-uniform) categories, free CDU syntactic categories,
finite stochastic matrices `ProbabilityTheory.FinStoch` inside compact-closed nonnegative real
matrices `ProbabilityTheory.MatNNReal`, functorial Bayesian network semantics, syntactic string
diagram surgery, `2`-comb factorisation, worked smoking/genotype/tar causal examples, and general
single-variable interventional identifiability.

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1811_08338/Defs.lean` | §§2–3 (Lemma 2.2, Eqs. (1)–(3)) | `OrderedDAG`, `dagSig`, `Syn G`, `FiniteBayesianNetwork`, `BN G` |
| `Papers/arxiv_1811_08338/BayesianNetwork.lean` | §3 (Proposition 3.1) | `ofCDUFunctor`, `toCDUFunctorCat_ofCDUFunctor_iso`, `strictBNEquiv` |
| `Papers/arxiv_1811_08338/WordOps.lean` | §3 | `projWire`, `extractWord`, `wordAppendSingletonIso`, strict functor helpers |
| `Papers/arxiv_1811_08338/JointDiagram.lean` | §3 | `jointDiagram`, `jointState`, `jointDist_eq_bayesianJointDist` |
| `Papers/arxiv_1811_08338/Surgery.lean` | §5 (Definition 5.1) | `synCut`, `cut`, `cut_idem_iso`, `cut_comp_self`, `jointState_cut`, `jointDist_cut_apply` |
| `Papers/arxiv_1811_08338/SmokingExample.lean` | §4 (Eqs. (5)–(7)), §5 | Naive smoking cut and latent-confounder non-identifiability (`latentSmoking_nonidentifiable`) |
| `Papers/arxiv_1811_08338/CombDisintegration.lean` | §2 (Proposition 2.3), §6 (Lemma 6.1, Definition 6.2, Theorem 6.3) | `disint_stoch_existsUnique`, `stoch_iff_discard_preserving`, `isTwoComb_iff_witness`, `thm_comb_unique_extraction`, `thm_comb_unit_left`, `thm_comb_unit_right` |
| `Papers/arxiv_1811_08338/SmokingMediated.lean` | §4 (Eq. (8)), §7 (Eq. (14)) | Mediated smoking model (`H → S → T → C`, `H → C`), `smokingCombF`, `smokingCutState_identifiable` |
| `Papers/arxiv_1811_08338/SmokingNumerical.lean` | §7 (Eq. (14)) | `realizeSmokingBN`, `smokingOmega1_cut_exact`, `smokingOmega1_cutC_exact`, `smokingOmega1Cut_first_entry_erratum`, `smokingOmega2_negligible_effect`, `smokingOmegaNull_zero_causal_effect`, `smokingOmega3_reverses_correlation` |
| `Papers/arxiv_1811_08338/SingleIntervention.lean` | §8 (Theorem 8.1, Eq. (15)) | `synXDiagram`, `synCut_map_synXDiagram`, `semXComb`, `cutCombAX`, `thm_single_intervention_bn`, `thm_single_intervention`, `thm_single_intervention_requires_positivity` |
| `Papers/arxiv_1811_08338/SemiMarkovian.lean` | §8 | `IsSemiMarkovian`, `NoConfoundingPathToChild`, `noConfoundingPathToChild_of_synXObsPartition`, `synXObsPartition_iff_exists_convex_cClosed`, `semiMarkovian_noConfoundingPath_counterexample` |

## Highlight Theorems

- **Functorial Bayesian Networks (Proposition 3.1, §3)**:
  `Papers.arxiv_1811_08338.ofCDUFunctor_toCDUFunctorCat`,
  `Papers.arxiv_1811_08338.toCDUFunctorCat_ofCDUFunctor_iso`, and
  `Papers.arxiv_1811_08338.strictBNEquiv`.
- **String Diagram Surgery & Truncated Factorization (Definition 5.1, §5)**:
  `Papers.arxiv_1811_08338.jointState_cut`, `Papers.arxiv_1811_08338.jointDist_cut_apply`,
  `Papers.arxiv_1811_08338.hasBayesianFactorization_deleteInEdges_jointDist_cut`, and surgery
  idempotence `Papers.arxiv_1811_08338.cut_idem_iso` / `Papers.arxiv_1811_08338.cut_comp_self`.
- **Disintegration & Unique `2`-Comb Extraction (Proposition 2.3 & Theorem 6.3)**:
  `Papers.arxiv_1811_08338.disint_stoch_existsUnique` and
  `Papers.arxiv_1811_08338.thm_comb_unique_extraction` (under full-support positivity of the
  joint distribution).
- **Mediated Smoking Front-Door Surgery (§7, Eq. (14))**:
  `Papers.arxiv_1811_08338.smokingCutState_identifiable` together with exact rational and rounded
  matrix evaluations in `SmokingNumerical.lean`.
- **General Single-Intervention Theorem (Theorem 8.1, Eq. (15), §8)**:
  `Papers.arxiv_1811_08338.thm_single_intervention_bn`,
  `Papers.arxiv_1811_08338.thm_single_intervention_identifiable`,
  `Papers.arxiv_1811_08338.thm_single_intervention`, and positivity sharpness
  `Papers.arxiv_1811_08338.thm_single_intervention_requires_positivity`.
- **Semi-Markovian Characterization (§8)**:
  `Papers.arxiv_1811_08338.noConfoundingPathToChild_of_synXObsPartition`,
  `Papers.arxiv_1811_08338.synXObsPartition_iff_exists_convex_cClosed`, and
  `Papers.arxiv_1811_08338.semiMarkovian_noConfoundingPath_counterexample`.
