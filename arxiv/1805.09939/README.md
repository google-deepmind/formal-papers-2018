# Formalization of `arXiv:1805.09939v3` — *An application of normaloid operators*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Abderrahim Baghdad and Mohamed Chraibi Kaadoud, *An application of normaloid
  operators* (arXiv record title: *Closed numerical ranges*,
  [arXiv:1805.09939v3](https://arxiv.org/abs/1805.09939v3))
- **Source**: `main.tex` (`arXiv:1805.09939v3`, updated 2019-01-24)
- **Lean module root**: `Papers.arxiv_1805_09939` (`Papers/arxiv_1805_09939/*.lean`)
- **Supporting modules**:
  - `TauCeti.Analysis.Normed.Lp.Diagonal.Basic`
  - `PaperLib.Analysis.InnerProductSpace.NormEquality`
  - `PaperLib.Analysis.InnerProductSpace.NumericalRange`
  - `PaperLib.Analysis.NormaloidOperator.Basic`
- **Scope & Axioms**: Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering every
  definition, lemma, theorem, corollary, and remark in the compiled LaTeX source with zero custom
  axioms or unproved assumptions.

## Formalization Notes

All main theorem, lemma, corollary, and remark statements in `main.tex` (`arXiv:1805.09939v3`)
hold as stated under the paper's standing assumption that the complex Hilbert space $\mathcal{H}$
is nontrivial ($\mathcal{H} \neq \{0\}$, so $W(A)$ is nonempty). Two minor proof-step
discrepancies occur in Section 2 of the compiled LaTeX source; each is illustrated by a compiling
Lean witness on `EuclideanSpace ℂ (Fin 2)` and handled cleanly in
`PaperLib/Analysis/InnerProductSpace/NormEquality.lean` and
`Papers/arxiv_1805_09939/NormaloidChar.lean`.

### 1. Theorem 2.3, direction $(1) \Rightarrow (2)$ (`main.tex`, lines 233–234)

- **Source passage**: The proof assumes $A \in \mathcal{B}(\mathcal{H})$ is normaloid and applies
  Lemma 2.2 to $K = \overline{W(A)}$ to obtain a nonzero scalar $\lambda \in \overline{W(A)}$ with
  $|\lambda| = w(A)$ and $\|A + \lambda I\| = \|A\| + |\lambda|$.
- **Note**: When $A = 0$, we have $\overline{W(0)} = \{0\}$, so $K = \{0\}$ violates the
  hypothesis $\{0\} \neq K$ of Lemma 2.2, and no nonzero $\lambda$ belongs to $\overline{W(0)}$.
  Nevertheless, Theorem 2.3 itself remains valid for $A = 0$ on any nontrivial Hilbert space
  ($\|0 + \lambda I\| = |\lambda| = \|0\| + |\lambda|$ for every $\lambda \in \mathbb{C}^*$).
- **Lean witness**:
  `Papers.arxiv_1805_09939.zeroOp_isNormaloid_and_not_exists_ne_zero_mem_closure_numericalRange`
  in `Papers/arxiv_1805_09939/NormaloidChar.lean` proves that $0 \in \mathcal{B}(\mathbb{C}^2)$ is
  normaloid while $\overline{W(0)}$ contains no nonzero scalar.
- **Amended proof**: Split on $A = 0$ versus $A \neq 0$: for $A = 0$, take $\lambda = 1$ (using
  $\mathcal{H} \neq \{0\}$ so $\|I\| = 1$); for $A \neq 0$, Lemma 2.2 applies directly to
  $\overline{W(A)} \neq \{0\}$
  (`Papers.arxiv_1805_09939.exists_mem_ne_zero_closure_numericalRange_norm_add_eq_of_isNormaloid_ne_zero`
  in `Papers/arxiv_1805_09939/NormaloidChar.lean`, combined with the $A = 0$ case in
  `ContinuousLinearMap.isNormaloid_iff_exists_norm_add_smul_one_eq` in
  `PaperLib/Analysis/InnerProductSpace/NormEquality.lean`).

### 2. Corollary 2.4, converse direction (`main.tex`, lines 249–251)

- **Source passage**: Assuming $A \in \mathcal{B}(\mathcal{H})$ is not normaloid and choosing
  $\mu \in \overline{W(A)}$ maximizing $\|A\| + |\lambda|$ (so $|\mu| = w(A) < \|A\|$), the proof
  writes
  $$
    \sup_{\lambda \in \overline{W(A)}} \|A + \lambda\| = \|A\| + |\mu| < 2\|A\|.
  $$
- **Note**: The intermediate equality `$=$` is false for every non-normaloid operator on a
  nontrivial complex Hilbert space: by compactness of $\overline{W(A)}$, the supremum of
  $\lambda \mapsto \|A + \lambda I\|$ is attained at some $\lambda_0 \in \overline{W(A)}$; equality
  with $\|A\| + w(A)$ would force $|\lambda_0| = w(A) > 0$ and $\|A + \lambda_0 I\| = \|A\| +
  |\lambda_0|$, which by Theorem 2.3 would make $A$ normaloid. Thus strict inequality
  $\sup_{\lambda \in \overline{W(A)}} \|A + \lambda I\| < \|A\| + |\mu| = \|A\| + w(A)$ always
  holds.
- **Lean witness**:
  `Papers.arxiv_1805_09939.jordanShiftFinTwo_not_isNormaloid_and_sSup_ne_add_numericalRadius` in
  `Papers/arxiv_1805_09939/NormaloidChar.lean` (deduced from
  `ContinuousLinearMap.jordanShiftFinTwo_sSup_norm_add_smul_one_lt` in
  `PaperLib/Analysis/InnerProductSpace/NormEquality.lean`) proves for the $2 \times 2$ nilpotent
  Jordan shift $J$ on `EuclideanSpace ℂ (Fin 2)` (where $\|J\| = 1$ and $w(J) = 1 / 2$) that $J$
  is not normaloid and $\sup_{\lambda \in \overline{W(J)}} \|J + \lambda I\| < \|J\| + w(J)$
  (hence $\neq \|J\| + w(J)$).
- **Amended proof**: Replace `$=$` with `$\le$` (or strictly `$<$`), yielding
  $\sup_{\lambda \in \overline{W(A)}} \|A + \lambda I\| < \|A\| + w(A) < 2\|A\|$ via
  `ContinuousLinearMap.sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid` in
  `PaperLib/Analysis/InnerProductSpace/NormEquality.lean`, from which
  `ContinuousLinearMap.isNormaloid_iff_sSup_norm_add_smul_one_eq` (Corollary 2.4) follows
  directly.

## Source & Attribution

- **Title**: *An application of normaloid operators* (arXiv record title: *Closed numerical ranges*)
- **Author(s)**: Abderrahim Baghdad and Mohamed Chraibi Kaadoud
- **Source**: [https://arxiv.org/abs/1805.09939v3](https://arxiv.org/abs/1805.09939v3)
  (`arXiv:1805.09939v3`, submitted 2018-05-24, updated 2019-01-24)
- **Copyright**: Copyright © 2018–2019 Abderrahim Baghdad and Mohamed Chraibi Kaadoud (retained
  by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules
  (`Papers/arxiv_1805_09939/*.lean`) and this `README.md` are a modified, adapted work generated
  autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were
  translated into Lean 4 declarations with machine-checked proofs (licensed under Apache-2.0, with
  formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies
  endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Overview

1. **Supremum Modulus & Compact Shift Additivity (`SupModulus.lean`)**:
   - Formalizes the supremum modulus $|\Delta| = \sup\{|z| : z \in \Delta\}$
     (`Papers.arxiv_1805_09939.supModulus`, Definition 2.1), its invariance under topological
     closure, and the identification $|W(A)| = |\overline{W(A)}| = w(A)$
     (`Papers.arxiv_1805_09939.supModulus_numericalRange`).
   - Proves Lemma 2.2 (`Papers.arxiv_1805_09939.exists_mem_ne_zero_supModulus_add_eq`): every
     nonempty compact subset $K \neq \{0\}$ of $\mathbb{C}$ contains $s \in K \setminus \{0\}$
     satisfying $|K + s| = |K| + |s|$.
   - Establishes Equation (1), the elementary triangle-inequality bound
     $\sup_{|\lambda| \le M_x} \sup_n |x_n + \lambda| \le 2 M_x$
     (`Papers.arxiv_1805_09939.sSup_sup_norm_add_le_two_mul`).
2. **Normaloid Operator Characterizations (`NormaloidChar.lean`, via `PaperLib.Analysis.InnerProductSpace.NormEquality`)**:
   - Formalizes and proves the Barraa–Boumazgour norm-additivity theorem on Hilbert spaces
     (`ContinuousLinearMap.norm_add_eq_add_iff_mem_closure_numericalRange` in
     `PaperLib.Analysis.InnerProductSpace.NormEquality`), specialized in
     `Papers.arxiv_1805_09939.norm_mul_norm_mem_closure_numericalRange_star_smul`
     (`NormaloidChar.lean`) to
     $|\lambda|\|A\| \in \overline{W(\overline{\lambda} A)} = \overline{\lambda}\,\overline{W(A)}$.
   - Proves Theorem 2.3 and Corollary 2.4
     (`ContinuousLinearMap.isNormaloid_iff_exists_norm_add_smul_one_eq` and
     `ContinuousLinearMap.isNormaloid_iff_sSup_norm_add_smul_one_eq` in
     `PaperLib.Analysis.InnerProductSpace.NormEquality`, together with the `supModulus`-based
     `(1) ⇒ (2)` step
     `Papers.arxiv_1805_09939.exists_mem_ne_zero_closure_numericalRange_norm_add_eq_of_isNormaloid_ne_zero`
     in `NormaloidChar.lean`):
     1. $A$ is normaloid iff $\exists \lambda \in \mathbb{C} \setminus \{0\}$ with
        $\|A + \lambda I\| = \|A\| + |\lambda|$ (on nontrivial spaces $\mathcal{H} \neq \{0\}$);
     2. $A$ is normaloid iff $\sup_{\lambda \in \overline{W(A)}} \|A + \lambda I\| = 2\|A\|$.
   - Establishes Remark 2.5 and Equation (3): attainment of $2\|A\|$ on $\overline{W(A)}$
     (`ContinuousLinearMap.exists_mem_closure_numericalRange_norm_add_smul_one_eq` in
     `PaperLib.Analysis.InnerProductSpace.NormEquality`) and equivalence with the
     norm-restricted supremum $\sup_{\lambda \in \overline{W(A)},\, |\lambda| \le \|A\|} \|A +
     \lambda I\| = 2\|A\|$
     (`Papers.arxiv_1805_09939.sSup_closure_numericalRange_norm_add_eq_filter` in
     `NormaloidChar.lean`).
   - Verifies the two proof-step notes recorded in `## Formalization Notes` via concrete operators
     on `EuclideanSpace ℂ (Fin 2)`
     (`Papers.arxiv_1805_09939.zeroOp_isNormaloid_and_not_exists_ne_zero_mem_closure_numericalRange`
     and `Papers.arxiv_1805_09939.jordanShiftFinTwo_not_isNormaloid_and_sSup_ne_add_numericalRadius`,
     the latter deduced directly from
     `ContinuousLinearMap.jordanShiftFinTwo_sSup_norm_add_smul_one_lt` in
     `PaperLib.Analysis.InnerProductSpace.NormEquality`) and proves the sharp strict inequality
     $\sup_{\lambda \in \overline{W(A)}} \|A + \lambda I\| < \|A\| + w(A)$ for every non-normaloid
     operator
     (`ContinuousLinearMap.sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid` in
     `PaperLib.Analysis.InnerProductSpace.NormEquality`).
3. **Complex Sequence Shift Supremum Identity (`SequenceIdentity.lean`)**:
   - Embeds any norm-bounded complex family (and sequence $x : \mathbb{N} \to \mathbb{C}$) into
     `ℓ^∞` and constructs the normaloid bounded diagonal operator $A_x$ on $\ell^2$ via
     `lp.diagonalCLM` (`Papers.arxiv_1805_09939.familyDiagOp`,
     `Papers.arxiv_1805_09939.seqDiagOp`), proving $w(A_x) = \|A_x\| = M_x$ and
     $\|A_x + \lambda I\| = \sup_n |x_n + \lambda|$.
   - Deduces Equation (2) and Theorem 2.6, $\sup_{\lambda \in \mathbb{C},\, |\lambda| \le M_x}
     \sup_n |x_n + \lambda| = 2 M_x$ (`Papers.arxiv_1805_09939.sSup_sup_norm_add_eq_two_mul` and
     `Papers.arxiv_1805_09939.sSup_iSup_norm_add_eq_two_mul`), along the paper's diagonal-operator
     proof.
   - Evaluates the theorem on the concrete non-constant sequence $x_n = i \frac{n}{n + 1}$ whose
     norm supremum $M_x = 1$ is unattained (`lp.skewUnattainedSeq` from
     `PaperLib.Analysis.InnerProductSpace.NormEquality`, with
     `Papers.arxiv_1805_09939.bddAbove_skewUnattainedSeq` and
     `Papers.arxiv_1805_09939.sSup_sup_norm_add_skewUnattainedSeq_eq`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Equation (1) (lines 184–186) | `SupModulus.lean` | `Papers.arxiv_1805_09939.sSup_range_norm_add_le_two_mul_of_mem`, `Papers.arxiv_1805_09939.sSup_iSup_norm_add_le_two_mul`, `Papers.arxiv_1805_09939.sSup_sup_norm_add_le_two_mul` |
| Sec. 1, Equation (2) (lines 188–190) | `SequenceIdentity.lean` | `Papers.arxiv_1805_09939.sSup_iSup_norm_add_eq_two_mul`, `Papers.arxiv_1805_09939.sSup_sup_norm_add_eq_two_mul` |
| Sec. 2, Definition 2.1 (lines 208–212) | `SupModulus.lean` | `Papers.arxiv_1805_09939.supModulus`, `Papers.arxiv_1805_09939.supModulus_def`, `Papers.arxiv_1805_09939.supModulus_closure`, `Papers.arxiv_1805_09939.supModulus_numericalRange` |
| Sec. 2, Lemma 2.2 (lines 214–219) | `SupModulus.lean` | `Papers.arxiv_1805_09939.exists_mem_ne_zero_supModulus_add_eq` |
| Sec. 2, Theorem 2.3 (lines 222–238) | `PaperLib.Analysis.InnerProductSpace.NormEquality`, `NormaloidChar.lean` | `Papers.arxiv_1805_09939.norm_mul_norm_mem_closure_numericalRange_star_smul`, `Papers.arxiv_1805_09939.exists_mem_ne_zero_closure_numericalRange_norm_add_eq_of_isNormaloid_ne_zero`, `ContinuousLinearMap.isNormaloid_iff_exists_norm_add_smul_one_eq` |
| Sec. 2, Corollary 2.4 (lines 240–251) | `PaperLib.Analysis.InnerProductSpace.NormEquality` | `ContinuousLinearMap.isNormaloid_iff_sSup_norm_add_smul_one_eq`, `ContinuousLinearMap.sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid` |
| Sec. 2, Remark 2.5 & Equation (3) (lines 253–258) | `PaperLib.Analysis.InnerProductSpace.NormEquality`, `NormaloidChar.lean` | `ContinuousLinearMap.exists_mem_closure_numericalRange_norm_add_smul_one_eq`, `Papers.arxiv_1805_09939.sSup_closure_numericalRange_norm_add_eq_filter` |
| Sec. 2, Theorem 2.6 (lines 262–284) | `SequenceIdentity.lean` | `Papers.arxiv_1805_09939.familyDiagOp`, `Papers.arxiv_1805_09939.seqDiagOp`, `Papers.arxiv_1805_09939.isNormaloid_seqDiagOp`, `Papers.arxiv_1805_09939.norm_seqDiagOp`, `Papers.arxiv_1805_09939.norm_seqDiagOp_add_smul_one`, `Papers.arxiv_1805_09939.sSup_iSup_norm_add_eq_two_mul`, `Papers.arxiv_1805_09939.sSup_sup_norm_add_eq_two_mul` |

## Building

```bash
lake build Papers.arxiv_1805_09939.SequenceIdentity
```

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_1805_09939/SupModulus.lean` | 180 |
| `Papers/arxiv_1805_09939/NormaloidChar.lean` | 214 |
| `Papers/arxiv_1805_09939/SequenceIdentity.lean` | 259 |
| **Total (`Papers/arxiv_1805_09939/*.lean`)** | **653** |
