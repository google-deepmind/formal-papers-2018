# Algebraic Machine Learning (`arXiv:1803.05252v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Algebraic Machine Learning* by Fernando Martin-Maroto and Gonzalo G. de Polavieja (`arXiv:1803.05252v2`, pinned to `main.tex`).

## Formalization Notes

During formalization of `arXiv:1803.05252v2`, one informal uniqueness remark in Section 3.4 was formally refuted, four theorem/algorithm statements required explicit hypotheses or scope clarifications matching the source proofs, and six minor typographical or rounding details were noted. All core algebraic theorems, algorithms, concrete toy models, compression-error bounds, voting bounds, and $N$-Queens completion results are proved in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

### Formal Refutation

#### Section 3.4 (Memorizing and generalizing models, `main.tex:5956, 5962`)

- **Source remark** (`main.tex:5956, 5962`): States that in the dual-inversion memorizing model constructed in Section 3.4, *"for any pair of terms or constants $a$ and $b$, the relation $a < b$ holds unless $R \models \neg(a < b)$"*, and calls this model *"precisely the least-free model compatible with these axioms"*.
- **Mathematical issue**: In the presence of negative relations $R^-$, a consistent relation set $R$ need not possess a unique global least-free bounded join-semilattice model. Moreover, the constructed dual-inversion memorizing model (`dualMemorizingModel R`) need not satisfy $a \le b$ even when $R$ admits models satisfying $a \le b$.
- **Formal refutation**: `Papers.arxiv_1803_05252.leastFreeModel_nonexistence` (`Papers/arxiv_1803_05252/DualPinningAndTrace.lean`) takes $C = \mathrm{Fin}\,3$ and $R = \{\neg(c_0 \le c_1)\}$, exhibits two incomparable models `M₁, M₂` of $R$, proves that no bounded join-semilattice model of $R$ is less free than all models of $R$, and proves `¬ (dualMemorizingModel R).modelLe (singleton 2) (singleton 1)` even though `M₂` models $R$ and satisfies $c_2 \le c_1$.
- **Accurate characterization**: `Papers.arxiv_1803_05252.dualMemorizingModel_models_of_consistent` and `dualMemorizingModel_card_le` prove that `dualMemorizingModel R` satisfies all of $R$ using at most $|R^-|$ atoms whenever $R$ is consistent, and `dualMemorizingModel_modelLe_iff` gives its exact order relation ($a \le b$ iff every negative-relation right-hand side entailed by $b$ under $R^+$ is also entailed by $a$ under $R^+$). No downstream theorem depends on global least-freeness.

### Statement Clarifications and Strengthened Hypotheses

#### 1. Theorem 5 (Appendix B, `main.tex:6855-6863`)

- **Source statement** (`main.tex:6856`): Defines an atom $\phi$ as *redundant* in model $M$ if for every constant $c$ with $\phi < c$ there exists an atom $\eta < c$ in $M$ such that $\phi$ is larger than $\eta$ ($\forall d,\, (\eta < d) \Rightarrow (\phi < d)$), and asserts that $\phi$ can be eliminated without altering $M$ if and only if it is redundant.
- **Clarification**: The literal wording omits $\eta \neq \phi$. Because the atom-size preorder is reflexive, taking $\eta = \phi$ would make every atom satisfy the literal condition, even when removing $\phi$ collapses strict inequalities between terms.
- **Formal counterexample**: `Papers.arxiv_1803_05252.literallyRedundant_elim_counterexample` (`Papers/arxiv_1803_05252/CrossingAndReduction.lean`) exhibits the 2-constant model `M : AtomizedModel Bool Unit` with `constAtoms true = {()}` and `constAtoms false = ∅`, showing `M.IsLiterallyRedundant ()`, `¬ M.modelLe (singleton true) (singleton false)`, and `(M.removeAtom ()).modelLe (singleton true) (singleton false)`.
- **Formalized statement & nonempty-term guard**: The source proof at `main.tex:6863` invokes *"some other atom $\eta_c < c$"*. `AtomizedModel.IsProperlyRedundant` adds $\eta \neq \phi$, and `Papers.arxiv_1803_05252.redundantAtom_iff` proves the exact equivalence over all terms for any finite-constant atomized model (`[Finite C]`, matching the paper's standing finite-constant setting at `main.tex:6906` so pinning terms $T_\phi$ exist as finite joins). Downstream uses (`main.tex:7237, 7357`) remain valid under `IsProperlyRedundant`. In addition, `Papers.arxiv_1803_05252.redundantAtom_nonempty_iff` records the nonempty-term variant ($a \neq \bot, b \neq \bot$), which requires the explicit non-universality guard `hd : ∃ d, φ ∉ M.constAtoms d`: a universal atom present in every constant belongs to every nonempty term and can be eliminated without altering order on nonempty terms even when it is not properly redundant.

#### 2. Theorem 4 (Appendix B, `main.tex:6845-6849`)

- **Source statement** (`main.tex:6845-6847`): Asserts that if $\neg p \wedge R \Rightarrow q$, where $p, q$ are positive order relations and $R$ is a set of positive and negative order relations, then $R \Rightarrow q$.
- **Clarification**: The literal statement omits the hypothesis that $\neg p \wedge R$ is consistent (whereas the proof at `main.tex:6849` assumes *"that $\neg p \wedge R \wedge q$ has a model $M_1$"*). If $R \models p$, then $\neg p \wedge R$ is inconsistent and vacuously entails every positive relation $q$, even when $R$ is consistent and $R \not\models q$.
- **Formal counterexample**: `Papers.arxiv_1803_05252.positiveEntail_literal_counterexample` (`Papers/arxiv_1803_05252/DualPinningAndTrace.lean`) takes $C = \mathrm{Fin}\,4$, $p = (c_0, c_1)$, $q = (c_2, c_3)$, and $R = \{p\}$, proving `R.Consistent`, `EntailsPos ⟨R.pos, insert p R.neg⟩ q`, and `¬ EntailsPos R q`.
- **Formalized statement**: `Papers.arxiv_1803_05252.positiveEntail_repair` adds `(⟨R.pos, insert p R.neg⟩ : RelSet C).Consistent` and formalizes the proof via `disjointSumModel`. The positive-only Horn corollary in Section 2.9 (`main.tex:5686`) requires only that $R$ itself be consistent and is proved unconditionally in `Papers.arxiv_1803_05252.entailsPos_posOnly_of_consistent`.

#### 3. Algorithm 1 shared-constant exclusion guard (Appendix C, `main.tex:6970-6981`)

- **Source pseudocode**: In Algorithm 1, the subroutine `findStronglyDiscriminantConstant(a, b)` selects a constant $c \in \mathbf{GL}^c(a)$ with $\mathbf{Tr}(b) \not\subseteq \mathbf{GL}^a([c])$ (i.e. $\exists \zeta \in \mathbf{Tr}(b),\, [c] \notin \mathbf{GU}(\zeta)$) and adds a fresh master atom under $c$, without explicitly excluding constants shared by $b$ ($c \in \mathbf{GL}(b)$).
- **Clarification**: If $c$ also lies below $b$ in the master graph, adding a fresh master atom under $c$ intersects $\mathbf{Tr}(b)$ with $\mathbf{GL}^a([c])$ as well, which can prevent separating $\mathbf{Tr}(b)$ from $\mathbf{Tr}(a)$. The step-resolution theorem `Papers.arxiv_1803_05252.negTrace_step_resolves` (`Papers/arxiv_1803_05252/DualPinningAndTrace.lean`) makes the shared-constant exclusion guard explicit (`hncb : ¬ S.mReach (.const c) (.term b)`).

#### 4. Theorem 7 existential realizability vs. alternating loops (Appendix B, `main.tex:6895-6910`)

- **Scope clarification**: `Papers.arxiv_1803_05252.traceConsistence_of_consistent` (and its graph-extension and dual-model forms `traceConsistence_of_dual_graph`, `traceConsistence_of_dual_model` in `Papers/arxiv_1803_05252/DualPinningAndTrace.lean`) proves existential realizability of all positive and negative trace constraints for any consistent relation set $R$ via the direct graph extension `extendWithMasterAndSharedDual`, mirroring the source proof at `main.tex:6902-6910`. Algorithms 1 and 2 are formalized via their single-step progress and preservation invariants (`negTrace_step_resolves`, `posTrace_step_shrinks_deficit`, `posTrace_step_shrinks_deficit_dualEdge`), rather than a termination proof for the alternating randomized loops of Algorithms 1–2.

### Minor Typographical, Indexing, and Rounding Notes

- **Pinning-term example indices (`main.tex:5141, 5143`, Section 2.9)**: Line 5141 prints $\phi_2 < c_4$ instead of $\phi_3 < c_4$ (compare `main.tex:4533`), and line 5143 prints $\neg(c_3 < T_{\phi_3})$ instead of $\neg(c_3 < T_{\phi_2})$. Both pinning terms and relations are computed accurately in `toySparseModel_pinningTerms` (`Papers/arxiv_1803_05252/ExactAtomizationAndExamples.lean`).
- **3 × 2 CNF display connectives (`main.tex:5840-5844`, Section 3.2, Eq. (25))**: The two $\vee$ symbols joining the three 3-clause rows of Eq. (25) should be $\wedge$, matching line 5849 (*"a conjunction of 9 terms"*).
- **15 × 15 threshold rounding (`main.tex:5910-5911`, Section 3.3, Eq. (32))**: Eq. (32) prints $\log(1/1000)/\log(1 - 0.9^{15}) = 29.9$, whereas the exact value is $\approx 29.897$, yielding integer threshold $A \ge 30$ (`approx_bar_15_30_lt`, `approx_bar_15_29_gt`, `approx_bar_15_threshold_iff`).
- **$N$-Queens column constant subscript (`main.tex:6548-6549`, Section 5.4, Eq. (43))**: $C_x$ in Eq. (43) is a subscript typo for $C_y$ (written correctly as $C_y$ at `main.tex:6574`).
- **Duplicate LaTeX label (`main.tex:7071, 7086`, Appendix C)**: Algorithms 5 (*atom set reduction for the dual algebra*) and 6 (*generation of pinning terms and relations*) share the same internal LaTeX label.
- **Inverse-atom intersection notation (`main.tex:7247-7251`, Appendix D.2, Eq. (75))**: Eq. (75) writes $\bar{g}$ for the literal shared by $\bar{\phi}_{a \to b, acd \to e}$ and $\psi_{a, b \to cd}$ (and line 7251 writes *"revert $\bar{\psi}$"* for $\psi$); $\bar{\phi}$ and $\psi$ share the unnegated clause $g$ (and $\phi$ and $\bar{\psi}$ share $\bar{g}$). Formalized cleanly in `inverseAtomIntersection` via `g a b c d e = .pos c₀`.

## Source & Attribution

- **Title**: *Algebraic Machine Learning*
- **Author(s)**: Fernando Martin-Maroto, Gonzalo G. de Polavieja
- **Copyright**: Copyright © 2018 Fernando Martin-Maroto, Gonzalo G. de Polavieja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.05252 (`arXiv:1803.05252v2`); arXiv cs.LG (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and README documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Complete formalization of the deductive content of `arXiv:1803.05252v2` (with formal refutation for the Section 3.4 global least-free remark, explicit hypotheses for Theorems 4–5 and Algorithm 1, all downstream claims proved, and zero `sorry`s):
  - Core algebraic foundations (Sections 2.2–2.6, 2.9, 3.4, Appendix A): positive/negative order relations on the free join-semilattice `FreeSemilatSup C`, `AtomizedModel`, `FinAtomizedModel`, Stone-type `idealAtomSet` / `idealAtomizedModel`, `AlgebraGraphSystem`, traces, trace constraints, algebraic freedom, and pinning structures.
  - All 7 named theorems (Appendix B): Theorem 1 (`main.tex:6751-6798`, `crossingTheorem`), Theorem 2 (`main.tex:6802-6821`, `termInversion`), Theorem 3 (`main.tex:6825-6840`, `pinningFree_pos`, `pinningFree_neg`, `pinningFree_atomLarger`, `pinningFree_isFreer`, `finPinningFree`), Theorem 4 (`main.tex:6845-6849`, `positiveEntail_repair` + `positiveEntail_literal_counterexample`), Theorem 5 (`main.tex:6855-6863`, `redundantAtom_iff`, `redundantAtom_nonempty_iff` + `literallyRedundant_elim_counterexample`), Theorem 6 (`main.tex:6867-6891`, `crossingFree_strictlyLessFree`, `sparseCrossingFree_strictlyLessFree`, `crossingFree_models_iff_entailsPos`), and Theorem 7 (`main.tex:6895-6910`, `traceConsistence_of_consistent`), together with the positive-only Horn corollary (`entailsPos_posOnly_of_consistent`, Section 2.9, `main.tex:5686`).
  - All 6 algorithms (Appendix C): step/preservation invariants and constructions for Algorithms 1–2 (`negTrace_step_resolves`, `posTrace_step_shrinks_deficit`, `posTrace_step_shrinks_deficit_dualEdge`), Sparse Crossing (`sparseCrossingModel`, `sparseCrossingSystem`, `sparseCrossingGreedyList`, Algorithm 3), trace-invariant reduction (`traceReduction`, Algorithm 4), dual reduction (`dualReduction`, Algorithm 5), and pinning generation (`finPinningRelSet`, Algorithm 6), plus the iterative Full Crossing freest model (`freestPosModel`) and dual-inversion memorizing model (`dualMemorizingModel`).
  - Concrete $2 \times 2$ vertical-bar models (`toyRelSet`, `toySparseModel`, `toySparsePlusBeta_traceReduction`, `toyFourAtomModel`, `toyFreest16Model`, `toyLeastFreeModel`, Sections 2–3.4), general $M \times N$ exact atomization (`exactBarModel`, Section 3.2), and $15 \times 15$ approximate atom-count threshold (Section 3.3, Eq. (32)).
  - Compression-error theory (Section 3.5 & Appendix E): Bayes tail bounds, logarithmic atomization bounds (`log_choose_two_pow_le`, `log_choose_three_pow_le`), general/paired log-compression bounds, and $d \times d$ row-column permutation orbit refinement (`card_orbit_staircaseGridAtom`, `compression_error_bound_symmetric_grid`).
  - Multi-atomization voting and misses-cutoff classifiers (Section 4): monotonicity, zero-error separation, double-counting error bounds, and exponential/majority binomial error amplification. (Empirical MNIST and synthetic training benchmark curves in Tables 1–2 and Figures 4–9, 14–16 are computational experiments outside the deductive claims.)
  - $N$-Queens completion embedding (Section 5, `tablero8.png`): embedding over `Combinatorics.Chessboard.queenGraphFin`, non-overlapping atom forcing, general consistency from solution sets, and explicit consistency of the 2-blocked $8 \times 8$ completion at `b4, d5`.
  - Exact atomization map-index calculus and inverse-atom intersection theorem (Appendix D).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_1803_05252/Defs.lean` | Order relations, `AtomizedModel`, `idealAtomSet` / `idealAtomizedModel`, `pinningTerm`, `AlgebraGraphSystem`, `trace` |
| `Papers/arxiv_1803_05252/CrossingAndReduction.lean` | Theorems 1, 5 (repaired + counterexample), 6; Algorithms 3–5; `freestPosModel` |
| `Papers/arxiv_1803_05252/DualPinningAndTrace.lean` | Theorems 2, 3, 4 (repaired + counterexample), 7; Algorithms 1–2, 6; Section 3.4 refutation; Horn corollary |
| `Papers/arxiv_1803_05252/QueensAndCompression.lean` | Section 5 $N$-Queens completion; Section 3.5 / Appendix E compression-error bounds; Section 4 voting/misses-cutoff |
| `Papers/arxiv_1803_05252/ExactAtomizationAndExamples.lean` | $2 \times 2$ toy models, $M \times N$ exact vertical-bar model, $15 \times 15$ threshold, Appendix D map index & intersection |
| `README.md` | Scope, module map, attribution, and formalization notes |

Canonical upstream structures reused directly include `FreeSemilatSup` (`PaperLib.Order.Category.FreeSemilattice`), `Combinatorics.Chessboard.queenGraphFin` (`PaperLib.Combinatorics.Chessboard.Basic`), `Order.Ideal` (`Mathlib.Order.Ideal`), and `Digraph` / `Relation.ReflTransGen` (`Mathlib.Combinatorics.Digraph.Basic`).
