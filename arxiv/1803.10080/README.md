# A Sequent Calculus for a Semi-Associative Law (`arXiv:1803.10080v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Intermediate splitting step in the proof of Lemma 2.15

- **Source location**: `tamari-lmcs.tex` (`arXiv:1803.10080v3`, LMCS Vol. 15, Issue 1, 2019), Section 2, proof of Lemma 2.15 (lines 1035–1037).
- **Statement vs. proof**: The statement of Lemma 2.15 — that if $\partial A = \partial B$ and $\partial \Gamma = \partial \Theta$ then $(A, \Gamma) \sqcup (B, \Theta) = (A \vee B, \Gamma \sqcup \Theta)$ — is **true**, and is formalized as `Papers.arxiv_1803_10080.isLUB_cons_of_isLUB` and `Papers.arxiv_1803_10080.cons_sup_cons` in `Papers/arxiv_1803_10080/ContextJoin.lean`.
- **Discrepancy in the proof**: After reducing to a singleton upper bound $i[C]$ with $A, \Gamma \longrightarrow C$ and $B, \Theta \longrightarrow C$, the proof passes via maximal decomposition to $\psi[A], \Gamma \le \psi[C]$ and $\psi[B], \Theta \le \psi[C]$, and then asserts that $\psi[C]$ must split as $(\Delta, \Delta')$ with $\psi[A] \le \Delta$, $\psi[B] \le \Delta$, $\Gamma \le \Delta'$, and $\Theta \le \Delta'$. That intermediate splitting claim does not hold in general: an upper-bound formula $C$ can absorb the rightmost part of $\psi[A]$ together with $\Gamma$ into a single component of $\psi[C]$, preventing any prefix of $\psi[C]$ from having frontier $\partial A$.
- **Counterexample**: Take $A = B = p \bullet q$, $\Gamma = \Theta = [r]$, and $C = p \bullet (q \bullet r)$. Then:
  - $A, \Gamma \longrightarrow C$ and $B, \Theta \longrightarrow C$ both hold (by one $\bullet L$ and two $\bullet R$ steps);
  - $\psi[A], \Gamma = [p, q, r] \le [p, q \bullet r] = \psi[C]$ holds;
  - yet $\psi[C] = [p, q \bullet r]$ has block frontiers $[p]$ and $[q, r]$, so there is no decomposition $\psi[C] = \Delta, \Delta'$ with $\partial \Delta = [p, q]$ (and hence none with $\psi[A] \le \Delta$).
- **Lean verification**:
  - Formal counterexample to the intermediate splitting claim: `Papers.arxiv_1803_10080.erratum_lem_join_pair_proof_counterexample` in `Papers/arxiv_1803_10080/Variations.lean`.
  - Sound proof of Lemma 2.15: `Papers.arxiv_1803_10080.isLUB_cons_of_isLUB` in `Papers/arxiv_1803_10080/ContextJoin.lean` (established directly from maximal-decomposition atom-peeling via `Papers.arxiv_1803_10080.ContextLE.atom_cons_iff` and `Papers.arxiv_1803_10080.derivable_append_iff_tail_le_maxDecomp_tail` in `Papers/arxiv_1803_10080/Lattice.lean`, together with the self-contained recursive join construction `Papers.arxiv_1803_10080.formulaJoin` / `Papers.arxiv_1803_10080.formulaJoin_isLUB` and pushout context decomposition).

## Source & Attribution

- **Title**: A sequent calculus for a semi-associative law
- **Author**: Noam Zeilberger
- **Copyright**: Copyright © 2018–2019 Noam Zeilberger (retained by the author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/1803.10080](https://arxiv.org/abs/1803.10080) (`arXiv:1803.10080v3`, Logical Methods in Computer Science, Volume 15, Issue 1, February 5, 2019, lmcs:4406; DOI: `10.23638/LMCS-15(1:9)2019`; compiled LaTeX source `tamari-lmcs.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including all `.lean` modules under `Papers/arxiv_1803_10080/` and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original author is implied.

## Overview & Scope

This directory formalizes Noam Zeilberger's *A sequent calculus for a semi-associative law* (`arXiv:1803.10080v3`, `tamari-lmcs.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorems or conditional hypotheses. All declarations are placed inside `namespace Papers.arxiv_1803_10080`.

Every mathematical definition, proposition, lemma, theorem, worked example, and Section 1.6 calculus variation/counterexample in `tamari-lmcs.tex` (`arXiv:1803.10080v3`) is formalized unconditionally under standard Lean axioms, covering the entire mathematical content of the paper (Appendix A, *A missed connection*, consists of historical background remarks):
- soundness, completeness, focusing completeness (cut-elimination), frontier invariance, and the Coherence Theorem for the left-restricted Lambek sequent calculus (Section 1);
- the substitution order on contexts, maximal decompositions, the adjoint triple $\psi \dashv \phi \dashv i$, composition pushouts, explicit context/formula join lemmas, and bounded lattice structures on fixed-frontier formulas $\mathsf{Y}_\Omega$, unlabelled trees $\mathsf{Y}_n$, fixed-frontier contexts $\mathsf{F}(\mathsf{Y})_\Omega$, and forests $\mathsf{F}(\mathsf{Y})_{[n]}$ (Section 2);
- two-variable focused-derivation generating functions $L(z,x)$ and $R(z,x)$, functional and discrete-difference equations, Chapoton's equation for $\Phi(z,x) = R(z,x) - x$, and a self-contained proof of the Tutte–Chapoton interval count $|\mathcal{I}_n| = \frac{2(4n+1)!}{(n+1)!(3n+2)!}$ via the Brown–Tutte quadratic method and division-free Lagrange–Bürmann inversion (Section 3).

One proof-level discrepancy in Lemma 2.15 is recorded with a Lean counterexample in [Formalization Notes](#formalization-notes); the lemma statement itself holds and is proved via maximal-decomposition atom-peeling and composition pushouts.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_1803_10080`.

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1.1–1.3 Syntax, Tamari order, sequent calculus, completeness & soundness (Prop. 1.1, Thm. 1.2, Props. 1.3–1.5, Thm. 1.6, Claim 0.1) | `Papers/arxiv_1803_10080/Defs.lean` | `Formula`, `Context`, `TamariLE`, `Deriv`, `Derivable`, `completeness`, `Context.toFormula`, `Context.rightAct`, `soundness`, `derivable_singleton_iff_tamariLE` |
| §1.4–1.5 Focusing, cut-elimination, frontier invariance, Coherence Theorem (Props. 1.8, 1.10, 1.16, Thms. 1.12, 1.17, Lemmas 1.13–1.15, 1.18, Claims 0.2–0.3) | `Papers/arxiv_1803_10080/Focusing.lean` | `Deriv.IsFocused`, `FocDeriv`, `FocDerivable`, `FocDeriv.equivFocusedDeriv`, `FocDerivable.deduction`, `FocDerivable.cut`, `focusing_completeness`, `derivable_iff_frontier_eq_and_map`, `FocDeriv.instSubsingleton`, `coherence`, `TamariLE.antisymm`, `formulaFrontierOrderIsoTamariTree`, `tamariTreeOrderIsoDualBinaryTree` |
| §1.6 Dual calculus, combined `•`/`∘` cut-elimination failure, unit `I` coherence failure; §0.2, Ex. 1.11 & Ex. 2.18 worked examples; Lemma 2.15 proof counterexample | `Papers/arxiv_1803_10080/Variations.lean` | `DualDeriv`, `dualDeriv_iff_tamariLE_rev`, `biDeriv_failure_cut_elimination`, `unit_naive_coherence_counterexample`, `example_section0_2`, `example_section0_2_converse`, `example_cut_vs_focused`, `exampleJoin_eq`, `erratum_lem_join_pair_proof_counterexample` |
| §2 Substitution order, multi-cut, maximal decomposition, adjoint triple `ψ ⊣ φ ⊣ i`, bottom elements, composition pushouts (Defs. 2.1, 2.3, Props. 2.2, 2.4–2.7, 2.10–2.13) | `Papers/arxiv_1803_10080/AdjointCompositions.lean` | `ContextLE`, `ContextLE.multicut`, `Context.IsMaxDecomp`, `Formula.maxDecomp`, `adjoint_toFormula_singleton`, `adjoint_maxDecomp_toFormula`, `ListComp`, `ListComp.exists_pushout`, `ListComp.ofContext_mono` |
| §2 Fixed-frontier context poset, coarsening splits, Lemma 2.9, atom-peeling reductions | `Papers/arxiv_1803_10080/Lattice.lean` | `ContextFrontier`, `instFintypeContextFrontier`, `splitAlongCoarsening`, `isLUB_toFormula_of_isLUB_maxDecomp`, `bot_formulaFrontier_eq`, `Formula.maxDecomp_eq_atom_cons`, `ContextLE.atom_cons_iff`, `derivable_append_iff_tail_le_maxDecomp_tail` |
| §2 Recursive formula & pushout context joins, formula/tree bounded lattices (Thm. 2.17), and Lemmas 2.14–2.16 | `Papers/arxiv_1803_10080/ContextJoin.lean` | `formulaJoin`, `formulaJoin_isLUB`, `instLatticeFormulaFrontier`, `instBoundedOrderFormulaFrontier`, `instLatticeTamariTree`, `instBoundedOrderTamariTree`, `contextJoin`, `contextJoin_isLUB`, `contextJoin_eq_of_pushout`, `toFormula_contextJoin_eq`, `isLUB_cons_of_isLUB`, `cons_sup_cons`, `isLUB_relPrime_of_isLUB`, `sup_eq_singleton_of_relPrime` |
| §2 Theorem 2.17 (context/forest bounded lattices) & Remark 2.8 (restricted adjoint triples) | `Papers/arxiv_1803_10080/ContextLattice.lean` | `instLatticeContextFrontier`, `instBoundedOrderContextFrontier`, `TamariForest`, `instLatticeTamariForest`, `instBoundedOrderTamariForest`, `contextFrontierOrderIsoTamariForest`, `galoisConnection_toFormulaFrontier_embedSingleton`, `galoisConnection_maxDecompFrontier_toFormula` |
| §3 Interval enumeration, generating series `L(z,x)`, `R(z,x)`, `Φ(z,x)`, Tutte–Chapoton formula (Props. 3.1–3.3, Eqns. (3.1)–(3.4), Thm. 3.4) | `Papers/arxiv_1803_10080/Enumeration.lean` | `TamariInterval`, `seriesL`, `seriesR`, `seriesL1`, `seriesR1`, `seriesChapoton`, `coeff_seriesL1_eq_card_tamariInterval`, `seriesL_functional_eq`, `seriesR_functional_eq`, `seriesL1_eq_seriesR1`, `seriesL_discrete_diff_eq`, `chapoton_functional_eq`, `seriesR1_eq_implicitTree_poly`, `factorial_mul_card_tamariInterval`, `card_tamariInterval`, `card_tamariInterval_three`, `card_tamariInterval_four` |

## Building

```bash
lake build Papers_arxiv_1803_10080
```
