# Coalgebraic Determinization of Alternating Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Meven Bertrand and Jurriaan Rot, *Coalgebraic Determinization of Alternating Automata* (`arXiv:1804.02546`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Coalgebraic Determinization of Alternating Automata*
- **Author(s)**: Meven Bertrand, Jurriaan Rot
- **Copyright**: Copyright © 2018 Meven Bertrand, Jurriaan Rot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.02546 (`arXiv:1804.02546v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, lemmas, propositions, theorems, corollaries, and motivating examples from `main.tex` (`arXiv:1804.02546`), building directly on Mathlib's `CategoryTheory.Monad`, `CategoryTheory.Monad.Algebra`, `CategoryTheory.Monad.Adjunction`, `CategoryTheory.Adjunction`, `CategoryTheory.Endofunctor.Coalgebra`, `CategoryTheory.Limits.IsTerminal`, `PartOrd`, `UpperSet`, and `LowerSet` (where Mathlib orders `UpperSet` by reverse inclusion and `LowerSet` by inclusion, matching the paper's poset conventions).

### Modules

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_1804_02546/Defs.lean` | Product, exponential, powerset, discrete-order, stream, and Moore/deterministic automaton functors; powerset monad; adjunction `O ⊣ forget PartOrd`; exponent strength `st`; distributive laws of a monad over a functor and between two monads (Sections 2, 3.1, 3.3–3.4, 4.2). |
| `Papers/arxiv_1804_02546/Determinization.lean` | Category of coalgebras; final stream and deterministic/Moore coalgebras; NFA acceptance, subset determinization, and preservation of semantics; pointwise Eilenberg–Moore algebras; bialgebraic semantics `beh₁`; generalized determinization via distributive laws; distributive laws arising from `T`-algebras; and the correspondence theorem `beh₂ ∘ η_X = beh₁` (Section 3). |
| `Papers/arxiv_1804_02546/OrderMonads.lean` | Beck's composition of monads via distributive laws; preliminary order closure lemmas; upset and downset monads `Up` and `Dn` on `PartOrd`; isomorphism `Dn ∘ O ≅ P`; the distributive law `λ : Dn Up ⟹ Up Dn`; and the composite monad `Up Dn` (Section 4.2, Appendices A.1–A.3). |
| `Papers/arxiv_1804_02546/AlternatingAutomata.lean` | Monad–adjunction recalls; the alternating monad `Alt = U ∘ Up ∘ Dn ∘ O` with explicit unit/multiplication diagrams and set-theoretic formulas; the `Alt`-algebra `(2, β)` and its isomorphism with `(Alt ∅, μ_∅)`; soundness of bialgebraic and determinization semantics for alternating automata; and concrete non-degenerate witnesses (Sections 4.1–4.3, Appendix A.4). |
| `Papers/arxiv_1804_02546.lean` | Root umbrella module re-exporting the package. |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_1804_02546`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Prop. "Adjunction for `O`" (Sec. 2.2, L487) | `discreteForgetAdj`, `discreteForgetAdj_unit_app`, `discreteForgetAdj_counit_app_apply` |
| Prop. "Category of coalgebras" (Sec. 3.1, L545) | `coalgebraCategory` (Mathlib `Category (Endofunctor.Coalgebra F)`) |
| Ex. "Final stream system" (Sec. 3.1, L560) | `finalStreamCoalg`, `streamBeh`, `isTerminal_finalStreamCoalg` |
| Ex. "Final deterministic automaton" (Sec. 3.1, L566) | `finalMooreCoalg`, `finalDetCoalg`, `mooreBeh`, `isTerminal_finalMooreCoalg`, `isTerminal_finalDetCoalg` |
| Thm. "Preservation of the semantics" (`\label{pressem}`, Sec. 3.2, L608) | `nfa_determinize_preserves_semantics` |
| Prop. "Pointwise Eilenberg–Moore algebra" (Sec. 3.3, L662) | `pointwiseAlgebra` |
| Thm. "Bialgebraic semantics" (Sec. 3.3, L672) | `bialgebraicSemantics`, `bialgebraicSemantics_comm`, `existsUnique_bialgebraicSemantics` |
| Ex. "Universal and existential NFAs" (Sec. 3.3, L689) | `powersetMaxAlgebra`, `powersetMinAlgebra` |
| Thm. "Determinization via a distributive law" (Sec. 3.4, L715) | `determinizeCoalg`, `determinizeCoalg_unit_comp` |
| Cor. "Semantics via final coalgebra" (Sec. 3.4, L727) | `existsUnique_determinizeBeh`, `determinizeBeh_outer_comm` |
| Prop. "Distributive law arising from an algebra" (Sec. 3.4, L737) | `distributiveLawOfAlgebra` |
| Ex. "Correspondence with concrete determinization" (Sec. 3.4, L745) | `determinizeCoalg_powersetMax_eq_determinizeNFA` |
| Thm. "Correspondence of the two semantics" (Sec. 3.4, L753) | `determinizeBeh_isAlgebraHom`, `determinizeBeh_comp_unit_eq_bialgebraicSemantics` |
| Prop. "Composition of monads" (Sec. 4.2, L828) | `MonadDistributiveLaw.compMonad` |
| Prop. "Downwards closed sets of a discrete order" (Sec. 4.2, L923) | `isLowerSet_discreteOrder`, `discreteCompDownsetIsoPowerset` |
| Thm. "Distributive law" (Sec. 4.2, L934 & App. A.3, L1132) | `dnUpDistLawApp`, `dnUpDistributiveLaw` |
| Cor. "Monad structure for `Up Dn`" (Sec. 4.2, L947) | `upDnMonad` |
| Thm. "Monad structure for `Alt`" (Sec. 4.2, L959 & App. A.4, L1322) | `altAdjunction`, `altMonad`, `altMonad_η_app`, `altMonad_μ_app`, `mem_altMonad_η_iff`, `mem_altMonad_μ_iff` |
| Prop. "Algebra for `Alt`" & free algebra note (Sec. 4.3, L989 & L1002) | `altBoolAlgebra`, `altBoolAlgebraIsoFreeEmpty` |
| Induced semantics & soundness (Sec. 4.3, L1005–1018) | `pointwise_altBoolAlgebra_eq_true_iff`, `altBialgebraicSemantics_nil`, `altBialgebraicSemantics_cons`, `altBialgebraicSemantics_eq_true_iff_altAccepts`, `altDeterminize_preserves_semantics` |
| Lem. "Downwards closure and union" (`\label{closun}`, App. A.1, L1049) | `sUnion_lowerClosure_eq_sUnion` |
| Lem. "Order closure and direct image" (`\label{closim}`, App. A.1, L1054) | `upperClosure_image_upperClosure`, `lowerClosure_image_lowerClosure` |
| Lem. "Upwards closure and intersection" (`\label{closint}`, App. A.1, L1059) | `forall_mem_upperClosure_inter_nonempty_iff` |
| Prop. "Upset monad" & Prop. "Downset monad" (App. A.2, L1066 & L1114) | `upsetFunctor`, `upsetMonad`, `downsetFunctor`, `downsetMonad` |
| Thm. `\label{MonAdj}`, Prop. `\label{AdjMon}`, Prop. `\label{CompAdj}` (App. A.4, L1289–1319) | `monadOfAdjunction`, `adjunctionOfMonad`, `adjunctionOfMonad_toMonadIso`, `compAdjunction`, `compAdjunction_unit_app`, `compAdjunction_counit_app` |

## Concrete Witnesses

- `exampleAltAutomaton`, `exampleAltAutomaton_determinize_accepts_iff`, `exampleAltAutomaton_concrete_words`: formalizes the paper's 5-state alternating automaton (Example, Section 4.1) over `{a, b}` with non-trivial 2-element forks `{q₁, q₃}` and `{q₂, q₄}` from `q₀`, proving that its coalgebraic determinization accepts exactly the nonempty words with equal parity of `a` and `b` (accepting `"aa"` and `"ab"`, rejecting `"a"` and `""`).
- `dnUpDistLawApp_bool_nontrivial`: evaluates `λ` on the non-discrete poset `Bool` (`false < true`), producing a nontrivial upset of downsets.
- `naive_card_one_not_natural`: confirms the Section 4.2 remark that the naive exact-cardinality-1 DNF-to-CNF map on `P P` is not natural.

## Design Notes

- **Canonical type-theoretic representation of `Dn ∘ O = P`**: In Lean, `LowerSet (discreteOrderFunctor.obj X)` bundles a `Set X` with a proof of `IsLowerSet`, whereas `powersetPosetFunctor.obj X` has carrier `Set X`. Both the set-level equality (`isLowerSet_discreteOrder`: every subset is downward-closed) and the functor-level natural isomorphism (`discreteCompDownsetIsoPowerset : discreteOrderFunctor ⋙ downsetFunctor ≅ powersetPosetFunctor`) are formalized, along with `altFunctorIsoUUpPowerset : altFunctor ≅ powersetPosetFunctor ⋙ upsetFunctor ⋙ forget PartOrd`.
- **Natural generality for Moore outputs**: The bialgebraic semantics, algebra-induced distributive law, and semantics correspondence results in `Determinization.lean` hold for any `T`-algebra `(B, β)` on `Type u` and `mooreFunctor B A`; setting `B = Bool` recovers `detFunctor A` and `finalDetCoalg A` directly.
