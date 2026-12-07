# Briefly on Bottom-up (`arXiv:1807.05555`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Paola Quaglia, *"Briefly on Bottom-up"* (`arXiv:1807.05555`), covering characteristic automata, bottom-up parsing tables, all six algorithms in the paper (Algorithms 1–6), Knuth's regularity theorem for characteristic strings, the strict inclusion hierarchy $\mathrm{SLR}(1) \subset \mathrm{LALR}(1) \subset \mathrm{LR}(1)$, and full end-to-end correctness of the symbolic LALR(1) lookahead-computation pipeline (symbolic automaton construction, equation-system reduction, and DeRemer–Pennello SCC digraph traversal).

## Source & Attribution

- **Title**: *Briefly on Bottom-up*
- **Author(s)**: Paola Quaglia
- **Copyright**: Copyright © 2018 Paola Quaglia
- **Source**: https://arxiv.org/abs/1807.05555 (`arXiv:1807.05555v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than re-implementing foundational types:

- `Mathlib.Computability.ContextFreeGrammar`: `ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `Produces`, `Derives`, `language`.
- `Mathlib.Computability.DFA` & `Mathlib.Computability.RegularExpressions`: `DFA`, `Language.IsRegular` (used for Knuth's regularity theorem).
- `Mathlib.Data.ENat.Basic`: `ℕ∞` (used for the `∞` depth sentinel in Algorithm 6).
- `CslibFrontier.Algorithms.Lean.DFS.Basic`: `Edge`, `StronglyConnected` (used for SCC analysis in Algorithm 6).

## Module Architecture

All declarations live in `namespace Papers.arxiv_1807_05555` and are re-exported by [`Papers/arxiv_1807_05555.lean`](Papers/arxiv_1807_05555/):

| Module | Contents |
| :--- | :--- |
| [`Grammar.lean`](Papers/arxiv_1807_05555/Grammar.lean) | Lookaheads `T ∪ {$}`, finite least-fixed-point engine `lfpStep`/`lfpFinset`, rightmost derivations (`RightProduces`, `RightDerives`), reducedness (`IsReduced`), augmented grammar `augment`, viable prefixes, and characteristic strings. |
| [`FirstFollow.lean`](Papers/arxiv_1807_05555/FirstFollow.lean) | Relational and computable `first`, `follow`, and `Nullable` sets (`isNullable`, `firstTerms`, `firstWithLookahead`, `followSet`) with exact equivalence on reduced grammars. |
| [`Items.lean`](Papers/arxiv_1807_05555/Items.lean) | `LR0Item`, item classifications (`isInitial`, `isAccepting`, `isKernel`, `isClosure`, `isReducing`), `closure0` & Algorithm 2 (`closure0Alg`), polymorphic `LookaheadItem` (`LR1Item`, `SymbolicItem`), `prj`, `kernel`, `gotoKernel`, and `evalSymItemSet`. |
| [`Closure1.lean`](Papers/arxiv_1807_05555/Closure1.lean) | Polymorphic Algorithm 3 (`closure1`) shared by LR(1) and symbolic LALR(1) automata, projection preservation (`prj_closure1`), core uniqueness (`coreUnique_closure1`), least-fixed-point specification, and commutation with symbolic evaluation (`evalSymItemSet_closure1`). |
| [`DeRemerPennello.lean`](Papers/arxiv_1807_05555/DeRemerPennello.lean) | Computable Algorithm 6 (`traverseDeRemer`) implementing the DeRemer–Pennello SCC digraph traversal with `ℕ∞` sentinels, proved equal to the least solution (`traverseDeRemer_eq_leastSolution`). |
| [`Automata.lean`](Papers/arxiv_1807_05555/Automata.lean) | `CharacteristicAutomaton`, Definition 3.1 (`parsingTable`, `IsErrorEntry`, conflict predicates, `IsConflictFree`), Algorithm 1 (`buildStates`), `lr0Automaton` / `IsSLR1`, `lr1Automaton` / `IsLR1`, `lrm1Automaton` / `IsLALR1`, and `isLR1_of_isLALR1`. |
| [`ViablePrefix.lean`](Papers/arxiv_1807_05555/ViablePrefix.lean) | Fundamental Theorem of LR(0)-items (`mem_lr0_eval_iff_viable_prefix`), Knuth's regularity theorem (`isRegular_characteristicStrings`), Fundamental Theorem of LR(1)-items (`mem_lr1_eval_iff_viable_prefix`), lookahead bounds, and `isLALR1_of_isSLR1`. |
| [`SymbolicAutomaton.lean`](Papers/arxiv_1807_05555/SymbolicAutomaton.lean) | Computable Algorithm 4 (`buildSymbolic`), symbolic transition automaton `symAutomaton`, equation-system least solution `symLeastSol`, full invariant (`buildSymbolic_spec`), and `symbolic_states_card_eq_lr0`. |
| [`SymbolicEquiv.lean`](Papers/arxiv_1807_05555/SymbolicEquiv.lean) | Soundness and completeness of symbolic least-solution lookaheads vs. merged `LR(1)` lookaheads (`symbolic_lookahead_eq_lrm`, `symbolic_isConflictFree_iff_isLALR1`). |
| [`ReducedSystem.lean`](Papers/arxiv_1807_05555/ReducedSystem.lean) | Step 2 partition (`varsReducing`, `varsBypassing`), `val_reducing_eq`, computable Algorithm 5 (`reduceSystem`, `reduceSystem_inv`), Step 3–4 pipeline (`reducedSystemVal`, `lalr1PipelineVal`), and end-to-end equivalence (`lalr1_pipeline_isConflictFree_iff_isLALR1`). |
| [`Examples.lean`](Papers/arxiv_1807_05555/Examples.lean) | Running grammar `𝒢₁` (`grammarG1`, all counts/values from Figs. 1–4 and §§4–6), separating grammar `𝒢₂` (`grammarG2`), and strict hierarchy `slr1_ssubset_lalr1` and `lalr1_ssubset_lr1`. |

## Paper-to-Lean Coverage

| Paper Reference (`main.tex`) | Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| §2 (lines 268–326) | Reduced CFGs, rightmost derivations, augmented grammar `𝒢'`, `first` & `follow` | `RightProduces`, `RightDerives`, `IsReduced`, `augment`, `augment_language_eq`, `FirstTerm`, `Follow`, `firstTerms`, `followSet`, `mem_followSet_iff_follow` |
| §2 (lines 328–391) | LR(0)- and LR(1)-items, classifications, `kernel`, `prj`, prose claims | `LR0Item`, `isInitial`, `isAccepting`, `isKernel`, `isClosure`, `isReducing`, `isInitial_iff_isKernel_before_nil`, `isClosure_and_isReducing_iff`, `LookaheadItem`, `LR1Item`, `prj`, `kernel` |
| §3 (lines 410–465) | Viable prefixes, characteristic strings, Knuth's Regularity Theorem | `IsViablePrefix`, `IsCharacteristicString`, `characteristicStrings`, `characteristicDFA`, `isRegular_characteristicStrings` |
| §3, Def. 3.1 (lines 519–547) | Parsing table `𝒬 × (V ∪ {$})`, directives, error entries, conflicts | `TableCol`, `ParseAction`, `parsingTable`, `IsErrorEntry`, `HasShiftReduceConflict`, `HasReduceReduceConflict`, `IsConflictFree` |
| §3, Alg. 1 (lines 556–585) | Generic characteristic-automaton state construction | `statesStep`, `buildStates`, `mem_buildStates_iff` |
| §3 (lines 602–604) | Strict hierarchy `SLR(1) ⊂ LALR(1) ⊂ LR(1)` | `isLALR1_of_isSLR1`, `isLR1_of_isLALR1`, `slr1_ssubset_lalr1`, `lalr1_ssubset_lr1` |
| §3–4 (lines 614–621, 735–821, Fig. 1) | Running grammar `𝒢₁`, LR(0)-automaton counts, `= ∈ follow(R)`, `𝒢₁ ∉ SLR(1)` | `grammarG1`, `grammarG1_isReduced`, `grammarG1_lr0_P0_card`, `grammarG1_lr0_states_card`, `grammarG1_lr0_final_states_card`, `grammarG1_follow_R_eq`, `grammarG1_not_isSLR1` |
| §4, Alg. 2 (lines 633–730) | `closure₀`, LR(0)-automaton, Fundamental Theorem of LR(0)-items, SLR(1) | `closure0`, `closure0Alg`, `closure0Alg_eq_closure0`, `lr0Automaton`, `mem_lr0_eval_iff_viable_prefix`, `laSLR`, `IsSLR1` |
| §5, Alg. 3 (lines 846–1094, Fig. 2) | `closure₁`, LR(1)-automaton, Fundamental Theorem of LR(1)-items, LR(1), `𝒢₁` counts | `closure1`, `closure1_closed`, `closure1_minimal`, `lr1Automaton`, `mem_lr1_eval_iff_viable_prefix`, `laLR`, `IsLR1`, `grammarG1_lr1_states_card`, `grammarG1_lr1_final_states_card`, `grammarG1_isLR1` |
| §6 (lines 1117–1159) | `LRm(1)` merged automaton, state-count equality, `LALR(1)` | `mergeClass`, `lrm1Automaton`, `lrm1_states_card_eq_lr0`, `laLRm`, `IsLALR1` |
| §6, Alg. 4 (lines 1197–1421, Fig. 3) | Symbolic automaton & equations, least-solution equivalence with `LRm(1)` | `SymLookahead`, `SymbolicItem`, `buildSymbolic`, `buildSymbolic_spec`, `symAutomaton`, `symbolic_states_card_eq_lr0`, `symLeastSol`, `symbolic_lookahead_eq_lrm`, `symbolic_isConflictFree_iff_isLALR1` |
| §6, Step 2 & Alg. 5 (lines 1430–1480) | Partition into `Vars_b`/`Vars_r`, system reduction `RVars`/`REqs` | `varsReducing`, `varsBypassing`, `val_reducing_eq`, `reduceSystem`, `reduceSystem_inv` |
| §6, Alg. 6 (lines 1499–1562) | DeRemer–Pennello SCC digraph traversal & least-solution theorem | `DPState`, `traverseDeRemer`, `IsGraphSolution`, `traverseDeRemer_val_eq_reachInit`, `traverseDeRemer_eq_leastSolution`, `traverseDeRemer_val_eq_of_stronglyConnected` |
| §6, Step 4 (lines 1570–1727, Fig. 4) | Value expansion, end-to-end LALR(1) pipeline correctness, `𝒢₁` & `𝒢₂` | `reducedSystemVal`, `lalr1PipelineVal`, `lalr1PipelineVal_eq_symLeastSol`, `lalr1_pipeline_isConflictFree_iff_isLALR1`, `grammarG1_symbolic_spec`, `grammarG1_isLALR1`, `grammarG2`, `grammarG2_isLR1`, `grammarG2_not_isLALR1` |
