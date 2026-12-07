# Formalization of Bojańczyk & Klin (`arXiv:1804.06667`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mikołaj Bojańczyk and Bartek Klin, *"A non-regular language of infinite trees that is recognizable by a sort-wise finite algebra"* (`arXiv:1804.06667`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *A non-regular language of infinite trees that is recognizable by a sort-wise finite algebra*
- **Author(s)**: Mikołaj Bojańczyk, Bartek Klin
- **Copyright**: Copyright © 2018 Mikołaj Bojańczyk, Bartek Klin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.06667 (`arXiv:1804.06667v4`); DOI: https://doi.org/10.23638/LMCS-15(4:11)2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper investigates whether finiteness conditions on $\omega$-clones (the Eilenberg–Moore algebras of the clone monad $\mathsf{C}$ on ranked sets) characterize regular languages of infinite trees:

1. **Foundations (`Trees.lean`, `Flattening.lean`, `OmegaClone.lean`)**: Formalizes ranked sets, possibly infinite ordered ranked trees (`RankedTree`), regular trees (`RankedTree.IsRegularTree`), terms with ports (`PreTerm`, `Clone`), path-based flattening (`PreTerm.flatten`, `Clone.mu`, Remark `rem:flat`), all monad laws for `Clone`, $\omega$-clones (`OmegaClone`), homomorphisms, free $\omega$-clones (`freeOmegaClone`), recognizability (`OmegaClone.Recognizes`), finite generation (`OmegaClone.IsFinitelyGenerated`), the Eilenberg–Moore quotient lemma (`OmegaClone.ofSurj`), and the observation that any $\omega$-clone with an element of rank $\ge 2$ cannot be globally finite (`OmegaClone.not_isFiniteRanked_of_exists_rank_gt_one`).
2. **Parity Games, Parity Automata, and Theorem 1 (`ParityGames.lean`, `ParityAutomata.lean`, `ProfileGame.lean`, `RegularOmegaClone.lean`)**: Formalizes Zielonka's positional determinacy theorem for parity games with bounded priorities over arbitrary vertex types, nondeterministic parity tree automata (`ParityTreeAutomaton`, Definition `def:npa`), Rabin's Basis Theorem (`regular_nonempty_contains_regular_tree`), and a complete self-contained proof of **Theorem 1** (`regular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone`). In the full proof of Theorem 1, run profiles are represented as upward-closed sets of port-triple constraints (`termProfile`) and composed via a two-player composition parity game (`compGame`) using positional determinacy.
3. **Densely Antiregular Trees and Counterexample $\omega$-Clone (`DenselyAntiregular.lean`, `FlatteningLemmas.lean`, `Classification.lean`, `CounterexampleClone.lean`)**: Formalizes the binary alphabet `BinSym = {a, b}`, antiregular and densely antiregular trees, **Lemmas 1–6**, **Corollary 1**, the rank-wise finite carrier `CounterexampleCarrier`, the decision-diagram product `counterexamplePr`, the resulting rank-wise finite, finitely generated $\omega$-clone `counterexampleOmegaClone`, and the paper's main theorem (`exists_nonregular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone`).

## Formalized Results

Every compiled definition, remark, lemma, theorem, and corollary of `main.tex` is formalized in `namespace Papers.arxiv_1804_06667`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. 1 (`def:npa`, lines 149–160) | `ParityTreeAutomaton`, `ParityTreeAutomaton.Run`, `IsRegularTreeLanguage` | `ParityAutomata.lean` |
| Rabin's Basis Theorem (line 165) | `ParityTreeAutomaton.regular_nonempty_contains_regular_tree`, `IsRegularTreeLanguage.exists_regularTree` | `ParityAutomata.lean` |
| Clone monad & Remark 1 (`rem:flat`, lines 182–228) | `Clone`, `Clone.map`, `Clone.eta`, `Clone.mu`, `PreTerm.flatten`, `Clone.mu_eta`, `Clone.mu_map_eta`, `Clone.mu_mu` | `Trees.lean`, `Flattening.lean` |
| $\omega$-clones & free $\omega$-clone (lines 232–263) | `OmegaClone`, `OmegaCloneHom`, `freeOmegaClone`, `freeOmegaCloneLift`, `OmegaClone.Recognizes` | `OmegaClone.lean` |
| No finite $\omega$-clone of rank $\ge 2$ (line 264) | `OmegaClone.not_isFiniteRanked_of_exists_rank_gt_one` | `OmegaClone.lean` |
| **Theorem 1** (`thm:regular-algebra-languages`, lines 270–280) | `regular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone` | `RegularOmegaClone.lean` |
| **Lemma 1** (`lem:exist-antiregular`, lines 296–301) | `palindromeTree`, `isAntiregular_palindromeTree`, `exists_antiregular` | `DenselyAntiregular.lean` |
| **Lemma 2** (`lem:densely-antiregular-is-not-regular`, lines 307–312) | `denselyAntiregularLang_not_regular` | `DenselyAntiregular.lean` |
| Four-kind classification & finiteness of Kind 4 (lines 314–342) | `TermKind`, `termKind`, `kind4_node_length_lt`, `finite_kind4_terms`, `termKind_zero_eq_kind2_iff` | `DenselyAntiregular.lean` |
| **Lemma 3** (`lem:flattening-subtree`, lines 348–354) | `flattening_subtree` (repaired), `flattening_subtree_trichotomy`, `flattening_subtree_port_leaf_counterexample` | `FlatteningLemmas.lean` |
| **Lemma 4** (`lem:has-a-leaf`, lines 365–371) | `every_subtree_hasPort_flatten_iff` | `FlatteningLemmas.lean` |
| **Lemma 5** (`lem:port-twice`, lines 378–384) | `port_occurs_twice_flatten_iff` | `FlatteningLemmas.lean` |
| **Lemma 6** (`lem:antiregular`, lines 395–405) | `ConditionII`, `isDenselyAntiregular_flatten_iff`, `isDenselyAntiregular_mu_zero_iff` | `FlatteningLemmas.lean` |
| **Corollary 1** (`cor:classification`, lines 414–460) | `classification_a`–`classification_g`, `classification_exhaustive` | `Classification.lean` |
| Quotient algebra lemma (lines 501–506) | `OmegaClone.ofSurj`, `OmegaClone.homOfSurj` | `OmegaClone.lean` |
| Counterexample $\omega$-clone & finite generation (lines 482–508) | `counterexampleOmegaClone`, `counterexampleOmegaClone_rankWiseFinite`, `counterexampleOmegaClone_generated_by_rank_le_two`, `counterexampleOmegaClone_isFinitelyGenerated`, `counterexampleOmegaClone_recognizes_denselyAntiregularLang` | `CounterexampleClone.lean` |
| **Main Theorem** (Abstract, Section 4, line 510) | `exists_nonregular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone` | `CounterexampleClone.lean` |
| Concrete non-vacuity witnesses | `palindromeTree_mem_denselyAntiregularLang`, `constATree_not_mem_denselyAntiregularLang`, `isRegularTreeLanguage_singleton_constATree` | `CounterexampleClone.lean` |

## Formalization Notes

- **Lemma 3 (`lem:flattening-subtree`, `main.tex:348-354`, `arXiv:1804.06667`)**: The statement in the source preprint asks that every subtree $s$ of the flattening of $t \in \mathsf{C}(\mathsf{C}\{a,b\})$ either `(A)` occurs as a subtree of some node label of $t$, or `(B)` contains the flattening of $t|_v$ as a proper subtree for some node $v$ of $t$. When $s$ is a single port leaf inherited directly from a port leaf of $t$ (corresponding to the final sentence of Remark `rem:flat`, where $v_k$ is a port in $t$), neither `(A)` nor `(B)` holds in general: `Papers.arxiv_1804_06667.flattening_subtree_port_leaf_counterexample` constructs an explicit rank-3 composite term $t = a(\mathrm{port}\;2, a(\mathrm{port}\;0, \mathrm{port}\;1)) \in \mathsf{C}(\mathsf{C}\{a,b\})_3$ whose flattened subtree at `[0]` is the single port leaf `PreTerm.singlePort 2` (which has no proper subtrees, while every node label of $t$ has rank `2` and therefore cannot contain port `2`). All downstream applications of Lemma 3 in Lemmas 4–6 and Corollary 1 invoke it solely on port-free subtrees, whose roots are never ports. The formalization records both the sharp repaired statement `Papers.arxiv_1804_06667.flattening_subtree` (adding the hypothesis `PreTerm.RootNotPort s`) and the unrestricted three-way trichotomy `Papers.arxiv_1804_06667.flattening_subtree_trichotomy` (adding the single-port-leaf case `(C)`), and proves all downstream results cleanly from them.
