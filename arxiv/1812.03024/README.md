# Formalization of `arXiv:1812.03024` — *Dickson's Lemma, Higman's Theorem and Beyond: a survey of some basic results in order theory*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source: `main.tex` (`arXiv:1812.03024`, submitted 2018-12-07; published in
*Expositiones Mathematicae* 38 (2020), 537–547).

### 1. Section 2, opening remark (lines 274–276): "every finite subset" vs. "every nonempty subset"

- **Compiled source statement** (`main.tex`, lines 274–276):
  > It can easily be shown, using, however, some form of the axiom of choice, that a partially
  > ordered set $(A, \le)$ has no descending chain if and only if every finite subset $X$ of $A$
  > contains a minimal element.
- **Note**: In every partially ordered set $(A, \le)$, every nonempty *finite* subset $X$
  contains a minimal element automatically, regardless of whether $(A, \le)$ has an infinite
  descending chain. The intended characterization of well-foundedness (absence of descending
  chains) is that every **nonempty** subset $X \subseteq A$ contains a minimal element. (Indeed,
  the paper itself applies the nonempty-subset form in Lemma 3.3 and Section 5 to potentially
  infinite sets $S_j$.)
- **Counterexample in Lean** (`Papers/arxiv_1812_03024/OrderBasics.lean`):
  `Papers.arxiv_1812_03024.int_finite_nonempty_exists_minimal_and_exists_descendingChain` proves
  on $(\mathbb{Z}, \le)$ that every nonempty finite subset of $\mathbb{Z}$ has a minimal element
  while $i \mapsto -i$ is an infinite descending chain in $(\mathbb{Z}, \le)$.
- **Amended statement in Lean** (`Papers/arxiv_1812_03024/OrderBasics.lean`):
  `Papers.arxiv_1812_03024.no_descendingChain_iff_forall_nonempty_exists_minimal` proves that a
  partially ordered set $(A, \le)$ has no descending chain if and only if every nonempty subset
  $X \subseteq A$ contains a minimal element.

### Minor typographical notes (not mathematical discrepancies)

For completeness, the following harmless typesetting slips in `main.tex` are resolved quietly in
the formalization:

- Section 4 (lines 385, 417): the proof headers reference the item labels of Theorem 1.2(1) and
  Theorem 1.2(2) where Theorem 1.1(1) and Theorem 1.1(2) are proved.
- Section 5, Lemma 5.1 (line 564): states "let $a \in X$" where $a \in A$ is intended (since
  $a^{-1} X$ is defined for $a \in A$ at line 551 and used as a letter throughout the proof).

## Source & Attribution

- **Title**: *Dickson's Lemma, Higman's Theorem and Beyond: a survey of some basic results in order theory*
- **Author(s)**: Erhard Aichinger, Florian Aichinger
- **Copyright**: Copyright © 2018 Erhard Aichinger and Florian Aichinger (retained under the source license)
- **Source**: [https://arxiv.org/abs/1812.03024](https://arxiv.org/abs/1812.03024) (`arXiv:1812.03024v1`, submitted 2018-12-07; published in *Expositiones Mathematicae* 38 (2020), 537–547, DOI `10.1016/j.exmath.2019.05.003`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is provided as-is and without warranties as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1812_03024/`, together with `README.md`, are an AI-generated formalization adapted from the source preprint (mathematical definitions, theorems, and proofs translated and formalized in Lean 4). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Lean module root**: `Papers.arxiv_1812_03024` (`Papers/arxiv_1812_03024/{OrderBasics,Dickson,Higman,QuasiEmbeddings}.lean`)
- **Scope**: Formalizes all definitions, lemmas, corollaries, and theorems across Sections 1–6 of `main.tex`, including both proofs of Theorem 1.1 (the direct Ramsey proof in Section 4 and the Higman/quasi-embedding proof in Section 6), the Nash-Williams minimal bad sequence and `Som(X)` proofs of Theorem 1.2 (Section 5), and the quasi-embedding proof of Theorem 1.3 for the first-occurrence marked word ordering `≤_E` (Section 6).
- **Foundational basis**: Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or open-conjecture hypotheses. Infinite Ramsey's theorem (cited in Section 1 from Ramsey 1929) is proved from first principles directly over Mathlib in `OrderBasics.lean`.

## Mathematical Overview

1. **Order-Theoretic Preliminaries and Bad Sequences (`OrderBasics.lean`)**:
   - Proves tuple-form Infinite Ramsey's theorem (`Papers.arxiv_1812_03024.exists_strictMono_tuple_color`) over Mathlib's `Filter.hyperfilter ℕ`.
   - Defines incomparability (`Papers.arxiv_1812_03024.Incomp`), infinite descending and ascending chains (`Papers.arxiv_1812_03024.IsDescendingChain`, `Papers.arxiv_1812_03024.IsAscendingChain`), antichain sequences (`Papers.arxiv_1812_03024.IsAntichainSeq`), subsequences (`Papers.arxiv_1812_03024.IsSubseq`), good and bad sequences (`Papers.arxiv_1812_03024.IsGoodSeq`, `Papers.arxiv_1812_03024.IsBadSeq`), the inclusion-ordered poset of upward closed subsets `Papers.arxiv_1812_03024.UpwardClosed A` (order-isomorphic to `(UpperSet A)ᵒᵈ`), and upward closure `Papers.arxiv_1812_03024.upwardClosure`.
   - Proves the four-way Ramsey subsequence dichotomy (`Papers.arxiv_1812_03024.exists_subseq_const_or_chain_or_antichain`), equivalence of good sequences with the absence of descending chains and antichains (`Papers.arxiv_1812_03024.forall_isGoodSeq_iff_no_desc_no_antichain`), existence of Nash-Williams minimal bad sequences (`Papers.arxiv_1812_03024.exists_isMinimalBadSeq`) and dual maximal co-bad sequences (`Papers.arxiv_1812_03024.exists_maximal_coBadSeq`), and equivalence with the ascending chain condition on upward closed sets (`Papers.arxiv_1812_03024.no_desc_and_no_antichain_iff_no_asc_upwardClosed`).
2. **Dickson's Ordering (`Dickson.lean`)**:
   - Proves Theorem 1.1(1) (`Papers.arxiv_1812_03024.dickson_no_desc_no_antichain`) directly via `2`-subset Ramsey coloring on `(Fin m → ℕ, ≤)`.
   - Defines the antitone height function `Papers.arxiv_1812_03024.upwardClosedHeight` ($\Phi_F : \mathbb{N}_0^{m-1} \to \mathbb{N}_0 \cup \{\infty\}$) and proves Theorem 1.1(2) (`Papers.arxiv_1812_03024.dickson_upwardClosed_no_asc_no_antichain`) directly via `3`-subset Ramsey coloring.
3. **Higman's Ordering (`Higman.lean`)**:
   - Defines the recursive word-embedding relation `Papers.arxiv_1812_03024.WordEmbed`, proves its equivalence with `List.Sublist` (`Papers.arxiv_1812_03024.wordEmbed_iff_sublist`), and equips `Papers.arxiv_1812_03024.EmbedWord A` with the partial order `≤_e`.
   - Proves Theorem 1.2(1) (`Papers.arxiv_1812_03024.higman_no_desc_no_antichain`) via minimal bad sequences, defines left quotients `Papers.arxiv_1812_03024.leftQuotWord` ($a^{-1} X$) and starting letters of minimal elements `Papers.arxiv_1812_03024.som` ($\mathrm{Som}(X)$), proves all three parts of Lemma 5.1 (`Papers.arxiv_1812_03024.le_leftQuotWord`, `Papers.arxiv_1812_03024.lt_leftQuotWord_of_mem_som`, `Papers.arxiv_1812_03024.le_of_forall_mem_som`), and proves Theorem 1.2(2) (`Papers.arxiv_1812_03024.higman_upwardClosed_no_asc_no_antichain`) via maximal co-bad sequences and `2`-subset Ramsey coloring.
4. **Quasi-Embeddings and the Ordering `≤_E` (`QuasiEmbeddings.lean`)**:
   - Defines quasi-embeddings (`Papers.arxiv_1812_03024.IsQuasiEmbedding`), proves Lemma 6.2 (`Papers.arxiv_1812_03024.IsQuasiEmbedding.exists_antichain`, `Papers.arxiv_1812_03024.IsQuasiEmbedding.exists_antichain_or_desc`), Lemma 6.3 (`Papers.arxiv_1812_03024.isQuasiEmbedding_upwardClosedMap`), and Corollary 6.4 (`Papers.arxiv_1812_03024.IsQuasiEmbedding.no_chains_and_antichains`).
   - Constructs the quasi-embedding `Papers.arxiv_1812_03024.natVecToEmbedWord` ($x \mapsto 1^{x_1} \cdots m^{x_m}$) to obtain the second proof of Theorem 1.1 (`Papers.arxiv_1812_03024.dickson_thm_via_higman`).
   - Defines the first-occurrence marking `Papers.arxiv_1812_03024.firstOccMark` ($\varphi$), letter set `Papers.arxiv_1812_03024.letterSet` ($S(u)$), the marked word poset `Papers.arxiv_1812_03024.MarkedWord A` ($(A^*, \le_E)$), and the fibered poset `Papers.arxiv_1812_03024.FiberedWord A` ($B^* \times \mathcal{P}(A)$), proving Theorem 1.3 (`Papers.arxiv_1812_03024.markedWord_thm`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Defs. (lines 124–138) | `OrderBasics.lean` | `Papers.arxiv_1812_03024.Incomp`, `Papers.arxiv_1812_03024.IsDescendingChain`, `Papers.arxiv_1812_03024.IsAscendingChain`, `Papers.arxiv_1812_03024.IsAntichainSeq`, `Papers.arxiv_1812_03024.UpwardClosed`, `Papers.arxiv_1812_03024.upwardClosure` |
| Sec. 1, Ramsey's Theorem (lines 248–253) | `OrderBasics.lean` | `Papers.arxiv_1812_03024.exists_strictMono_tuple_color` |
| Sec. 1 & 4, Theorem 1.1 | `Dickson.lean` | `Papers.arxiv_1812_03024.dickson_no_desc_no_antichain`, `Papers.arxiv_1812_03024.upwardClosedHeight`, `Papers.arxiv_1812_03024.dickson_upwardClosed_no_asc_no_antichain`, `Papers.arxiv_1812_03024.dickson_thm` |
| Sec. 1 & 5, Theorem 1.2 | `Higman.lean` | `Papers.arxiv_1812_03024.WordEmbed`, `Papers.arxiv_1812_03024.EmbedWord`, `Papers.arxiv_1812_03024.higman_no_desc_no_antichain`, `Papers.arxiv_1812_03024.higman_upwardClosed_no_asc_no_antichain`, `Papers.arxiv_1812_03024.higman_thm` |
| Sec. 1 & 6, Theorem 1.3 | `QuasiEmbeddings.lean` | `Papers.arxiv_1812_03024.firstOccMark`, `Papers.arxiv_1812_03024.letterSet`, `Papers.arxiv_1812_03024.MarkedWord`, `Papers.arxiv_1812_03024.FiberedWord`, `Papers.arxiv_1812_03024.markedWord_no_desc_no_antichain`, `Papers.arxiv_1812_03024.markedWord_upwardClosed_no_asc_no_antichain`, `Papers.arxiv_1812_03024.markedWord_thm` |
| Sec. 2, opening remark (lines 274–276) | `OrderBasics.lean` | `Papers.arxiv_1812_03024.no_descendingChain_iff_forall_nonempty_exists_minimal`, `Papers.arxiv_1812_03024.int_finite_nonempty_exists_minimal_and_exists_descendingChain` |
| Sec. 2, Lemma 2.1 | `OrderBasics.lean` | `Papers.arxiv_1812_03024.IsSubseq`, `Papers.arxiv_1812_03024.exists_subseq_const_or_chain_or_antichain` |
| Sec. 3, Definition 3.1 & Lemma 3.2 | `OrderBasics.lean` | `Papers.arxiv_1812_03024.IsGoodSeq`, `Papers.arxiv_1812_03024.IsBadSeq`, `Papers.arxiv_1812_03024.forall_isGoodSeq_iff_no_desc_no_antichain`, `Papers.arxiv_1812_03024.wellQuasiOrderedLE_iff_no_desc_no_antichain` |
| Sec. 3, Lemma 3.3 | `OrderBasics.lean` | `Papers.arxiv_1812_03024.IsMinimalBadSeq`, `Papers.arxiv_1812_03024.exists_isMinimalBadSeq`, `Papers.arxiv_1812_03024.exists_maximal_coBadSeq` |
| Sec. 3, Lemma 3.4 | `OrderBasics.lean` | `Papers.arxiv_1812_03024.no_desc_and_no_antichain_iff_no_asc_upwardClosed` |
| Sec. 5, Lemma 5.1 | `Higman.lean` | `Papers.arxiv_1812_03024.leftQuotWord`, `Papers.arxiv_1812_03024.som`, `Papers.arxiv_1812_03024.le_leftQuotWord`, `Papers.arxiv_1812_03024.lt_leftQuotWord_of_mem_som`, `Papers.arxiv_1812_03024.le_of_forall_mem_som` |
| Sec. 6, Definition 6.1 & Lemma 6.2 | `QuasiEmbeddings.lean` | `Papers.arxiv_1812_03024.IsQuasiEmbedding`, `Papers.arxiv_1812_03024.IsQuasiEmbedding.exists_antichain`, `Papers.arxiv_1812_03024.IsQuasiEmbedding.exists_antichain_or_desc` |
| Sec. 6, Lemma 6.3 | `QuasiEmbeddings.lean` | `Papers.arxiv_1812_03024.upwardClosedMap`, `Papers.arxiv_1812_03024.isQuasiEmbedding_upwardClosedMap` |
| Sec. 6, Corollary 6.4 | `QuasiEmbeddings.lean` | `Papers.arxiv_1812_03024.IsQuasiEmbedding.no_chains_and_antichains` |
| Sec. 6, second proof of Theorem 1.1 (lines 754–773) | `QuasiEmbeddings.lean` | `Papers.arxiv_1812_03024.natVecToEmbedWord`, `Papers.arxiv_1812_03024.isQuasiEmbedding_natVecToEmbedWord`, `Papers.arxiv_1812_03024.dickson_thm_via_higman` |
