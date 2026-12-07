# Communication Complexity with Small Advantage

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2018.9`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
- **Title:** Communication Complexity with Small Advantage
- **Author:** Thomas Watson
- **Venue:** 33rd Computational Complexity Conference (CCC 2018), LIPIcs Vol. 102, Article No. 9
- **DOI:** `10.4230/LIPIcs.CCC.2018.9`
- **URL:** https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2018.9

## Module Structure

- `Papers/lipics-ccc-2018-9/Defs.lean`: Partial communication problems (`PartialFun`, `PartialCommFun`), problem composition (`composeFun`), gadgets (`and2`, `threeEq`, `andFn`, `orFn`, `unambigOr`, `whichFn`, `setInter`, `tribes`, `tribesThreeEq`, `orTwoThreeEq`, `unambigInter`, `unambigThreeEq`, `whichUnambigInter`, `whichUnambigThreeEq`, `tribesOuter`), public- and private-coin randomized communication protocols (`RandCommProtocol`, `PrivateCoinProtocol`), and communication complexity measures (`randCC`, `distRandCC`, `infoComplexity`, `distInfoComplexity`).
- `Papers/lipics-ccc-2018-9/TranscriptInequalities.lean`: Transcript-level probability and mutual-information inequalities: `infoContrib`, Lemma 7, Lemma 8, Lemma 6 (via Pinsker's inequality), and Lemma 5 (rectangle cancellation inequality).
- `Papers/lipics-ccc-2018-9/InfoCostBasics.lean`: Chain rules for conditional entropy and conditional mutual information in bits (`condMutualInfoRVBits`), direct-sum decomposition (`sum_internalIC_coord_le_internalIC`), `internalIC_le_worstCaseCost`, and transcript conditional entropy bound (`condEntropy_leafIndex_le_worstCaseCost`).
- `Papers/lipics-ccc-2018-9/GadgetReductions.lean`: Protocol pullbacks, trit-to-unambiguous-AND₃ gadget reductions, and trivial advantage-positivity bounds.
- `Papers/lipics-ccc-2018-9/QueryTribesUpper.lean`: Query upper bound for `AND_2 ∘ OR_m^2` (`theorem_2_upper`) and decision-tree-to-communication simulation (`simulateDTreeAnd2`, `simulateRandDTreeTribes`, `randCC_tribes_two_le`) built on `PaperLib`'s `QueryComplexity.RandDTree` and `RandDTree.relQueryComplexity`.
- `Papers/lipics-ccc-2018-9/QueryTribes.lean`: Query lower bound for `AND_2 ∘ OR_m^2` (`theorem_2_lower`), `TRIBES_{2,m}` communication upper bound (`tribes_two_upper`), combined Theorem 2 (`theorem_2`), and `theorem_2_nonvacuity_witness`.
- `Papers/lipics-ccc-2018-9/SetIntersectionIC.lean`: Self-contained proof of the Braverman–Moitra internal information complexity lower bound for `UNAMBIG-OR_m ∘ 3EQ^m` (`braverman_moitra_unambigThreeEq_ic`) and its communication lower bound (`randCC_unambigThreeEq_lower`).
- `Papers/lipics-ccc-2018-9/TribesLowerBound.lean`: Upper bound for `TRIBES_{ℓ,m}` (`theorem_1_upper`), 1-windows and 0-windows of `3EQ`, and Step 2–4 lower bound (`lemma_4`).
- `Papers/lipics-ccc-2018-9/TribesStep1.lean`: Step 1 direct-sum averaging and conditioning reduction (`theorem_1_tribesThreeEq_lower`), full lower bound (`theorem_1_lower`), Theorem 1 (`theorem_1`), and `theorem_1_nonvacuity_witness`.
- `Papers/lipics-ccc-2018-9/WhichOneMinimax.lean`: Yao's minimax principle (`yao_minimax_randCC`) and Lemma 10 (`lemma_10`, `lemma_10_two`).
- `Papers/lipics-ccc-2018-9/WhichOneLemma9.lean`: Direct-sum internal information-cost reduction (`lemma_9`) for `WHICH_ℓ ∘ F^ℓ`.
- `Papers/lipics-ccc-2018-9/WhichOne.lean`: Upper and lower bounds for `WHICH_ℓ ∘ UNAMBIG-INTER_m^ℓ` (`theorem_3_upper`, `theorem_3_lower`, `theorem_3`), `UP ∩ coUP` black-box reduction (`corollary_which2_unambigInter`), and non-vacuity witnesses (`theorem_3_nonvacuity_witness`, `lemma_9_nonvacuity_witness`, `lemma_10_nonvacuity_witness`).
- `Papers/lipics-ccc-2018-9.lean`: Public umbrella module re-exporting all formalization modules.

## Formalization Notes

- In §4.1 (Proof of Theorem 3), the paper cites Braverman–Moitra (STOC 2013) for the linear advantage-$\varepsilon$ internal information complexity lower bound for `UNAMBIG-OR_m ∘ 3EQ^m` under the $0$-input distribution. Rather than axiomatizing this result, we proved it completely from scratch in `SetIntersectionIC.lean` under standard Lean axioms (`braverman_moitra_unambigThreeEq_ic`).
- The explicit asymptotic constants verified in the main two-sided theorems are:
  - Theorem 1: $\frac{1}{1024} \varepsilon \ell m \le \mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}_{\ell,m}) \le 10 \varepsilon \ell m$ for $m \ge 2$, $0 \le \varepsilon \le 1/2$, and $\varepsilon \ell \ge 1$.
  - Theorem 2: $\frac{1}{2} \sqrt{\varepsilon} m \le \mathrm{R}^{\mathrm{dt}}_{1/2+\varepsilon}(\mathrm{AND}_2 \circ \mathrm{OR}_m^2) \le 6 \sqrt{\varepsilon} m$ for $0 \le \varepsilon \le 1/2$ and $\sqrt{\varepsilon} m \ge 1$.
  - Theorem 3: $\frac{1}{480} \varepsilon \ell m \le \mathrm{R}_{1/\ell+\varepsilon}(\mathrm{WHICH}_\ell \circ \mathrm{UNAMBIG\text{-}INTER}_m^\ell) \le 6 \varepsilon \ell m$ for $\ell \ge 2$, $m \ge 1$, $0 \le \varepsilon$, $1/\ell + \varepsilon \le 1$, and $\varepsilon \ell m \ge 1$.

## Source & Attribution

- **Title**: *Communication Complexity with Small Advantage*
- **Author(s)**: Thomas Watson
- **Copyright**: Copyright © Thomas Watson (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2018-9`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2018.9; LIPIcs CCC 2018
- **Canonical URL**: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2018.9
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.
