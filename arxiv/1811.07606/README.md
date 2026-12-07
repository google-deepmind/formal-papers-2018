# On Rings of Baire one functions (`arXiv:1811.07606`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of A. Deb Ray and Atanu Mondal, *On Rings of Baire one functions*, *Applied General Topology* 20, no. 1 (2019), 237–249 (`arXiv:1811.07606`, DOI: `10.4995/agt.2019.10776`).

## Scope

- **Scope**: Formalizes all definitions, examples, counterexamples, lemmas, propositions, theorems, and corollaries across Sections 2–5 of `main.tex` inside `namespace Papers.arxiv_1811_07606`, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`IsBaireClassOne`, `Descriptive.IsBaireOne`, `Subring`, `Sublattice`, `TopologicalSpace.IsFunctionallyHausdorff`, `TopologicalSpace.IsPseudocompact`, `TotallyDisconnectedSpace`, `IsGδ`, `Descriptive.IsBoldfaceSigma0`).

## Module Map

- [`Papers/arxiv_1811_07606.lean`](Papers/arxiv_1811_07606/) — root export module importing all four section formalizations.
- [`Papers/arxiv_1811_07606/BaireOneRing.lean`](Papers/arxiv_1811_07606/BaireOneRing.lean) — **Section 2 ($B_1(X)$ and $B_1^*(X)$)**:
  - `BaireOneMap`: bundled real-valued Baire class one functions $B_1(X)$ with `CommRing`, `Module ℝ`, `Algebra ℝ`, `DistribLattice`, and `IsOrderedRing` instances, plus explicit formulas `sup_eq_half_add_add_abs_sub` and `inf_eq_half_add_sub_abs_sub`.
  - `BaireOneMap.continuousSubring`, `BaireOneMap.continuousSublattice`, `BaireOneMap.continuousMapRingEquiv`: $C(X)$ as a subring and sublattice of $B_1(X)$.
  - `baireClassOne_subset_isBaireOne`, `isBaireClassOne_iff_isBaireOne_of_normalSpace`, `baireClassOne_eq_isBaireOne_of_normalSpace`: Veselý's $F_\sigma$-preimage characterization of $B_1(X, \mathbb{R})$ on normal spaces.
  - `BaireOneMap.zeroSet`, `BaireOneMap.isUnit_iff_zeroSet_eq_empty_of_normalSpace`, `BaireOneMap.isUnit_iff_zeroSet_eq_empty`, `BaireOneMap.isUnit_of_forall_pos_or_forall_neg`: zero sets and unit criteria in $B_1(X)$.
  - `isBaireClassOne_comp_continuous_real`, `BaireOneMap.compContinuous`, `BaireOneMap.compContinuousOnIoo`: postcomposition with continuous functions on $\mathbb{R}$ and on open intervals.
  - `BaireOneMap.boundedSubring`, `BaireOneMap.boundedSublattice`: the bounded Baire class one subring and sublattice $B_1^*(X)$.
- [`Papers/arxiv_1811_07606/BoundedSubring.lean`](Papers/arxiv_1811_07606/BoundedSubring.lean) — **Section 3 (Is $B_1^*(X)$ always a proper subring of $B_1(X)$?)**:
  - `BaireOneMap.piecewiseReciprocal`, `exists_not_mem_boundedSubring_of_accPt_zero`, `boundedSubring_lt_top_of_accPt_zero`: existence of unbounded Baire one functions when $0$ is an accumulation point of $f(X)$ for $f \in C(X, [0, 1])$, and contrast between $C^*([0, 1]) = C([0, 1])$ and $B_1^*([0, 1]) \subsetneq B_1([0, 1])$.
  - `not_accPt_range_of_boundedSubring_eq_top`, `not_connectedSpace_of_boundedSubring_eq_top`, `isPseudocompact_of_boundedSubring_eq_top`: topological consequences of $B_1^*(X) = B_1(X)$.
  - `totallyDisconnectedSpace_of_isFunctionallyHausdorff_of_boundedSubring_eq_top` and `exists_isFunctionallyHausdorff_totallyDisconnected_boundedSubring_ne_top`: total disconnectedness of functionally Hausdorff spaces with $B_1^*(X) = B_1(X)$, and failure of the converse on $\mathbb{Q}$.
  - `ringHomToLatticeHom`, `boundedRingHomToLatticeHom`, `ringHom_maps_boundedSubring`, `not_exists_surjective_boundedRingHom_of_not_totallyDisconnectedSpace`, `nonempty_ringEquiv_boundedSubring_iff`, `map_boundedSubring_eq_of_boundedSubring_le_range`: lattice preservation, boundedness preservation, non-surjectivity, isomorphism iff equality, and surjectivity on $B_1^*$ for ring homomorphisms.
- [`Papers/arxiv_1811_07606/ZeroSets.lean`](Papers/arxiv_1811_07606/ZeroSets.lean) — **Section 4 (Zero sets in $B_1(X)$)**:
  - `BaireOneMap.zeroSets`, `BaireOneMap.cozeroSets`, `BaireOneMap.boundedZeroSets`: algebraic zero-set identities, four canonical families of zero and cozero sets, and $Z(B_1(X)) = Z(B_1^*(X))$ (`BaireOneMap.zeroSets_eq_boundedZeroSets`).
  - `BaireOneMap.isGδ_zeroSet`, `BaireOneMap.isBoldfaceSigma0_two_cozeroSet`, `BaireOneMap.exists_iUnion_mem_zeroSets_not_mem_zeroSets_real`: $G_\delta$ / $F_\sigma$ regularity and failure of countable-union closure on $\mathbb{R}$ via $\mathbb{Q}$.
  - `exists_continuous_abs_le_tendsto`, `isBaireClassOne_tsum_of_abs_le`, `BaireOneMap.tsumOfBound`, `BaireOneMap.iInter_mem_zeroSets`: uniform-bound continuous approximation, Weierstrass $M$-test series in $B_1(X)$, and countable-intersection closure of $Z(B_1(X))$.
  - `AreBaireOneCompletelySeparated`, `areBaireOneCompletelySeparated_iff_exists_le_ge`, `areBaireOneCompletelySeparated_iff_exists_zero_one`, `exists_areBaireOneCompletelySeparated_not_closure`, `areBaireOneCompletelySeparated_iff_exists_disjoint_zeroSets`: complete separation by $B_1(X)$, $[0, 1)$ vs $\{1\}$ closure counterexample, and disjoint zero-set characterization.
- [`Papers/arxiv_1811_07606/Embedding.lean`](Papers/arxiv_1811_07606/Embedding.lean) — **Section 5 ($B_1$-embedded and $B_1^*$-embedded)**:
  - `IsBaireOneEmbedded`, `IsBoundedBaireOneEmbedded`, `IsBaireOneEmbedded.isBoundedBaireOneEmbedded`: definitions of $B_1$- and $B_1^*$-embedding and implication $B_1$-embedded $\implies B_1^*$-embedded.
  - `isBaireClassOne_of_tendstoUniformly`, `BaireOneMap.ofTendstoUniformly`: uniform limits of Baire class one functions are Baire class one.
  - `isBoundedBaireOneEmbedded_iff_areBaireOneCompletelySeparated`: Urysohn's extension theorem analogue characterizing $B_1^*$-embedding via complete separation.
  - `IsBaireOneEmbedded.areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint`, `isBaireOneEmbedded_iff_of_isBoundedBaireOneEmbedded`, `isBaireOneEmbedded_iff_isBoundedBaireOneEmbedded_of_mem_zeroSets`: complete separation of $B_1$-embedded subsets from disjoint zero sets, $\arctan$/$\tan$ characterization of $B_1$-embedding among $B_1^*$-embedded subspaces, and equivalence of $B_1$- and $B_1^*$-embedding for zero sets.
- `## Formalization Notes` — mathematical discrepancy recorded from `arXiv:1811.07606` with formalized counterexample and repair.

## Formalization Notes

Source: A. Deb Ray, Atanu Mondal, *On Rings of Baire one functions*, `arXiv:1811.07606` (DOI: `10.4995/agt.2019.10776`).

1. **Section 4 (`main.tex`, line 190): Unboundedness of $f \wedge \mathbf{1}$ when $f \in B_1(X)$ is unbounded below.**
   - **Compiled claim**: To establish $Z(B_1(X)) = Z(B_1^*(X))$, the text states that for any $f \in B_1(X)$ there exists $g \in B_1^*(X)$ given by $g = f \wedge \mathbf{1}$ such that $Z(f) = Z(g)$.
   - **Mathematical issue**: While $Z(f \wedge \mathbf{1}) = Z(f)$ holds (since $\min(y, 1) = 0 \iff y = 0$), the function $f \wedge \mathbf{1}$ is only bounded above by $1$ and need not be bounded below when $f$ is unbounded below on $X$; hence $f \wedge \mathbf{1}$ need not belong to $B_1^*(X)$.
   - **Formalized counterexample**: On $X = \mathbb{R}$, taking the continuous identity map $f(x) = x$, the function $f \wedge \mathbf{1} = \min(x, 1)$ satisfies $(f \wedge \mathbf{1})(-(|M| + 1)) = -(|M| + 1)$ for every $M \in \mathbb{R}$ and therefore does not belong to `BaireOneMap.boundedSubring ℝ` (`Papers.arxiv_1811_07606.BaireOneMap.id_inf_one_not_mem_boundedSubring_real` in `Papers/arxiv_1811_07606/ZeroSets.lean`).
   - **Formalization**: Replacing $f \wedge \mathbf{1}$ by $|f| \wedge \mathbf{1}$ (`|f| ⊓ 1`) satisfies $0 \leq (|f| \wedge \mathbf{1})(x) \leq 1$ for all $x \in X$ (`BaireOneMap.abs_inf_one_mem_boundedSubring`) and $(|f| \wedge \mathbf{1})^{-1}(\{0\}) = Z(f)$ (`BaireOneMap.zeroSet_abs_inf_one`), proving `BaireOneMap.exists_mem_boundedSubring_zeroSet_eq` and `BaireOneMap.zeroSets_eq_boundedZeroSets` on every topological space $X$.

## Source & Attribution

- **Title**: *On Rings of Baire one functions*
- **Author(s)**: A. Deb Ray, Atanu Mondal
- **Copyright**: Copyright © 2018 A. Deb Ray, Atanu Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.07606 (`arXiv:1811.07606v1`); DOI: https://doi.org/10.4995/agt.2019.10776; Appl. Gen. Topol. 20, no. 1 (2019), 237-249
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
