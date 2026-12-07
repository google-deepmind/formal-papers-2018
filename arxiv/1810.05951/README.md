# Formalization of *The relationship between graphs and Nichols braided Lie algebras* (`arXiv:1810.05951v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Parenthetical characterization of disconnected monomials in Proposition `7.5`(i) (`main.tex` line 177)

- **Source location**: `main.tex` (`arXiv:1810.05951v2`), Section 2, Proposition `7.5`(i) (, line 177).
- **Note**:
  In the Preliminaries (line 125 and line 135), the augmented Dynkin graph $\Gamma_a(V)$ is defined as an undirected simple graph with edge set
  $$\{ \{i, j\} \mid p_{ij} \neq 1 \text{ or } p_{ji} \neq 1,\; i \neq j \},$$
  so disconnectedness between monomials $u$ and $v$ in $\Gamma_a(V)$ means that for all $x_i \in \mu(u)$ and $x_j \in \mu(v)$, $\{i, j\}$ is not an edge of $\Gamma_a(V)$ — i.e., **both** $p_{i,j} = 1$ and $p_{j,i} = 1$ whenever $i \neq j$.
  In Proposition `7.5`(i) (line 177), the source adds a one-sided parenthetical gloss:
  > *If it is disconnected between monomial $u$ and monomial $v$ in $\Gamma_a(V)$ (i.e. $p_{x_i,x_j}=1$ for any $x_i \in \mu(u)$, $x_j \in \mu(v)$ and $i \neq j$), then $[u, v]^- = 0$.*

  The one-sided condition $p_{x_i, x_j} = 1$ for $x_i \in \mu(u)$, $x_j \in \mu(v)$, $i \neq j$ does not by itself imply $p_{x_j, x_i} = 1$, and therefore does not imply disconnectedness in $\Gamma_a(V)$, nor $x_i x_j = x_j x_i$ in $\mathfrak{B}(V)$, nor $[u, v]^- = 0$.
- **Formal counterexample ([`Errata.lean`](Papers/arxiv_1810_05951/Errata.lean))**:
  `Papers.arxiv_1810_05951.one_sided_commutation_counterexample` (over $\mathbb{Q}$) and `Papers.arxiv_1810_05951.one_sided_commutation_counterexample_charZero` (over any field $F$ of characteristic zero, in particular algebraically closed fields of characteristic zero) construct the $2 \times 2$ diagonal braiding matrix:
  $$q = \begin{pmatrix} 1 & 1 \\ 2 & 1 \end{pmatrix}$$
  with $u = x_0 \neq 0$ and $v = x_1 \neq 0$. Here $q_{0,1} = 1$, yet $q_{1,0} = 2 \neq 1$, $\{0, 1\}$ is an edge of $\Gamma_a(V)$, $\mu(u)$ and $\mu(v)$ are not disconnected in $\Gamma_a(V)$, and $[x_0, x_1]^- = x_1 x_0 - x_0 x_1 \neq 0$ in $\mathfrak{B}(V)$ (since $x_0 x_1 = q_{0,1} x_1 x_0 = x_1 x_0$ holds iff $q_{0,1} q_{1,0} = 1$, whereas $q_{0,1} q_{1,0} = 2 \neq 1$).
- **Amended statement ([`AugmentedDynkin.lean`](Papers/arxiv_1810_05951/AugmentedDynkin.lean), [`Errata.lean`](Papers/arxiv_1810_05951/Errata.lean))**:
  - `Papers.arxiv_1810_05951.proposition_7_5_i` formalizes the undirected statement `AreMonomialsDisconnected q u v → lieBracketMinus u v = 0`, matching the Preliminaries definition of $\Gamma_a(V)$ and the proof on line 185 ($x_i x_j = x_j x_i$).
  - `Papers.arxiv_1810_05951.proposition_7_5_i_repaired` proves that the symmetric condition $q_{i,j} = 1 \wedge q_{j,i} = 1$ for all $i \in \mu(u)$, $j \in \mu(v)$ with $i \neq j$ implies `AreMonomialsDisconnected q u v` and `lieBracketMinus u v = 0`.

## Source & Attribution

- **Title**: *The relationship between graphs and Nichols braided Lie algebras*
- **Author(s)**: Weicai Wu, Shouchuan Zhang, Zhengtang Tan
- **Copyright**: Copyright © 2018 Weicai Wu, Shouchuan Zhang, Zhengtang Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.05951 (`arXiv:1810.05951v2`); arXiv math.CO (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory provides a complete, `sorry`-free formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of the compiled mathematical content of Wu, Zhang,
and Tan (`arXiv:1810.05951v2`), using the diagonal Nichols algebra `NicholsAlgebra q` and
coordinate-free Nichols algebra `BraidedNicholsAlgebra F V`. Every formalized result is unconditional
under standard Lean axioms and introduces zero custom axioms.

Three routine boundary assumptions left implicit in the prose are stated explicitly in the Lean
signatures:
- Realizing an arbitrary finite simple graph `G` as a pure generalized Dynkin graph via
  `graphBraiding` (with diagonal/edge entry `2` and non-edge entry `1`) assumes `(2 : F) ≠ 0` and
  `(2 : F) * 2 ≠ 1` over the base field `F` (which holds automatically in characteristic zero as
  stated in the paper's Preliminaries, and over any field of characteristic other than `2` or `3`).
- Proposition `7.5`(ii) applies to nontrivial Lie bracketings containing at least one bracket
  operation (`BracketTree.node L R`, equivalently `2 ≤ t.leaves.length`), matching the inductive base
  case `m = 2` in the source proof (`main.tex` line 190); a single unbracketed generator `x_i` of
  support cardinality `1` is nonzero whenever `V ≠ 0`.
- Theorem `6.1` assumes `Finite I` / `Fintype I` corresponding to the finite dimension
  `dim V = n < ∞` in the paper.

One minor parenthetical misstatement in Proposition `7.5`(i) (`main.tex` line 177) is documented
with a formal counterexample and repaired symmetric characterization in
`## Formalization Notes` and [Errata.lean](Papers/arxiv_1810_05951/Errata.lean).

## Module Map

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella module | [`Papers.arxiv_1810_05951`](Papers/arxiv_1810_05951/) | Re-exports all modules below |
| Preliminaries (`lines 84–143`), `(0.1)`, `(0.2)`, Remark (`line 138`) | [`Defs.lean`](Papers/arxiv_1810_05951/Defs.lean) | `freeBraidedBracket`, `braidedBracket`, `braidedBracket_bracket_left`, `braidedBracket_mul_right`, `braidedLieSubalgebra`, `mul_mem_braidedLieSubalgebra_of_mutual_ne_one`, `mul_three_mem_braidedLieSubalgebra`, `lieBracketMinus`, `lieSubalgebraMinus`, `augmentedDynkinGraph`, `IsMonomial`, `monomialSupport`, `toFinset_eq_of_list_prod_eq_ne_zero`, `exists_zero_monomial_connected_and_disconnected`, `AreMonomialsConnected`, `AreMonomialsDisconnected`, `braidedBracketSpace`, `braidedLieSubalgebraSpace`, `lieSubalgebraMinusSpace` |
| Combinatorial cut / three-cycle graph predicates & duality | [`GraphCutDefs.lean`](Papers/arxiv_1810_05951/GraphCutDefs.lean) | `IsDownClosed`, `IsUpClosed`, `IsInducedConnected`, `UniqueEdgeBetween`, `IsGoodCutPair`, `IsGoodThreeCycle`, `isInducedConnected_singleton`, `isInducedConnected_union_or_disjoint`, `isInducedConnected_subtype_map` |
| Cut-or-three-cycle decomposition on linearly ordered finite connected graphs | [`GraphCut.lean`](Papers/arxiv_1810_05951/GraphCut.lean) | `exists_goodCutPair_or_goodThreeCycle` |
| Section 1 (`lines 145–168`): Graph realization and Theorem `6.1` | [`PureDynkin.lean`](Papers/arxiv_1810_05951/PureDynkin.lean) | `isConnected_monomialSupport_of_mem_braidedLieSubalgebra`, `list_prod_ι_ne_zero_of_nodup`, `list_prod_ι_mem_braidedLieSubalgebra_of_connected`, `graphBraiding`, `diagramGraph_graphBraiding`, `theorem_6_1_i`, `theorem_6_1_ii`, `theorem_6_1_ii_fin`, `theorem_6_1_i_space`, `theorem_6_1_ii_space`, `finThree_path_nonvacuity_witness` |
| Section 2 (`lines 171–197`): Proposition `7.5` | [`AugmentedDynkin.lean`](Papers/arxiv_1810_05951/AugmentedDynkin.lean) | `BracketTree`, `BracketTree.leaves`, `BracketTree.leafSupport`, `BracketTree.evalMinus`, `BracketTree.evalMinusSpace`, `ι_comm_of_not_augmentedDynkinGraph_adj`, `proposition_7_5_i`, `proposition_7_5_ii`, `proposition_7_5_i_space`, `proposition_7_5_ii_space`, `augmentedDynkin_finThree_nonvacuity_witness` |
| Source discrepancy & repaired characterization (`main.tex` line 177) | [`Errata.lean`](Papers/arxiv_1810_05951/Errata.lean) | `one_sided_commutation_counterexample`, `one_sided_commutation_counterexample_charZero`, `proposition_7_5_i_repaired` |
