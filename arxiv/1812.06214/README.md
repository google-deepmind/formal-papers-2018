# An Efficient Characterization of Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Gheorghe Craciun, Jiaxin Jin, and Polly Y. Yu
- **Title**: *An Efficient Characterization of Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems*
- **Publication**: *SIAM Journal on Applied Mathematics* **80**(1), 183–201, 2020 (DOI: `https://doi.org/10.1137/19m1244494`)
- **arXiv version**: `arXiv:1812.06214v4` (submitted 2018-12-14, updated 2019-12-27)

## Source & Attribution

- **Title**: *An efficient characterization of complex-balanced, detailed-balanced, and weakly reversible systems*
- **Author(s)**: Gheorghe Craciun, Jiaxin Jin, Polly Y. Yu
- **Copyright**: Copyright © 2018 Gheorghe Craciun, Jiaxin Jin, Polly Y. Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.06214 (`arXiv:1812.06214v4`; published version DOI: `https://doi.org/10.1137/19m1244494`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:1812.06214v4`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Gheorghe Craciun, Jiaxin Jin, and Polly Y. Yu, *An Efficient Characterization of
Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems*, `arXiv:1812.06214v4`
(published in *SIAM Journal on Applied Mathematics* **80**(1), 183–201, 2020).

All main theorems of `arXiv:1812.06214v4` hold unconditionally. Below we record four minor
convention and statement clarifications encountered when formalizing the manuscript, together with
the corresponding Lean declarations (all declarations reside inside
`namespace Papers.arxiv_1812_06214`).

---

### 1. Off-Diagonal Condition $\mathbf{y}_i \neq \mathbf{y}_k$ in Explicit Redirected-Flux Formulas on Loopless Networks

- **Source location (`arXiv:1812.06214v4`)**:
  - Section 4, Lemma 4.3 together with the Remark following Lemma 4.3
  - Section 4, Theorem 4.4, Equation (14)
  - Section 4, Theorem 4.9, Equation (15)
- **Clarification**: Definition 2.1 requires every reaction network $G = (V_G, E_G)$ to have no
  self-loops ($(\mathbf{y}, \mathbf{y}) \notin E_G$), and Section 3 sets
  $J'_{\mathbf{y} \to \mathbf{y}'} = 0$ whenever $(\mathbf{y}, \mathbf{y}') \notin E_{G'}$, so
  $J'_{\mathbf{y}_i \to \mathbf{y}_i} = 0$ for every flux system $(G', \mathbf{J}')$. In
  Theorem 4.4 Equation (14) and Theorem 4.9 Equation (15), the explicit formula
  $$J'_{\mathbf{y}_i \to \mathbf{y}_k} = J_{\mathbf{y}_i \to \mathbf{y}_k} + J_{\mathbf{y}^* \to \mathbf{y}_k} \frac{J_{\mathbf{y}_i \to \mathbf{y}^*}}{\sum_{\mathbf{y}_j \to \mathbf{y}^* \in G} J_{\mathbf{y}_j \to \mathbf{y}^*}}$$
  omits the distinctness condition $\mathbf{y}_i \neq \mathbf{y}_k$ (which is stated explicitly in
  the proof of Theorem 4.9 and throughout Section 5). Whenever a vertex $\mathbf{y}_1$ has a
  reversible pair $\mathbf{y}_1 \rightleftharpoons \mathbf{y}^* \in G$ (which occurs for every
  neighbor of $\mathbf{y}^*$ in any detailed-balanced flux system of Theorem 4.9), setting
  $\mathbf{y}_i = \mathbf{y}_k = \mathbf{y}_1$ makes the right-hand side strictly positive while
  $J'_{\mathbf{y}_1 \to \mathbf{y}_1} = 0$ by looplessness. Likewise, in Lemma 4.3, when
  $\mathbf{z} = \mathbf{y}_j$ (explicitly permitted by the Remark after Lemma 4.3), only
  off-diagonal edges $\mathbf{z} \to \mathbf{y}_j$ with $\mathbf{y}_j \neq \mathbf{z}$ are added;
  dropping the self-loop leaves both net reaction vectors and vertex potentials unchanged.
- **Lean witness**: `FluxSystem.counterexample_diagonal_flux_formula_on_reversible`
  (`FluxElimination.lean`), on the 3-complex reversible detailed-balanced flux system
  $-1 \rightleftharpoons 0 \rightleftharpoons 1$ in $\mathbb{R}^1$ with virtual source $0$.
- **Formalized statements**: All existential conclusions of Lemma 4.3, Theorem 4.4, and Theorem 4.9
  hold without extra hypotheses, and the explicit redirected edge-flux formulas are proved for all
  distinct complexes $\mathbf{y}_i \neq \mathbf{y}_k$ in $V_G \setminus \{\mathbf{y}^*\}$
  (`FluxSystem.divertSingleIncoming_flux_of_ne`, `FluxSystem.eliminateVirtualSource_flux_of_ne`,
  `FluxSystem.exists_fluxEquiv_isComplexBalanced_erase_virtualSource`, and
  `FluxSystem.exists_fluxEquiv_isDetailedBalanced_erase_virtualSource`).

---

### 2. Quantification Over Directed Reactions vs. Reversible Pairs in Detailed-Balanced Steady States

- **Source location (`arXiv:1812.06214v4`)**:
  - Section 2, Definition 2.8, Equation (6) vs. Section 3, Definition 3.2, Equation (9) and
    Lemma 3.4(2)
- **Clarification**: Definition 3.2 (Equation (9)) defines a flux vector $\mathbf{J}$ on $G$ to be
  detailed-balanced if $J_{\mathbf{y} \to \mathbf{y}'} = J_{\mathbf{y}' \to \mathbf{y}}$ for every
  directed reaction $\mathbf{y} \to \mathbf{y}' \in G$ (with $J_{\mathbf{y}' \to \mathbf{y}} = 0$
  when $\mathbf{y}' \to \mathbf{y} \notin G$, forcing $G$ to be reversible as in Lemma 3.5). By
  contrast, Definition 2.8 (Equation (6)) writes "for every $\mathbf{y} \rightleftharpoons
  \mathbf{y}' \in G$" without separately requiring $G$ to be reversible. On an irreversible network
  with no reversible pairs and a positive steady state $\mathbf{x}_0$, quantifying Equation (6)
  only over reversible pairs holds vacuously while the induced flux
  $J_{\mathbf{y} \to \mathbf{y}'} = k_{\mathbf{y} \to \mathbf{y}'} \mathbf{x}_0^{\mathbf{y}}$ is
  not detailed-balanced, contradicting Lemma 3.4(2).
- **Lean witness**: `MassActionSystem.counterexample_naiveReversiblePair_detailedBalance`
  (`KineticFluxBridge.lean`), on the 3-complex irreversible mass-action system
  $0 \xrightarrow{1} 1,\ 0 \xrightarrow{1} -1$ in $\mathbb{R}^1$ at positive steady state
  $\mathbf{x}_0 = (1)$.
- **Formalized definition and theorem**: `MassActionSystem.IsDetailedBalancedSteadyState`
  (`MassActionSystems.lean`) quantifies $k_{\mathbf{y} \to \mathbf{y}'} \mathbf{x}_0^{\mathbf{y}} =
  k_{\mathbf{y}' \to \mathbf{y}} \mathbf{x}_0^{\mathbf{y}'}$ over all directed reactions
  $\mathbf{y} \to \mathbf{y}' \in G$ under the Section 2 convention
  $k_{\mathbf{y}' \to \mathbf{y}} = 0$ outside $E_G$ (matching Definition 3.2 and standard chemical
  reaction network theory), under which `MassActionSystem.isDetailedBalanced_toFluxSystem_iff`
  (Lemma 3.4(2)) holds unconditionally.

---

### 3. Closed Endpoint Feasibility in Example 5.1 (Equation (20))

- **Source location (`arXiv:1812.06214v4`)**:
  - Section 5.1, Example 5.1, Equation (20)
- **Clarification**: Example 5.1 states that Equations (17)–(19) hold if and only if
  $J_1 = J_3$, $J_2 = J_4$, and $\frac{1}{5} < \frac{J_1}{J_2} < 5$. Because Equation (19) allows
  non-negative fluxes $\mathbf{J}' \ge \mathbf{0}$ (dropping zero-flux edges to pass to a subgraph
  of $G'$ in Figure 2(b)), both boundary ratios $\frac{J_1}{J_2} = \frac{1}{5}$ and
  $\frac{J_1}{J_2} = 5$ also admit valid complex-balanced realizations on proper subgraphs of $G'$.
- **Formalized statements**: `FluxSystem.twoTargetSquareFlux_exists_isFeasibleCBFluxSol_iff` and
  `FluxSystem.twoTargetSquareFlux_exists_isComplexBalanced_iff` (`FluxFeasibility.lean`) prove the
  exact necessary and sufficient closed interval $J_1 = J_3 \wedge J_2 = J_4 \wedge
  \frac{1}{5} \le \frac{J_1}{J_2} \le 5$, together with subgraph realization inside $G'$ in
  `FluxSystem.twoTargetSquareFlux_exists_isComplexBalanced_subnetwork`.

---

### 4. Closed Endpoint Feasibility and Reaction Count in Example 5.2 (Equation (25))

- **Source location (`arXiv:1812.06214v4`)**:
  - Section 5.2, Example 5.2, Equation (25) and the subsequent deficiency remark
- **Clarification**:
  1. Example 5.2 states that Equations (21)–(24) hold if and only if
     $\frac{1}{25} < \frac{k_1 k_3}{k_2 k_4} < 25$. As in Example 5.1, because Equation (23) allows
     $\mathbf{k}' \ge \mathbf{0}$, both boundary endpoints $\frac{k_1 k_3}{k_2 k_4} = \frac{1}{25}$
     and $\frac{k_1 k_3}{k_2 k_4} = 25$ also admit complex-balanced realizations on proper subgraphs
     of $G'$ in Figure 2(b), whereas strict interior parameters ($1 < \frac{k_1 k_3}{k_2 k_4} < 25$,
     and symmetrically $\frac{1}{25} < \frac{k_1 k_3}{k_2 k_4} < 1$) use all reactions of the
     single-diagonal reversible square.
  2. The remark following Equation (25) refers to "eight rate constants" for the deficiency-$1$
     reversible square with one pair of reversible diagonals, whereas this 4-complex network has
     $10$ directed reactions (four reversible boundary pairs plus one reversible diagonal pair).
- **Formalized statements**: `MassActionSystem.twoTargetSquareParamMAS_exists_isComplexBalanced_iff`
  and `MassActionSystem.twoTargetSquareParamMAS_exists_isFeasibleCBMASSol_iff`
  (`MassActionFeasibility.lean`) establish the exact closed characterization
  $\frac{1}{25} \le \frac{k_1 k_3}{k_2 k_4} \le 25$;
  `MassActionSystem.twoTargetSquareParamMAS_exists_isComplexBalanced_reversibleSquareDiag13`
  constructs the full single-diagonal realization for $1 < \frac{k_1 k_3}{k_2 k_4} < 25$; and
  `ReactionNetwork.deficiency_reversibleSquareDiag13Network` ($\delta = 1$) and
  `ReactionNetwork.card_reactions_reversibleSquareDiag13Network` ($|E| = 10$) verify its
  deficiency and directed-reaction count.

## Mathematical Scope and Verification Status

This directory contains a complete, unconditional Lean 4 formalization of `arXiv:1812.06214v4`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
declarations, zero external axioms, and zero unproved conditional assumptions. All paper
declarations live inside `namespace Papers.arxiv_1812_06214`.

Every definition, remark, lemma, proposition, theorem, feasibility characterization, and concrete
planar benchmark across Sections 1–6 of the paper is formalized on genuine Euclidean-embedded
reaction networks (`ReactionNetwork n`), mass-action kinetic systems (`MassActionSystem n`), and
positive edge-flux systems (`FluxSystem n`) in $\mathbb{R}^n$ (`Fin n → ℝ`), including:

1. **Dedekind linear independence of real-exponent monomials**: proof that distinct power-law
   monomials $\mathbf{x} \mapsto \mathbf{x}^{\mathbf{y}} = \prod_{i=1}^n x_i^{y_i}$ are
   $\mathbb{R}$-linearly independent on $\mathbb{R}_{>0}^n$, yielding the exact vertex-wise linear
   characterization of dynamical equivalence.
2. **Classical reversibility and flux-balance equivalences**: self-contained proofs under standard
   Lean axioms both that every detailed-balanced (resp. complex-balanced) flux or mass-action
   system has a reversible (resp. weakly reversible) underlying network and, conversely, that a
   reaction network is reversible (resp. weakly reversible) if and only if it admits a
   detailed-balanced (resp. complex-balanced) flux or mass-action realization.
3. **Deficiency nonnegativity, kernel–image formula, and virtual-source decrease**: proof of
   $\delta_G = |V_G| - \ell_G - s = \dim(\ker Y \cap \mathrm{im}\, I_G) \ge 0$ for every reaction
   network $G$ and $\delta_{G'} = \delta_G - 1$ upon eliminating a virtual source from a weakly
   reversible mass-action system.
4. **No-additional-vertices support reduction and finite feasibility characterizations**: proof that
   complex-balanced, detailed-balanced, weakly reversible, and reversible realizations exist if and
   only if they exist using solely the source complexes $V_{G,s}$ of the original system, together
   with the linear and nonlinear feasibility characterizations on $\mathbb{R}^{N^2 - N}$ and
   complete proofs of the explicit parameter inequalities $\frac{1}{5} \le \frac{J_1}{J_2} \le 5$
   (Example 5.1) and $\frac{1}{25} \le \frac{k_1 k_3}{k_2 k_4} \le 25$ (Example 5.2).

Four minor convention and boundary clarifications identified during formalization are documented in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:1812.06214v4`) | Lean module | Contents |
|:--- |:--- |:--- |
| Sections 1–2 (power-law kinetics, Eqs. (1)–(4)) | `Papers.arxiv_1812_06214.PowerLawMonomials` | Positive orthant $\mathbb{R}_{>0}^n$, real-exponent monomials $\mathbf{x}^{\mathbf{y}}$, exponential characters, and linear independence on $\mathbb{R}_{>0}^n$ |
| Section 2 & Section 4.1 (Def. 2.1, Exs. 2.2–2.3, Def. 4.11, Eq. (16)) | `Papers.arxiv_1812_06214.ReactionNetworks` | Euclidean reaction networks, source/product complexes, stoichiometric subspaces and compatibility classes, digraph bridge, reversibility, weak reversibility, linkage classes, deficiency $\delta_G = \dim(\ker Y \cap \mathrm{im}\, I_G)$, Lotka–Volterra and Figure 2 networks |
| Section 2 & Section 4 (Defs. 2.4, 2.6, 2.8, Eqs. (2)–(7), Figure 3, Exs. 2.5, 2.7) | `Papers.arxiv_1812_06214.MassActionSystems` | Mass-action systems, ODE vector fields, dynamical equivalence, kinetic vs. stoichiometric subspaces (Figure 3 separation witness), Example 2.7 equivalences, positive/detailed-balanced/complex-balanced steady states, mass-action virtual sources |
| Section 3 & Section 4 (Defs. 3.1, 3.2, 3.6, 4.1, 4.2, Eqs. (8)–(13), Lemmas 3.5, 3.7, Figure 4) | `Papers.arxiv_1812_06214.FluxSystems` | Flux systems, steady-state/detailed-balanced/complex-balanced fluxes, Lemma 3.5 and weak-reversibility cycle-sum converse, flux equivalence relation, virtual sources (and relative-interior convex-hull property), vertex potentials |
| Section 3 (Ex. 3.3, Figure 4, Lemma 3.4, Props. 3.8–3.9) | `Papers.arxiv_1812_06214.KineticFluxBridge` | Mass-action ↔ flux conversion at $\mathbf{x} \in \mathbb{R}_{>0}^n$, Figure 4 non-uniqueness benchmark, Lemma 3.4, Proposition 3.8 (plus general positive kinetics), Proposition 3.9 |
| Section 4 (Lemma 4.3, Thms. 4.4, 4.5, 4.6, 4.9, Eqs. (14)–(15)) | `Papers.arxiv_1812_06214.FluxElimination` | Single-incoming diversion, complex-balanced and detailed-balanced virtual-source elimination, isolated non-source removal, and $V_{G'} \subseteq V_{G,s}$ flux support-reduction theorems |
| Section 4 & Section 4.1 (Thms. 4.8, 4.10, 4.12) | `Papers.arxiv_1812_06214.NetworkElimination` | Mass-action virtual-source elimination, preservation of weak reversibility and reversibility, $V_{G'} \subseteq V_{G,s}$ support reduction, and exact deficiency drop $\delta_{G'} = \delta_G - 1$ |
| Section 5.1 (Eqs. (17), (18a), (18b), (19), Ex. 5.1, Eq. (20)) | `Papers.arxiv_1812_06214.FluxFeasibility` | Linear feasibility characterizations on $\mathbb{R}^{N^2 - N}$ for complex-balanced and detailed-balanced flux realizations, and Example 5.1 ($\frac{1}{5} \le \frac{J_1}{J_2} \le 5$) |
| Section 1 (Theorem), Section 4 (Thm. 4.7), Sections 5.2–5.3 (Eqs. (21)–(29), Ex. 5.2) | `Papers.arxiv_1812_06214.MassActionFeasibility` | Mass-action complex-balanced and detailed-balanced support reduction, nonlinear feasibility characterizations for complex-balanced, detailed-balanced, and weakly reversible realizations, Example 5.2 ($\frac{1}{25} \le \frac{k_1 k_3}{k_2 k_4} \le 25$), and Lotka–Volterra obstruction |

## Principal Theorem Correspondence

All Lean declarations below reside in `namespace Papers.arxiv_1812_06214`.

| Source item (`arXiv:1812.06214v4`) | Lean declaration(s) (under `Papers.arxiv_1812_06214`) |
|:--- |:--- |
| Section 1, Theorem (unnumbered) | `MassActionSystem.exists_dynamicallyEquiv_isComplexBalanced_iff_subset_complexes`, `MassActionSystem.exists_dynamicallyEquiv_isComplexBalanced_iff_subset_sourceComplexes` |
| Section 2, Definition 2.1 | `ReactionNetwork`, `ReactionNetwork.sourceComplexes`, `ReactionNetwork.stoichiometricSubspace`, `ReactionNetwork.IsReversible`, `ReactionNetwork.IsWeaklyReversible` |
| Section 2, Examples 2.2 & 2.3 (Figures 1–2) | `ReactionNetwork.lotkaVolterraNetwork`, `ReactionNetwork.twoTargetSquareNetwork`, `ReactionNetwork.reversibleCompleteFourNetwork`, `ReactionNetwork.twoTargetWeaklyReversibleNetwork` |
| Section 2, Definition 2.4 (Eq. (2)) & Example 2.5 | `MassActionSystem`, `MassActionSystem.vectorField`, `MassActionSystem.lotkaVolterraMAS_vectorField` |
| Section 2, Definition 2.6 (Eq. (3)) & Remark (Eq. (4)) | `MassActionSystem.DynamicallyEquiv`, `MassActionSystem.dynamicallyEquiv_iff_forall_union_complexes` |
| Section 2, Kinetic subspace remark & Figure 3 | `MassActionSystem.kineticSubspace`, `MassActionSystem.DynamicallyEquiv.kineticSubspace_eq`, `MassActionSystem.dynamicallyEquiv_fig3MASA_fig3MASB`, `MassActionSystem.stoichiometricSubspace_fig3NetworkA_ne_fig3NetworkB` |
| Section 2, Example 2.7 | `MassActionSystem.dynamicallyEquiv_twoTargetSquare_reversibleCompleteFour`, `MassActionSystem.dynamicallyEquiv_twoTargetSquareMAS_reversibleCompleteFourMAS`, `MassActionSystem.dynamicallyEquiv_twoTargetSquareMAS_twoTargetWeaklyReversibleMAS` |
| Section 2, Definition 2.8 (Eqs. (5)–(7)) | `MassActionSystem.IsPositiveSteadyState`, `MassActionSystem.IsDetailedBalancedSteadyState`, `MassActionSystem.IsComplexBalancedSteadyState` |
| Section 3, Definitions 3.1 & 3.2 (Eqs. (8)–(10)) | `FluxSystem`, `FluxSystem.IsSteadyStateFlux`, `FluxSystem.IsDetailedBalanced`, `FluxSystem.IsComplexBalanced` |
| Section 3, Example 3.3 (Figure 4) | `FluxSystem.planarFigureFluxSystem`, `MassActionSystem.planarFigureMASAtOne_toFluxSystem`, `MassActionSystem.planarFigureMASAtOneTwo_toFluxSystem`, `MassActionSystem.planarFigureMASAtOne_ne_planarFigureMASAtOneTwo` |
| Section 3, Lemma 3.4 | `MassActionSystem.isSteadyStateFlux_toFluxSystem_iff`, `MassActionSystem.isDetailedBalanced_toFluxSystem_iff`, `MassActionSystem.isComplexBalanced_toFluxSystem_iff`, `MassActionSystem.flux_steadyState_equivalences` |
| Section 3, Lemma 3.5 & converses | `FluxSystem.IsDetailedBalanced.isReversible`, `FluxSystem.IsComplexBalanced.isWeaklyReversible`, `FluxSystem.IsDetailedBalanced.isComplexBalanced`, `FluxSystem.IsComplexBalanced.isSteadyStateFlux`, `ReactionNetwork.isReversible_iff_exists_isDetailedBalanced`, `ReactionNetwork.isWeaklyReversible_iff_exists_isComplexBalanced` |
| Section 3, Definition 3.6 (Eq. (11)) & Lemma 3.7 | `FluxSystem.FluxEquiv`, `FluxSystem.equivalence_fluxEquiv` |
| Section 3, Proposition 3.8 & general-kinetics remark | `MassActionSystem.dynamicallyEquiv_tfae`, `MassActionSystem.dynamicallyEquiv_iff_forall_toFluxSystem_fluxEquiv`, `MassActionSystem.dynamicallyEquiv_iff_exists_toFluxSystem_fluxEquiv`, `MassActionSystem.toGeneralKineticFlux_fluxEquiv_tfae` |
| Section 3, Proposition 3.9 | `MassActionSystem.exists_dynamicallyEquiv_isComplexBalancedSteadyState_of_fluxEquiv`, `MassActionSystem.exists_dynamicallyEquiv_isDetailedBalancedSteadyState_of_fluxEquiv` |
| Section 4, Definitions 4.1 & 4.2 (Eqs. (12)–(13)) & Remark | `FluxSystem.IsVirtualSource`, `FluxSystem.potential`, `FluxSystem.isComplexBalanced_iff_forall_sourceComplexes_potential_eq_zero` |
| Section 4, Lemma 4.3 & Remark | `FluxSystem.divertSingleIncoming`, `FluxSystem.divertSingleIncoming_flux_of_ne`, `FluxSystem.exists_fluxEquiv_notMem_potential_eq_of_singleIncoming` |
| Section 4, Theorem 4.4 (Eq. (14)) | `FluxSystem.eliminateVirtualSource`, `FluxSystem.eliminateVirtualSource_flux_of_ne`, `FluxSystem.exists_fluxEquiv_isComplexBalanced_erase_virtualSource` |
| Section 4, Theorem 4.5 | `FluxSystem.exists_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes` |
| Section 4, Theorem 4.6 | `ReactionNetwork.exists_flux_isComplexBalanced_fluxEquiv_iff_subset_sourceComplexes`, `ReactionNetwork.exists_flux_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes` |
| Section 4, Theorem 4.7 | `MassActionSystem.exists_dynamicallyEquiv_isComplexBalanced_iff_subset_sourceComplexes`, `MassActionSystem.exists_dynamicallyEquiv_isDetailedBalanced_iff_subset_sourceComplexes` |
| Section 4, Theorem 4.8 | `MassActionSystem.exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_sourceComplexes`, `MassActionSystem.exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_complexes` |
| Section 4, Theorem 4.9 (Eq. (15)) | `FluxSystem.exists_fluxEquiv_isDetailedBalanced_erase_virtualSource`, `FluxSystem.exists_isDetailedBalanced_fluxEquiv_iff_subset_sourceComplexes` |
| Section 4, Theorem 4.10 | `MassActionSystem.exists_dynamicallyEquiv_isReversible_iff_subset_sourceComplexes`, `MassActionSystem.exists_dynamicallyEquiv_isReversible_iff_subset_complexes` |
| Section 4.1, Definition 4.11 (Eq. (16)) & Theorem 4.12 | `ReactionNetwork.deficiency`, `ReactionNetwork.deficiency_eq_finrank_ker_inf_range`, `MassActionSystem.deficiency_eliminateVirtualSource_add_one`, `MassActionSystem.deficiency_eliminateVirtualSource`, `MassActionSystem.one_le_deficiency_of_isVirtualSource` |
| Section 5.1, Eqs. (17), (18a), (18b), (19) & Example 5.1 (Eq. (20)) | `FluxSystem.exists_isFeasibleCBFluxSol_iff`, `FluxSystem.exists_isFeasibleDBFluxSol_iff`, `FluxSystem.twoTargetSquareFlux_exists_isFeasibleCBFluxSol_iff`, `FluxSystem.twoTargetSquareFlux_exists_isComplexBalanced_iff`, `FluxSystem.twoTargetSquareFlux_exists_isDetailedBalanced_iff` |
| Section 5.2, Eqs. (21)–(24) & Example 5.2 (Eq. (25)) | `MassActionSystem.exists_isFeasibleCBMASSol_iff`, `MassActionSystem.exists_isFeasibleDBMASSol_iff`, `MassActionSystem.twoTargetSquareParamMAS_exists_isComplexBalanced_iff`, `MassActionSystem.twoTargetSquareParamMAS_exists_isComplexBalanced_reversibleSquareDiag13`, `ReactionNetwork.deficiency_reversibleSquareDiag13Network`, `ReactionNetwork.card_reactions_reversibleSquareDiag13Network` |
| Section 5.3, Eqs. (26)–(29) | `MassActionSystem.exists_isFeasibleWRMASSol_iff` |
