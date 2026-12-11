# Formalization of `arxiv:1802.10163`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the graph-theoretical results of

> Søren Wengel Mogensen and Niels Richard Hansen,
> *Markov equivalence of marginalized local independence graphs*, arXiv:1802.10163v2.

All declarations live in the namespace `Papers.arxiv_1802_10163`. There are no `sorry`s and
only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

## Source & Attribution

- **Source:** <https://arxiv.org/abs/1802.10163v2>
- **Authors:** Søren Wengel Mogensen, Niels Richard Hansen
- **License of the source:** arXiv.org perpetual, non-exclusive license 1.0
  (<https://arxiv.org/licenses/nonexclusive-distrib/1.0/>). The formalization is contributed
  by one of the authors of the paper (Niels Richard Hansen).
- **License of the formalization:** Apache-2.0, see [`LICENSE`](LICENSE).
- No source files of the manuscript are included in this package.

## Section Map

Numbering follows v2 on arXiv, including its supplementary material (Sections A–F).

| Source | Lean declaration | File |
| :--- | :--- | :--- |
| Def. 2.6 (DMG), walks, routes, `An` | `DMG`, `DMG.Walk`, `DMG.Walk.IsRoute`, `DMG.An` | `Basic.lean` |
| Def. 3.1–3.2 (μ-connecting walk, μ-separation) | `DMG.Walk.MuConnecting`, `DMG.MuSep` | `Basic.lean` |
| Independence models, Markov equivalence | `IndepModel`, `DMG.indepModel`, `DMG.MarkovEquiv` | `Basic.lean` |
| Prop. 3.3 | `DMG.exists_muConnecting_allColliders` | `Basic.lean` |
| Prop. 3.5 | `DMG.exists_muConnecting_route` | `Route.lean` |
| Prop. 3.6 | `DMG.separable_iff_not_dir` | `Separability.lean` |
| Def. 3.8 (latent projection) | `DMG.latentProjection` | `LatentProjection.lean` |
| Prop. 3.9 | `DMG.biLoopClosed_latentProjection` | `LatentProjection.lean` |
| Prop. 3.10 | `DMG.no_loops_iff_muSep_compl` | `Separability.lean` |
| Prop. 3.11 | `DMG.mem_An_latentProjection_iff` | `LatentProjection.lean` |
| Thm. 3.12, eq. (3.1) | `DMG.muSep_latentProjection_iff`, `DMG.mem_indepModel_latentProjection_iff` | `LatentProjection.lean` |
| Prop. 3.13 (marginalization algorithm) | `DMG.AlgStep`, `DMG.algStep_wellFounded`, `DMG.algStep_output` | `Marginalization.lean` |
| Def. 4.3 (maximal DMG) | `DMG.IsMaximal` | `Maximal.lean` |
| Def. 4.4 (inducing paths) | `DMG.Walk.IsInducing`, `DMG.Walk.IsDirectedInducing` | `InducingPath.lean` |
| Prop. 4.5 | `DMG.exists_muConnecting_of_isInducing` | `InducingPath.lean` |
| Cor. 4.6 | `DMG.mem_u_of_isInducing` | `InducingPath.lean` |
| Prop. 4.7 | `DMG.indepModel_addBi_of_isInducing` | `InducingPath.lean` |
| Prop. 4.8 | `DMG.indepModel_addDir_of_isDirectedInducing` | `InducingPath.lean` |
| Def. 4.9, Prop. 4.10 | `DMG.D`, `DMG.muSep_D_of_not_isInducing` | `InducingPath.lean` |
| Def. 5.1, Prop. 5.2, Prop. 5.3, Lemma 5.4 | `IndepModel.PotentialSiblings`, `DMG.potentialSiblings_iff_graphical`, `DMG.potentialSiblings_of_bi`, `DMG.indepModel_addBi_of_potentialSiblings` | `PotentialSiblings.lean` |
| Def. 5.5, Prop. 5.6, Prop. 5.7, Lemma 5.8 | `IndepModel.PotentialParent`, `DMG.potentialParent_iff_graphical`, `DMG.potentialParent_of_dir`, `DMG.indepModel_addDir_of_potentialParent` | `PotentialParents.lean` |
| Thm. 5.9 | `DMG.markovEquiv_maximalGraph`, `DMG.le_maximalGraph_of_markovEquiv`, `DMG.isMaximal_maximalGraph` | `Maximal.lean` |
| Def. 5.10 (DMEG) and the remark following it | `DMG.dashed`, `DMG.IsMaximal.mem_dashed_iff` | `DMEG.lean` |
| Prop. 5.11 | `DMG.IsMaximal.markovEquiv_delDir_iff`, `DMG.IsMaximal.inl_mem_dashed_iff` | `EdgeRemoval.lean`, `DMEG.lean` |
| Prop. 5.12 | `DMG.IsMaximal.markovEquiv_delBi_iff`, `DMG.IsMaximal.inr_mem_dashed_iff` | `EdgeRemoval.lean`, `DMEG.lean` |
| Def. C.1 (m-separation) | `DMG.MSep` | `Augmentation.lean` |
| Def. C.2, Lemma C.3 (unrolled graph) | `DMG.unrolled`, `DMG.mSep_unrolled_of_muSep`, `DMG.exists_forall_muSep_iff_mSep_unrolled` | `Unrolled.lean` |
| Def. D.1, Prop. D.2 | `DMG.historyVersion`, `DMG.muSep_iff_mSep_historyVersion` | `Augmentation.lean` |
| Def. D.3, Prop. D.4 | `DMG.augmented`, `DMG.muSep_iff_undirSep_augmented` | `AugmentedGraph.lean` |
| Lemma F.1 | `DMG.IsMaximal.exists_isDirectedInducing_delDir` | `EdgeRemoval.lean` |
| Lemma F.2 | `DMG.IsMaximal.markovEquiv_delDir`, `DMG.IsMaximal.markovEquiv_delBi` | `EdgeRemoval.lean` |

`Supergraph.lean` contains auxiliary results on supergraphs and on replacing edges by walks
that are used throughout.

## Formalization Notes

**Scope.** The formalization covers the graph-theoretical content of the paper. Not
formalized are the probabilistic parts: local independence and the local Markov property
(Definitions 2.1–2.2 and Section B), the time-series interpretation of unrolled graphs in
Section C, and Proposition E.1 on compensators. Also not formalized are the comparison with
δ-separation in Section A and the examples.

**Modelling choices.**
- A DMG on a node type `V` is a set of directed edges and a symmetric set of bidirected edges
  (`G.dir a b` and `G.bi a b` are the corresponding relations); loops of both kinds are
  allowed and there is no finiteness assumption unless stated. A walk records the orientation
  of every edge, and "head at a node" is tracked by propositions.
- An independence model is a set of triples `(A, B, C)` of subsets of `V`; no restriction to
  disjoint sets is imposed.
- The latent projection onto `O` and induced subgraphs are graphs on the subtype of `O`; the
  history version `G(B)` is a graph on `V ⊕ B`; the unrolled graph `D_T(G)` is a graph on
  `Fin (T + 1) × V`.
- Results proved by adding edges one at a time (Theorem 5.9 and its consequences) assume
  `[Finite V]`.
- The DMEG of a maximal DMG `N` (Definition 5.10) is represented by `N` together with its set
  of dashed edges `DMG.dashed N`. An edge is an element of `(V × V) ⊕ (V × V)`; the two
  orientations `(α, β)` and `(β, α)` of a bidirected edge denote the same edge.

**Deviations from the source.**
- *Proposition 3.13.* The termination argument in the source does not account for loops at
  nodes of `M`. In the formalization a step of the algorithm (`DMG.AlgStep`) is not applied to
  a loop at the node being eliminated; with this reading, termination
  (`DMG.algStep_wellFounded`) and correctness of the output (`DMG.algStep_output`) are proved.
- *Proposition 5.12.* The informal "trimmed down" step of the proof is replaced by an explicit
  argument.
- *Propositions 4.10, Lemmas 5.4, 5.8, F.1 and F.2.* The statements are those of the source;
  the Lean proofs are organized differently from the written proofs (they use a general
  walk-replacement lemma, `DMG.indepModel_eq_of_segments`, and inductions over suffixes of
  walks).
- *Lemma C.3.* "For large enough `T`" is formalized as the existence of a `T₀` that works for
  all `A, B, C` simultaneously, on a finite node set
  (`DMG.exists_forall_muSep_iff_mSep_unrolled`); a version for fixed `A, B, C` without the
  finiteness assumption is `DMG.exists_forall_muSep_of_mSep_unrolled`.
- *Proposition D.4.* The source derives the result from Proposition D.2 and Theorem 1 of
  Richardson (2003), after removing loops. Here the augmentation criterion is proved directly
  for arbitrary DMGs, loops included, as `DMG.undirSep_augmented_iff`. It is stated for walks
  on which every collider is in `An(C)` and no noncollider is in `C`, rather than for
  m-connecting paths, and assumes `A` and `B` disjoint from `C`. A walk version of
  Proposition D.2 (`DMG.muSep_iff_forall_not_mInterior`) connects the two.

**Use of AI.** The Lean code was written with an AI coding assistant (Claude, Anthropic)
under the direction of Niels Richard Hansen. The statements have not yet been independently
reviewed line by line against the source.
