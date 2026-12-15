# Formalization of `arxiv:1802.10163`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of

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
| Sec. 2.1: filtrations `F^C`, compensators, Def. 2.1 (local independence), local independence model, Def. 2.2 (local independence graph) | `filtration`, `IsCompensator`, `LocallyIndependent`, `localIndepModel`, `localIndependenceGraph` | `LocalIndependence.lean` |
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
| Def. A.1 (bereaved graph), δ-separation | `DMG.bereaved`, `DMG.DeltaSep` | `DeltaSeparation.lean` |
| Eq. (A.1) | `DMG.muSep_union_iff_deltaSep` | `DeltaSeparation.lean` |
| Remarks in Sec. A: paths suffice, the head at the final node is obsolete | `DMG.deltaSep_iff_forall_isPath`, `DMG.deltaSep_iff_forall_not_interiorFrom` | `DeltaSeparation.lean` |
| δ*-separation in the graph `α → β` (Sec. A) | `DMG.deltaSep_singleEdge` | `DeltaSeparation.lean` |
| Def. B.1, Def. B.2 (pairwise and global Markov property) | `IndepModel.PairwiseMarkov`, `IndepModel.GlobalMarkov` | `MarkovProperties.lean` |
| `S_d`, `S`, the bijection `s`, `I^d = s⁻¹(I)` (Sec. B) | `IndepModel.triplesD`, `IndepModel.triplesS`, `IndepModel.bijOn_condUnion`, `IndepModel.didelez`, `DMG.setOf_deltaSep_eq`, `DMG.forall_deltaSep_mem_didelez_iff` | `MarkovProperties.lean` |
| DMGs with all loops: `I(G₁) ∩ S = I(G₂) ∩ S ⇔ I(G₁) = I(G₂)`; the maximal element has all loops (Sec. B) | `DMG.HasAllLoops`, `DMG.indepModel_inter_triplesS_eq_iff`, `DMG.HasAllLoops.maximalGraph` | `MarkovProperties.lean` |
| Def. C.1 (m-separation) | `DMG.MSep` | `Augmentation.lean` |
| Def. C.2, Lemma C.3 (unrolled graph) | `DMG.unrolled`, `DMG.mSep_unrolled_of_muSep`, `DMG.muSep_of_mSep_unrolled`, `DMG.exists_forall_muSep_iff_mSep_unrolled` | `Unrolled.lean` |
| Def. C.4, Def. C.5, global Markov property and faithfulness for time series (Sec. C) | `LocallyIndependentTS`, `IndepModel.Faithful`, `globalMarkov_localIndepModelTS`, `faithful_localIndepModelTS` | `TimeSeries.lean` |
| Def. D.1, Prop. D.2 | `DMG.historyVersion`, `DMG.muSep_iff_mSep_historyVersion` | `Augmentation.lean` |
| Def. D.3, Prop. D.4 | `DMG.augmented`, `DMG.muSep_iff_undirSep_augmented` | `AugmentedGraph.lean` |
| Theorem 1 of Richardson (2003), cited in the proof of Prop. D.4 | `DMG.mSep_iff_undirSep_augmented` | `AugmentedGraph.lean` |
| Innovation theorem (discussion in Sec. E) | `exists_isCompensator_of_condExp_density` | `Compensators.lean` |
| Prop. E.1 | `locallyIndependent_of_condExp_density` | `Compensators.lean` |
| Lemma F.1 | `DMG.IsMaximal.exists_isDirectedInducing_delDir` | `EdgeRemoval.lean` |
| Lemma F.2 | `DMG.IsMaximal.markovEquiv_delDir`, `DMG.IsMaximal.markovEquiv_delBi` | `EdgeRemoval.lean` |

`Supergraph.lean` contains auxiliary results on supergraphs and on replacing edges by walks
that are used throughout. `WalkMap.lean` contains auxiliary results on transferring walks to
a supergraph, on splitting a walk at the occurrences of an added edge, and on composing open
walks, used in the proofs of Lemmas 5.4 and 5.8. `ProcessMeasurability.lean` contains three
standard facts on continuous-time processes that are not in Mathlib and are used for
Proposition E.1: a process with right-continuous paths is jointly measurable, the time
integral of a jointly measurable process is measurable, and an adapted process with
continuous paths is predictable.

## Formalization Notes

**Scope.** The formalization covers every numbered definition, theorem, proposition, lemma
and corollary of the paper and of its supplementary material (Sections A–F). It also covers
the arguments that are given in the text of the supplementary material without a numbered
statement: equation (A.1) and the remarks on δ- and δ*-separation in Section A; the bijection
`s`, the two formulations of the global Markov property and the claim on DMGs with all loops
in Section B; the global Markov property and faithfulness of the local independence model of a
time series in Section C; and the innovation theorem in Section E.

The following parts of the paper are not formalized.
- *Examples.* Examples 2.3, 3.7, 4.2, 4.11, 4.12 and 5.13, and the remarks in the text that
  rest on examples or figures: that the local independence model is in general not symmetric
  (Section 2.1); that the inverse of a `μ`-connecting walk need not be `μ`-connecting, and
  that there can be a `μ`-connecting walk but no `μ`-connecting path (Section 3.1); that DGs
  are not closed under marginalization (Section 3.2); that the conditions of Lemmas 5.4 and
  5.8 are necessary (Section 5.3); that a Markov equivalence class need not have a least
  element, and that not every subset of the dashed edges of a DMEG can be removed
  (Section 5.4).
- *Statements made in the running text.*
  - Section 2.1: the identity `E(X_t^β ∣ F_t^C) = X_t^β` for `β ∈ C`. Only the adaptedness of
    `X^β` to `F^C` is proved (`measurable_filtration`).
  - Section 2.3: DAGs, ADMGs and complete graphs are not defined; no formalized statement
    uses them.
  - Section 3.1: that a route is a path, a cycle, or the composition of a path and a cycle.
  - Section 3.2: the canonical DG `C(G)`, and the claim that a DMG satisfying (3.3) is the
    latent projection of its canonical DG.
  - Section 4.1: that `pa(β) ⊆ D(α, β)` when there is no directed edge from `α` to `β`, with
    equality in a DG.
  - Sections 5.3 and 5.4: that `α` is a potential parent and a potential sibling of itself if
    and only if `α ∈ u(α, I(G))`, so that in a maximal DMG either both loops at a node are
    present or neither; and that one of the two loops is present in every Markov equivalent
    DMG satisfying (3.3).
  - Section 5.5: that the DMEG can be constructed from the maximal DMG with a number of
    separation tests that is linear in the number of edges. Propositions 4.10, 5.11 and 5.12,
    on which this rests, are formalized.
  - Section C: that the unrolled graph `D_T(G)` is acyclic; the structural equations of the
    time series and the pairwise Markov property of `D_T(G)` that they imply; and the
    concluding statement that for every DG there is a time series whose local independence
    model is faithful to it.
  - Section E: the statements on the optional and the predictable projection in the
    discussion preceding Proposition E.1, other than the innovation theorem; and the
    reformulation of Proposition E.1 in terms of indistinguishable optional projections.
- *Results cited from the literature.* The existence and uniqueness of compensators (Rogers
  and Williams), the global Markov property for point processes (Didelez, 2008), the
  equivalence of the pairwise and global Markov properties for DAGs (Section C), and the
  existence of faithful distributions (Meek, 1995).

Where a formalized argument of the paper applies one of the statements that are not
formalized, its conclusion is a hypothesis of the Lean statement; see the notes on Sections C
and E below.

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
- *Continuous time (Section 2.1 and Section E).* A process is a family `X α t : Ω → ℝ` with
  `α : V` and time `t : ℝ≥0`. The source uses a compact time interval `[0, T]`; a process on
  `[0, T]` is the special case of a process that is constant after time `T`. The filtration
  `F^C` (`filtration hX μ C`) is `⋂_{s > t} F_s^{C,0}` completed by the measurable sets of
  measure zero. It is right-continuous (`iInf_filtration_le`, `isRightContinuous_filtration`)
  and contains the measurable null sets (`measurableSet_filtration_of_null`); when the
  probability space is complete it is complete in the sense of Mathlib
  (`isComplete_filtration`).
- A compensator of `Z` with respect to a filtration `𝓖` (`IsCompensator 𝓖 μ Z Λ`) is a
  `𝓖`-predictable process `Λ` of finite and integrable variation such that
  `E(Z_t ∣ 𝓖_t) - Λ_t` is a `𝓖`-martingale. Predictability is Mathlib's
  `IsStronglyPredictable`. "Finite and integrable variation" (`HasIntegrableVariation`) is the
  statement that the total variation is bounded by an integrable random variable, which is the
  usual statement when the total variation is measurable (`hasIntegrableVariation_iff`).
- Local independence `A ↛ B ∣ C` (`LocallyIndependent hX μ A B C`) is the statement that for
  all `β ∈ B` there is an `F^C`-predictable process that is a compensator of `X^β` with
  respect to `F^{A ∪ C}`. No existence or uniqueness theorem for compensators is used, and the
  standing assumption of the source that the coordinates are right-continuous and of finite
  and integrable variation is not part of the definition.
- The time integral `∫₀ᵗ h_s ds` of a path `h : ℝ≥0 → ℝ` is written as the interval integral
  `∫ s in (0 : ℝ)..t, h s.toNNReal` over `ℝ`, since Mathlib has no Lebesgue measure on `ℝ≥0`.
- *Discrete time (Section C).* A time series is a family `X s α : Ω → E` with `s : ℕ`. Local
  independence is stated with Mathlib's conditional independence of `σ`-algebras, which
  requires `Ω` to be a standard Borel space.

**Deviations from the source.** The Lean proofs follow the arguments of the written proofs,
with the exceptions and remarks listed here.
- *Proposition 3.13.* In the proof of the first inclusion in the source (an edge of the latent
  projection is in the output of the algorithm), the step "if `e_l` is present then `e_{l+1}`
  is added" fails when the walk has a loop at a node of `M`, since a triroute has a middle
  node different from its endpoints. In the formalization such loops are skipped; removing a
  loop at a node of `M` from the walk creates no collider (see the lemma
  `exists_step_of_walk_of_terminal` in `Marginalization.lean`). The statement is not
  affected.
- *Propositions 4.5 and 4.10.* Extremal indices in the source (the maximal index `k` in the
  proof of Proposition 4.5, the largest index `j` in the proof of Proposition 4.10) are
  obtained by induction along the walk. In Proposition 4.10 the claim that an index `i` exists
  uses that a walk without noncolliders and with all nodes in `An(α, β)` can be shortened to
  an inducing path, which is implicit in the source.
- *Lemma 5.8.* When the added edge `e` occurs twice on the route, the source considers
  `β ← α → β`; the other order, `α → β ← α`, is excluded explicitly as the route must have a
  head at its final node.
- *Proposition 5.12.* The informal "trimmed down" step of the proof is replaced by an explicit
  argument.
- *Lemma F.2.* The proof of the second claim, which the source describes as similar to that of
  the first, is carried out by the same substitution of edges on a `μ`-connecting walk.
- *Lemma C.3.* "For large enough `T`" is formalized as the existence of a `T₀` that works for
  all `A, B, C` simultaneously, on a finite node set
  (`DMG.exists_forall_muSep_iff_mSep_unrolled`). As in the written proof, `T₀ = 3(|E| + 1) + 1`
  works, where `|E|` is the number of edges (`DMG.muSep_of_mSep_unrolled`). The written proof
  uses without comment that a route has length at most `|E| + 1` and that an ancestor of `C`
  has a directed path to `C` with at most `|E|` edges; both are proved. A version for fixed
  `A, B, C` without the finiteness assumption, which is not in the source, is
  `DMG.exists_forall_muSep_of_mSep_unrolled`.
- *Proposition D.4.* The proof follows the source: Proposition D.2, removal of all loops from
  `G(B)` (`DMG.removeLoops`, `DMG.mSep_removeLoops`), and Theorem 1 of Richardson (2003)
  applied to the resulting graph. The cited theorem is not available in Mathlib and is proved
  in this package as `DMG.mSep_iff_undirSep_augmented`, for arbitrary DMGs and for `A` and `B`
  disjoint from `C`. Its proof is not taken from Richardson (2003); it goes through a walk
  form of the criterion (`DMG.undirSep_augmented_iff`) and the fact that a walk on which every
  collider is in `An(C)` and no noncollider is in `C` can be trimmed down to an m-connecting
  path. The proof uses neither acyclicity, in agreement with the remark in the source, nor
  the absence of loops, so the removal of loops is not needed for the conclusion; it is kept
  to follow the source.

- *Section A.* Equation (A.1) is proved for an arbitrary DMG and for disjoint `A` and `B`,
  with no condition on `C` (the source: a DG and disjoint `A`, `B`, `C`). The written proof
  of the direction from a `μ`-connecting walk given `C ∪ B` in `G` to a `δ`-connecting walk
  has a gap: it takes the subwalk up to the first node in `B` and concludes that it is
  `δ`-connecting, but a collider on the subwalk is an ancestor of `C ∪ B` in `G` and need not
  be an ancestor of `C` in `G^B`. Example: `α → c ← d → b` and `c → b'` with `A = {α}`,
  `B = {b, b'}`, `C = ∅`. The proof is repaired by rerouting: at the first collider that is
  not an ancestor of `C` in `G^B`, the walk is continued along a directed path into `B`. The
  statement is not affected.
- *Section B.* The claim that for DMGs with all directed and bidirected loops
  `I(G₁) ∩ S = I(G₂) ∩ S` if and only if `I(G₁) = I(G₂)` is stated in the source without
  proof. It is proved here from the following fact (`DMG.not_muSep_iff_of_hasAllLoops`): in
  such a graph, for `x ≠ y` outside `C`, `y` is not `μ`-separated from `x` by `C` if and only
  if `y` is not separated from `x` by `C ∪ {y}`, or `x` is not separated from `y` by
  `C ∪ {x}`, or there is `c ∈ C` that is not separated from `x` by `C` and not separated from
  `y` by `C`. The equivalence of the pairwise and global Markov properties for point
  processes cited from Didelez (2008) is not formalized.
- *Section C.* The structural equations and the resulting pairwise Markov property of the
  unrolled graphs are not formalized. The hypotheses of the two results are that for every `T`
  the distribution of `X_{s ≤ T}` satisfies the global Markov property with respect to
  `D_T(G)` (for disjoint sets of nodes), and, for faithfulness, that for some
  `T ≥ 3(|E| + 1) + 1` conditional independence implies `m`-separation in `D_T(G)`. The source
  passes through conditional independence of `X^{A ∖ C}_{s<T}` and the vector `X^B_T`; local
  independence only gives this for each coordinate `β ∈ B` separately, and the Lean proof
  applies faithfulness for each `β`, which suffices.
- *Proposition E.1.* The source gives no proof; it derives the proposition from the preceding
  discussion, in which the martingale property is stated to be clear. The Lean proof
  constructs the compensator `Λ₀ + ∫₀ᵗ m_s ds` from the `F^C`-adapted version `m` of the
  optional projection and proves predictability (via continuity of the paths), integrable
  variation and the martingale property (via Fubini's theorem). The hypotheses are read as
  follows. "`X^β` has a compensator with respect to `F^V` of the form `Λ₀ + ∫₀ᵗ λ_s ds`": the
  process `Λ₀ + ∫₀ᵗ λ_s ds` satisfies `IsCompensator`; only its martingale property is used.
  "Integrable right-continuous process `λ`": right-continuous paths, measurable coordinates,
  and `E ∫₀^∞ |λ_s| ds < ∞`. "The optional projection has an `F^C`-adapted version": there is
  a right-continuous `F^C`-adapted process `m` with `m_t = E(λ_t ∣ F_t^{A ∪ C})` almost surely
  for every `t`. The optional projection itself is not defined. The process `m` is set to zero
  on the null set of sample points where its path is not integrable; this is where the
  completeness of `F^C` is used. The abstract form for filtrations `𝓗 ≤ 𝓖 ≤ 𝓕`
  (`exists_isCompensator_of_condExp_density`) assumes joint integrability of `λ` instead of
  right-continuity.

**Use of AI.** The Lean code was written with an AI coding assistant (Claude, Anthropic)
under the direction of Niels Richard Hansen. The statements have not yet been independently
reviewed line by line against the source.
