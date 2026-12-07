# Stinespring's Construction as an Adjunction

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arthur J. Parzygnat, *"Stinespring's construction as an adjunction"*,
*Compositionality* 1, Issue 2 (2019), DOI `https://doi.org/10.32408/compositionality-1-2`
(`arXiv:1807.02533v2`).

## Source & Attribution

- **Title**: *Stinespring's construction as an adjunction*
- **Author(s)**: Arthur J. Parzygnat
- **Copyright**: Copyright © 2019 Arthur J. Parzygnat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.02533 (`arXiv:1807.02533v2`); DOI: https://doi.org/10.32408/compositionality-1-2; Compositionality, Volume 1, Issue 2 (2019) (December 20, 2019), compositionality:13505
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, remarks with formal
claims, and explicit counterexamples across Sections 2–7 and Appendix B of `arXiv:1807.02533v2` are
formalized inside `namespace Papers.arxiv_1807_02533` under standard Lean axioms (Remark 6.17 on
Paschke/Westerbaan dilations for von Neumann algebras is an informal literature comparison with no
theorem claimed in the paper).

## Formalization Notes

- **Lemma 7.18 (`finDimStinespringDilation_iso`)**: Notation 2.1 sets $\mathbb{N} = \{1, 2, 3, \dots\}$,
  under which Lemma 7.18 states the existence of a multiplicity $p \in \mathbb{N}$ and a unitary
  $R : \mathcal{H} \to \mathbb{C}^n \otimes \mathbb{C}^p$ for every finite-dimensional Stinespring
  representation $(\mathbb{C}^k, \mathcal{H}, \pi, V)$ of an OCP map
  $\varphi : \mathcal{M}_n(\mathbb{C}) \leadsto \mathcal{B}(\mathbb{C}^k)$. At the zero-space
  boundary ($\varphi = 0$ and $\mathcal{H} = \{0\}$), the dimension identity $\dim \mathcal{H} = np$
  with $n \ge 1$ forces $p = 0$. In `Papers/arxiv_1807_02533/Commutants.lean`,
  `finDimStinespringDilation_iso` allows $p : \mathbb{N}$ (including $p = 0$ when $\mathcal{H}$ is
  trivial) and records the exact positivity condition `Nontrivial S.hilbert → 0 < p`.

## Section-to-Module Mapping

| Source Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Appendix B | `Papers/arxiv_1807_02533/TwoCategory.lean` | Oplax-natural transformations, modifications, 2-categorical adjunctions, Yoneda universal properties (`adjunction_iff_universalPropertyLeft`, `adjunction_iff_universalPropertyRight`), and lifting of pointwise adjunctions in functor 2-categories (`adjunctionOfPointwise`, `adjunctionFunctorCatOfPointwise`). |
| Section 2 | `Papers/arxiv_1807_02533/OCP.lean` | Categories `OCP(A)` and `OpSt(A)` of operator-valued completely positive maps and operator states, morphism characterizations (`opStHom_tfae_of_unitary`), counterexamples (`exImplication1_witness`, `exImplication2_witness`), direct-sum characterization (`exists_opStHom_iff_directSum`), and contravariant functors `OCPFunctor`, `OpStFunctor`. |
| Sections 3–4 | `Papers/arxiv_1807_02533/AnchoredRep.lean` | Categories `AnRep(A)` and `PAnRep(A)` of anchored and preserving anchored representations, subspace morphism characterization (`alternate_morphism_panrep_iff`), pointed representations, contravariant functors `AnRepFunctor`, `PAnRepFunctor`, and strict naturality of restriction (`restAnRepStrongTrans`, `restPAnRepStrongTrans`). |
| Section 5 (i)–(ii) | `Papers/arxiv_1807_02533/StinespringFunctor.lean` | Stinespring functors `stineFunctor` and `pStineFunctor` on `OCP(A)` and `OpSt(A)`. |
| Section 5 (iii), (v) | `Papers/arxiv_1807_02533/StinespringCounit.lean` | Pullback natural transformations `stinePullbackTrans`, `pStinePullbackTrans`, counit transformations `counitAnRep`, `counitPAnRep`, strict unit identities `restAnRep_comp_stineFunctor`, `restPAnRep_comp_pStineFunctor`, and pointwise adjunctions `stineAdjunction`, `pStineAdjunction`. |
| Section 5 (iv), (vi)–(viii) & Remark B.40 | `Papers/arxiv_1807_02533/StinespringAdjunction.lean` | Oplax-natural transformations `stineOplaxTrans`, `pStineOplaxTrans`, counit modifications `counitMod`, `pCounitMod`, main 2-categorical Stinespring adjunctions `stinespringAdjunction`, `pStinespringAdjunction`, and simplified pointwise-lifted adjunctions (`stinespringAdjunctionSimplified`, `pStinespringOplaxIsoSimplified`). |
| Section 6 (universal properties) | `Papers/arxiv_1807_02533/UniversalProperties.lean` | Stinespring representations `StinespringRep`, universal property of counit maps (`universalPropMorphismStine`), initiality in `StinespringRep` (`stinespringInitial`, `stineRep_isInitial`), minimal unitary equivalence (`minimalStinespring_uniqueIso`), and algebra-morphism functoriality (`stinePullbackComponent_eq_counit`, `stinePullbackComponent_comp`). |
| Section 6 (dagger structure & partial isometries) | `Papers/arxiv_1807_02533/PartialIsometries.lean` | Dagger categories `OCP(A)` and `AnRep(A)`, partial isometries and their partial order, non-closure under composition (`exists_partialIsometry_comp_not_partialIsometry`), unitary and isometry/co-isometry extensions, unique minimal connecting partial isometries (`connectingPartialIsometry`, `connectingStinespringReps`), and order equivalence (`intertwiningOrders_iff`). |
| Section 7 (GNS comparison) | `Papers/arxiv_1807_02533/GNSComparison.lean` | Pointed GNS adjunction `pGNSAdjunction`, faithful non-full embeddings `sigma` and `upsilon` (`sigma_faithful`, `upsilon_faithful`, `upsilon_and_sigma_not_full_complex`), strict compatibility with restriction (`sigma_comp_rest_oplax_eq`), and invertible modification `pGNSUpsilonIso` ($\Sigma \circ \mathbf{GNS}^{\bullet} \cong \mathbf{Stine} \circ \Upsilon$). |
| Section 7 (matrix dilations & commutants) | `Papers/arxiv_1807_02533/Commutants.lean` | Matrix-unit decomposition of representations of $M_n(\mathbb{C})$ (`matrixTensorEquivOfRep`, `finDimStinespringDilation_iso`), commutant $C^*$-subalgebras (`commutantStarSubalgebra`, `isClosed_commutant`), and scalar, tensor-factor, matrix, and block-diagonal commutant characterizations (`commutant_top_eq_scalars`, `commutant_includeLeft_eq_includeRight`, `commutant_matrixRep_eq`, `commutant_blockSumRep_eq`). |
| Section 7 (matrix purification) | `Papers/arxiv_1807_02533/Purification.lean` | Purifications of states and OCP maps, existence and finite-dimensionality (`purificationPostulate_existence`, `finiteDimensional_stinespringSpace`), Chiribella–D'Ariano–Perinotti purification theorem for matrix algebras (`chiribellaPurification`), non-uniqueness (`chiribellaPurification_not_unique`), and isometry/co-isometry generalization (`chiribellaPurification_isometry_or_coisometry`). |
| Section 7 (finite-dimensional $C^*$-algebra purification) | `Papers/arxiv_1807_02533/FiniteDimPurification.lean` | Unitary extension of partial isometries in commutants of finite-dimensional von Neumann algebras (`exists_unitary_commutant_extending_partialIsometry_finiteDimensional`), purification postulate for finite-dimensional $C^*$-algebras (`fdCAlgPurification`), and maximal block-diagonal extensions with counterexample when $c_j - d_j$ changes sign (`droppingEquivalenceDirectSum_maximal_extension`, `droppingEquivalenceDirectSum_counterexample`). |
