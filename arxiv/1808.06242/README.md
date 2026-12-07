# Non-isomorphism of categories of algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Walter D. Neumann's paper *Non-isomorphism of categories of algebras* (`arXiv:1808.06242v1`, `math.RA`), proving that two categories $\mathfrak{A}(\Delta)$ and $\mathfrak{A}(\Delta')$ of algebras of arbitrary (possibly infinitary) similarity types $\Delta = (K_i)_{i \in I}$ and $\Delta' = (L_j)_{j \in J}$ are isomorphic (or equivalent) as categories if and only if $\Delta$ and $\Delta'$ are equivalent types.

## Formalization Notes

The following discrepancies in `main.tex` (`arXiv:1808.06242v1`) were identified and resolved during formalization:

1. **Codomain of a $K$-ary operation on $F$ (Section 1, `main.tex:47`)**:
   - **Original text**: *"Let $f \colon F^K \to K$ be a $K$--ary operation on $F$ ($F, K$ any sets)."*
   - **Note**: The codomain is printed as $K$ rather than $F$, whereas the immediately following definition of $\operatorname{supp}(f)$ on `main.tex:49-52` compares $f(\alpha) = f(\beta)$ for $\alpha, \beta \in F^K$ and Section 1 throughout treats $K$-ary operations on $F$ as maps $F^K \to F$.
   - **Formalization**: Formalized with the intended codomain `(K → F) → F` in `PaperLib.UniversalAlgebra.opSupport` and `PaperLib.UniversalAlgebra.essentialRank` (`PaperLib/Algebra/Universal/InfinitaryAlgebra/Support.lean`).

2. **Endomorphism-monomorphism criterion for rank-1 free algebras (Section 2, proof of Lemma 2, `main.tex:141-142`)**:
   - **Original text**: *"For instance, $P \in \mathfrak{A}(\Delta)$ is a free algebra if and only if every epimorphism to $P$ has a section, and it furthermore has rank $1$ if and only if every morphism $P \to P$ is mono."*
   - **Note**: Among projective (free) algebras $P \cong F_\Delta(X)$ in $\mathfrak{A}(\Delta)$, the condition that every endomorphism $P \to P$ is a monomorphism requires two additional hypotheses not stated explicitly in the parenthetical remark:
     1. **Non-initiality ($|X| \neq 0$)**: When $X = \emptyset$, the rank-0 free algebra $F_\Delta(\emptyset)$ is initial in $\mathfrak{A}(\Delta)$, so its sole endomorphism is $\mathrm{id}_{F_\Delta(\emptyset)}$, which is trivially a monomorphism even though $F_\Delta(\emptyset)$ has rank $0$ rather than $1$.
     2. **Absence of nullary operations ($\forall i \in I,\, K_i \neq \emptyset$)**: When $\Delta$ possesses a nullary operation $c$ ($K_{i_0} = \emptyset$), the constant endomorphism $F_\Delta(1) \to F_\Delta(1)$ determined by $\iota_1(*) \mapsto c$ also fixes $c \in F_\Delta(1)$, so it maps the distinct elements $\iota_1(*) \neq c$ to the same value and is therefore not a monomorphism.
   - **Formalization**:
     - `Papers.arxiv_1808_06242.mono_endomorphism_freeAlg_empty` (`Papers/arxiv_1808_06242/AbstractIso.lean`) confirms that every endomorphism of `FreeAlg Δ PEmpty` is monic at rank `0`.
     - `Papers.arxiv_1808_06242.not_mono_const_freeAlg_pointed_unit` (`Papers/arxiv_1808_06242/AbstractIso.lean`) exhibits a non-monic constant endomorphism of `FreeAlg OpSignature.pointed PUnit` when a nullary constant is present.
     - `Papers.arxiv_1808_06242.AlgCat.projective_and_endo_mono_iff_iso_freeUnit` (`Papers/arxiv_1808_06242/AbstractIso.lean`) proves Neumann's exact criterion under `NoNullaryOps Δ` and `¬ Nonempty (IsInitial P)`.
     - `Papers.arxiv_1808_06242.IsCategoricalRankOneFree` and `Papers.arxiv_1808_06242.AlgCat.isCategoricalRankOneFree_iff_iso_freeUnit` (`Papers/arxiv_1808_06242/AbstractIso.lean`) characterize rank-1 free algebras purely categorically (projective, non-initial, and coproduct-indecomposable among projectives) for **all** operational signatures $\Delta$, including signatures with nullary operations, ensuring that Lemma 2 and the Main Theorem hold unconditionally without extra assumptions on $\Delta$.

## Source & Attribution

- **Title**: *Non-isomorphism of categories of algebras*
- **Author(s)**: Walter D. Neumann
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1808.06242 (`arXiv:1808.06242v1`); arXiv math.RA (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, the main theorem, and the concluding Schreier primitive class generalization in `main.tex` (`arXiv:1808.06242v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Infinitary Universal Algebra Foundation** (`PaperLib.Algebra.Universal.InfinitaryAlgebra.{Basic,Free,Support,Variety}`):
  - Operational signatures `PaperLib.UniversalAlgebra.OpSignature`, cardinal-indexed equivalence `OpSignature.Equiv`, `Δ`-algebras `InfinitaryAlgebra`, homomorphisms, subalgebras, products, and the concrete category `AlgCat.{u} Δ` with amnestic strictification of pseudoconcrete isomorphisms (`Basic.lean`).
  - Inductive free term algebras `Term Δ X` and `FreeAlg Δ X`, universal mapping property, free–forgetful adjunction, corepresentability of the forgetful functor, coproduct decomposition, constructor disjointness, basis cardinality invariance, Kurosh–Schreier subalgebra freeness, surjectivity of epimorphisms, and characterization of projectives (`Free.lean`).
  - Felscher's coordinate support `opSupport`, essential rank `essentialRank`, surjective evaluation homomorphism onto `X`-ary algebraic operations `algebraicOps`, Słomiński's cardinal bound `slominskiBound`, variety rank `varietyRank`, and exact support of fundamental operation terms (`Support.lean`).
  - Infinitary equational varieties `PrimitiveClass`, relativized free algebras `PrimitiveClass.FreeAlg`, characterization of regular epimorphisms as surjections, regular-projective objects, and Schreier primitive classes `PrimitiveClass.IsSchreier` (`Variety.lean`).
- **Paper Formalization** (`Papers.arxiv_1808_06242`):
  - `Papers/arxiv_1808_06242/Reindexing.lean`: signature reindexing (`reindex`, `reindexFunctor`, `reindexCatIso`), proving that equivalent signatures `Δ.Equiv Δ'` induce strict concrete and abstract categorical isomorphisms (`exists_concreteIso_of_equiv`, `nonempty_catIso_of_equiv`).
  - `Papers/arxiv_1808_06242/ConcreteIso.lean`: Neumann's Lemma 1 — partitioning `nonBasisSet Δ X = F \ X` by the equivalence relation `endoEquivSetoid` generated by endomorphism reachability `endoReachRel`, establishing the bijection `opIdxEquivClassQuot : Δ.Idx ≃ OpClassQuot Δ X` when `varietyRank Δ ≤ #X`, recovering arity cardinalities `#(Δ.Arity i)` via essential ranks of orbit generators (`essentialRank_of_isClassEndoGenerator`), and deducing `Δ.Equiv Δ'` from any concrete equivalence or concrete isomorphism (`equiv_of_concreteEquivalence`, `equiv_of_concreteIso`, `exists_concreteIso_iff_equiv`, `nonempty_overForgetIso_iff_equiv`).
  - `Papers/arxiv_1808_06242/AbstractIso.lean`: Neumann's Lemma 2 (`AlgCat.nonempty_natIso_forget_of_equivalence`, `AlgCat.exists_concreteIso_of_catIso`), Neumann's Main Theorem (`equiv_of_catIso`, `equiv_of_equivalence`, `equiv_iff_nonempty_catIso`, `equiv_iff_nonempty_equivalence`), and concrete and abstract non-isomorphism witnesses (`not_nonempty_catIso_unary_magma`, `not_nonempty_catIso_pointed_empty`, `not_nonempty_catIso_countableInfinitary_magma`).
  - `Papers/arxiv_1808_06242/SchreierVarieties.lean`: generalization to Schreier primitive classes whose rank-1 free algebras are not isomorphic to free algebras of any other rank (`PrimitiveClass.nonempty_natIso_forget_of_equivalence`, `PrimitiveClass.exists_concreteIso_of_catIso`, `PrimitiveClass.nonempty_overForgetIso_of_catIso`).
