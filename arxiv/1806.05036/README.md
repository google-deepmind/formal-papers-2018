# Simple Laws about Nonprominent Properties of Binary Relations (`arXiv:1806.05036v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jochen Burghardt, *"Simple Laws about Nonprominent Properties of Binary
Relations"*, `arXiv:1806.05036v2` (November 2018).

## Formalization Notes

Source: Jochen Burghardt, *"Simple Laws about Nonprominent Properties of Binary Relations"*,
`arXiv:1806.05036v2` (November 2018), https://arxiv.org/abs/1806.05036v2.

### 1. Subsection 4.4, Lemma 14 (`nonprominentProperties.tex`, lines 2130–2139)

- **Compiled statement (`arXiv:1806.05036v2`)**: Lemma 14 states that on a finite set $X$, an
  asymmetric and transitive relation can neither be left serial nor right serial, whereas on the
  infinite set $\mathbb{Z}$, the usual strict order $<$ satisfies all four properties
  simultaneously.
- **Empty-carrier boundary guard**: On the empty set $X = \emptyset$ (which is finite), the empty
  relation $R = \emptyset$ is vacuously asymmetric, transitive, left serial, and right serial.
  Accordingly, `Papers.arxiv_1806_05036.not_isSerial_of_isAsymm_of_isTrans` and
  `Papers.arxiv_1806_05036.not_isLeftSerial_of_isAsymm_of_isTrans`
  (`Papers/arxiv_1806_05036/Coreflexive.lean`) include the explicit nonemptiness hypothesis
  `[Nonempty X]` alongside `[Finite X]`, matching the explicit nonemptiness assumption stated in
  Lemma 57. The infinite witness `<` on $\mathbb{Z}$ is formalized as
  `Papers.arxiv_1806_05036.intLtRel_isAsymm_isTrans_isLeftSerial_isSerial`.

### 2. Subsection 4.9, Lemma 43 (`nonprominentProperties.tex`, lines 3679–3693)

- **Compiled statement (`arXiv:1806.05036v2`)**: For a relation $R$ on a set $X$, Lemma 43 states
  that $R$ is right Euclidean if and only if $R' := R{\upharpoonright}_{\mathrm{ran}(R)}$ is an
  equivalence relation and
  $$\forall x \in X \setminus \mathrm{ran}(R)\; \exists y \in \mathrm{ran}(R).\; xR \subseteq [y]_{R'},$$
  and dually that $R$ is left Euclidean if and only if $R' := R{\upharpoonright}_{\mathrm{dom}(R)}$
  is an equivalence relation and
  $$\forall y \in X \setminus \mathrm{dom}(R)\; \exists x \in \mathrm{dom}(R).\; Ry \subseteq [x]_{R'}.$$
- **Empty-relation boundary case**: Throughout `arXiv:1806.05036v2`, the empty relation
  $R = \emptyset$ is explicitly included among binary relations on $X$, and Example 74(2)
  (`nonprominentProperties.tex`, line 5381) proves that $R = \emptyset$ is both left and right
  Euclidean on every set $X$. However, when $X$ is nonempty (for instance on
  $X = \mathrm{Fin}\, 5$, the paper's primary 5-element carrier) and $R = \emptyset$, one has
  $\mathrm{ran}(R) = \mathrm{dom}(R) = \emptyset$ while $X \setminus \mathrm{ran}(R) = X$ is
  nonempty, so no witness $y \in \mathrm{ran}(R)$ (or $x \in \mathrm{dom}(R)$) exists for any
  element of $X$. In the proof of the forward implication (`nonprominentProperties.tex`, lines
  3699–3704), a witness in $\mathrm{ran}(R)$ exists whenever $x$ has at least one $R$-successor
  ($x \in \mathrm{dom}(R)$), whereas elements $x \notin \mathrm{dom}(R)$ satisfy $xR = \emptyset$
  and only admit a witness $y \in \mathrm{ran}(R)$ when $R$ itself is nonempty.
- **Lean counterexamples**:
  - `Papers.arxiv_1806_05036.empty_fin5_isEuclidean_and_not_eucl8_unguarded`
    (`Papers/arxiv_1806_05036/Euclidean.lean`)
  - `Papers.arxiv_1806_05036.empty_fin5_isLeftEuclidean_and_not_leftEucl8_unguarded`
    (`Papers/arxiv_1806_05036/Euclidean.lean`)
- **Amended characterizations**:
  - Unconditional characterizations valid for every relation $R$ on every carrier $X$ (quantifying
    over $x \in \mathrm{dom}(R) \setminus \mathrm{ran}(R)$ and
    $y \in \mathrm{ran}(R) \setminus \mathrm{dom}(R)$, since elements outside $\mathrm{dom}(R)$
    resp. $\mathrm{ran}(R)$ have empty post-set resp. pre-set):
    `Papers.arxiv_1806_05036.isEuclidean_iff_induce_cod_and_succ_subset` and
    `Papers.arxiv_1806_05036.isLeftEuclidean_iff_induce_dom_and_ball_subset`
    (`Papers/arxiv_1806_05036/Euclidean.lean`).
  - Exact quantifier form of Lemma 43 under the nonemptiness hypothesis `R.Nonempty`:
    `Papers.arxiv_1806_05036.isEuclidean_iff_induce_cod_of_nonempty` and
    `Papers.arxiv_1806_05036.isLeftEuclidean_iff_induce_dom_of_nonempty`
    (`Papers/arxiv_1806_05036/Euclidean.lean`).

## Source & Attribution

- **Title**: *Simple Laws about Nonprominent Properties of Binary Relations*
- **Author**: Jochen Burghardt
- **Copyright**: Copyright © 2018 Jochen Burghardt, retained under the Creative Commons Attribution
  4.0 International license.
- **Source**: https://arxiv.org/abs/1806.05036v2 (formalized from version `arXiv:1806.05036v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal text:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or
  representations of any kind, as described in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1806_05036/*.lean`,
  together with `README.md`, constitute an AI-generated formalization adapted from
  `arXiv:1806.05036v2` that translates its mathematical definitions, theorems, proofs, and
  separating examples into Lean 4. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_1806_05036` compile without `sorry` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no
unproved conjecture assumptions:

- **Canonical carrier & reuse**: Homogeneous binary relations on an arbitrary type `X` are
  represented directly on Mathlib's `SetRel X X` (`Set (X × X)`), reusing `SetRel.IsRefl`,
  `SetRel.IsIrrefl`, `SetRel.IsSymm`, `SetRel.IsTrans`, `SetRel.id`, `SetRel.inv`, `SetRel.dom`,
  `SetRel.cod`, `SetRel.ball`, and `SetRel.symmetrize` from `Mathlib.Basic.Rel` together with
  `SetRel.IsSerial`, `SetRel.IsEuclidean`, `SetRel.induce`, and `SetRel.succ` from
  `PaperLib.Logic.Modal`. Cardinality thresholds on possibly infinite sets are expressed via
  Mathlib's non-totalized extended cardinality `ENat.card X : ℕ∞`.
- **Full coverage of Definitions, Lemmas, Examples, and Normal Forms**:
  - **Section 2 (Definitions 1–3)**: All 24 relation properties, their 24 converse (`R.inv`)
    dualities, incomparability `Papers.arxiv_1806_05036.Incomp`, all 15 composite relation classes
    (equivalence, partial equivalence, tolerance, idempotent, trichotomous, non-strict and strict
    partial orders, semi-order, preorder, weak ordering, and partial/total/injective/surjective/
    bijective functions), and restriction/slice operations.
  - **Section 4 (Subsections 4.1–4.15, Lemmas 4–73)**: All 70 lemmas (covering every verified law
    from the Section 3 tables), together with every inline sharpness witness on `Unit`, `Fin 2`,
    `Fin 3`, `Fin 4`, `Fin 6`, `ℕ`, and `ℤ` (plus the classical Scott–Suppes unit-interval
    semi-order `{(p, q) : ℚ × ℚ | p + 1 < q}` on `ℚ`). On Lemma 14 and Lemma 43, see
    `## Formalization Notes` for the empty-carrier and empty-relation boundary treatments.
  - **Section 5 (Examples 74–93)**: All 20 examples, including all 14 properties of `∅` and all 12
    properties of `Set.univ`, the exact 7-element threshold `(7 : ℕ∞) ≤ ENat.card X` and `Fin 7` /
    `ℚ` witnesses for nonempty asymmetric dense relations (Example 76, Law 186), and **both** the
    explicit 6-element separating relations on `Fin 6` **and** universal `ENat.card X ≤ 5` proofs
    under standard Lean axioms for all remaining Quine–McCluskey candidates (Examples 77–93,
    Laws 227–274).
  - **Section 6.1 (Improved relation enumeration)**: Simultaneous row-and-column relabeling
    `Papers.arxiv_1806_05036.relabel`, invariance of all 24 properties from Definition 1,
    lexicographic row profiles `Papers.arxiv_1806_05036.rowProfile`, normalizability
    `Papers.arxiv_1806_05036.exists_perm_isNormalForm`, pruning completeness
    `Papers.arxiv_1806_05036.forall_iff_forall_isNormalForm`, and the 4-element worked example of
    Figure 39. Empirical `C` timing tables and Quine–McCluskey rectangle-ordering commentary in
    Sections 1, 3, and 6.2–6.3 are algorithmic exposition rather than formal theorems.

## Section-to-Module Mapping

| Paper Section / Items | Lean Module | Highlights |
|:--- |:--- |:--- |
| §2 (Definitions 1–3) | `Papers/arxiv_1806_05036/Defs.lean` | 24 properties, 24 `inv` dualities, 15 relation classes, `ENat.card` bridges |
| §4.1–§4.5, §4.7 (Lemmas 4–16, 22–24); §5 (Examples 74–75) | `Papers/arxiv_1806_05036/Coreflexive.lean` | Co-reflexivity, reflexivity, irreflexivity, asymmetry, symmetry, anti-transitivity, `∅` & `Set.univ` |
| §4.10–§4.13 (Lemmas 48–60) | `Papers/arxiv_1806_05036/ConnexSerialUnique.lean` | Density, connex/semi-connex tournament bounds, seriality, finite bijection & odd-cardinality laws |
| §4.9 (Lemmas 36–47) | `Papers/arxiv_1806_05036/Euclidean.lean` | Left/right Euclidean equivalences on domain/range, Lemma 43 counterexamples & adjusted formulations |
| §4.6, §4.8 (Lemmas 17–21, 25–35) | `Papers/arxiv_1806_05036/Incomparability.lean` | Sen's symmetric–transitive decomposition, cycle bounds for `5 ≤ ENat.card X`, Law 265 |
| §4.14–§4.15 (Lemmas 61–73) | `Papers/arxiv_1806_05036/SemiOrder.lean` | Semi-order properties 1 & 2, connex TFAE, 5-element path threshold, unit-interval semi-order on `ℚ` |
| §5 (Examples 76–80; Laws 186, 227, 243, 251–258) | `Papers/arxiv_1806_05036/CardinalityBounds.lean` | 7-element threshold for asymmetric dense relations (`Fin 7`, `ℚ`) and Laws 227, 243, 251–258 |
| §5 (Examples 83–86, 88, 91; Laws 262–264, 266, 268, 271) | `Papers/arxiv_1806_05036/WitnessesTransitive.lean` | `Fin 6` counterexamples and `ENat.card X ≤ 5` proofs for Laws 262, 263, 264, 266, 268, 271 |
| §5 (Examples 81–82, 87, 89–90, 92–93; Laws 259–261, 267, 269–270, 272–274) | `Papers/arxiv_1806_05036/WitnessesSemiOrder.lean` | `Fin 6` counterexamples and `ENat.card X ≤ 5` proofs for Laws 259–261, 267, 269, 270, 272–274 |
| §6.1 (Normal Form & Figure 39) | `Papers/arxiv_1806_05036/NormalForm.lean` | `relabel`, 24-property invariance, lexicographic `rowProfile`, `exists_perm_isNormalForm`, Figure 39 |
