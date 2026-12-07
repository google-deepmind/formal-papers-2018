# Topological entropy for locally linearly compact vector spaces and field extensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ilaria Castellano, *"Topological entropy for locally linearly compact vector spaces and field extensions"* (`arXiv:1809.02144v1`).

## Source & Attribution

- **Title**: *Topological entropy for locally linearly compact vector spaces and field extensions*
- **Author(s)**: Ilaria Castellano
- **Copyright**: Copyright © 2018 Ilaria Castellano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.02144 (`arXiv:1809.02144v1`); DOI: https://doi.org/10.1515/taa-2020-0005; *Topological algebra and its Applications*, 2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, remark, and theorem in `main.tex` (`arXiv:1809.02144v1`) is formalized in `namespace Papers.arxiv_1809_02144` and exported by `Papers/arxiv_1809_02144.lean`.

- **Erratum**: Remark 4.2 (`main.tex:362-365`, `arXiv:1809.02144v1`) contains a minor field-degree typo in its right-hand equality (writing $[K : F] \cdot \mathrm{ent}_K^*(V, \phi) = \mathrm{ent}_K^*(\mathrm{Res}_K^L(\mathrm{Ind}_K^L(V, \phi)))$ instead of $[L : K] \cdot \mathrm{ent}_K^*(V, \phi)$). Both a genuine counterexample (`Papers.arxiv_1809_02144.remark4_2_counterexample`) and the sharp repaired identity (`Papers.arxiv_1809_02144.remark4_2_right_repair`) are proved; see [Formalization Notes](#formalization-notes). All downstream results (Lemma 4.3 and Theorem 4.4) are unaffected and proved in full.

## Module Map

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `LinearlyCompact.lean` | §1, §2.1 | `IsLinearlyCompact`, `IsLocallyLinearlyCompact`, open linearly compact subspaces, properties `(P1)`–`(P6)` |
| `LinearlyCompactDuality.lean` | §2.1, §4.2 | Properties `(P7)`–`(P11)`, projective systems, `DiscreteDual`, Lefschetz duality, splitting $V \cong_{\mathrm{top}} U \oplus V/U$ |
| `CompleteTensorProduct.lean` | §2.2 | `CompleteTensorProduct`, Proposition 2.1 (universal property and continuity), completion equivalence, functoriality, unit isomorphisms |
| `CompleteTensorProductProj.lean` | §2.2 | Mittag-Leffler stabilization, arbitrary projective system realization (`projSystemEquiv`, Remark 2.2), explicit kernel-neighborhood topology (`tensorKernelUniformSpace`, `completionEquiv_projSystem`), additivity of `CompleteTensorProduct.map`, naturality of `rid` and `lid` |
| `TopologicalEntropy.lean` | §2.3 | `cotrajectory`, `cotrajectoryCodim`, `localEntropy`, `topEntropy`, Fekete limit theorem, properties `(eP1)`–`(eP5)` |
| `EntropyReduction.lean` | §4.1, §4.2 | `IsGoodSubspace`, `leftBernoulliShift`, `topEntropy_leftBernoulliShift`, reduction of `topEntropy` on $V_c \times V_d$ to the $(c, c)$ block |
| `RestrictionScalars.lean` | §3.1, §3.3 | `Res`, restriction of scalars on linearly compact and locally linearly compact spaces, functoriality, necessity of $[K : F] < \infty$ |
| `ExtensionScalarsLC.lean` | §3.2 | `IndLC`, $L$-vector-space structure and linear topology, Proposition 3.1, functoriality, universal property |
| `ExtensionScalarsLLC.lean` | §3.3 | `Ind`, filter-basis topology on $L \otimes_K V$, coincidence `Ind.lcEquiv` with `IndLC`, functoriality, product preservation, adjunction `(3.10)` |
| `EntropyChangeOfFields.lean` | §4.1, §4.2 | Bernoulli shift examples, Proposition 4.1 (`prop4_1`), Remark 4.2 (`remark4_2_left`, `remark4_2_right_repair`, `remark4_2_counterexample`, `remark4_2_generate_bernoulli`), Lemma 4.3 (`res_block_decomposition`, `ind_block_decomposition`), Theorem 4.4 (`thm4_4`), non-vacuity witness (`thm4_4_nonvacuity_witness`) |

## Main Theorems

- **Proposition 4.1** (`Papers.arxiv_1809_02144.prop4_1`): For finite field extensions $F \le K \le L$ and every linearly compact $K$-flow $(V, \phi)$,
  $$\mathrm{ent}_F^*(\mathrm{Res}_F^K(V, \phi)) = [K : F] \cdot \mathrm{ent}_K^*(V, \phi) \quad\text{and}\quad \mathrm{ent}_L^*(\mathrm{Ind}_K^L(V, \phi)) = \mathrm{ent}_K^*(V, \phi).$$
- **Theorem 4.4** (`Papers.arxiv_1809_02144.thm4_4`): For finite field extensions $F \le K \le L$ and every locally linearly compact $K$-flow $(V, \phi)$,
  $$\mathrm{ent}_F^*(\mathrm{Res}_F^K(V, \phi)) = [K : F] \cdot \mathrm{ent}_K^*(V, \phi) \quad\text{and}\quad \mathrm{ent}_L^*(\mathrm{Ind}_K^L(V, \phi)) = \mathrm{ent}_K^*(V, \phi).$$

## Formalization Notes

1. **Remark 4.2 — Field-extension degree in the right-hand equality** (`main.tex:362-365`, `arXiv:1809.02144v1`):
   - **Original claim**: For finite field extensions $F \le K \le L$ and a linearly compact $K$-flow $(V, \phi)$, Remark 4.2 states
     $$\mathrm{ent}_K^*(\mathrm{Ind}_F^K(\mathrm{Res}_F^K(V, \phi))) = [K : F] \cdot \mathrm{ent}_K^*(V, \phi) = \mathrm{ent}_K^*(\mathrm{Res}_K^L(\mathrm{Ind}_K^L(V, \phi))).$$
   - **Discrepancy**: While the left-hand equality holds (`Papers.arxiv_1809_02144.remark4_2_left`), Proposition 4.1 yields
     $$\mathrm{ent}_K^*(\mathrm{Res}_K^L(\mathrm{Ind}_K^L(V, \phi))) = [L : K] \cdot \mathrm{ent}_L^*(\mathrm{Ind}_K^L(V, \phi)) = [L : K] \cdot \mathrm{ent}_K^*(V, \phi),$$
     which depends on $[L : K]$ rather than $[K : F]$. Whenever $[K : F] \ne [L : K]$ and $0 < \mathrm{ent}_K^*(V, \phi) < \infty$, the right-hand equality is false.
   - **Counterexample**: Proved under standard Lean axioms in `Papers.arxiv_1809_02144.remark4_2_counterexample` with $F = K = \mathbb{F}_2$ (`ZMod 2`), $L = \mathbb{F}_4$ (`GaloisField 2 2`), $V = \mathbb{N} \to \mathbb{F}_2$, and $\phi$ the 1-dimensional left Bernoulli shift over $\mathbb{F}_2$, where the left-hand side equals $1$ while the right-hand side equals $2$.
   - **Sharp repair**: Proved in `Papers.arxiv_1809_02144.remark4_2_right_repair`:
     $$\mathrm{ent}_K^*(\mathrm{Res}_K^L(\mathrm{Ind}_K^L(V, \phi))) = [L : K] \cdot \mathrm{ent}_K^*(V, \phi).$$
     Combined with `Papers.arxiv_1809_02144.remark4_2_generate_bernoulli`, this confirms the intended application in Remark 4.2 (generating the $n$-dimensional left Bernoulli shift over $K$ using a degree-$n$ field extension $L / K$). No downstream result in the paper depends on the misstated equality.
