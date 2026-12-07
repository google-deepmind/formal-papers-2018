# Sampling Theory for Graph Signals on Product Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sampling Theory for Graph Signals on Product Graphs* (`arXiv:1809.10049v1`) by Rohan Varma and Jelena Kovačević, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies and typographical notes were identified while formalizing Rohan Varma and Jelena Kovačević, *Sampling Theory for Graph Signals on Product Graphs* (`arXiv:1809.10049v1`, `main.tex`).

### 1. Intermediate Proof Identity in Theorem 2 (`main.tex`, Section IV-A, Eq. (15), lines 260–262)

- **Source statement**: In the proof of Theorem 2 (Eq. (15)), the text writes:
  $$\Psi \mathbf{V}_{(K)} = \bigotimes_{j=1}^J \Psi^{(j)} \mathbf{V}_{R_{(j)}}^{(j)} \quad \text{and} \quad \mathrm{rank}(\Psi \mathbf{V}_{(K)}) = \prod_{j=1}^J R_{(l)}.$$
- **Note**: The right-hand side $\bigotimes_{j=1}^J \Psi^{(j)} \mathbf{V}_{R_j}^{(j)}$ equals $\Psi \mathbf{V}_S \in \mathbb{R}^{S \times S}$ (where $\mathbf{V}_S = \bigotimes_{j=1}^J \mathbf{V}_{R_j}^{(j)} \in \mathbb{R}^{N \times S}$ and $S = \prod_{j=1}^J R_j$), which has rank $\prod_{j=1}^J R_j = S$. By contrast, $\Psi \mathbf{V}_{(K)} \in \mathbb{R}^{S \times K}$ has only $K$ columns and rank $K$, which is strictly smaller than $S$ whenever $K < S$ (for instance, in the paper's own Section IV-B example where $K = 3$ and $S = 6$).
- **Counterexample and formalization**:
  - `Papers.arxiv_1809_10049.erratum_proof_rank_counterexample` (`Papers/arxiv_1809_10049/ToyExampleAndErrata.lean`) exhibits the explicit two-factor instance $J = 2$, $N_1 = N_2 = 2$, $\mathbf{V}^{(1)} = \mathbf{V}^{(2)} = \mathbf{I}_2$, $\Psi^{(1)} = \Psi^{(2)} = \mathbf{I}_2$, $R_1 = R_2 = 2$, $S = 4$, and $K = 3$, proving $\mathrm{rank}(\Psi \mathbf{V}_{(3)}) = 3 \neq 4 = R_1 R_2$.
  - `Papers.arxiv_1809_10049.productGraphRecovery` (`Papers/arxiv_1809_10049/ProductGraph.lean`) states and proves the corrected rank identity $\mathrm{rank}(\Psi \mathbf{V}_S) = \prod_{j=1}^J R_j = S$, from which $\Phi \Psi$ acts as the identity on $\mathrm{BL}_S(\mathbf{V}_S) \supseteq \mathrm{BL}_K(\mathbf{V})$ and the conclusion of Theorem 2 holds unconditionally.

### 2. Minor Typographical Symbol Notes

- **Theorem 1 (`main.tex`, Section IV, line 190)**: The statement prints $\mathbf{x} \in \mathrm{BL}_K(\mathbf{U})$ where Definition 1 (line 155) and Section IV-A (line 218) write $\mathrm{BL}_K(\mathbf{V})$ and the theorem uses $\mathbf{V}_{(K)}$; `singleGraphRecovery` uses `IsBandlimited V K x` in accordance with Definition 1.
- **Section IV preamble (`main.tex`, lines 160–164)**: The text writes $J$ for the sample count in two sentences alongside $M < N$ and $\mathbf{x}_{\mathcal{M}} = \Psi \mathbf{x} \in \mathbb{R}^M$; `samplingMatrix` uses the row dimension $m$ ($M$ in the paper).
- **Section IV-B (`main.tex`, line 290)**: The text prints "$R_2 = R_1 = \{1,3\}$" where $R_1 = \{1,3,4\}$ had just been defined of size $3$ and $R_2$ has size $|R_2| = 2$ (selecting nodes $\{2,3\}$ in $\Psi^{(2)}$ and Figure 3, with $|R_1||R_2| = 6$).

## Source & Attribution

- **Title**: *Sampling Theory for Graph Signals on Product Graphs*
- **Author(s)**: Rohan Varma, Jelena Kovačević
- **Copyright**: Copyright © 2018 Rohan Varma, Jelena Kovačević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.10049 (`arXiv:1809.10049v1`); arXiv cs.IT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, algebraic identities, sampling and interpolation theorems, sample complexity bounds, and the worked two-factor product-graph example from `arXiv:1809.10049v1` under standard Lean axioms:

1. **Single-Graph GFT and Bandlimited Sampling (`SingleGraph.lean`, Sections II, III-A, and IV)**:
   - Spectral decompositions $\mathbf{A} = \mathbf{V}\Lambda\mathbf{V}^{-1}$, symmetry in the orthogonal eigenvector case $\mathbf{V}^{-1} = \mathbf{V}^T$, the graph Fourier transform $\widehat{\mathbf{x}} = \mathbf{V}^{-1}\mathbf{x}$, and inverse graph Fourier transform $\mathbf{x} = \mathbf{V}\widehat{\mathbf{x}}$.
   - $K$-bandlimited graph signals $\mathrm{BL}_K(\mathbf{V})$ (Definition 1), row-selection sampling matrices $\Psi$, the rank obstruction preventing universal recovery of all signals when $m < N$, single-graph perfect recovery $\mathbf{x} = \Phi \Psi \mathbf{x}$ with sampled graph shift $\mathbf{A}_{\mathcal{M}} = \mathbf{W}^{-1}\Lambda_{(K)}\mathbf{W}$ (Theorem 1), and existence of $K$ linearly independent rows in $\mathbf{V}_{(K)}$.

2. **Product-Graph Spectral Theory and Structured Sampling (`ProductGraph.lean`, Sections II, III-B, and IV-A)**:
   - Two-factor Kronecker ($\mathbf{A}_1 \otimes \mathbf{A}_2$), Cartesian ($\mathbf{A}_1 \oplus \mathbf{A}_2$), and strong ($\mathbf{A}_1 \boxtimes \mathbf{A}_2$) graph products with adjacency characterizations.
   - Multi-factor Kronecker products over $J$ graph atoms (`kroneckerPi`), mixed-product and inverse identities $\mathbf{U} = \mathbf{V}^{-1}$, spectral decomposition $\mathbf{A} = \mathbf{V}\Lambda\mathbf{U}$, tensor-product eigenvector-eigenvalue pairs, and multiplicativity of matrix rank.
   - Multi-index bandlimited signals supported on a $K$-element frequency set $I \subseteq \prod_{j=1}^J \mathcal{R}_j$ with $S = \prod_{j=1}^J R_j$, sample complexity inequalities $K \le S \le K^J$, structured product-graph sampling $\Psi = \bigotimes_{j=1}^J \Psi^{(j)}$ and interpolation $\Phi = \bigotimes_{j=1}^J \Phi^{(j)}$ achieving exact recovery $\mathbf{x} = \Phi \Psi \mathbf{x}$ (Theorem 2), and sampled product graph shift decomposition $\mathbf{A}_{\mathcal{M}} = \bigotimes_{j=1}^J \mathbf{A}^{(j)}_{\mathcal{M}}$.

3. **Worked Two-Factor Example & Proof Discrepancy Counterexample (`ToyExampleAndErrata.lean`, Section IV-B)**:
   - Explicit construction of the two weighted factor graphs $\mathbf{A}_1 \in \mathbb{R}^{4 \times 4}$ and $\mathbf{A}_2 \in \mathbb{R}^{3 \times 3}$ and the operators $\Psi^{(1)}, \Phi^{(1)}, \Psi^{(2)}, \Phi^{(2)}$ from Section IV-B, proving $\Psi^{(1)}\Phi^{(1)} = \mathbf{I}_3$, $\Psi^{(2)}\Phi^{(2)} = \mathbf{I}_2$, $\Psi\Phi = \mathbf{I}_6$, idempotence of $\Phi\Psi$, exact recovery on the 6-dimensional interpolation subspace (and any 3-dimensional bandlimited subspace therein), and the eigenspace match for $\mathbf{A}_2$.
   - Compiling counterexample to the intermediate rank identity written in the proof of Theorem 2 (`## Formalization Notes`).

Note: Informal complexity comparisons and remarks on extensions to noisy sampling or Cartesian-product smoothness bounds in Section IV-C are discussion commentary rather than formal statements.

## Module Map

- `Papers/arxiv_1809_10049/SingleGraph.lean`: single-graph spectral decompositions, GFT/IGFT, `IsBandlimited`, `samplingMatrix`, and `singleGraphRecovery`.
- `Papers/arxiv_1809_10049/ProductGraph.lean`: Kronecker/Cartesian/strong graph products, multi-factor `kroneckerPi` spectral decomposition, sample bounds $K \le S \le K^J$, and `productGraphRecovery`.
- `Papers/arxiv_1809_10049/ToyExampleAndErrata.lean`: Section IV-B two-factor product-graph example and Theorem 2 proof-step counterexample.
- `## Formalization Notes`: statement discrepancies and formalization notes for `arXiv:1809.10049v1`.
