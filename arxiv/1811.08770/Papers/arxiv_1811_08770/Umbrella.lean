module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Findlay, "A Dual Construction of the
   Isotropic Landau-Lifshitz Model", arXiv:1811.08770v2 (Physica D 398, 13-22 (2019),
   DOI: https://doi.org/10.1016/j.physd.2019.06.003), https://arxiv.org/abs/1811.08770.
   Original paper copyright (c) 2018 Iain Findlay, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1811_08770.Basic
public import Papers.arxiv_1811_08770.RMatrix
public import Papers.arxiv_1811_08770.STSGenerator
public import Papers.arxiv_1811_08770.PoissonBrackets
public import Papers.arxiv_1811_08770.PeriodicHierarchy
public import Papers.arxiv_1811_08770.HigherHierarchy
public import Papers.arxiv_1811_08770.OpenBoundary

/-!
# A Dual Construction of the Isotropic Landau--Lifshitz Model (`arXiv:1811.08770v2`)

Complete formalization in Lean 4 under standard Lean axioms of Iain Findlay,
*A Dual Construction of the Isotropic Landau-Lifshitz Model*, `arXiv:1811.08770v2`
(Physica D 398, 13-22 (2019), DOI: `10.1016/j.physd.2019.06.003`).

## Modules

- `Papers.arxiv_1811_08770.Basic`: spin coordinates $S_\pm, S_z$, $\mathfrak{sl}_2(\mathbb{C})$
  matrix embedding, Casimir constraints, Lax pair $(U, V)$, auxiliary linear problem, zero-curvature
  equivalences, dual space-evolution equations, and an exact smooth non-constant spin-wave witness.
- `Papers.arxiv_1811_08770.RMatrix`: rational Yangian $r$-matrix, classical Yang--Baxter
  equation, classical reflection equation for $K(\lambda)$, Sklyanin quadratic Poisson bracket
  algebra, involutivity of periodic transfer matrices, and Sklyanin open-boundary transfer
  commutativity.
- `Papers.arxiv_1811_08770.STSGenerator`: Semenov-Tian-Shansky (STS) Lax-partner generators in
  both periodic and open-boundary settings, zero-curvature flows along spectral trajectories, and
  Riccati diagonalization reductions.
- `Papers.arxiv_1811_08770.PoissonBrackets`: ultra-local equal-time and equal-space Poisson
  brackets, linear $r$-matrix algebras, Casimir elements, Hamiltonian evolution equations, and
  Darboux canonical coordinates.
- `Papers.arxiv_1811_08770.PeriodicHierarchy`: gauge-transformation Riccati compatibility,
  abelianization expansions for $U(\lambda)$ and $V(\lambda)$, conserved charges, periodic
  momentum and Hamiltonians, and STS Lax matrices $\mathbb{V}^{(0)}, \mathbb{V}^{(1)},
  \mathbb{V}^{(2)}$ and $\mathbb{U}^{(0)}, \mathbb{U}^{(1)}, \mathbb{U}^{(2)}$.
- `Papers.arxiv_1811_08770.HigherHierarchy`: order-$\mu^2$ dual Lax pair $(U_2, V)$, 6-field
  higher space-evolution system, zero-curvature equivalence, base Lax pair and base STS hierarchy,
  early ($n < 3$) commutativity of the dual hierarchies, and space-time coordinate swap invariance.
- `Papers.arxiv_1811_08770.OpenBoundary`: space-like and time-like open conserved charges, dual
  open Hamiltonian, boundary STS generators, and boundary-condition sewing equivalences.
-/

@[expose] public section

namespace Papers.arxiv_1811_08770

end Papers.arxiv_1811_08770
