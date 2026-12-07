# Formalization of `arXiv:1809.00828v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite cell discretization, multi-level $hp$-refinement block structure,
spectral pseudoinverse stabilization, Additive-Schwarz conditioning, and parallel assembly theory in
J. N. Jomo et al., *Robust and parallel scalable iterative solutions for large-scale finite cell
analyses* (`arXiv:1809.00828v2`).

## Formalization Notes

This document records statement discrepancies identified between the compiled LaTeX source of
J. N. Jomo et al., *Robust and parallel scalable iterative solutions for large-scale finite cell
analyses* (`arXiv:1809.00828v2`), and the Lean 4 formalization in
[`Papers/arxiv_1809_00828/`](Papers/arxiv_1809_00828/), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Remark 3 (`preconditioning/preconditioning.tex:120-122`)

### Source Statement (`arXiv:1809.00828v2`)

In Section 3.2 (*Stabilization using pseudo inverses*), Remark 3 discusses the effect of replacing
singular or near-singular submatrix inverses with relative-threshold pseudoinverses (Eq. (10)):

1. It states that because the stabilized preconditioner `S` generally has a non-trivial nullspace,
   zero-initialized Krylov solvers such as Conjugate Gradient theoretically do not fully converge to
   the exact solution *"unless `b` is exactly in the range `R(A)`"*.
2. It states quantitatively that even when disregarded kernel modes are present in the solution:
   *(i)* the relative residual still converges to at least `ε`;
   *(ii)* the relative energy error (Eq. (13)) still converges to at least `√ε`;
   and *(iii)* the relative preconditioned residual (Eq. (12)) can theoretically
   still converge to `0`.

### Note

1. **Range condition (`b ∈ R(A)` vs. `b ∈ R(A S)`)**: In linear elasticity with `α > 0` (or
   penalty stabilization making `A` SPD, see `Papers.arxiv_1809_00828.posDef_fcmStiffness`), `A`
   is nonsingular, so `LinearMap.range A.toEuclideanLin = ⊤`
   (`Papers.arxiv_1809_00828.range_toEuclideanLin_eq_top_of_posDef`), meaning `b ∈ R(A)` holds
   automatically for every right-hand side `b`. However, zero-initialized preconditioned Krylov
   iterates lie in the Krylov subspace `K_m(S A, S b) ≤ R(S)`
   (`Papers.arxiv_1809_00828.krylovSubspace_mul_le_range`). Consequently, the unique
   `A`-energy-norm minimizer `x_star = rangeEnergyMinimizer A S x_ref` in `R(S)` recovers
   `x_ref = A⁻¹ b` if and only if `x_ref ∈ R(S)`, which is equivalent to `b = A x_ref ∈ R(A S)`
   (`Papers.arxiv_1809_00828.rangeEnergyMinimizer_eq_self_iff`), rather than `b ∈ R(A)`.
2. **Unweighted relative error lower bounds (`ε` and `√ε`)**: Because `λ_thres = ε * λ_max(M_B)` is
   defined relative to the largest block eigenvalue, an exact solution `x_ref` can lie entirely in
   the truncated kernel `ker S` (`S b = 0`, `x_keep = 0`) while still having `b ∈ R(A)` and nonzero
   norm `‖b‖ > 0`, `‖x_ref‖_A > 0`. On any such mode, zero-initialized PCG remains identically `0`
   at every iteration, giving relative residual `1 > ε` and relative energy error `1 > √ε` for all
   `ε ∈ (0, 1)`. (Part *(iii)* holds whenever `S b ≠ 0`: the relative preconditioned residual
   vanishes at `rangeEnergyMinimizer A S x_ref` by
   `relPrecondResidual_rangeEnergyMinimizer_eq_zero`.)

### Formalized Witness (`KrylovRangeAnalysis.lean`)

Theorem `Papers.arxiv_1809_00828.exists_computePreconditioner_pcg_kernel_mode_witness` constructs,
for every `ε` with `0 < ε < 1`, a coupled non-diagonal SPD matrix `A : Matrix (Fin 2) (Fin 2) ℝ`
with `A = !![(1 + ε) / 2, (-1 + ε) / 2; (-1 + ε) / 2, (1 + ε) / 2]` (`A 0 1 ≠ 0`), a single
global block `Finset.univ`, and `x_ref = (1, 1)` such that:

- `A.PosDef` holds and `b = A x_ref ∈ LinearMap.range A.toEuclideanLin`;
- `stabilizedBlockSum A Finset.univ blocks ε` has positive diagonal entries `1 / 2`, so the
  diagonal Jacobi fallback in `computePreconditioner` is inactive and
  `S = computePreconditioner A Finset.univ blocks ε = stabilizedBlockSum A Finset.univ blocks ε`
  is genuinely singular (`¬ IsUnit S`);
- `S b = 0` and `rangeEnergyMinimizer A S x_ref = 0`;
- `0 < ‖b‖`, `0 < A.energyNorm x_ref`, and for every iteration `m : ℕ`,
  `pcgIterate A S b 0 m = 0`, with
  `ε < ‖b - A (pcgIterate A S b 0 m)‖ / ‖b‖ = 1` and
  `√ε < relEnergyError A x_ref (pcgIterate A S b 0 m) = 1`.

### Adjusted formulation (`KrylovRangeAnalysis.lean`)

For SPD `A` and `S = thresholdPseudoInv A ε` (`0 < ε`), letting `x_keep = S.hermitianRangeProj x_ref`
and `x_ker = x_ref - x_keep`:

- **Exact range criterion (`rangeEnergyMinimizer_eq_self_iff`)**:
  `rangeEnergyMinimizer A S x_ref = x_ref ↔ x_ref ∈ LinearMap.range S.toEuclideanLin ↔`
  `A.toEuclideanLin x_ref ∈ LinearMap.range (A * S).toEuclideanLin`.
- **Absolute residual and energy bounds (`thresholdPseudoInv_remark3_abs_bounds`)**:
  `x_star = x_keep`, `‖b - A x_star‖ ≤ ε * λ_max(A) * ‖x_ker‖`, and
  `‖x_ref - x_star‖_A ≤ √(ε * λ_max(A)) * ‖x_ker‖`.
- **Unconditional operator-norm relative bounds (`thresholdPseudoInv_remark3_opNorm_rel_bounds`)**:
  for every nonzero `x_ref`,
  `‖b - A x_star‖ / (‖A‖ * ‖x_ref‖) ≤ ε` and `‖x_ref - x_star‖_A / (√‖A‖ * ‖x_ref‖) ≤ √ε`.
- **Kept-mode-dominant relative bounds (`thresholdPseudoInv_remark3_rel_bounds`)**: when
  `x_keep ≠ 0`, `λ_max(A) * ‖x_ker‖ ≤ ‖A x_keep‖` implies `‖b - A x_star‖ / ‖b‖ ≤ ε`, and
  `√λ_max(A) * ‖x_ker‖ ≤ ‖x_keep‖_A` implies `relEnergyError A x_ref x_star ≤ √ε`.
- **Vanishing preconditioned residual (`precondResidual_rangeEnergyMinimizer_eq_zero`,
  `relPrecondResidual_rangeEnergyMinimizer_eq_zero`)**: `S (b - A x_star) = 0`, so
  `relPrecondResidual S A b x_star = 0` whenever `S b ≠ 0`.

### 2. Section 3.2 Truncated-Block Multiplicity Bound `≤ 2^d` on Locally Refined Multi-Level `hp` Overlay Meshes (`preconditioning/preconditioning.tex:82`)

### Source Statement (`arXiv:1809.00828v2`)

In Section 3.2 (*Selecting suitable blocks*, Figure 3 and Table 3,
`preconditioning/preconditioning.tex:82`), after describing 1D block truncation on a multi-level
$hp$ grid, the paper states:

> *"The truncation in multiple dimensions is achieved by the tensor product of the procedure in one
> dimension, yielding blocks of $(p+1)^d$ basis functions. Moreover, this choice of blocks not only
> reduces the size of each block, but also ensures that the number of blocks a single basis
> function belongs to is at most $2^d$."*

### Note

1. **Cartesian tensor-product multi-level $hp$ meshes (bound holds)**: When a $d$-dimensional
   multi-level $hp$ mesh is a genuine Cartesian product of 1D refinement hierarchies
   (`MlhpMesh d N₀`), the tensor product of the 1D truncation procedure yields blocks of exact size
   `(p + 1)^d` that span all `Q_p` polynomials on every leaf box (`qpPolynomial_span_truncatedBlock_on_leaf`
   in `MultiLevelHpCartesianD.lean`) and satisfy the `≤ 2^d` multiplicity bound
   (`blockMultiplicity_truncated_le_pow` in `MultiLevelHpBlocks.lean`).
2. **General locally refined 2D/3D overlay meshes with arbitrary hanging nodes (bound fails)**: On a
   genuine locally refined hierarchical overlay mesh (`OverlayMesh d N₀` in
   `MultiLevelHpOverlay.lean`, e.g., Figure 2(b)/(c) of `problemformulation/problemformulation.tex`),
   topological boundary deactivation forces every higher-level (`ℓ ≥ 1`) basis function to vanish on
   any interface adjacent to an unrefined coarse leaf (`hangingEdge2D_boundary_deactivation`,
   `hangingFace3D_boundary_deactivation` in `MultiLevelHpHangingNode.lean`). Consequently, on the
   2D mesh `hangingEdgeMesh2D K` (`[0, 1]^2` unrefined adjacent to `[1, 2] × [0, 1]` uniformly
   refined `K` times) and the 3D mesh `hangingFaceMesh3D K` (`[0, 1]^3` unrefined adjacent to
   `[1, 2] × [0, 1]^2` uniformly refined `K` times), **no** leaf-indexed block family `blocks` can
   simultaneously span `Q_p` (or even constant functions for large `K`) on every leaf while keeping
   every active basis function in at most `2^d` leaf blocks.

### Formalized Witnesses (`MultiLevelHpHangingNode.lean`)

All witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
using genuine $C^0$ globally linearly independent overlay basis functions (`continuous_overlayBasis`,
`linearIndependent_overlayBasis` in `MultiLevelHpOverlay.lean`):

- **2D hanging edge (`impossibility_2d_hangingNode_multiplicity`,
  `impossibility_2d_hangingNode_multiplicity_trace`)**: For any `p ≥ 1`, `K ≥ 2`, and any block
  assignment `blocks` on `hangingEdgeMesh2D K` whose spans cover `Q_p` on each leaf (or merely on
  the interface `{x₀ = 1}`), the active coarse corner hat `coarseCornerHatD p`
  (`coarseCornerHatD_active`) must belong to at least `2 ^ K + 1` leaves (`> 4 = 2^2`).
- **2D constant-span lower bound (`impossibility_2d_hangingNode_multiplicity_const`)**: Even if
  each leaf block only spans the constant function `1`, whenever `4 * (p + 1) < 2 ^ K` some active
  basis function belongs to strictly more than `4` leaf blocks.
- **3D hanging face (`impossibility_3d_hangingNode_multiplicity`,
  `impossibility_3d_hangingNode_multiplicity_trace`,
  `impossibility_3d_hangingNode_multiplicity_depth3`)**: For any `p ≥ 1`, `K ≥ 2`, and any block
  assignment `blocks` on `hangingFaceMesh3D K` spanning `Q_p` on each leaf, `coarseCornerHatD p`
  must belong to at least `4 ^ K + 1` leaves (`> 8 = 2^3`; at refinement depth `K = 3`, at least
  `65 > 8` leaf blocks).
- **3D constant-span lower bound (`impossibility_3d_hangingNode_multiplicity_const`)**: Even if
  each leaf block only spans `1`, whenever `8 * (p + 1)^2 < 4 ^ K` some active basis function
  belongs to strictly more than `8` leaf blocks.

### Adjusted formulation (`MultiLevelHpBlocks.lean`, `MultiLevelHpCartesianD.lean`)

The `≤ 2^d` multiplicity bound and `(p + 1)^d` tensor-product truncation hold rigorously under the
explicit hypothesis that the multi-level $hp$ mesh has Cartesian tensor-product refinement
structure (`MlhpMesh d N₀`: `blockMultiplicity_truncated_le_pow` in `MultiLevelHpBlocks.lean`,
`qpPolynomial_span_truncatedBlock_on_leaf` and `linearIndependent_truncatedBlock_on_leaf` in
`MultiLevelHpCartesianD.lean`). On general locally refined 2D/3D overlay meshes with arbitrary
hanging-node depth `K`, preserving leaf-wise polynomial span requires coarse interface basis
functions to appear in `Ω((2^(d-1))^K)` leaf blocks unless refinement grading/level-jump limits
are imposed or polynomial completeness on hanging interfaces is relaxed.

### 3. Block-Selection Threshold Convention (Section 3.2 Eq. (8) vs. Figure 9)

### Source Statement (`arXiv:1809.00828v2`)

In Section 3.2 (*Optimizing the number of blocks*, `preconditioning/preconditioning.tex:90-96`), the
prose around Eq. (8) (`η_T = |T ∩ Ω_phys| / |T|`) selects blocks for elements whose volume fraction
is strictly smaller than the threshold (`η_T < η_bar`). However, Section 5.2
(`numericalresults/numericalresults.tex:170`) states that `η_bar = 1.0` yields *"the preconditioner
with a block for every element"* (`η_T ≤ 1`), and Figure 9's caption states *Preconditioning of cut
cells with `η_T ≤ η_bar`*.

### Adjusted formulation (`SpectralStabilization.lean`)

Following Figure 9 and the Section 5.2 boundary behavior at `η_bar = 1.0`,
`Papers.arxiv_1809_00828.etaSelectedBlocks` defines selection using the closed threshold `η_T ≤ η_bar`
so that `etaSelectedBlocks_one_eq_univ` and `computePreconditioner_eta_one` recover full
Additive-Schwarz preconditioning at `η_bar = 1` without excluding intact interior elements (`η_T = 1`).
At `η_bar = 0`, `computePreconditioner_eta_zero` retains only zero-volume exterior elements (if any),
reducing to Jacobi diagonal scaling on physical DOFs.

All remaining mathematical claims formalized from `arXiv:1809.00828v2` hold as stated without
formalization notes.

## Source & Attribution

- **Title**: *Robust and parallel scalable iterative solutions for large-scale finite cell analyses*
- **Author(s)**: John N. Jomo, Frits de Prenter, Mohamed Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke, Vera Nübel, Harald van Brummelen, Ernst Rank (listed in `template/titleAndAuthors.tex` with `E. H. van Brummelen`)
- **Copyright**: Copyright © 2018 John N. Jomo, Frits de Prenter, Mohamed Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke, Vera Nübel, Harald van Brummelen, Ernst Rank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.00828 (`arXiv:1809.00828v2`); DOI: https://doi.org/10.1016/j.finel.2019.01.009; arXiv math.NA (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including these [Formalization Notes](#formalization-notes)) is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Discrepancies

- **Mathematical scope**: Covers all compiled mathematical definitions, constructions, theoretical
  estimates, algorithms, and remarks in Sections 2–4 and the mathematical convergence metrics
  (Eq. (12)–(13)) and overlap counts (Table 3) of Section 5 of `arXiv:1809.00828v2`:
  - Section 2.1 (Eq. (1)): modified linear-elasticity FCM weak form,
    Walpole-projector coercivity, SPD stiffness matrix, non-vacuity witness, and the Sobolev–Korn–trace
    bridge (`FiniteCellSobolevBridge.lean`) connecting $C^0$ MLHP bases to `TauCeti.PDE`
    $H^1$/Korn coercivity and curved cut domains.
  - Section 2.2 (Figure 2): dyadic multi-level $hp$ refinement trees
    (1D, Cartesian tensor-product $d$D, and general locally refined $d$D overlay meshes),
    boundary/parent topological deactivation rules, $C^0$-continuity, and global linear independence.
  - Section 3.1: element volume fractions (Eq. (5)),
    tensor-product $Q_p$ cut-cell condition-number scaling (Eq. (4)), Remark 1 failure of
    Jacobi diagonal scaling as well as forward Gauss–Seidel and Symmetric Gauss–Seidel (`CutCellGaussSeidel.lean`)
    vs. single-block Schwarz optimality, index-block Additive-Schwarz preconditioner
    (Eq. (6)), variational Additive-Schwarz lemma (Eq. (7)),
    graph-coloring spectral equivalence, and PCG Chebyshev convergence.
  - Section 3.2: full vs. truncated Additive-Schwarz blocks (Figure 3), exact `(p + 1)^d` `Q_p`
    span and bounded `≤ 2^d` (`≤ 8` in 3D) overlap on Cartesian tensor-product multi-level $hp$
    meshes vs. unbounded `2^(d K)` full-block overlap (Table 3), hanging-node multiplicity
    impossibility on general locally refined 2D/3D overlay meshes (`MultiLevelHpHangingNode.lean`),
    Remark 2 singular PSD range compatibility and Krylov solvability at `α = 0`, block-selection
    threshold `η_bar` (Eq. (8)), and spectral pseudoinverse stabilization (Eq. (10)).
  - Section 4: conflict-free OpenMP graph-coloring assembly (Section 4.1), two-layer MPI
    ghost-element partition invariance with a 1D $P^1$ 1-layer sharpness counterexample
    (Section 4.2, Figure 4), and Algorithm 1 (`computePreconditioner`).
- **Source discrepancies and conventions (`## Formalization Notes`)**:
  1. **Remark 3 (`preconditioning/preconditioning.tex:120-122`, `arXiv:1809.00828v2`)**: Exact Krylov
     convergence with a singular stabilized preconditioner `S` for SPD `A` is stated to fail
     "unless `b` is exactly in the range `R(A)`," and the relative residual and relative energy error
     are stated to converge to at least `ε` and `√ε`. For SPD `A`,
     `LinearMap.range A.toEuclideanLin = ⊤` (`Papers.arxiv_1809_00828.range_toEuclideanLin_eq_top_of_posDef`),
     whereas zero-initialized Krylov iterates lie in `range S` and reach `x_ref = A⁻¹ b` iff
     `x_ref ∈ range S` (equivalently `b ∈ range (A * S)` via `rangeEnergyMinimizer_eq_self_iff`).
     Theorem `Papers.arxiv_1809_00828.exists_computePreconditioner_pcg_kernel_mode_witness` constructs
     a coupled non-diagonal `2 × 2` SPD witness where `b ∈ range A`, `S b = 0`, all PCG iterates stay
     at `0`, and relative errors remain `1 > ε` and `1 > √ε`; theorems
     `thresholdPseudoInv_remark3_abs_bounds`, `thresholdPseudoInv_remark3_opNorm_rel_bounds`, and
     `thresholdPseudoInv_remark3_rel_bounds` establish the sharp absolute, operator-norm relative,
     and kept-mode-dominant relative bounds.
  2. **Section 3.2 truncated-block multiplicity `≤ 2^d` (`preconditioning/preconditioning.tex:82`,
     `arXiv:1809.00828v2`)**: The `≤ 2^d` multiplicity bound and `(p + 1)^d` block span hold on
     Cartesian tensor-product multi-level $hp$ meshes (`blockMultiplicity_truncated_le_pow`,
     `qpPolynomial_span_truncatedBlock_on_leaf`). On general locally refined 2D/3D overlay meshes with
     arbitrary hanging nodes (`hangingEdgeMesh2D K`, `hangingFaceMesh3D K`), topological boundary
     deactivation forces every leaf-indexed block family spanning `Q_p` (or even constants for large `K`)
     to place the coarse corner hat `coarseCornerHatD p` in at least `2^K + 1 > 4` (2D) or
     `4^K + 1 > 8` (3D; `≥ 65` at depth 3) leaf blocks (`impossibility_2d_hangingNode_multiplicity`,
     `impossibility_3d_hangingNode_multiplicity`, `impossibility_3d_hangingNode_multiplicity_depth3`).
  3. **Block-selection threshold `<` vs. `≤` (Section 3.2 Eq. (8) vs. Figure 9)**: Clarifies the
     notation mismatch by adopting `η_T ≤ η_bar` in `etaSelectedBlocks`, matching Figure 9 and
     Section 5.2 (`computePreconditioner_eta_one`).
  See [Formalization Notes](#formalization-notes) for full details.
- **Empirical benchmark note**: Sections 5.1–5.3 report empirical finite-element runs
  (spherical-cavity cube, CT lumbar vertebra, die-cast gearbox housing, cluster timing plots; the
  arXiv source distribution omits the external figure image files) rather than mathematical theorems,
  so those empirical FE runs and plots are not numerically simulated in Lean. The mathematical
  diagnostics and scaling mechanisms from Section 5 (Eq. (12)–(13), Table 3 overlap bounds, Jacobi
  vs. Schwarz conditioning, negative rounding eigenmodes, `η_bar` trade-offs, and parallel
  invariance) are formalized.

## Module Map

The package consists of 15 leaf modules under `Papers.arxiv_1809_00828`:

- [`FiniteCellWeakForm.lean`](Papers/arxiv_1809_00828/FiniteCellWeakForm.lean): Linear-elasticity FCM weak form
  (Eq. (1)), coercivity, SPD stiffness, and Remark 2 range compatibility.
- [`FiniteCellSobolevBridge.lean`](Papers/arxiv_1809_00828/FiniteCellSobolevBridge.lean): Sobolev–Korn–trace bridge
  connecting Section 2.2 $C^0$ MLHP bases to `TauCeti.PDE` $H^1$/Korn coercivity and curved cut domains.
- [`CutCellConditioning.lean`](Papers/arxiv_1809_00828/CutCellConditioning.lean): Volume fractions (Eq. (5)),
  tensor-product $Q_p$ cut-cell condition-number scaling (Eq. (4)), and Remark 1
  Jacobi failure vs. single-block Schwarz optimality.
- [`CutCellGaussSeidel.lean`](Papers/arxiv_1809_00828/CutCellGaussSeidel.lean): Remark 1 Gauss–Seidel and Symmetric
  Gauss–Seidel splittings, exact spectra, slow iterate decay, and condition-number blowup vs. Schwarz.
- [`MultiLevelHpDefs.lean`](Papers/arxiv_1809_00828/MultiLevelHpDefs.lean): Dyadic $hp$-$d$ refinement trees, active vertex
  rules, and full vs. truncated Additive-Schwarz block definitions.
- [`MultiLevelHpBlocks.lean`](Papers/arxiv_1809_00828/MultiLevelHpBlocks.lean): Truncated block cardinality `(p + 1)^d`,
  cut-cell linear-pair span, `≤ 2^d` vs. unbounded `2^(d K)` overlap multiplicity, and the Figure 3
  five-element witness (Table 3).
- [`MultiLevelHpBasis.lean`](Papers/arxiv_1809_00828/MultiLevelHpBasis.lean): 1D global $C^0$-continuity, exact `(p + 1)`
  polynomial span of truncated blocks, and global linear independence of active basis functions.
- [`MultiLevelHpCartesianD.lean`](Papers/arxiv_1809_00828/MultiLevelHpCartesianD.lean): Arbitrary-dimensional Cartesian
  tensor-product active-basis independence, `(p + 1)^d` cut-box/leaf independence, and `Q_p` span.
- [`MultiLevelHpOverlay.lean`](Papers/arxiv_1809_00828/MultiLevelHpOverlay.lean): General $d$-dimensional locally refined
  hierarchical overlay meshes (`CellTreeD`, `OverlayMesh`), topological boundary/parent deactivation,
  global $C^0$-continuity, and global linear independence.
- [`MultiLevelHpHangingNode.lean`](Papers/arxiv_1809_00828/MultiLevelHpHangingNode.lean): 2D and 3D hanging-node boundary
  deactivation and multiplicity impossibility theorems ([Formalization Notes §2](#formalization-notes)).
- [`BlockAdditiveSchwarz.lean`](Papers/arxiv_1809_00828/BlockAdditiveSchwarz.lean): SPD Rayleigh extrema, index-block
  restriction, Additive-Schwarz preconditioner (Eq. (6)), and variational lemma (Eq. (7)).
- [`SchwarzOverlapBounds.lean`](Papers/arxiv_1809_00828/SchwarzOverlapBounds.lean): Single-block eigenvalue inheritance,
  graph-coloring spectral equivalence and Chebyshev PCG convergence, and `n`-overlap Rayleigh blowup.
- [`SpectralStabilization.lean`](Papers/arxiv_1809_00828/SpectralStabilization.lean): Relative-threshold spectral
  pseudoinverse (Eq. (10)), rounding-error PSD stabilization, `η_bar` block
  selection (Eq. (8)), and Algorithm 1 (`computePreconditioner`).
- [`KrylovRangeAnalysis.lean`](Papers/arxiv_1809_00828/KrylovRangeAnalysis.lean): Singular PSD Krylov solvability (`α = 0`,
  Remark 2), convergence metrics (Eq. (12)–(13)), and Remark 3
  range-projection minimization, kernel-mode witness, and sharp error bounds.
- [`ParallelGhostAssembly.lean`](Papers/arxiv_1809_00828/ParallelGhostAssembly.lean): Conflict-free OpenMP graph-coloring
  assembly, two-layer MPI ghost-element partition invariance, and 1D $P^1$ one-layer sharpness
  counterexample (Figure 4).

## Building and Checking

```bash
lake build --no-ansi -q Papers_arxiv_1809_00828
lake exe runLinter --no-build Papers_arxiv_1809_00828
lake exe axioms --root Papers
```
