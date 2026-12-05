# Formalization of `arXiv:1804.01717v1`

Formalization in Lean 4 of Bernd Kolar, Hubert Rams, and Markus Schöberl, *"Application of
Symmetry Groups to the Observability Analysis of Partial Differential Equations"*
(`arXiv:1804.01717v1`, Proceedings of the 23rd International Symposium on Mathematical Theory of
Networks and Systems (MTNS 2018), pp. 247–254), verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Application of Symmetry Groups to the Observability Analysis of Partial Differential Equations*
- **Author(s)**: Bernd Kolar, Hubert Rams, Markus Schöberl
- **Copyright**: Copyright © 2018 Bernd Kolar, Hubert Rams, Markus Schöberl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.01717 (`arXiv:1804.01717v1`); Proceedings of the 23rd International Symposium on Mathematical Theory of Networks and Systems (MTNS), pp. 247-254, 2018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying notes below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All theorems and examples are formalized inside `namespace Papers.arxiv_1804_01717` using smooth
manifolds, maximal flows, regular-value submanifolds, and moving-boundary Leibniz differentiation
from `Mathlib`, `TauCeti`, `PaperLib.Geometry.Manifold.EmbeddedSubmanifold.FlowInvariance`, and
`PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`, under **standard Lean axioms** only (no
megatheorems or open conjectures are introduced). Following Section II of the paper, solutions are
$C^\infty$ sections on `[0, 1] × T` (covering both $T = [0, \infty)$ and finite intervals
$T = [0, \tau]$), and Hadamard well-posedness (`IsWellPosedOn T U X₀`) is taken as an explicit
system hypothesis in the general observability theorems while also proved unconditionally on explicit
state-space witnesses for all three PDE examples (Sections IV-A, IV-B on `[0, ∞)`, and V-A).

## Module Map

- **`PaperLib/Geometry/Manifold/EmbeddedSubmanifold/FlowInvariance.lean`** — Flow invariance
  of embedded submanifolds and regular level sets under tangent vector fields.
- **`PaperLib/MeasureTheory/Integral/MovingBoundaryLeibniz.lean`** — Moving-boundary Leibniz
  rules and spatial integration by parts used in the energy uniqueness proofs.
- **`Papers/arxiv_1804_01717/JetCoordinates.lean`** — Spatial/temporal domains, bundle and jet
  coordinates (`BundleCoord`, `Jet1Coord`, `Jet2Coord`, `BdyJetCoord`), open jet submanifolds,
  within-domain partial derivatives, Schwarz mixed-partial commutation, and section prolongations.
- **`Papers/arxiv_1804_01717/VerticalVectorFields.lean`** — Vertical vector fields `v = v_x ∂_x +
  v_u ∂_u`, total derivatives `d_z`, `d_t`, prolonged vector fields `j¹(v)`, `j²(v)`, boundary
  restrictions, and Lie derivatives.
- **`Papers/arxiv_1804_01717/SectionFlows.lean`** — Maximal flows of vertical vector fields and
  induced section transformations `flowSection Edom v ε γ`.
- **`Papers/arxiv_1804_01717/ProlongedFlowEquivalence.lean`** — Prolongation commutation identity
  `j²(Φ_ε ∘ γ) = j²(Φ_ε) ∘ j²(γ)` and its first-jet and boundary counterparts.
- **`Papers/arxiv_1804_01717/NonlinearPDESymmetry.lean`** — Regular submanifolds `S² ⊂ J²(E)`,
  `S_A¹ ⊂ B_A`, `S_B¹ ⊂ B_B`, Definition 1 (`IsLocalSymmetryGroup`), Theorem 1, and Remark 1
  counterexample (`not_necessary_symmetryGroup_cond`).
- **`Papers/arxiv_1804_01717/Observability.lean`** — Indistinguishability, observability
  (`IsObservableOn`), Theorem 2 (in compact-time solution-orbit, complete-flow, and system-level
  non-observability forms), and distributed-output systems.
- **`Papers/arxiv_1804_01717/NonlinearWaveExample.lean`** — Section IV-A nonlinearly damped wave
  equation: Lie-derivative verification, explicit flow, energy uniqueness, well-posedness, and
  unconditional non-observability on `[0, ∞)` and `[0, τ]`.
- **`Papers/arxiv_1804_01717/AcademicExample.lean`** — Section IV-B singular academic example
  (`x¹ > 0`): Lie-derivative verification, local flow, characteristic invariant `x¹ x² = 1`,
  heat-energy uniqueness, well-posedness, and unconditional non-observability on `[0, ∞)`.
- **`Papers/arxiv_1804_01717/LinearSystems.lean`** — Section V linear time-invariant PDE systems,
  linearity of solutions and outputs, and superposition symmetry group (Remark 2).
- **`Papers/arxiv_1804_01717/LinearObservability.lean`** — Section V linear Lie-derivative
  degeneration, distributed-output embedding, non-observable subspace, and necessity/sufficiency
  equivalence.
- **`Papers/arxiv_1804_01717/LinearWaveExample.lean`** — Section V-A linear wave equation with
  midpoint Dirichlet output, explicit non-observable harmonic mode, Lie-derivative verification,
  energy uniqueness, well-posedness, and unconditional non-observability.

## Formalization Notes

- **Theorem 2 (Section IV) — explicit regularity, domain connectivity, and well-posedness hypotheses:**
  To make the paper's local geometric argument completely rigorous in Lean 4, the general
  non-observability theorems in `Observability.lean` make explicit several standard geometric
  hypotheses left implicit in the manuscript:
  1. *Preconnected initial input slices* (`HasPreconnectedInitialInputSlices osys.Edom`): the
     infinitesimal condition `∂_u v_x|_{t=0} = 0` implies input-independence of `v_x` along each
     `t = 0` input fiber `{u | (z, 0, x, u) ∈ Edom}` when those slices are preconnected (automatically
     satisfied when `Edom = univ` or a product domain `Ω_x × ℝ^m`, as in all paper examples).
  2. *Compact-time local flow vs. global flow split*: on a general compact time interval `T = [0, τ]`
     (`isIndistinguishable_of_nonObservability_cond_of_isCompact`), the maximal flow is uniformly
     defined on `(-ε₀, ε₀) × [0, 1] × T`; on non-compact intervals such as `T = [0, ∞)`
     (`isIndistinguishable_of_nonObservability_cond_complete` and
     `not_observableOn_of_nonObservability_cond`), existence of the flow on a uniform parameter
     interval `Ioo (-ε₀) ε₀` or `[0, ε₀)` along the solution graph is stated explicitly.
  3. *Admissible state/input sets and non-vanishing along `x₀`*: system-level non-observability
     (`not_observableOn_of_nonObservability_cond`) explicitly takes `U.Nonempty`, well-posedness
     `IsWellPosedOn T U X₀`, a base initial condition `x₀ ∈ X₀` whose flow orbit remains in `X₀`
     (`hX₀_inv`), and the sharp pointwise non-vanishing condition `v.vx (z_star, 0, x₀ z_star, u_star) ≠ 0`
     at some `z_star ∈ [0, 1]` and `u_star = u (z_star, 0)` (which replaces the paper's informal
     "`v_x|_{t=0} ≠ 0`" with the exact witness needed to separate `x₀` from its deformed initial state).
- **Section IV-B (Academic Example) — explicit open half-space domain `x¹ > 0`:**
  The second PDE equation `∂_t x² = ∂_z x² - (x²)² ∂_z² x¹ + (x²/x¹)(∂_z x¹ - u)` and the
  symmetry generator `v = ∂_{x¹} - (x²/x¹) ∂_{x²}` have a division singularity at `x¹ = 0`, and
  the flow `Φ_ε(z, t, x¹, x², u) = (z, t, x¹ + ε, x¹ x² / (x¹ + ε), u)` blows up at `ε = -x¹`.
  The formalization (`AcademicExample.lean`) therefore works on the open half-space domain
  `academicExEdom := {p | 0 < p.x 0}` (`x¹ > 0`), where all PDE residuals and vector fields are
  `C^∞` and the flow is globally smooth and forward complete for all `ε ≥ 0`, yielding
  unconditional non-observability on `[0, ∞)`.

Source: Bernd Kolar, Hubert Rams, Markus Schöberl, *"Application of Symmetry Groups to the Observability Analysis of Partial Differential Equations"*, `arXiv:1804.01717v1` (MTNS 2018).
