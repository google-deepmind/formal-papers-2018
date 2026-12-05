# Hénon-like families and blender-horseshoes at non-transverse heterodimensional cycles

## Source & Attribution

- **Title**: *Hénon-like families and blender-horseshoes at non-transverse heterodimensional cycles*
- **Author(s)**: Lorenzo J. Díaz, Sebastián A. Pérez
- **Copyright**: Copyright © 2018 Lorenzo J. Díaz, Sebastián A. Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.06409 (`arXiv:1806.06409v1`); DOI: https://doi.org/10.1142/S0218127419300064; arXiv math.DS (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Lorenzo J. Díaz and Sebastián A. Pérez,
*Hénon-like families and blender-horseshoes at non-transverse heterodimensional cycles*
(`arXiv:1806.06409v1`, single-version preprint source `arxiv-dp-homoreno.tex`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no custom
axioms.

Given a `C^r` diffeomorphism `f` (`r ≥ 2`) on a compact boundaryless 3-manifold `M` exhibiting a
non-transverse heterodimensional cycle between two saddle-focus periodic points `P` and `Q`
satisfying Conditions **(A)**–**(C)**, the formalization constructs an 8-parameter
`DiffeomorphWeakWhitney`-continuous unfolding family `F` with `F 0 = f` and a renormalisation
scheme `(m_k, n_k, Ψ_k, ῡ_k)` whose rescaled return maps converge in `C^r` on compact subsets of
`ℝ³` to the three-dimensional quadratic endomorphism `E_{ξ, μ, ς̄(ξ, f)}` (Theorem 1). Whenever the
limit coefficients satisfy the blender-horseshoe parameter restrictions, every sufficiently large
`k` admits a `DiffeomorphWeakWhitney`-open set `𝒰_k` arbitrarily `C^r`-close to `f` whose members
all possess strict `cu`-blender-horseshoes arbitrarily close to the heterodimensional tangency `Ỹ`
(Remark 2.2 and Corollary 1). A concrete `C^r` diffeomorphism on the 3-sphere `S³` is constructed
explicitly to verify Lemma 9.1 and joint non-vacuity of the main hypotheses.

## Shared Reusable Theory (`PaperLib`)

The paper-independent three-dimensional blender-horseshoe and center-unstable Hénon-like theory
(Section 2.1, Remark 2.2, and `C¹`-persistence) is developed in three reusable `PaperLib`
modules:

- `PaperLib.Dynamics.Hyperbolic.BlenderBox`: reference `cu`-blender boxes, unstable/strong
  unstable/stable cones, `uu`-curves in superposition, `u`-surfaces, strict `cu`-blender maps, and
  `C¹`-openness (`IsStrictCuBlenderMap.exists_c1_ball`).
- `PaperLib.Dynamics.Hyperbolic.BlenderHorseshoe`: symbolic coding by the two-sided Bernoulli
  2-shift (`semiconj_shift`), full topological conjugacy on injective maps
  (`horseshoe_conjugate_shift`), existence of two fixed points (`exists_two_fixedPoints`), the
  blending intersection property (`inter_localStableSet_nonempty`), and an explicit linear model.
- `PaperLib.Dynamics.Hyperbolic.HenonBlender`: explicit strict `cu`-blender criterion for the
  center-unstable Hénon-like endomorphism `centerUnstableHenon` on
  `(1.18, 1.19) × (-10, -9) × (-ε, ε)²` (`ε = 10⁻⁵`), `C¹`-robustness
  (`exists_c1_blender_near_centerUnstableHenon`), and sharpness bounds in `ξ` and `μ`.

## Module Map (`Papers/arxiv_1806_06409/`)

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Sections 2–3 (Eqs. (2.1)–(2.3), Lemma 3.1, Claim 3.2, Remarks 3.3–3.4) | `henonG`, `endomorphismE`, `thetaConj`, `thetaSpatial_semiconj`, `SatisfiesBlenderRestrictions`, `spectralSet`, `isOpen_spectralSet`, `nonempty_spectralSet`, `transition1_quasiTransverse`, `transition2_heterodimensionalTangency`, `NonTransverseCycle` |
| `Perturbations.lean` | Section 4 (Eqs. (4.1)–(4.2)) | `diffeoThroughChart`, `continuous_diffeoThroughChart_weakWhitney`, `cylRotXDiffeo`, `cylRotYDiffeo`, `exists_translationDiffeo`, `exists_cylScalePDiffeo` |
| `Unfolding.lean` | Section 5, Remarks 5.1, 6.5, 6.6 | `UnfoldingSetup`, `exists_unfoldingSetup`, `unfoldingFamily`, `unfoldingFamilyScaled`, `continuous_unfoldingFamily`, `continuous_unfoldingFamilyScaled`, `unfoldingFamily_iterate_chartP`, `unfoldingFamily_iterate_chartQ`, `exists_nhds_transitionX`, `exists_nhds_transitionY` |
| `SojournAndScheme.lean` | Section 6 (Lemma 6.1, Claim 6.4, Remarks 6.2, 6.3, 6.5, 6.6, 6.7) | `lemma_neutralDynamics`, `RenormScheme`, `RenormScheme.ofAny`, `RenormScheme.ofIrrational`, `upsilon_tendsto_uniform_on_compact`, `psiM_image_eventually_subset`, `family_upsilon_tendsto` |
| `ReturnMap.lean` | Section 7 (Lemma 7.1) | `stepA`, `stepB`, `stepC`, `stepD`, `breveMap`, `leadingMap`, `hotMap`, `lemma_pausa`, `breveMap_eq_leading_add_hot`, `returnDiffeo_psiM_eq` |
| `CrBounds.lean` | Section 8 (analytic estimates) | `TendstoCrOnCompact`, `TendstoCrOnCompacts`, `TendstoCrOnCompact.to_c1_ball`, `iteratedFDeriv_comp_orderTwo_bound`, `tendstoCrOnCompact_tangency_comp` |
| `Reduction.lean` | Section 8 (Lemma 8.2, Claim 8.4) | `RenormScheme.lemma_buenaventura`, `claim_reduction_a`–`d`, `claim_reduction` |
| `Convergence.lean` | Sections 2.2, 8 (Theorem 1, Proposition 8.1, Lemma 8.3) | `RenormScheme.lemma_hot`, `proposition_teo1`, `proposition_teo1_onCompacts`, `theorem_one`, `theorem_one_irrational` |
| `Existence.lean` | Section 9 (Lemma 9.1) | `sphere3`, `exists_nonTransverseCycle_blender` |
| `Corollary.lean` | Section 2.2 (Remark 2.2, Corollary 1) | `HasBlenderHorseshoeIn`, `RenormScheme.exists_open_blender_nhds`, `remark_hayblenders`, `corollary_one`, `corollary_one_irrational`, `exists_nonTransverseCycle_with_blender_horseshoes` |
| `Errata.lean` | Statement-discrepancy counterexamples | `counterexample_blenderRestrictions`, `counterexample_omitted_cross_term`, `counterexample_cubic_term`, `counterexample_neutralDynamics_sign`, `counterexample_reduction_bound_sign`, `not_disjoint_printedCubeV_ball_ptXTilde`, `not_contDiff_printedAlphaP` |

## Scope & Notes

- **Axioms**: Every declaration in `Papers.arxiv_1806_06409` and the three supporting
  `PaperLib.Dynamics.Hyperbolic.*` modules depends strictly on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Formalization adjustments**: Four localized formula/perturbation discrepancies in
  `arXiv:1806.06409v1` (the conjugated fourth parameter in Eq. (2.3), higher-order cross/cubic
  remainder subtractions, sign conventions in Lemma 6.1 and Claim 8.4, and disjointness/smoothness
  of the Section 5–6 rotation perturbations) together with two structural/notation clarifications
  (intermediate-iterate non-re-entry guards in `NonTransverseCycle` and convergence to
  `Ỹ = f^{N₂}(Y) ∈ U_Q` in Theorem 1) are documented in [Formalization Notes](#formalization-notes)
  (with compiling counterexamples for Notes 1–4 in `Errata.lean`). Both the general radially scaled
  unfolding family (`theorem_one`, `corollary_one`) and the unscaled Section 5 unfolding family for
  irrational spectral exponents (`theorem_one_irrational`, `corollary_one_irrational`) are proved.
- **Standalone verification**: The paper cites standard results from Bonatti–Díaz (2012) and
  Díaz–Kiriki–Shinohara (2014) for `C¹`-persistence of blender-horseshoes and the center-unstable
  Hénon-like family; all required persistence and blender-horseshoe theorems are proved directly in
  `PaperLib.Dynamics.Hyperbolic.*` under standard Lean axioms.

## Formalization Notes

This section documents statement adjustments, convention clarifications, and localized formula
discrepancies noted while formalizing the compiled LaTeX source (`arxiv-dp-homoreno.tex`) of
Lorenzo J. Díaz and Sebastián A. Pérez, *Hénon-like families and blender-horseshoes at
non-transverse heterodimensional cycles* (`arXiv:1806.06409v1`, DOI:
`10.1142/S0218127419300064`), together with Lean 4 counterexamples on canonical carriers in
`Papers/arxiv_1806_06409/Errata.lean` and the repairs used in the formalization.

---

### 1. Parameter subscript in the blender-horseshoe restriction Eq. (2.3)

- **Compiled location**: Section 2.2, Eq. (2.3) (`arxiv-dp-homoreno.tex`, lines 591–597),
  referenced in Remark 2.2, Corollary 1, and Section 9, Lemma 9.1.
- **Compiled statement**: Eq. (2.3) states that the conjugacy `Θ` maps the endomorphism family
  `E_{ξ, μ, ς̄}` into the open blender domain `𝒪` when `ς₁ ς₂ ς₅ ≠ 0` and
  `(ξ, μ, ς₁² ς₃ ς₂⁻¹, ς₁ ς₅ ς₂⁻¹) ∈ 𝒪`, placing `ς₅` instead of `ς₄` in the fourth coordinate.
- **Discrepancy**: In Section 2.1 (lines 434–448), the linear conjugacy
  `Θ(μ, x, y, z) = (ς₂⁻¹ μ, ς₂⁻¹ ς₁ z, ς₂⁻¹ y, ς₂⁻¹ ς₅ x)` conjugates `G_{ξ, μ, κ, η}` to
  `E_{ξ, ς₂⁻¹ μ, ς̄}` with `κ = ς₁² ς₃ ς₂⁻¹` and `η = ς₁ ς₄ ς₂⁻¹` (verified in
  `Defs.lean:thetaConj_semiconj`). Because `ς₅` can be small while `ς₄` is large, the printed
  condition with `ς₁ ς₅ ς₂⁻¹` does not ensure `η ∈ (-ε, ε)` and does not match the conjugacy
  identity.
- **Counterexample**: `Errata.lean:counterexample_blenderRestrictions` constructs, for every
  `ε ∈ (0, 1)`, valid transition coefficients `(q, p)` satisfying `γ₃ (a₃ - a₂) > 0` and
  `printedBlenderRestrictions ε (1185 / 1000) (-19 / 2) (limitCoeffs ...)` that fail
  `SatisfiesBlenderRestrictions` and fail the `Θ`-semiconjugacy identity at an explicit point in
  `ℝ³`.
- **Repair**: `Defs.lean:SatisfiesBlenderRestrictions`,
  `Existence.lean:exists_nonTransverseCycle_blender`, and
  `Corollary.lean:{remark_hayblenders, corollary_one, corollary_one_irrational}` use the conjugated
  formula `(ξ, μ, ς₁² ς₃ ς₂⁻¹, ς₁ ς₄ ς₂⁻¹) ∈ blenderOpenSet ε`.

---

### 2. Omitted cross-term and cubic-term contributions in the flat-condition subtraction

- **Compiled location**: Section 6.3, Eqs. (6.6)–(6.7) (`arxiv-dp-homoreno.tex`, lines 1875–1898);
  Section 7, Lemma 7.1 and Eq. (7.12) (lines 2514–2625); Section 8, Claim 8.4 (lines 3139–3192).
- **Compiled statement**: Eq. (6.6) defines the diagonal second-order correction
  `ρ̃_{2,k} = ½ ∂_{xx} H̃₂(0) (𝔠_k - 𝔰_k)² + ½ ∂_{zz} H̃₂(0) (𝔰_k + 𝔠_k)²` (and analogously
  `ρ̃_{3,k}`), omitting the mixed partial `∂_{xz} H̃_i(0)`. Eq. (7.12) and Lemma 7.1 then assert that
  `Ĥ_i(x_k) = H̃_i(x_k) - λ_Q^{2 n_k} ρ̃_{i,k} = O(σ_P^{-m_k} λ_Q^{2 n_k} σ_Q^{-n_k})` and
  `σ_P^{m_k} Ĥ_i(x_k) = O(σ_P^{-m_k} σ_Q^{-n_k})` (lines 2603–2624), and Claim 8.4(b) asserts that
  `σ_P^{2 m_k} σ_Q^{n_k} Ĥ_2(x_k) → 0` in `C^r` on compacts (lines 3148–3150).
- **Discrepancy**:
  1. For a smooth second-order remainder with nonzero mixed partial `∂_{xz} H̃₂(0)` (such as
     `remCross(u) = u₀ u₂`), the printed subtraction `tildeRho2` vanishes identically. For every
     spectral quadruple `(λ_P, σ_P, λ_Q, σ_Q) ∈ spectralSet` (merely from `σ_Q > 1`, along any
     sojourn sequence with `σ_P^{m_k} λ_Q^{n_k} → L > 0`, `c_k → 0`, `s_k → 1`), the rescaled
     remainder `|σ_P^{2 m_k} σ_Q^{n_k} hatH2Printed remCross λ_Q n_k c_k s_k|` diverges to `+∞`,
     violating both `σ_P^{m_k} Ĥ_2(x_k) = O(σ_P^{-m_k} σ_Q^{-n_k})` and Claim 8.4(b).
  2. Even for a smooth cubic remainder with vanishing second derivative at `0` (such as
     `remCubic(u) = u₀³`), `|σ_P^{2 m_k} σ_Q^{n_k} remCubic(λ_Q^{n_k}(c_k - s_k, 0, c_k + s_k))|`
     grows like `L² (λ_Q σ_Q)^{n_k}`, which diverges to `+∞` whenever `λ_Q σ_Q > 1` (permitted in
     `spectralSet`, including with irrational spectral exponent).
- **Counterexamples**:
  - `Errata.lean:counterexample_omitted_cross_term`: `remCross(u) = u₀ u₂` is `C^∞`, satisfies
    `IsOrderTwoAtZero`, has `tildeRho2 remCross c s = 0`, diverges under `σ_P^{2 m_k} σ_Q^{n_k}`
    rescaling, and fails `σ_P^{m_k} Ĥ_2 = O(σ_P^{-m_k} σ_Q^{-n_k})` for every quadruple in
    `spectralSet`.
  - `Errata.lean:counterexample_cubic_term_general` and `Errata.lean:counterexample_cubic_term` (at
    the explicit witness `mem_spectralSet_counterexample_cubic` with irrational spectral exponent
    `irrational_spectralExponent_two_one_third`): `remCubic(u) = u₀³` is `C^∞`, satisfies
    `IsOrderTwoAtZero` and `iteratedFDeriv ℝ 2 remCubic 0 = 0`, yet its rescaled values under
    `σ_P^{2 m_k} σ_Q^{n_k}` diverge to `+∞`.
- **Repair**: The full base-point value `H̃_i(R.x0 k)` is absorbed into the translation shift `ν̄_k`
  (cancelling the entire constant jet of `H̃_i(stepA k p)` at `p = 0`, including all quadratic mixed
  terms and higher-order base-point terms). `ReturnMap.lean:lemma_pausa` and
  `Reduction.lean:claim_reduction_b` then derive the sharp `O(σ_{P,k}^{-m_k} λ_Q^{2 n_k} σ_Q^{-n_k})`
  derivative bounds for `R.hatH k i`; multiplying by `σ_{P,k}^{2 m_k} σ_Q^{n_k}` cancels
  `σ_Q^{± n_k}` and leaves `O((σ_{P,k}^{m_k} λ_Q^{n_k}) λ_Q^{n_k}) → 0` using `c.hSpectral` alone.

---

### 3. Sign conventions in the Diophantine sojourn-time estimate and reduction exponent

- **Compiled location**: Section 6.1, Lemma 6.1 (`arxiv-dp-homoreno.tex`, lines 1571–1596), and
  Section 8, proof of Claim 8.4 (lines 3199–3216).
- **Compiled statement**:
  1. Lemma 6.1 states that for every `ε, ξ, τ > 0` (`ε < ξ`) and `N₀ > 0`, there exist
     `m, n > N₀` satisfying `|τ σ^m λ^n - ξ| < ε` and `|m - n η - η̃| < 1`, where
     `η = log(λ⁻¹) / log σ` and `η̃ = log(τ ξ⁻¹) / log σ` (lines 1579–1587). Taking logarithms of
     `τ σ^m λ^n ≈ ξ` yields `m - n η ≈ -η̃`, so the printed `- η̃` carries the opposite sign.
  2. In the proof of Claim 8.4(a) (lines 3199–3211), the constant is written as
     `C := (λ_P^{1/2} σ_P)^{2(1 + η̃)}` in
     `λ_P^{m_k} σ_P^{2 m_k} σ_Q^{2 n_k} < C ((λ_P^{1/2} σ_P)^η σ_Q)^{2 n_k}`. Because
     `0 < λ_P^{1/2} σ_P < 1`, the exponent `2(1 + η̃)` makes `C` too small whenever `η̃ > 0`
     (the required exponent is `-2(1 + η̃)`).
- **Counterexamples**:
  - `Errata.lean:counterexample_neutralDynamics_sign` witnesses the sign discrepancy in the printed
    `- η̃` inequality at `σ = 2`, `λ = 1/3` (irrational spectral exponent), `τ = 4`, `ξ = 1`,
    `ε = 1/2`.
  - `Errata.lean:counterexample_reduction_bound_sign` witnesses the exponent sign discrepancy in the
    Claim 8.4 upper bound at `(1/100, 2, 1/2, 3/2) ∈ spectralSet`, `τ = 4`, `ξ = 1`, `m = 1`,
    `n = 3`.
- **Repair**: `SojournAndScheme.lean:lemma_neutralDynamics` proves the corrected Diophantine
  approximation `|m - n η + η̃| < 1` together with `|τ σ^m λ^n - ξ| < ε` (giving
  `σ^{m_k} λ^{n_k} → τ⁻¹ ξ`), and `ReturnMap.lean` / `Reduction.lean` prove all required
  exponential decay rates (`λ_P^{m_k} σ_{P,k}^{2 m_k} σ_Q^{2 n_k} → 0`,
  `λ_P^{m_k} σ_{P,k}^{m_k} σ_Q^{n_k} → 0`, and `λ_P^{m_k} σ_Q^{n_k} → 0`) directly from
  `c.hSpectral` (`Defs.lean:spectralSet`).

---

### 4. Disjoint cylindrical unfolding supports, local fixity near `Ỹ`, and smooth rotation-angle parameterisations

- **Compiled location**: Section 5, Eq. (5.2) (`arxiv-dp-homoreno.tex`, lines 1255–1305 including
  `V_R = [-8, 8]³`, lines 1393–1410 defining `Γ^P_α := R^x_{α, 8}` and `Γ^Q_β := R^y_{β, 8}`, and
  lines 1489–1503 in Remark 5.1), and Section 6.2, Eq. (6.3) (`arxiv-dp-homoreno.tex`,
  lines 1640–1675).
- **Compiled statement**:
  1. Section 5 specifies the rotation supports using the cube `V = [-8, 8]³`, while simultaneously
     treating the rotation perturbations as supported away from balls around `X̃ = (1, 0, 0)` and
     `Ỹ = (1, 0, 1)` (and leaving `Ỹ` fixed under the `Q`-rotation `rotY`).
  2. Eq. (6.3) defines the rotation-parameter map `α_k(θ)` via a floor expression `⌊…⌋` and states
     that `ῡ_k` is `C^∞` in `(μ, θ, ψ)`.
- **Discrepancy & counterexamples**:
  - `Errata.lean:ptXTilde_mem_printedCubeV`, `ptYTilde_mem_printedCubeV`,
    `not_disjoint_printedCubeV_ball_ptXTilde`, and `not_disjoint_printedCubeV_ball_ptYTilde` show
    that `X̃, Ỹ ∈ [-8, 8]³`, so `[-8, 8]³` intersects every ball `B_ρ(X̃)` and `B_ρ(Ỹ)`.
  - `Errata.lean:rotY_ptYTilde_ne` shows that `rotY β ptYTilde ≠ ptYTilde` for every
    `β ∈ (0, 1/2)`.
  - `Errata.lean:not_continuousAt_printedAlphaP_zero` and `not_contDiff_printedAlphaP` show that
    the floor-based parameter `printedAlphaP` has a jump discontinuity at `θ = 0` and is not
    `C^∞` (nor even continuous).
- **Repair**:
  - `Unfolding.lean:UnfoldingSetup` uses strictly disjoint compact cylindrical supports around `P`
    and `Q` together with disjoint small balls around `X̃` and `Ỹ` avoiding all intermediate
    heteroclinic transition iterates.
  - `SojournAndScheme.lean:RenormScheme` defines `upsilon k` using affine-smooth (continuous,
    `C^∞`) rotation angles `alphaP k` and `betaQ k` chosen per `k` modulo `2π` without `⌊·⌋`
    discontinuities in the parameter variables.
  - For rational spectral exponents `η = log(λ_Q⁻¹) / log(σ_P)` (where `m_k log σ_P + n_k log λ_Q`
    lies in a discrete lattice and cannot approximate an arbitrary `log(τ⁻¹ ξ)`),
    `Unfolding.lean` and `SojournAndScheme.lean` provide both the general radially scaled unfolding
    family (`theorem_one`, `corollary_one`) and the exact unscaled Section 5 unfolding family when
    `η` is irrational (`theorem_one_irrational`, `corollary_one_irrational`).

---

### 5. Non-re-entry guards for intermediate heteroclinic iterates in `NonTransverseCycle`

- **Compiled location**: Section 3 (Conditions **(B)**–**(C)**, `arxiv-dp-homoreno.tex`,
  lines 945–1080) and Section 5 (Remark 5.1, lines 1467–1515).
- **Adjustment**: In addition to the first-hitting conditions `hFirstHitP` (`f^j(X) ∉ U_P` for
  `0 < j < N₁`) and `hFirstHitQ` (`f^j(Y) ∉ U_Q` for `0 < j < N₂`), `Defs.lean:NonTransverseCycle`
  includes two non-re-entry guards:
  - `hAvoidQ_X`: every intermediate iterate `f^j(X)` (`0 < j < N₁`) that falls in `U_Q` lies
    outside the cylindrical region `{|y| ≤ 1}` (i.e., `1 < |(chartQ (f^[j] X)) 1|`);
  - `hAvoidP_Y`: every intermediate iterate `f^j(Y)` (`0 < j < N₂`) that falls in `U_P` lies
    outside the cylindrical region `{√(y² + z²) ≤ √2}` (i.e.,
    `√2 < √(((chartP (f^[j] Y)) 1)² + ((chartP (f^[j] Y)) 2)²)`).
- **Rationale**: In `Unfolding.lean:exists_unfoldingSetup`, the cylindrical rotation perturbations
  around `P` and `Q` have supports slightly larger than the inner cylinders `{√(y² + z²) ≤ √2}`
  in `U_P` and `{|y| ≤ 1}` in `U_Q`. Isolating intermediate iterates of `X` and `Y` from those
  cylindrical supports guarantees that the semi-local transition maps `f^{N₁}` near `X` and
  `f^{N₂}` near `Y` are affected only by the translation bumps at `X̃` and `Ỹ` (yielding the exact
  Remark 5.1 transition formulas). Both guards hold vacuously whenever `N₁ = N₂ = 1`, including the
  explicit `S³` diffeomorphism constructed in `Existence.lean:exists_nonTransverseCycle_blender`.

---

### 6. Target convergence point `Ỹ = f^{N₂}(Y) ∈ U_Q` in Theorem 1

- **Compiled location**: Section 2.2, Theorem 1 (`arxiv-dp-homoreno.tex`, lines 506–552,
  specifically line 544 printing `Ψ_k(Δ) → {Y}`) and Section 6.2, Remark 6.3 (lines 1752–1761,
  stating `Ψ_k(K) → Ỹ = (1, 0, 1) ∈ U_Q`).
- **Adjustment**: While the statement of Theorem 1 writes `Ψ_k(Δ) → {Y}` (where `Y = (0, 1, 1) ∈ U_P`
  is the heterodimensional tangency point in `U_P`), the renormalisation parameterisations `Ψ_k`
  constructed in Section 6.2 and used throughout Sections 7–8 are centered in `U_Q` at the forward
  iterate `Ỹ = f^{N₂}(Y) = (1, 0, 1) ∈ U_Q` along the same heterodimensional tangency orbit, so
  `Ψ_k(Δ) → {Ỹ}` as proved in Remark 6.3.
- **Implementation**: `Convergence.lean:{theorem_one, theorem_one_irrational}`,
  `SojournAndScheme.lean:RenormScheme.psiM_image_eventually_subset`, and
  `Corollary.lean:{remark_hayblenders, corollary_one, corollary_one_irrational}` state the
  convergence `Ψ_k(Δ) → {c.pointYTilde}` and localize the resulting blender-horseshoes in arbitrary
  neighborhoods of `c.pointYTilde` (`Ỹ = f^{N₂}(Y)`), matching Remark 6.3 and the proof in
  Sections 6–8.
