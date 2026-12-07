# Formalization of `arXiv:1803.05204v1` (*Some remarks on Yamabe solitons*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some remarks on Yamabe solitons*
- **Author(s)**: Debabrata Chakraborty, Yadab Chandra Mandal, Shyamal Kumar Hui
- **Copyright**: Copyright © 2018 Debabrata Chakraborty, Yadab Chandra Mandal, Shyamal Kumar Hui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.05204 (`arXiv:1803.05204v1`); arXiv math.DG (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record the statement and proof discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:1803.05204v1`, lines 1–241 up to `\end{document}`), together with the formal counterexamples and amended statements proved in `Papers.arxiv_1803_05204`.

### 1. Lemma 2.1(iii) and Eq. `(2.3)` (Section 2, lines 65 and 95, `arXiv:1803.05204v1`)

- **Source text**:
  `£_V R_{ij} = g^{jk} ∇_k ∇_i R - ΔR g_{ij} + ∇_j ∇^i R - n ∇_j ∇_i R`.
- **Note**:
  Tracing the curvature-tensor evolution formula `(2.2)` in the `h` and `k` indices (using the analysts' sign `Δ = div grad`) gives:
  1. `δ^k_j ∇_k ∇_i R → ∇_j ∇_i R`,
  2. `-δ^k_k ∇_j ∇_i R → -n ∇_j ∇_i R`,
  3. `g_{ik} ∇_j ∇^k R → ∇_j ∇_i R`,
  4. `-g_{ij} ∇_h ∇^h R → -ΔR g_{ij}`,
  which sums to `-(n - 2) ∇_j ∇_i R - ΔR g_{ij}`. In Eq. `(2.3)` and Lemma 2.1(iii), the first and third terms are written with mismatched indices `g^{jk} ∇_k ∇_i R` and `∇_j ∇^i R` instead of `2 ∇_j ∇_i R`.
- **Amended formalization**:
  Proved in `Papers/arxiv_1803_05204/Evolution.lean` as `IsYamabeSoliton.lieDerivRicci_eq`:
  `(ℒ_V Ric)(U, W) = -(n - 2) Hess R(U, W) - ΔR ⟪U, W⟫`.

### 2. Lemma 2.1(iv), Eq. `(2.4)`, and Eq. `(2.5)` (Section 2, lines 68, 99–101, and 110, `arXiv:1803.05204v1`)

- **Source text**:
  `£_V R = 2(1 - n) ΔR` (Lemma 2.1(iv) / Eq. `(2.4)`) and `g(∇R, V) = (1 - n) ΔR` (Eq. `(2.5)`).
- **Note**:
  When contracting `R = g^{ij} R_{ij}`, differentiating along `V` produces an additional metric-variation term `(£_V g^{ij}) R_{ij} = -2 (R - c) g^{ij} R_{ij} = -2 (R - c) R`, because `£_V g_{ij} = 2 (R - c) g_{ij}` implies `£_V g^{ij} = -2 (R - c) g^{ij}`. Thus the exact scalar curvature evolution identity is
  `V(R) = £_V R = -2 (n - 1) ΔR - 2 (R - c) R` (with `Δ = div grad`), so Eq. `(2.4)` omits `-2 (R - c) R` (and Eq. `(2.5)` both inherits the missing `-2 (R - c) R` term and drops a factor of `2` relative to `(2.4)`).
- **Counterexamples**:
  Formally disproved in `Papers/arxiv_1803_05204/ErrataCounterexamples.lean` (`not_lemma_2_1_iv_eq_scalarCurvature_evolution` and `not_eq_2_5_inner_mgradient_eq`) on `(ℝ³, g)` with conformal metric `g = (1 + ‖x‖²)⁻¹ g_Eucl`, scalar curvature `R(x) = 2 + 10 / (1 + ‖x‖²)`, soliton vector field `V(x) = 10 x`, and soliton constant `c = 2`. At `x = 0`, `V(0) = 0` so `V(R)(0) = ⟪grad R(0), V(0)⟫ = 0`, whereas `2 (1 - 3) ΔR(0) = 240 ≠ 0` and `(1 - 3) ΔR(0) = 120 ≠ 0`.
- **Amended formalization and impact on Theorem 2.1**:
  Amended in `Papers/arxiv_1803_05204/Evolution.lean` as `IsYamabeSoliton.mvfderiv_scalarCurvature_eq` and `IsYamabeSoliton.inner_mgradient_scalarCurvature_eq`. Note that on a compact boundaryless manifold `M`, integrating `div V = n(R - c)` directly yields `∫_M (R - c) dv_g = 0` without passing through Eqs. `(2.4)`–`(2.8)` (`div X` at line 133 is also a minor symbol typo for `div V`); hence Theorem 2.1 (`α ≤ c` and `0 < c` when `0 < α ≤ R` on nonempty compact boundaryless positive-dimensional `M`) holds unconditionally.

### 3. Theorem 3.1 Proof Step `c₁ < c₂` and Omitted `X(R)` Term (Section 3, lines 155–165, `arXiv:1803.05204v1`)

- **Source text**:
  *"Since the Yamabe solitons are unique, without loss of generality we may assume `c₁ < c₂`"* (line 155), followed by `£_X (R - c₂) g = 2 (R - c₂)(c₂ - c₁) g` (line 163).
- **Note**:
  1. On a nonempty compact boundaryless Riemannian manifold of positive dimension, `V₁ - V₂` is homothetic with constant `c₂ - c₁`, whose divergence is `n (c₂ - c₁)`. Integrating over `M` forces `c₁ = c₂`, so the assumption `c₁ < c₂` is impossible (`not_theorem_3_1_wlog_lt_of_compactSpace` in `RemarkErrata.lean`).
  2. Line 163 also omits the directional derivative `2 X(R) g = 2 dR(X) g` in `£_X (2(R - c₂) g)`; for a Killing field `X = V₁ - V₂` on a compact manifold, `X(R) = 0` follows from preservation of scalar curvature by infinitesimal isometries (`£_X R = 0`).
- **Amended formalization**:
  Both `IsYamabeSoliton.solitonConstant_eq_of_compactSpace` (`c₁ = c₂`) and Theorem 3.1 (`IsYamabeSoliton.isKillingField_mlieBracket_of_compactSpace`) are proved without assuming `c₁ < c₂` in `Papers/arxiv_1803_05204/Commutator.lean`.

### 4. Remark 1 on Almost Yamabe Solitons (Section 3, line 168, `arXiv:1803.05204v1`)

- **Source text**:
  *"Remark 1. The theorem is also true for almost Yamabe solitons."*
- **Note**:
  False even on the compact unit round `3`-sphere `S³`. When `c₁, c₂ : M → ℝ` are non-constant soliton functions, `V₁ - V₂` is only conformal Killing with conformal factor `c₂ - c₁` rather than homothetic, so its Lie bracket with `V₂` generally has nonzero conformal factor `V₁(R - c₂) - V₂(R - c₁)` and fails to be Killing.
- **Counterexample**:
  Formally disproved in `Papers/arxiv_1803_05204/RemarkErrata.lean` (`not_remark_1_almostYamabeSoliton_mlieBracket_isKillingField`) using the height gradients `V₁ = grad(x₀)` (with `c₁(p) = 6 + x₀(p)`) and `V₂ = grad(x₁) + rot_{0,1}` (with `c₂(p) = 6 + x₁(p)`) on `S³`: both are distinct non-zero almost Yamabe solitons, yet `[V₁, V₂]` has nonzero conformal factor at `e₁ = (0, 1, 0, 0) ∈ S³` and therefore is not a Killing vector field.

### 5. Remark 2 on Surface Ricci and Yamabe Solitons (Section 4, line 208, `arXiv:1803.05204v1`)

- **Source text**:
  *"Remark 2. As for a surface, the notion of Ricci soliton and Yamabe soliton coincides, it follows from (4.5) that the soliton vector field is a geodesic vector field."*
- **Note**:
  On any `2`-dimensional Riemannian manifold, `Ric = (R / 2) g` (`ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two`). Substituting `Ric = (R / 2) g` into the Ricci soliton equation `½ ℒ_V g + Ric = λ g` (`IsRicciSoliton I V λ`) yields `ℒ_V g = 2 (λ - R / 2) g`, so scaling `V` by `-2` gives `ℒ_{(-2 : ℝ) • V} g = 2 (R - 2 λ) g`. Because `main.tex` fixes no Ricci soliton sign or factor convention, `IsRicciSoliton I V λ ↔ IsYamabeSoliton I (2 * λ) ((-2 : ℝ) • V)` holds unconditionally on every surface (`isRicciSoliton_iff_isYamabeSoliton_neg_two_smul` in `Papers/arxiv_1803_05204/GeodesicVectorField.lean`). Both `V` and `(-2 : ℝ) • V` are conformal Killing fields (with factors `λ - R / 2` and `R - 2 λ`), so both satisfy `□ = (2 - 2) grad σ = 0` (`isGeodesicVectorField_of_isRicciSoliton_of_finrank_eq_two` and `IsYamabeSoliton.isGeodesicVectorField_of_finrank_eq_two`). Keeping `W = V` unrescaled without the `-2` sign/factor scaling agrees iff `R` is constant (`isRicciSoliton_iff_isYamabeSoliton_of_const_scalar`).
- **Example**:
  Verified on Hamilton's cigar soliton `(ℝ², (1 + ‖x‖²)⁻¹ g_Eucl)` (`WithMetric cigarMetric` in `Papers/arxiv_1803_05204/RemarkErrata.lean`), which has non-constant scalar curvature `R(x) = 4 / (1 + ‖x‖²)`: `cigarField(x) = -2 x` is a steady Ricci soliton (`isRicciSoliton_cigarField`, `λ = 0`), `((-2 : ℝ) • cigarField)(x) = 4 x` is a steady Yamabe soliton (`isYamabeSoliton_neg_two_smul_cigarField`, `c = 0`), and both are geodesic vector fields (`isGeodesicVectorField_cigarField`, `isGeodesicVectorField_neg_two_smul_cigarField`).

## Scope

This formalization covers the compiled LaTeX content of `arXiv:1803.05204v1` (`main.tex`, lines 1–241 up to `\end{document}`) in Lean 4 (`v4.36.0`, `module` system), under `Papers.arxiv_1803_05204` (`Papers/arxiv_1803_05204/`). Every theorem, witness, and counterexample is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where literal formulas or remarks in `arXiv:1803.05204v1` do not hold as stated—specifically Lemma 2.1(iii) / Eq. `(2.3)`, Lemma 2.1(iv) / Eq. `(2.4)`–`(2.5)`, the `c₁ < c₂` reduction and omitted `X(R)` term in Theorem 3.1's proof, and Remark 1 on almost Yamabe solitons—we formalize the repaired geometric identities and also prove explicit Riemannian counterexamples in Lean on `(ℝ³, (1 + ‖x‖²)⁻¹ g_Eucl)` and the unit round `3`-sphere `S³`. For Remark 2, we formalize the surface identity `Ric = (R / 2) g`, the unconditional surface equivalence `IsRicciSoliton I V λ ↔ IsYamabeSoliton I (2 * λ) ((-2 : ℝ) • V)`, the geodesic-field property `□ = 0`, and Hamilton's cigar soliton on `(ℝ², (1 + ‖x‖²)⁻¹ g_Eucl)`.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Eq. `(1.2)`, lines 48–54) | Yamabe solitons, almost Yamabe solitons, shrinking/steady/expanding classification | `Papers/arxiv_1803_05204/Defs.lean` | `IsYamabeSoliton`, `IsAlmostYamabeSoliton`, `IsShrinkingSoliton`, `IsSteadySoliton`, `IsExpandingSoliton`, `IsYamabeSoliton.divergence_eq` |
| Section 2 (Lemma 2.1, Eq. `(2.1)`–`(2.9)`, Theorem 2.1, lines 57–141) | Evolution of `∇`, `R^h_{kji}`, repaired `Ric` and `R`, compact divergence integral, and lower bound `c ≥ α > 0` | `Papers/arxiv_1803_05204/Evolution.lean` | `IsYamabeSoliton.lieDerivConnTensor_eq`, `IsYamabeSoliton.lieDerivCurvature_eq`, `IsYamabeSoliton.lieDerivRicci_eq`, `IsYamabeSoliton.mvfderiv_scalarCurvature_eq`, `IsYamabeSoliton.inner_mgradient_scalarCurvature_eq`, `IsYamabeSoliton.le_solitonConstant_and_isExpanding_of_compactSpace` |
| Section 3 (Theorem 3.1, lines 145–167) | Equal soliton constants on compact positive-dim manifolds; `[V₁, V₂]` is Killing | `Papers/arxiv_1803_05204/Commutator.lean` | `IsYamabeSoliton.isKillingField_mlieBracket_of_eq`, `IsYamabeSoliton.solitonConstant_eq_of_compactSpace`, `IsYamabeSoliton.isKillingField_mlieBracket_of_compactSpace`, `exists_distinct_nontrivial_yamabeSoliton_sphereThree` |
| Section 4 (Definition 4.1, Theorem 4.1, Remark 2, lines 172–208) | Yano–Nagano geodesic operator `□ X`, `□ V = (n - 2) grad R`, constant-`R` iff for `n ≠ 2`, and `n = 2` surface case (`Ric = (R/2) g`, unconditional `V ↦ -2 • V` Ricci/Yamabe equivalence) | `Papers/arxiv_1803_05204/GeodesicVectorField.lean` | `geodesicOperator`, `IsGeodesicVectorField`, `IsYamabeSoliton.geodesicOperator_eq`, `IsYamabeSoliton.isGeodesicVectorField_iff_const_scalarCurvature`, `IsYamabeSoliton.isGeodesicVectorField_of_finrank_eq_two`, `ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two`, `isRicciSoliton_iff_isConformalKillingFieldWith_of_finrank_eq_two`, `isGeodesicVectorField_of_isRicciSoliton_of_finrank_eq_two`, `isRicciSoliton_iff_isYamabeSoliton_neg_two_smul`, `isRicciSoliton_iff_isYamabeSoliton_of_const_scalar` |
| Section 2 formalization notes & counterexamples | Concrete counterexamples on `(ℝ³, (1 + ‖x‖²)⁻¹ g_Eucl)` to Lemma 2.1(iv) and Eq. `(2.5)` | `Papers/arxiv_1803_05204/ErrataCounterexamples.lean` | `solMetric`, `solRadialField`, `isYamabeSoliton_solRadialField`, `not_lemma_2_1_iv_eq_scalarCurvature_evolution`, `not_eq_2_5_inner_mgradient_eq` |
| Sections 3–4 counterexamples and surface example | Counterexamples to Theorem 3.1's `c₁ < c₂` step and Remark 1 on `S³`, and Hamilton's cigar on `(ℝ², cigarMetric)` | `Papers/arxiv_1803_05204/RemarkErrata.lean` | `not_theorem_3_1_wlog_lt_of_compactSpace`, `not_remark_1_almostYamabeSoliton_mlieBracket_isKillingField`, `cigarMetric`, `cigarField`, `isRicciSoliton_cigarField`, `isYamabeSoliton_neg_two_smul_cigarField`, `isGeodesicVectorField_cigarField`, `isGeodesicVectorField_neg_two_smul_cigarField` |
| Intended-Domain Witnesses | Non-vacuity and separation witnesses on `S³`, `(ℝ³, solMetric)`, `S²`, and `(ℝ², cigarMetric)` | `Papers/arxiv_1803_05204/Witnesses.lean` | `exists_expanding_geodesic_yamabeSoliton_sphereThree`, `not_isGeodesicVectorField_solRadialField`, `exists_yamabeSoliton_geodesic_sphereTwo`, `exists_cigar_steady_ricci_and_yamabeSoliton` |
