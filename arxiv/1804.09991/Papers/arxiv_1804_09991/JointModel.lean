module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Tovey, Martin Benning, Christoph
   Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane
   Schoenlieb, "Directional Sinogram Inpainting for Limited Angle Tomography", arXiv:1804.09991
   (v2), https://arxiv.org/abs/1804.09991, DOI: https://doi.org/10.1088/1361-6420/aaf2fe.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Convolution
public import Papers.arxiv_1804_09991.StructureTensorRegularity
public import Papers.arxiv_1804_09991.XRayOperators
public import TauCeti.Analysis.BoundedVariation.Sobolev.Basic
public import TauCeti.Analysis.BoundedVariation.TotalVariation

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Joint Sinogram Inpainting and Tomography Model (Sections 2, 3 & Appendix B)

This module formalizes the continuous functional-analytic framework of Sections 2 and 3 and
Appendix B of `arXiv:1804.09991v2` (`Tovey et al., 2018`) on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers:

1. **2D X-ray transform in sinogram coordinates (Section 2.1, eq. (2.1))**:
   `Papers.arxiv_1804_09991.xrayTransform2D`, built directly on `PaperLib.xrayTransform`,
   together with its integral formula, scalar homogeneity, and nonnegativity.
2. **`BV(ℝ²) ↪ L²(ℝ²)` Sobolev embedding (Section 2.2, eq. (2.2))**:
   `Papers.arxiv_1804_09991.bv_l2_embedding_2d` via `TauCeti.eLpNorm_le_totalVariationOn`.
3. **Directional total variation (Section 2.3, eqs. (2.3)–(2.4))**:
   `Papers.arxiv_1804_09991.dtvIntegrand` (with orthonormal decomposition
   `Papers.arxiv_1804_09991.dtvIntegrand_directionTensor_sq`), coercivity
   `Papers.arxiv_1804_09991.mul_norm_le_dtvIntegrand_directionTensor`, variational directional TV
   `Papers.arxiv_1804_09991.dtvOn`, coercivity
   `Papers.arxiv_1804_09991.mul_totalVariationOn_le_dtvOn`, and joint lower semicontinuity
   `Papers.arxiv_1804_09991.dtvOn_le_liminf_of_tendsto_weightedDiv`.
4. **Mollification compactness lemma (Appendix B, Lemma B.1)**:
   `Papers.arxiv_1804_09991.tendstoUniformlyOn_convolution_of_tendsto_apply`, proved via
   Hölder/Cauchy–Schwarz equicontinuity and finite subcovers on compact sets.
5. **Joint energy functional and lower-semicontinuity assembly helpers (eq. (3.1))**:
   `Papers.arxiv_1804_09991.JointModelParams`, `Papers.arxiv_1804_09991.jointEnergy`,
   `Papers.arxiv_1804_09991.hilbert_bounded_has_weak_subseq`, and the termwise `ENNReal`
   lower-semicontinuity assembly helper `Papers.arxiv_1804_09991.jointEnergy_le_liminf` (used
   by `CoupledJointModel.coupledJointEnergy_le_liminf_of_weak` and
   `CoupledJointModel.theorem_3_1_coupledJointEnergy` to prove Theorem 3.1). -/

namespace Papers.arxiv_1804_09991

open Filter MeasureTheory Metric Set TopologicalSpace Topology TestFunction
open scoped ContDiff Convolution Distributions ENNReal Matrix NNReal Pointwise
  RealInnerProductSpace Topology


@[expose] public section

/-! ### 2. `BV(ℝ²) ↪ L²(ℝ²)` Sobolev Embedding (Section 2.2) -/

section BVEmbedding2D

/-- **2D `BV ↪ L²` embedding (Section 2.2, line 163 of `arXiv:1804.09991v2`)**:
every integrable function `u : ℝ² → ℝ` with finite total variation belongs to `L²(ℝ²)` with
`‖u‖_{L²} ≤ C |Du|(ℝ²)`. -/
theorem bv_l2_embedding_2d {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : Integrable u volume) :
    eLpNorm u 2 volume ≤
      eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2 *
        TauCeti.totalVariationOn volume ⊤ u := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hp : NNReal.HolderConjugate (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) 2 := by
    rw [hfin]
    constructor <;> norm_num
  exact TauCeti.eLpNorm_le_totalVariationOn hu hp

theorem memLp_two_of_integrable_of_totalVariationOn_lt_top
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : Integrable u volume)
    (htv : TauCeti.totalVariationOn volume ⊤ u < ⊤) :
    MemLp u 2 volume :=
  (bv_l2_embedding_2d hu).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top htv)

end BVEmbedding2D

/-! ### 3. Directional Total Variation (Section 2.3, eqs. (2.3)–(2.4)) -/

section DirectionalTV

/-- Pointwise directional gradient integrand `|A(x) g|₂` for a `2 × 2` matrix `A` and
gradient vector `g ∈ ℝ²`. -/
noncomputable def dtvIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖(WithLp.toLp 2 (A.mulVec g.ofLp) : EuclideanSpace ℝ (Fin 2))‖

/-- **Eq. (2.4) of `arXiv:1804.09991v2`**: for `A = directionTensor c₁ c₂ M`,
`|A g|₂² = c₁(Δ, Σ)² ⟪e₁, g⟫² + c₂(Δ, Σ)² ⟪e₂, g⟫²`. -/
theorem dtvIntegrand_directionTensor_sq (c₁ c₂ : ℝ → ℝ → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    dtvIntegrand (directionTensor c₁ c₂ M) g ^ 2 =
      c₁ (symmCoherence M) (symmTrace M) ^ 2 * inner ℝ (symmEigenvec₁ M) g ^ 2 +
      c₂ (symmCoherence M) (symmTrace M) ^ 2 * inner ℝ (symmEigenvec₂ M) g ^ 2 := by
  set e₁ := symmEigenvec₁ M
  set e₂ := symmEigenvec₂ M
  set w₁ := c₁ (symmCoherence M) (symmTrace M)
  set w₂ := c₂ (symmCoherence M) (symmTrace M)
  have he1_norm : e₁.ofLp 0 ^ 2 + e₁.ofLp 1 ^ 2 = 1 := by
    have h : ‖e₁‖ ^ 2 = 1 := by rw [norm_symmEigenvec₁ M, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  have he2_norm : e₂.ofLp 0 ^ 2 + e₂.ofLp 1 ^ 2 = 1 := by
    have h : ‖e₂‖ ^ 2 = 1 := by rw [norm_symmEigenvec₂ M, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  have horth : e₁.ofLp 0 * e₂.ofLp 0 + e₁.ofLp 1 * e₂.ofLp 1 = 0 := by
    have h := inner_symmEigenvec₁_symmEigenvec₂ M
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h
    linarith
  rw [dtvIntegrand, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs, directionTensor_def, vecOuter_apply, Matrix.mulVec, dotProduct,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp only [e₁, e₂, w₁, w₂] at he1_norm he2_norm horth ⊢
  have h_id :
      ((c₁ (symmCoherence M) (symmTrace M) *
            ((symmEigenvec₁ M).ofLp 0 * (symmEigenvec₁ M).ofLp 0) +
          c₂ (symmCoherence M) (symmTrace M) *
            ((symmEigenvec₂ M).ofLp 0 * (symmEigenvec₂ M).ofLp 0)) * g.ofLp 0 +
        (c₁ (symmCoherence M) (symmTrace M) *
            ((symmEigenvec₁ M).ofLp 0 * (symmEigenvec₁ M).ofLp 1) +
          c₂ (symmCoherence M) (symmTrace M) *
            ((symmEigenvec₂ M).ofLp 0 * (symmEigenvec₂ M).ofLp 1)) * g.ofLp 1) ^ 2 +
      ((c₁ (symmCoherence M) (symmTrace M) *
            ((symmEigenvec₁ M).ofLp 1 * (symmEigenvec₁ M).ofLp 0) +
          c₂ (symmCoherence M) (symmTrace M) *
            ((symmEigenvec₂ M).ofLp 1 * (symmEigenvec₂ M).ofLp 0)) * g.ofLp 0 +
        (c₁ (symmCoherence M) (symmTrace M) *
            ((symmEigenvec₁ M).ofLp 1 * (symmEigenvec₁ M).ofLp 1) +
          c₂ (symmCoherence M) (symmTrace M) *
            ((symmEigenvec₂ M).ofLp 1 * (symmEigenvec₂ M).ofLp 1)) * g.ofLp 1) ^ 2 =
      c₁ (symmCoherence M) (symmTrace M) ^ 2 *
        (g.ofLp 0 * (symmEigenvec₁ M).ofLp 0 + g.ofLp 1 * (symmEigenvec₁ M).ofLp 1) ^ 2 *
        ((symmEigenvec₁ M).ofLp 0 ^ 2 + (symmEigenvec₁ M).ofLp 1 ^ 2) +
      c₂ (symmCoherence M) (symmTrace M) ^ 2 *
        (g.ofLp 0 * (symmEigenvec₂ M).ofLp 0 + g.ofLp 1 * (symmEigenvec₂ M).ofLp 1) ^ 2 *
        ((symmEigenvec₂ M).ofLp 0 ^ 2 + (symmEigenvec₂ M).ofLp 1 ^ 2) +
      2 * c₁ (symmCoherence M) (symmTrace M) * c₂ (symmCoherence M) (symmTrace M) *
        (g.ofLp 0 * (symmEigenvec₁ M).ofLp 0 + g.ofLp 1 * (symmEigenvec₁ M).ofLp 1) *
        (g.ofLp 0 * (symmEigenvec₂ M).ofLp 0 + g.ofLp 1 * (symmEigenvec₂ M).ofLp 1) *
        ((symmEigenvec₁ M).ofLp 0 * (symmEigenvec₂ M).ofLp 0 +
          (symmEigenvec₁ M).ofLp 1 * (symmEigenvec₂ M).ofLp 1) := by ring
  rw [h_id, he1_norm, he2_norm, horth]
  ring

/-- **Coercivity of `directionTensor` (`A_d ≳ c_min I`, Appendix B line 631)**:
if `c_min ≤ c₁(Δ, Σ)` and `c_min ≤ c₂(Δ, Σ)` with `0 ≤ c_min`, then
`c_min * ‖g‖ ≤ dtvIntegrand (directionTensor c₁ c₂ M) g` for all `g ∈ ℝ²`. -/
theorem mul_norm_le_dtvIntegrand_directionTensor {c₁ c₂ : ℝ → ℝ → ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {c_min : ℝ} (hc_min : 0 ≤ c_min)
    (hc₁ : c_min ≤ c₁ (symmCoherence M) (symmTrace M))
    (hc₂ : c_min ≤ c₂ (symmCoherence M) (symmTrace M))
    (g : EuclideanSpace ℝ (Fin 2)) :
    c_min * ‖g‖ ≤ dtvIntegrand (directionTensor c₁ c₂ M) g := by
  have hparseval :
      inner ℝ (symmEigenvec₁ M) g ^ 2 + inner ℝ (symmEigenvec₂ M) g ^ 2 = ‖g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have he1 : (symmEigenvec₁ M).ofLp 0 ^ 2 + (symmEigenvec₁ M).ofLp 1 ^ 2 = 1 := by
      have h : ‖symmEigenvec₁ M‖ ^ 2 = 1 := by rw [norm_symmEigenvec₁ M, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
    simp only [Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs, symmEigenvec₂_def]
    change (g.ofLp 0 * (symmEigenvec₁ M).ofLp 0 + g.ofLp 1 * (symmEigenvec₁ M).ofLp 1) ^ 2 +
      (g.ofLp 0 * -(symmEigenvec₁ M).ofLp 1 + g.ofLp 1 * (symmEigenvec₁ M).ofLp 0) ^ 2 =
      g.ofLp 0 ^ 2 + g.ofLp 1 ^ 2
    have h_id :
        (g.ofLp 0 * (symmEigenvec₁ M).ofLp 0 + g.ofLp 1 * (symmEigenvec₁ M).ofLp 1) ^ 2 +
          (g.ofLp 0 * -(symmEigenvec₁ M).ofLp 1 + g.ofLp 1 * (symmEigenvec₁ M).ofLp 0) ^ 2 =
        (g.ofLp 0 ^ 2 + g.ofLp 1 ^ 2) *
          ((symmEigenvec₁ M).ofLp 0 ^ 2 + (symmEigenvec₁ M).ofLp 1 ^ 2) := by ring
    rw [h_id, he1, mul_one]
  have hsq : (c_min * ‖g‖) ^ 2 ≤ dtvIntegrand (directionTensor c₁ c₂ M) g ^ 2 := by
    rw [dtvIntegrand_directionTensor_sq, mul_pow, ← hparseval]
    have h1 : c_min ^ 2 ≤ c₁ (symmCoherence M) (symmTrace M) ^ 2 := by nlinarith
    have h2 : c_min ^ 2 ≤ c₂ (symmCoherence M) (symmTrace M) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (inner ℝ (symmEigenvec₁ M) g), sq_nonneg (inner ℝ (symmEigenvec₂ M) g)]
  have hdtv_nonneg : 0 ≤ dtvIntegrand (directionTensor c₁ c₂ M) g := norm_nonneg _
  nlinarith [norm_nonneg g, hdtv_nonneg]

/-- Classical divergence of `x ↦ (A x)ᵀ.mulVec (φ x)` for a `C¹` matrix field `A` and smooth
compactly supported vector field `φ : 𝓓(Ω, ℝ²)`. -/
noncomputable def weightedDiv {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
    (Matrix.transpose (A y)).mulVec (φ y).ofLp i) x (EuclideanSpace.single i 1)

theorem weightedDiv_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    weightedDiv A φ x = ∑ i : Fin 2, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (Matrix.transpose (A y)).mulVec (φ y).ofLp i) x (EuclideanSpace.single i 1) := rfl

/-- **Variational Directional Total Variation (`DTV`, eqs. (2.3) and (663) of
`arXiv:1804.09991v2`)**:
`DTV_A(v) = sup { ∫ div(Aᵀ φ) · v dμ | φ ∈ 𝓓(Ω, ℝ²), ‖φ(x)‖ ≤ 1 }`. -/
noncomputable def dtvOn (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (_ : ∀ x, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x, weightedDiv A φ x * v x ∂μ)

theorem dtvOn_le_iff {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℝ≥0∞} :
    dtvOn μ Ω A v ≤ c ↔
      ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)), (∀ x, ‖φ x‖ ≤ 1) →
        ENNReal.ofReal (∫ x, weightedDiv A φ x * v x ∂μ) ≤ c :=
  iSup₂_le_iff

theorem ofReal_integral_le_dtvOn {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, weightedDiv A φ x * v x ∂μ) ≤ dtvOn μ Ω A v :=
  le_iSup₂ (f := fun (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (_ : ∀ x, ‖φ x‖ ≤ 1) ↦
    ENNReal.ofReal (∫ x, weightedDiv A φ x * v x ∂μ)) φ hφ

private lemma fderiv_ofLp_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (x v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (φ y).ofLp i) x v =
      (fderiv ℝ (⇑φ) x v).ofLp i := by
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (φ y).ofLp i) =
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) ∘ φ := rfl
  rw [hcomp]
  have hf := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt (x := φ x)).comp x
    ((φ.contDiff.differentiable (by simp) x).hasFDerivAt)
  rw [hf.fderiv]
  rfl

/-- When `A(x) = I₂` everywhere, `weightedDiv (fun _ ↦ 1) φ = divergenceCLM φ` and
`dtvOn μ Ω (fun _ ↦ 1) v = TauCeti.totalVariationOn μ Ω v`. -/
theorem weightedDiv_one_eq_divergenceCLM {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    weightedDiv (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) φ x = divergenceCLM φ x := by
  simp only [weightedDiv, Matrix.transpose_one, Matrix.one_mulVec, divergenceCLM_apply]
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, fderiv_ofLp_apply]

theorem dtvOn_one_eq_totalVariationOn (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    dtvOn μ Ω (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) v = TauCeti.totalVariationOn μ Ω v := by
  simp only [dtvOn, TauCeti.totalVariationOn_def, weightedDiv_one_eq_divergenceCLM]

private lemma weightedDiv_eq_zero_of_notMem_tsupport {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ tsupport φ) :
    weightedDiv A φ x = 0 := by
  have hev : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 hx
  have heq : ∀ i : Fin 2,
      (fun y ↦ (Matrix.transpose (A y)).mulVec (φ y).ofLp i) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := fun i ↦ by
    filter_upwards [hev] with y hy
    simp [hy]
  have hf0 : (fderiv ℝ (fun y ↦ (Matrix.transpose (A y)).mulVec (φ y).ofLp 0) x)
      (EuclideanSpace.single 0 1) = 0 := by
    rw [(heq 0).fderiv_eq]; simp
  have hf1 : (fderiv ℝ (fun y ↦ (Matrix.transpose (A y)).mulVec (φ y).ofLp 1) x)
      (EuclideanSpace.single 1 1) = 0 := by
    rw [(heq 1).fderiv_eq]; simp
  simp [weightedDiv, hf0, hf1]

/-- **Joint lower semicontinuity of `dtvOn` under `C¹` convergence of `A_n → A` on compacts and
weak convergence `v_n ⇀ v` (Appendix B, eq. (664))**. -/
theorem dtvOn_le_liminf_of_tendsto_weightedDiv {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {A : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {v₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv_int : ∀ n, LocallyIntegrable (v n) volume)
    (hW : ∃ W : ℝ, 0 ≤ W ∧ ∀ n (K : Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact K → ∫ x in K, |v n x| ≤ W * (volume K).toReal)
    (hdiv_unif : ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)),
      TendstoUniformlyOn (fun n ↦ weightedDiv (A n) φ) (weightedDiv A₀ φ) atTop (tsupport φ))
    (hdiv_cont : ∀ n (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))), Continuous (weightedDiv (A n) φ))
    (hdiv₀_cont : ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)), Continuous (weightedDiv A₀ φ))
    (hweak : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n ↦ ∫ x, g x * v n x) atTop (𝓝 (∫ x, g x * v₀ x))) :
    dtvOn volume Ω A₀ v₀ ≤ liminf (fun n ↦ dtvOn volume Ω (A n) (v n)) atTop := by
  refine dtvOn_le_iff.2 fun φ hφ ↦ ?_
  obtain ⟨W, hW_nonneg, hW_bound⟩ := hW
  set K := tsupport φ
  have hK_comp : IsCompact K := φ.hasCompactSupport.isCompact
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have ht1 : Tendsto (fun n ↦ ∫ x, weightedDiv A₀ φ x * v n x) atTop
      (𝓝 (∫ x, weightedDiv A₀ φ x * v₀ x)) :=
    hweak (weightedDiv A₀ φ) (hdiv₀_cont φ)
      (HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ by
        by_contra hxK
        exact hx (weightedDiv_eq_zero_of_notMem_tsupport A₀ φ hxK))
  have ht2 : Tendsto (fun n ↦ ∫ x, (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := W * (volume K).toReal + 1
    have hM_pos : 0 < M := by positivity
    have hunif := Metric.tendstoUniformlyOn_iff.1 (hdiv_unif φ) (ε / M) (div_pos hε hM_pos)
    filter_upwards [hunif] with n hn
    rw [Real.dist_eq, sub_zero]
    have hvK : IntegrableOn (v n) K volume := (hv_int n).integrableOn_isCompact hK_comp
    have hsupp : Function.support (fun x ↦ (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x) ⊆
        K := by
      intro x hx
      by_contra hxK
      have h1 := weightedDiv_eq_zero_of_notMem_tsupport (A n) φ hxK
      have h2 := weightedDiv_eq_zero_of_notMem_tsupport A₀ φ hxK
      exact hx (by simp [h1, h2])
    have hint_K : IntegrableOn (fun x ↦ (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x)
        K volume := by
      refine (hvK.norm.const_mul (ε / M)).mono'
        (((hdiv_cont n φ).sub (hdiv₀_cont φ)).aestronglyMeasurable.mul
          hvK.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hK_meas] with x hxK
      rw [Real.norm_eq_abs, abs_mul]
      have hdiff_le : |weightedDiv (A n) φ x - weightedDiv A₀ φ x| ≤ ε / M := by
        simpa [Real.dist_eq, abs_sub_comm] using (hn x hxK).le
      exact mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
    have hint_eq : ∫ x, (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x =
        ∫ x in K, (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x := by
      rw [← integral_indicator hK_meas, Set.indicator_eq_self.2 hsupp]
    rw [hint_eq]
    have hnorm_le : ‖∫ x in K, (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x‖ ≤
        (ε / M) * ∫ x in K, |v n x| := by
      calc
        ‖∫ x in K, (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x‖
            ≤ ∫ x in K, ‖(weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ x in K, (ε / M) * |v n x| := by
              refine setIntegral_mono_on hint_K.norm (hvK.abs.const_mul (ε / M))
                hK_meas fun x hxK ↦ ?_
              rw [Real.norm_eq_abs, abs_mul]
              have hdiff_le : |weightedDiv (A n) φ x - weightedDiv A₀ φ x| ≤ ε / M := by
                simpa [Real.dist_eq, abs_sub_comm] using (hn x hxK).le
              exact mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
        _ = (ε / M) * ∫ x in K, |v n x| := integral_const_mul _ _
    have hW_n : (ε / M) * ∫ x in K, |v n x| ≤ (ε / M) * (W * (volume K).toReal) :=
      mul_le_mul_of_nonneg_left (hW_bound n K hK_comp) (div_nonneg hε.le hM_pos.le)
    have hlt : (ε / M) * (W * (volume K).toReal) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
      dsimp [M]
      nlinarith [ENNReal.toReal_nonneg (a := volume K)]
    exact (Real.norm_eq_abs _ ▸ hnorm_le).trans_lt (hW_n.trans_lt hlt)
  have hsum : Tendsto (fun n ↦ ∫ x, weightedDiv (A n) φ x * v n x) atTop
      (𝓝 (∫ x, weightedDiv A₀ φ x * v₀ x)) := by
    have heq : (fun n ↦ ∫ x, weightedDiv (A n) φ x * v n x) =
        fun n ↦ (∫ x, (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x) +
          (∫ x, weightedDiv A₀ φ x * v n x) := by
      ext n
      have hvK : IntegrableOn (v n) K volume := (hv_int n).integrableOn_isCompact hK_comp
      have h1 : Integrable
          (fun x ↦ (weightedDiv (A n) φ x - weightedDiv A₀ φ x) * v n x) volume := by
        refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) ?_ fun x hxK ↦ by
          simp [weightedDiv_eq_zero_of_notMem_tsupport (A n) φ hxK,
            weightedDiv_eq_zero_of_notMem_tsupport A₀ φ hxK]
        have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
        have hbdd :
            BddAbove (Set.range fun y : K ↦ |weightedDiv (A n) φ y - weightedDiv A₀ φ y|) :=
          (isCompact_range
            (((hdiv_cont n φ).sub (hdiv₀_cont φ)).abs.comp continuous_subtype_val)).bddAbove
        refine (hvK.norm.const_mul
          (⨆ y : K, |weightedDiv (A n) φ y - weightedDiv A₀ φ y|)).mono'
          (((hdiv_cont n φ).sub (hdiv₀_cont φ)).aestronglyMeasurable.mul
            hvK.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hK_meas] with x hxK
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨x, hxK⟩) (abs_nonneg _)
      have h2 : Integrable (fun x ↦ weightedDiv A₀ φ x * v n x) volume := by
        refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) ?_ fun x hxK ↦ by
          simp [weightedDiv_eq_zero_of_notMem_tsupport A₀ φ hxK]
        have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
        have hbdd : BddAbove (Set.range fun y : K ↦ |weightedDiv A₀ φ y|) :=
          (isCompact_range ((hdiv₀_cont φ).abs.comp continuous_subtype_val)).bddAbove
        refine (hvK.norm.const_mul (⨆ y : K, |weightedDiv A₀ φ y|)).mono'
          ((hdiv₀_cont φ).aestronglyMeasurable.mul hvK.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hK_meas] with x hxK
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨x, hxK⟩) (abs_nonneg _)
      rw [← integral_add h1 h2]
      congr 1 with x
      ring
    rw [heq]
    simpa using ht2.add ht1
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hsum).liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦ ofReal_integral_le_dtvOn φ hφ)

private lemma det_ne_zero_of_mul_norm_le_dtvIntegrand
    {M : Matrix (Fin 2) (Fin 2) ℝ} {c_min : ℝ} (hc_min : 0 < c_min)
    (hcoerc : ∀ g : EuclideanSpace ℝ (Fin 2), c_min * ‖g‖ ≤ dtvIntegrand M g) :
    M.det ≠ 0 := by
  intro hdet
  rw [Matrix.det_fin_two] at hdet
  have hzero : ∀ g : EuclideanSpace ℝ (Fin 2), M.mulVec g.ofLp = 0 → g = 0 := fun g hg ↦ by
    have h1 := hcoerc g
    rw [dtvIntegrand, hg] at h1
    have hnorm : ‖(WithLp.toLp 2 (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 0 := by simp
    rw [hnorm] at h1
    have hg0 : ‖g‖ = 0 := le_antisymm (by nlinarith [norm_nonneg g]) (norm_nonneg g)
    exact norm_eq_zero.1 hg0
  have h1 : M.mulVec (!₂[M 0 1, -M 0 0] : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := by
    ext i; fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Fin.zero_eta]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Fin.mk_one]
      linarith
  have h2 : M.mulVec (!₂[M 1 1, -M 1 0] : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := by
    ext i; fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Fin.zero_eta]
      linarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Fin.mk_one]
      ring
  have hg1 := hzero _ h1
  have hg2 := hzero _ h2
  have hm01 : M 0 1 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg1
  have hm00 : M 0 0 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg1
  have hm11 : M 1 1 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg2
  have hm10 : M 1 0 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg2
  have he0 : M.mulVec (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm00, hm01, hm10, hm11]
  have hcontra := hzero _ he0
  have h01 : (1 : ℝ) = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcontra
  norm_num at h01

private noncomputable def inv2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (M.det)⁻¹ • !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma mulVec_inv2_mulVec {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0)
    (w : Fin 2 → ℝ) : M.mulVec ((inv2 M).mulVec w) = w := by
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by rwa [Matrix.det_fin_two] at hdet
  ext i; fin_cases i
  · simp only [inv2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.det_fin_two, Fin.zero_eta]
    calc
      _ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * w 0 := by ring
      _ = w 0 := by rw [mul_inv_cancel₀ hdet', one_mul]
  · simp only [inv2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.det_fin_two, Fin.mk_one]
    calc
      _ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * w 1 := by ring
      _ = w 1 := by rw [mul_inv_cancel₀ hdet', one_mul]

private lemma contDiff_inv2_entry
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hA_cd : ∀ i j : Fin 2, ContDiff ℝ 1 (fun x ↦ A x i j))
    (hdet : ∀ x, (A x).det ≠ 0) :
    ∀ i j : Fin 2, ContDiff ℝ 1 (fun x ↦ inv2 (A x) i j) := by
  have hdet_cd : ContDiff ℝ 1 (fun x ↦ (A x).det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((hA_cd 0 0).mul (hA_cd 1 1)).sub ((hA_cd 0 1).mul (hA_cd 1 0))
  have hinv_cd : ContDiff ℝ 1 (fun x ↦ ((A x).det)⁻¹) := hdet_cd.inv hdet
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [inv2] using hinv_cd.mul (hA_cd 1 1)
  · simpa [inv2] using hinv_cd.mul (hA_cd 0 1).neg
  · simpa [inv2] using hinv_cd.mul (hA_cd 1 0).neg
  · simpa [inv2] using hinv_cd.mul (hA_cd 0 0)

private lemma tendstoUniformly_bump_convolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : EuclideanSpace ℝ (Fin 2) → E} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    {b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))}
    (hb : Tendsto (fun k ↦ (b k).rOut) atTop (𝓝 0)) :
    TendstoUniformly
      (fun k ↦ ((b k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) g atTop := by
  have hug : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 hug (ε / 2) (half_pos hε)
  have hev : ∀ᶠ k in atTop, (b k).rOut < δ := by
    have h := Metric.tendsto_nhds.1 hb δ hδ
    filter_upwards [h] with k hk
    have hpos : 0 < (b k).rOut := (b k).rOut_pos
    simpa [Real.dist_eq, abs_of_pos hpos] using hk
  filter_upwards [hev] with k hk x
  rw [dist_comm, dist_eq_norm, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  have hbk_cont : Continuous ((b k).normed volume) :=
    ((b k).contDiff_normed (n := 0)).continuous
  have hbk_int : Integrable ((b k).normed volume) volume :=
    hbk_cont.integrable_of_hasCompactSupport ((b k).hasCompactSupport_normed (μ := volume))
  have hint_const : Integrable (fun y ↦ (b k).normed volume y • g x) volume :=
    hbk_int.smul_const (g x)
  have hint_conv : Integrable (fun y ↦ (b k).normed volume y • g (x - y)) volume := by
    have hcs : HasCompactSupport (fun y ↦ (b k).normed volume y • g (x - y)) :=
      ((b k).hasCompactSupport_normed (μ := volume)).smul_right
    have hcont : Continuous (fun y ↦ (b k).normed volume y • g (x - y)) :=
      hbk_cont.smul (hg_cont.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport hcs
  have hsub : (∫ y, (b k).normed volume y • g (x - y)) - g x =
      ∫ y, (b k).normed volume y • (g (x - y) - g x) := by
    have h1 : g x = ∫ y, (b k).normed volume y • g x := by
      rw [integral_smul_const, (b k).integral_normed, one_smul]
    conv_lhs => rw [h1]
    rw [← integral_sub hint_conv hint_const]
    congr 1 with y
    rw [smul_sub]
  rw [hsub]
  have hbound : ‖∫ y, (b k).normed volume y • (g (x - y) - g x)‖ ≤ ε / 2 := by
    calc
      ‖∫ y, (b k).normed volume y • (g (x - y) - g x)‖
          ≤ ∫ y, ‖(b k).normed volume y • (g (x - y) - g x)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y, (b k).normed volume y * (ε / 2) := by
            refine integral_mono (hint_conv.sub hint_const |>.congr
              (Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)).norm
              (hbk_int.mul_const (ε / 2)) fun y ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((b k).nonneg_normed y)]
            by_cases hy : (b k).normed volume y = 0
            · simp [hy]
            · have hmem : y ∈ Function.support ((b k).normed volume) := hy
              rw [(b k).support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
              have hdist : dist (x - y) x < δ := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact hmem.trans hk
              have hle : ‖g (x - y) - g x‖ ≤ ε / 2 := by
                rw [← dist_eq_norm]
                exact (huc hdist).le
              exact mul_le_mul_of_nonneg_left hle ((b k).nonneg_normed y)
      _ = (∫ y, (b k).normed volume y) * (ε / 2) := integral_mul_const _ _
      _ = ε / 2 := by rw [(b k).integral_normed, one_mul]
  linarith

private lemma tendstoUniformlyOn_mul_left_of_continuous
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    {g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {g₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : TendstoUniformlyOn g g₀ atTop K) :
    TendstoUniformlyOn (fun k x ↦ f x * g k x) (fun x ↦ f x * g₀ x) atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hbdd : BddAbove (Set.range fun y : K ↦ |f y|) :=
    (isCompact_range (hf.abs.comp continuous_subtype_val)).bddAbove
  set M : ℝ := max (⨆ y : K, |f y|) 0 + 1
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
  intro ε hε
  filter_upwards [hg (ε / M) (div_pos hε hM_pos)] with k hk x hxK
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  have hfx : |f x| ≤ M := by
    have h1 : |f x| ≤ ⨆ y : K, |f y| := le_ciSup hbdd ⟨x, hxK⟩
    have h2 : ⨆ y : K, |f y| ≤ max (⨆ y : K, |f y|) 0 := le_max_left _ _
    linarith
  have hgx : |g₀ x - g k x| < ε / M := by simpa [Real.dist_eq] using hk x hxK
  calc
    |f x| * |g₀ x - g k x| ≤ M * |g₀ x - g k x| :=
      mul_le_mul_of_nonneg_right hfx (abs_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hgx hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private lemma weightedDiv_sum_prod_rule
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hA_cd : ∀ i j : Fin 2, ContDiff ℝ 1 (fun x ↦ A x i j))
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hw : ContDiff ℝ 1 w)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (Matrix.transpose (A y)).mulVec (w y).ofLp i) x (EuclideanSpace.single i 1) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (w x).ofLp j +
          A x j i * (fderiv ℝ w x (EuclideanSpace.single i 1)).ofLp j) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw_j : ∀ j : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (w y).ofLp j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).comp (fderiv ℝ w x)) x := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt (x := w x)).comp x
      ((hw.differentiable (by norm_num) x).hasFDerivAt)
  have hterm : ∀ j : Fin 2,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ A y j i * (w y).ofLp j)
        (A x j i • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).comp (fderiv ℝ w x)) +
          (w x).ofLp j • fderiv ℝ (fun y ↦ A y j i) x) x := fun j ↦
    ((hA_cd j i).differentiable (by norm_num) x).hasFDerivAt.mul (hw_j j)
  have hsum_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Matrix.transpose (A y)).mulVec (w y).ofLp i)
      (∑ j : Fin 2,
        (A x j i • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).comp (fderiv ℝ w x)) +
          (w x).ofLp j • fderiv ℝ (fun y ↦ A y j i) x)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Matrix.transpose (A y)).mulVec (w y).ofLp i) =
        fun y ↦ ∑ j : Fin 2, A y j i * (w y).ofLp j := by
      ext y; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
  rw [hsum_fd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Coercivity of variational directional TV (`c_min * TV(v) ≤ DTV_A(v)`, `master.tex:626`)**:
for any `C¹` symmetric matrix field `A : ℝ² → M₂(ℝ)` satisfying pointwise ellipticity
`c_min * ‖g‖ ≤ ‖A(x) g‖` with `c_min > 0`, and any locally integrable `v : ℝ² → ℝ`,
`ENNReal.ofReal c_min * TV(v) ≤ DTV_A(v)`. -/
theorem mul_totalVariationOn_le_dtvOn
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hA_symm : ∀ x, (A x).IsSymm)
    (hA_cd : ∀ i j : Fin 2, ContDiff ℝ 1 (fun x ↦ A x i j))
    {c_min : ℝ} (hc_min : 0 < c_min)
    (hcoerc : ∀ x (g : EuclideanSpace ℝ (Fin 2)), c_min * ‖g‖ ≤ dtvIntegrand (A x) g)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : LocallyIntegrable v volume) :
    ENNReal.ofReal c_min * TauCeti.totalVariationOn volume ⊤ v ≤ dtvOn volume ⊤ A v := by
  rw [TauCeti.totalVariationOn_def, ENNReal.mul_iSup]
  refine iSup_le fun φ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hφ ↦ ?_
  have hdet : ∀ x, (A x).det ≠ 0 := fun x ↦
    det_ne_zero_of_mul_norm_le_dtvIntegrand hc_min (hcoerc x)
  have hinv_cd := contDiff_inv2_entry hA_cd hdet
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ c_min • WithLp.toLp 2 ((inv2 (A x)).mulVec (φ x).ofLp)
  have hψ_cd : ContDiff ℝ 1 ψ := by
    have hφ1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      φ.contDiff.of_le (by simp)
    have hφj : ∀ j : Fin 2, ContDiff ℝ 1 (fun x ↦ (φ x).ofLp j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff.comp hφ1
    have hpi : ContDiff ℝ 1 (fun x ↦ (inv2 (A x)).mulVec (φ x).ofLp) :=
      contDiff_pi.2 fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact ((hinv_cd i 0).mul (hφj 0)).add ((hinv_cd i 1).mul (hφj 1))
    exact (contDiff_const (c := c_min)).smul
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi)
  have hψ_supp_sub : tsupport ψ ⊆ tsupport φ := by
    refine closure_mono fun x hx ↦ ?_
    intro hφ0
    exact hx (by simp [ψ, hφ0])
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
      (subset_tsupport ψ |>.trans hψ_supp_sub)
  have hAψ : ∀ x, (A x).mulVec (ψ x).ofLp = c_min • (φ x).ofLp := fun x ↦ by
    have h1 : (ψ x).ofLp = c_min • (inv2 (A x)).mulVec (φ x).ofLp := rfl
    rw [h1, Matrix.mulVec_smul, mulVec_inv2_mulVec (hdet x)]
  have hψ_norm : ∀ x, ‖ψ x‖ ≤ 1 := fun x ↦ by
    have h1 := hcoerc x (ψ x)
    have h2 : dtvIntegrand (A x) (ψ x) ≤ c_min := by
      rw [dtvIntegrand, hAψ x]
      have heq : (WithLp.toLp 2 (c_min • (φ x).ofLp) : EuclideanSpace ℝ (Fin 2)) =
          c_min • φ x := rfl
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hc_min]
      nlinarith [hφ x]
    nlinarith
  have hAψ_trans : ∀ x, (Matrix.transpose (A x)).mulVec (ψ x).ofLp = c_min • (φ x).ofLp :=
    fun x ↦ by
    rw [(hA_symm x).eq, hAψ x]
  have hψ_div : ∀ x,
      ∑ i : Fin 2, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (Matrix.transpose (A y)).mulVec (ψ y).ofLp i) x (EuclideanSpace.single i 1) =
        c_min * divergenceCLM φ x := fun x ↦ by
    rw [← weightedDiv_one_eq_divergenceCLM φ x, weightedDiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Matrix.transpose (A y)).mulVec (ψ y).ofLp i) =
        fun y ↦ c_min * ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec (φ y).ofLp i) := by
      ext y; simp [hAψ_trans y]
    rw [heq]
    have hdiff : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec (φ y).ofLp i)
        x := by
      simp only [Matrix.transpose_one, Matrix.one_mulVec]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).differentiableAt.comp x
        ((φ.contDiff.differentiable (by simp) x)))
    rw [fderiv_const_mul hdiff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  let b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := fun k ↦
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hk]; linarith⟩
  have hb_rOut : ∀ k, (b k).rOut = 1 / ((k : ℝ) + 1) := fun _ ↦ rfl
  have hb_rOut_le : ∀ k, (b k).rOut ≤ 1 := fun k ↦ by
    rw [hb_rOut, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb_tendsto : Tendsto (fun k ↦ (b k).rOut) atTop (𝓝 0) := by
    simp_rw [hb_rOut]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let ψk : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ ((b k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hψk_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψk k) := fun k ↦
    ((b k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (b k).contDiff_normed hψ_cd.continuous.locallyIntegrable
  have hψk_cs : ∀ k, HasCompactSupport (ψk k) := fun k ↦
    HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      ((b k).hasCompactSupport_normed (μ := volume)) hψ_cs
  let K' : Set (EuclideanSpace ℝ (Fin 2)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 + tsupport ψ
  have hK'_comp : IsCompact K' := (isCompact_closedBall 0 1).add hψ_cs.isCompact
  have hK'_meas : MeasurableSet K' := hK'_comp.measurableSet
  have hψk_tsupp : ∀ k, tsupport (ψk k) ⊆ K' := fun k ↦
    ((b k).tsupport_normed_convolution_subset (μ := volume) (g := ψ)).trans
      (Set.add_subset_add_right (closedBall_subset_closedBall (hb_rOut_le k)))
  have hφ_tsupp_sub : tsupport φ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 + tsupport φ :=
    fun x hx ↦ ⟨0, mem_closedBall_self zero_le_one, x, hx, zero_add x⟩
  let φk : ℕ → 𝓓(⊤, EuclideanSpace ℝ (Fin 2)) := fun k ↦
    TestFunction.mk (ψk k) (hψk_cd k) (hψk_cs k) (fun _ _ ↦ trivial)
  have hbk_cont : ∀ k, Continuous ((b k).normed volume) := fun k ↦
    ((b k).contDiff_normed (n := 0)).continuous
  have hφk_norm : ∀ k x, ‖φk k x‖ ≤ 1 := by
    intro k x
    change ‖(((b k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x‖ ≤ 1
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    have hcont_smul : Continuous (fun y ↦ (b k).normed volume y • ψ (x - y)) :=
      (hbk_cont k).smul (hψ_cd.continuous.comp (continuous_const.sub continuous_id))
    have hint : Integrable (fun y ↦ (b k).normed volume y • ψ (x - y)) volume :=
      hcont_smul.integrable_of_hasCompactSupport
        ((b k).hasCompactSupport_normed (μ := volume)).smul_right
    calc
      ‖∫ y, (b k).normed volume y • ψ (x - y)‖
          ≤ ∫ y, ‖(b k).normed volume y • ψ (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (b k).normed volume y := by
            refine integral_mono hint.norm
              ((hbk_cont k).integrable_of_hasCompactSupport
                ((b k).hasCompactSupport_normed (μ := volume))) fun y ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((b k).nonneg_normed (μ := volume) y)]
            nlinarith [(b k).nonneg_normed (μ := volume) y, hψ_norm (x - y)]
      _ = 1 := (b k).integral_normed
  have hunif_ψ : TendstoUniformly ψk ψ atTop :=
    tendstoUniformly_bump_convolution hψ_cd.continuous hψ_cs hb_tendsto
  have hunif_fd : ∀ i : Fin 2,
      TendstoUniformly (fun k x ↦ fderiv ℝ (ψk k) x (EuclideanSpace.single i 1))
        (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single i 1)) atTop := by
    intro i
    have hcont_fd : Continuous (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) :=
      (hψ_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcs_fd : HasCompactSupport (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun y hy ↦ ?_
      by_contra hy'
      have hev : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy'
      exact hy (by dsimp only; rw [hev.fderiv_eq]; simp)
    have hconv_eq : (fun k x ↦ fderiv ℝ (ψk k) x (EuclideanSpace.single i 1)) =
        fun k ↦ ((b k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) := by
      funext k x
      exact hψ_cs.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
        ((hbk_cont k).locallyIntegrable) hψ_cd x (EuclideanSpace.single i 1)
    rw [hconv_eq]
    exact tendstoUniformly_bump_convolution hcont_fd hcs_fd hb_tendsto
  have hunif_div : TendstoUniformlyOn (fun k ↦ weightedDiv A (φk k))
      (fun x ↦ c_min * divergenceCLM φ x) atTop K' := by
    have h1 : (fun k ↦ weightedDiv A (φk k)) = fun k x ↦
        ∑ i : Fin 2, ∑ j : Fin 2,
          (fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (ψk k x).ofLp j +
            A x j i * (fderiv ℝ (ψk k) x (EuclideanSpace.single i 1)).ofLp j) := by
      ext k x
      exact weightedDiv_sum_prod_rule hA_cd ((hψk_cd k).of_le (by simp)) x
    have h2 : (fun x ↦ c_min * divergenceCLM φ x) = fun x ↦
        ∑ i : Fin 2, ∑ j : Fin 2,
          (fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (ψ x).ofLp j +
            A x j i * (fderiv ℝ ψ x (EuclideanSpace.single i 1)).ofLp j) := by
      ext x
      rw [← hψ_div x]
      exact weightedDiv_sum_prod_rule hA_cd hψ_cd x
    rw [h1, h2]
    have hterm : ∀ i j : Fin 2, TendstoUniformlyOn
        (fun k x ↦ fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (ψk k x).ofLp j +
          A x j i * (fderiv ℝ (ψk k) x (EuclideanSpace.single i 1)).ofLp j)
        (fun x ↦ fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (ψ x).ofLp j +
          A x j i * (fderiv ℝ ψ x (EuclideanSpace.single i 1)).ofLp j) atTop K' := by
      intro i j
      have hproj_unif : TendstoUniformlyOn (fun k x ↦ (ψk k x).ofLp j) (fun x ↦ (ψ x).ofLp j)
          atTop K' :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).uniformContinuous.comp_tendstoUniformly
          hunif_ψ).tendstoUniformlyOn
      have hfd_proj_unif : TendstoUniformlyOn
          (fun k x ↦ (fderiv ℝ (ψk k) x (EuclideanSpace.single i 1)).ofLp j)
          (fun x ↦ (fderiv ℝ ψ x (EuclideanSpace.single i 1)).ofLp j) atTop K' :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).uniformContinuous.comp_tendstoUniformly
          (hunif_fd i)).tendstoUniformlyOn
      have hAfd_cont :
          Continuous (fun x ↦ fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1)) :=
        ((hA_cd j i).continuous_fderiv (by norm_num)).clm_apply continuous_const
      exact (tendstoUniformlyOn_mul_left_of_continuous hK'_comp hAfd_cont hproj_unif).add
        (tendstoUniformlyOn_mul_left_of_continuous hK'_comp (hA_cd j i).continuous hfd_proj_unif)
    simp_rw [Fin.sum_univ_two]
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  have hdiv_cont : ∀ k, Continuous (weightedDiv A (φk k)) := by
    intro k
    have hψk_c1 : ContDiff ℝ 1 (ψk k) := (hψk_cd k).of_le (by simp)
    have heq : weightedDiv A (φk k) = fun x ↦
        ∑ i : Fin 2, ∑ j : Fin 2,
          (fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (ψk k x).ofLp j +
            A x j i * (fderiv ℝ (ψk k) x (EuclideanSpace.single i 1)).ofLp j) := by
      ext x; exact weightedDiv_sum_prod_rule hA_cd hψk_c1 x
    rw [heq]
    have hterm : ∀ i j : Fin 2, Continuous (fun x ↦
        fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (ψk k x).ofLp j +
          A x j i * (fderiv ℝ (ψk k) x (EuclideanSpace.single i 1)).ofLp j) := by
      intro i j
      have h1 := ((hA_cd j i).continuous_fderiv (by norm_num)).clm_apply
        (continuous_const (y := EuclideanSpace.single i 1))
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous.comp hψk_c1.continuous
      have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous.comp
        ((hψk_c1.continuous_fderiv (by norm_num)).clm_apply
          (continuous_const (y := EuclideanSpace.single i 1)))
      exact (h1.mul h2).add ((hA_cd j i).continuous.mul h3)
    simp_rw [Fin.sum_univ_two]
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  have hlim_int : Tendsto (fun k ↦ ∫ x, weightedDiv A (φk k) x * v x) atTop
      (𝓝 (∫ x, (c_min * divergenceCLM φ x) * v x)) := by
    have hvK' : IntegrableOn v K' volume := hv.integrableOn_isCompact hK'_comp
    have hdivφ_cont : Continuous (fun x ↦ c_min * divergenceCLM φ x) := by
      have heq : (fun x ↦ c_min * divergenceCLM φ x) = fun x ↦
          ∑ i : Fin 2, ∑ j : Fin 2,
            (fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (ψ x).ofLp j +
              A x j i * (fderiv ℝ ψ x (EuclideanSpace.single i 1)).ofLp j) := by
        ext x; rw [← hψ_div x]; exact weightedDiv_sum_prod_rule hA_cd hψ_cd x
      rw [heq]
      have hterm : ∀ i j : Fin 2, Continuous (fun x ↦
          fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (ψ x).ofLp j +
            A x j i * (fderiv ℝ ψ x (EuclideanSpace.single i 1)).ofLp j) := by
        intro i j
        have h1 := ((hA_cd j i).continuous_fderiv (by norm_num)).clm_apply
          (continuous_const (y := EuclideanSpace.single i 1))
        have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous.comp hψ_cd.continuous
        have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous.comp
          ((hψ_cd.continuous_fderiv (by norm_num)).clm_apply
            (continuous_const (y := EuclideanSpace.single i 1)))
        exact (h1.mul h2).add ((hA_cd j i).continuous.mul h3)
      simp_rw [Fin.sum_univ_two]
      exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
    have hsupp_k : ∀ k, Function.support (fun x ↦ weightedDiv A (φk k) x * v x) ⊆ K' := by
      intro k x hx
      by_contra hxK'
      have hx_not : x ∉ tsupport (φk k) := fun hm ↦ hxK' (hψk_tsupp k hm)
      exact hx (by simp [weightedDiv_eq_zero_of_notMem_tsupport A (φk k) hx_not])
    have hsupp_lim : Function.support (fun x ↦ (c_min * divergenceCLM φ x) * v x) ⊆ K' := by
      intro x hx
      by_contra hxK'
      have hx_not : x ∉ tsupport ψ := fun hm ↦
        hxK' ⟨0, mem_closedBall_self zero_le_one, x, hm, zero_add x⟩
      have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx_not
      have heq0 : c_min * divergenceCLM φ x = 0 := by
        rw [← hψ_div x]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hloc : (fun y ↦ (Matrix.transpose (A y)).mulVec (ψ y).ofLp i) =ᶠ[𝓝 x]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [hev] with y hy; simp [hy]
        rw [hloc.fderiv_eq]; simp
      exact hx (by dsimp only; rw [heq0, zero_mul])
    have hint_k : ∀ k, IntegrableOn (fun x ↦ weightedDiv A (φk k) x * v x) K' volume := fun k ↦
      hvK'.continuousOn_mul (hdiv_cont k).continuousOn hK'_comp
    have hint_lim : IntegrableOn (fun x ↦ (c_min * divergenceCLM φ x) * v x) K' volume :=
      hvK'.continuousOn_mul hdivφ_cont.continuousOn hK'_comp
    rw [Metric.tendsto_nhds]
    intro ε hε
    set I : ℝ := (∫ x in K', |v x|) + 1
    have hI_int_nonneg : 0 ≤ ∫ x in K', |v x| :=
      setIntegral_nonneg hK'_meas fun _ _ ↦ abs_nonneg _
    have hI_pos : 0 < I := by linarith
    have hunif_ε := Metric.tendstoUniformlyOn_iff.1 hunif_div (ε / I) (div_pos hε hI_pos)
    filter_upwards [hunif_ε] with k hk
    rw [Real.dist_eq]
    have h1 : ∫ x, weightedDiv A (φk k) x * v x = ∫ x in K', weightedDiv A (φk k) x * v x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        Function.notMem_support.1 fun hm ↦ hx (hsupp_k k hm)).symm
    have h2 : ∫ x, (c_min * divergenceCLM φ x) * v x =
        ∫ x in K', (c_min * divergenceCLM φ x) * v x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        Function.notMem_support.1 fun hm ↦ hx (hsupp_lim hm)).symm
    rw [h1, h2, ← integral_sub (hint_k k) hint_lim]
    have hsub_eq :
        (fun x ↦ weightedDiv A (φk k) x * v x - (c_min * divergenceCLM φ x) * v x) =
        fun x ↦ (weightedDiv A (φk k) x - c_min * divergenceCLM φ x) * v x := by
      ext x; ring
    rw [hsub_eq]
    have hdiff_int :
        IntegrableOn (fun x ↦ (weightedDiv A (φk k) x - c_min * divergenceCLM φ x) * v x)
          K' volume := by
      have heq_sub :
          (fun x ↦ (weightedDiv A (φk k) x - c_min * divergenceCLM φ x) * v x) =
          (fun x ↦ weightedDiv A (φk k) x * v x) - (fun x ↦ (c_min * divergenceCLM φ x) * v x) := by
        ext x; simp [sub_mul]
      rw [heq_sub]
      exact (hint_k k).sub hint_lim
    have hbound :
        |∫ x in K', (weightedDiv A (φk k) x - c_min * divergenceCLM φ x) * v x| ≤
        ∫ x in K', (ε / I) * |v x| := by
      calc
        |∫ x in K', (weightedDiv A (φk k) x - c_min * divergenceCLM φ x) * v x|
            = ‖∫ x in K', (weightedDiv A (φk k) x - c_min * divergenceCLM φ x) * v x‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in K', ‖(weightedDiv A (φk k) x - c_min * divergenceCLM φ x) * v x‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ x in K', (ε / I) * |v x| := by
              refine setIntegral_mono_on hdiff_int.norm
                (hvK'.abs.const_mul (ε / I)) hK'_meas fun x hx ↦ ?_
              rw [Real.norm_eq_abs, abs_mul]
              have hdist : |weightedDiv A (φk k) x - c_min * divergenceCLM φ x| < ε / I := by
                have h := hk x hx
                rwa [Real.dist_eq, abs_sub_comm] at h
              exact mul_le_mul_of_nonneg_right hdist.le (abs_nonneg _)
    have hlt : ∫ x in K', (ε / I) * |v x| < ε := by
      rw [integral_const_mul]
      calc
        (ε / I) * (∫ x in K', |v x|) < (ε / I) * I :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε hI_pos)
        _ = ε := div_mul_cancel₀ ε hI_pos.ne'
    exact lt_of_le_of_lt hbound hlt
  have hlim_eq : ∫ x, (c_min * divergenceCLM φ x) * v x = c_min * ∫ x, divergenceCLM φ x * v x := by
    simp_rw [mul_assoc, integral_const_mul]
  rw [hlim_eq] at hlim_int
  have hle : ENNReal.ofReal (c_min * ∫ x, divergenceCLM φ x * v x) ≤ dtvOn volume ⊤ A v :=
    le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hlim_int)
      (Eventually.of_forall fun k ↦ ofReal_integral_le_dtvOn (φk k) (hφk_norm k))
  rwa [ENNReal.ofReal_mul hc_min.le] at hle

end DirectionalTV

/-! ### 4. Mollification Compactness Lemma (Appendix B, Lemma B.1) -/

section MollificationCompactness

/-- **Appendix B, Lemma B.1 (`w_n ⋆ φ → w ⋆ φ` uniformly on compact sets)**:
if `K ⊂ ℝ²` is compact, `φ : ℝ² → ℝ` is continuous with compact support and `Lφ`-Lipschitz, and
`w_n` have uniformly bounded `L¹`-norm on `K - tsupport φ` and converge pointwise on `K` to
`w₀ ⋆ φ`, then `w_n ⋆ φ → w₀ ⋆ φ` uniformly on `K`. -/
theorem tendstoUniformlyOn_convolution_of_tendsto_apply
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_cont : Continuous φ)
    (hφ_cs : HasCompactSupport φ) {Lφ : ℝ≥0} (hφ_lip : LipschitzWith Lφ φ)
    {w : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {w₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_loc : ∀ n, LocallyIntegrable (w n) volume)
    {W : ℝ} (hW_nonneg : 0 ≤ W)
    (hW : ∀ n, ∫ z in K - tsupport φ, |w n z| ≤ W)
    (hpt : ∀ x ∈ K,
      Tendsto (fun n ↦ (w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
        atTop (𝓝 ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x))) :
    TendstoUniformlyOn
      (fun n ↦ (w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ))
      (w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) atTop K := by
  set S := K - tsupport φ
  have hS_eq : S = (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 - p.2) ''
      (K ×ˢ tsupport φ) := by
    ext z
    simp [S, Set.mem_sub]
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact (hK.prod (HasCompactSupport.isCompact hφ_cs)).image (continuous_fst.sub continuous_snd)
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have hint_prod : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      Integrable (fun z ↦ w n z * φ (x - z)) volume := by
    intro n x
    have hcs : HasCompactSupport (fun z ↦ φ (x - z)) :=
      hφ_cs.comp_homeomorph (Homeomorph.subLeft x)
    have hcont : Continuous (fun z ↦ φ (x - z)) := hφ_cont.comp (continuous_const.sub continuous_id)
    exact (((hw_loc n).integrableOn_isCompact hcs.isCompact).mul_continuousOn
      hcont.continuousOn hcs.isCompact).integrable_of_forall_notMem_eq_zero fun z hzt ↦ by
      simp [image_eq_zero_of_notMem_tsupport hzt]
  let C : ℝ := (Lφ : ℝ) * W + 1
  have hC_pos : 0 < C := by positivity
  have hF_lip : ∀ (n : ℕ) {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ K → y ∈ K →
      dist ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
        ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y) ≤ C * dist x y := by
    intro n x y hx hy
    simp only [Real.dist_eq, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub (hint_prod n x) (hint_prod n y)]
    have hsupp : Function.support (fun z ↦ w n z * φ (x - z) - w n z * φ (y - z)) ⊆ S := by
      intro z hz
      by_contra hzS
      have hx_not : x - z ∉ tsupport φ := fun hm ↦
        hzS ⟨x, hx, x - z, hm, sub_sub_cancel x z⟩
      have hy_not : y - z ∉ tsupport φ := fun hm ↦
        hzS ⟨y, hy, y - z, hm, sub_sub_cancel y z⟩
      exact hz (by simp [image_eq_zero_of_notMem_tsupport hx_not,
        image_eq_zero_of_notMem_tsupport hy_not])
    have hint_eq : ∫ z, (w n z * φ (x - z) - w n z * φ (y - z)) =
        ∫ z in S, (w n z * φ (x - z) - w n z * φ (y - z)) := by
      rw [← integral_indicator hS_meas, Set.indicator_eq_self.2 hsupp]
    rw [hint_eq]
    calc
      |∫ z in S, (w n z * φ (x - z) - w n z * φ (y - z))|
          ≤ ∫ z in S, ‖w n z * φ (x - z) - w n z * φ (y - z)‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z in S, ((Lφ : ℝ) * dist x y) * |w n z| := by
            refine setIntegral_mono_on
              ((hint_prod n x).sub (hint_prod n y)).integrableOn.norm
              (((hw_loc n).integrableOn_isCompact hS_comp).abs.const_mul _) hS_meas fun z _ ↦ ?_
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hlip := hφ_lip.dist_le_mul (x - z) (y - z)
            simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hlip
      _ = ((Lφ : ℝ) * dist x y) * ∫ z in S, |w n z| := integral_const_mul _ _
      _ ≤ ((Lφ : ℝ) * dist x y) * W :=
            mul_le_mul_of_nonneg_left (hW n) (by positivity)
      _ ≤ C * dist x y := by
            have : (Lφ : ℝ) * W ≤ C := by dsimp [C]; linarith
            calc
              ((Lφ : ℝ) * dist x y) * W = ((Lφ : ℝ) * W) * dist x y := by ring
              _ ≤ C * dist x y := mul_le_mul_of_nonneg_right this dist_nonneg
  have hF0_lip : ∀ x ∈ K, ∀ y ∈ K,
      dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
        ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y) ≤ C * dist x y := by
    intro x hx y hy
    have hdist_tendsto :
        Tendsto (fun n ↦ dist ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
          ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y))
          atTop (𝓝 (dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
            ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y))) :=
      (hpt x hx).dist (hpt y hy)
    exact le_of_tendsto_of_tendsto hdist_tendsto tendsto_const_nhds
      (Eventually.of_forall fun n ↦ hF_lip n hx hy)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, hsub⟩ := hK.elim_finite_subcover
    (fun x : K ↦ Metric.ball x.1 (ε / (3 * C)))
    (fun _ ↦ Metric.isOpen_ball)
    fun x hxK ↦ Set.mem_iUnion.2 ⟨⟨x, hxK⟩, Metric.mem_ball_self (by positivity)⟩
  have hev_fin : ∀ᶠ n in atTop, ∀ x ∈ t,
      dist ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1)
        ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1) < ε / 3 :=
    t.eventually_all.2 fun x _ ↦
      Metric.tendsto_nhds.1 (hpt x.1 x.2) (ε / 3) (by positivity)
  filter_upwards [hev_fin] with n hn y hyK
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hsub hyK)
  have hyx' : dist y x.1 < ε / (3 * C) := by simpa [dist_comm] using hyx
  have hd1 : dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
      ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1) < ε / 3 := by
    calc
      dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
          ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1)
          ≤ C * dist y x.1 := hF0_lip y hyK x.1 x.2
      _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hyx' hC_pos
      _ = ε / 3 := by field_simp [hC_pos.ne']
  have hd2 : dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1)
      ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1) < ε / 3 := by
    simpa only [dist_comm] using hn x hxt
  have hd3 : dist ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1)
      ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y) < ε / 3 := by
    calc
      dist ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1)
          ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
          ≤ C * dist x.1 y := hF_lip n x.2 hyK
      _ = C * dist y x.1 := by rw [dist_comm]
      _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hyx' hC_pos
      _ = ε / 3 := by field_simp [hC_pos.ne']
  calc
    dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
        ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
        ≤ dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
            ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1) +
          dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1)
            ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y) := dist_triangle _ _ _
    _ ≤ dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)
          ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1) +
        (dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1)
          ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1) +
         dist ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x.1)
          ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y)) :=
        add_le_add_right (dist_triangle _ _ _) _
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hd1 (add_lt_add hd2 hd3)
    _ = ε := by ring

end MollificationCompactness

/-! ### 5. Joint Energy Functional & Theorem 3.1 (Section 3, eq. (3.1)) -/

section JointEnergy

/-- Parameters of the joint sinogram inpainting and tomography energy functional
(Section 3, eq. (3.1) of `arXiv:1804.09991v2`). -/
structure JointModelParams where
  /-- Bounded open reconstruction domain `Ω ⊂ ℝ²`. -/
  Ω : Opens (EuclideanSpace ℝ (Fin 2))
  hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Bounded open visible sinogram domain `Ω' ⊆ [0, π) × ℝ`. -/
  Ω' : Opens (EuclideanSpace ℝ (Fin 2))
  hΩ'_sub : (Ω' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ sinoStrip
  /-- Spatially varying sinogram-consistency weight `α₁(y) ≥ 0` (e.g. `c 1_{Ω'^c}`). -/
  α₁ : EuclideanSpace ℝ (Fin 2) → ℝ
  hα₁_nonneg : ∀ y, 0 ≤ α₁ y
  hα₁_meas : Measurable α₁
  hα₁_bdd : ∃ C : ℝ, ∀ y, α₁ y ≤ C
  /-- Visible-domain X-ray data weight `α₂ > 0`. -/
  α₂ : ℝ
  hα₂ : 0 < α₂
  /-- Visible-domain sinogram data weight `α₃ > 0`. -/
  α₃ : ℝ
  hα₃ : 0 < α₃
  /-- Image total-variation weight `β₁ > 0`. -/
  β₁ : ℝ
  hβ₁ : 0 < β₁
  /-- Sinogram directional-TV weight `β₂ > 0`. -/
  β₂ : ℝ
  hβ₂ : 0 < β₂
  /-- Observed limited-angle sinogram data `b` (extended by `0` outside `Ω'`). -/
  b : EuclideanSpace ℝ (Fin 2) → ℝ

/-- **Joint energy functional `E(u, v)`** (Section 3, eq. (3.1) of `arXiv:1804.09991v2`):
`E(u, v) = (1/2) ‖ℛ u - v‖_{α₁}² + (α₂/2) ‖S ℛ u - b‖₂² + (α₃/2) ‖S v - b‖₂²`
`          + β₁ TV(u) + β₂ DTV_A(v)` with nonnegativity indicator (`0` if `u ≥ 0` a.e. on `Ω`). -/
noncomputable def jointEnergy (P : JointModelParams)
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (1 / 2) *
      ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u) (y 0) (y 1) -
          v y‖ₑ ^ 2 ∂volume +
    ENNReal.ofReal (P.α₂ / 2) *
      ∫⁻ y in P.Ω',
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u) (y 0) (y 1) -
          P.b y‖ₑ ^ 2 ∂volume +
    ENNReal.ofReal (P.α₃ / 2) *
      ∫⁻ y in P.Ω', ‖v y - P.b y‖ₑ ^ 2 ∂volume +
    ENNReal.ofReal P.β₁ * TauCeti.totalVariationOn volume P.Ω u +
    ENNReal.ofReal P.β₂ * dtvOn volume ⊤ A v +
    if ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u x then 0 else ⊤

/-- Termwise lower bound on `jointEnergy` by the nonnegativity indicator on `Ω`. -/
lemma jointEnergy_nonneg_indicator_le (P : JointModelParams)
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hneg : ¬ ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u x) :
    (⊤ : ℝ≥0∞) ≤ jointEnergy P A u v := by
  classical
  unfold jointEnergy
  rw [ite_eq_right hneg]
  exact le_add_self

/-- Termwise lower bound on `jointEnergy` by the weighted image total variation `β₁ TV_Ω(u)`. -/
lemma jointEnergy_tv_le (P : JointModelParams)
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ENNReal.ofReal P.β₁ * TauCeti.totalVariationOn volume P.Ω u ≤ jointEnergy P A u v := by
  unfold jointEnergy
  exact le_add_of_le_left (le_add_of_le_left le_add_self)

/-- Termwise lower bound on `jointEnergy` by the weighted directional TV `β₂ DTV_A(v)`. -/
lemma jointEnergy_dtv_le (P : JointModelParams)
    (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ENNReal.ofReal P.β₂ * dtvOn volume ⊤ A v ≤ jointEnergy P A u v := by
  unfold jointEnergy
  exact le_add_of_le_left le_add_self

/-- **Weak sequential compactness of norm-bounded sequences in a separable Hilbert space `H`**
(used in Theorem 3.1 for bounded sublevel sets in `L² × L²`). -/
theorem hilbert_bounded_has_weak_subseq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {z : ℕ → H} {R : ℝ} (hz : ∀ n, ‖z n‖ ≤ R) :
    ∃ (z₀ : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ w : H, Tendsto (fun k ↦ inner ℝ w (z (φ k))) atTop (𝓝 (inner ℝ w z₀)) := by
  let toW : H → WeakDual ℝ H := fun x ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)
  have hmem :
      ∀ n : ℕ, toW (z n) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    simpa [toW, LinearIsometryEquiv.norm_map] using hz n
  obtain ⟨ℓ, _, φ, hφ, hlim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) R hmem
  let z₀ : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ℓ)
  refine ⟨z₀, φ, hφ, fun w ↦ ?_⟩
  have hev := ((WeakDual.eval_continuous w).tendsto ℓ).comp hlim
  have hact : ℓ w = inner ℝ w z₀ := by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)
      (x := w) (y := WeakDual.toStrongDual ℓ)).symm
  have hact_n : ∀ k, (toW (z (φ k))) w = inner ℝ w (z (φ k)) := fun k ↦ real_inner_comm _ _
  simpa only [Function.comp_def, hact, hact_n] using hev

/-- **Weak lower semicontinuity of Hilbert squared norm** (`w_n ⇀ w ⇒ ‖w‖² ≤ liminf ‖w_n‖²`). -/
theorem hilbert_norm_sq_le_liminf_of_weak {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {w : ℕ → H} {w₀ : H}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖w n‖ ^ 2))
    (hweak : ∀ y : H, Tendsto (fun n ↦ inner ℝ y (w n)) atTop (𝓝 (inner ℝ y w₀))) :
    ‖w₀‖ ^ 2 ≤ liminf (fun n ↦ ‖w n‖ ^ 2) atTop := by
  have hlim : Tendsto (fun n ↦ 2 * inner ℝ w₀ (w n) - ‖w₀‖ ^ 2) atTop (𝓝 (‖w₀‖ ^ 2)) := by
    have h : Tendsto (fun n ↦ 2 * inner ℝ w₀ (w n) - ‖w₀‖ ^ 2) atTop
        (𝓝 (2 * inner ℝ w₀ w₀ - ‖w₀‖ ^ 2)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (hweak w₀)).sub tendsto_const_nhds
    have hid : 2 * inner ℝ w₀ w₀ - ‖w₀‖ ^ 2 = ‖w₀‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rwa [hid] at h
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_) hlim.isBoundedUnder_ge
    hbdd.isCoboundedUnder_ge
  have hnonneg : 0 ≤ ‖w n - w₀‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm] at hnonneg
  linarith

private lemma ennreal_const_mul_le_liminf {c : ℝ≥0∞} (hc : c ≠ ⊤) (u : ℕ → ℝ≥0∞) :
    c * liminf u atTop ≤ liminf (fun n ↦ c * u n) atTop := by
  by_cases hc0 : c = 0
  · simp [hc0]
  · rw [mul_comm c (liminf u atTop), le_liminf_iff]
    intro b hb
    have hb' : b / c < liminf u atTop := (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc)).2 hb
    filter_upwards [eventually_lt_of_lt_liminf hb'] with n hn
    have hmul := ENNReal.mul_lt_mul_right hc0 hc hn
    rwa [ENNReal.mul_div_cancel hc0 hc] at hmul

private lemma ennreal_liminf_add_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n ↦ u n + v n) atTop := by
  rw [le_liminf_iff]
  intro c hc
  by_cases hvT : liminf v atTop = ⊤
  · have hcT : c < liminf v atTop := hvT ▸ lt_of_lt_of_le hc le_top
    exact (eventually_lt_of_lt_liminf hcT).mono fun _ hn ↦ lt_of_lt_of_le hn le_add_self
  · by_cases hcv : c < liminf v atTop
    · exact (eventually_lt_of_lt_liminf hcv).mono fun _ hn ↦ lt_of_lt_of_le hn le_add_self
    · have hvc : liminf v atTop ≤ c := not_lt.1 hcv
      have hsub : c - liminf v atTop < liminf u atTop :=
        (ENNReal.sub_lt_iff_lt_right hvT hvc).2 hc
      obtain ⟨a', ha'1, ha'2⟩ := exists_between hsub
      by_cases hca : c < a'
      · exact (eventually_lt_of_lt_liminf ha'2).mono fun _ hn ↦
          lt_of_lt_of_le (hca.trans hn) le_self_add
      · have hac : a' ≤ c := not_lt.1 hca
        have ha'_ne : a' ≠ ⊤ := ne_top_of_lt ha'2
        have hcb : c - a' < liminf v atTop :=
          (ENNReal.sub_lt_iff_lt_right ha'_ne hac).2
            (by rw [add_comm]; exact (ENNReal.sub_lt_iff_lt_right hvT hvc).1 ha'1)
        obtain ⟨b', hb'1, hb'2⟩ := exists_between hcb
        filter_upwards [eventually_lt_of_lt_liminf ha'2,
          eventually_lt_of_lt_liminf hb'2] with n hna hnb
        have hc_lt : c < a' + b' := by
          rw [add_comm]
          exact (ENNReal.sub_lt_iff_lt_right ha'_ne hac).1 hb'1
        exact hc_lt.trans (ENNReal.add_lt_add hna hnb)

/-- Termwise `ENNReal` lower-semicontinuity assembly helper for `jointEnergy`: combines termwise
`liminf` inequalities for the three data-fidelity terms, `TV(u)`, `DTV(A, v)`, and the
nonnegativity constraint `u ≥ 0` into
`jointEnergy P A₀ u₀ v₀ ≤ liminf (jointEnergy P (A n) (u n) (v n))`.
See `CoupledJointModel.coupledJointEnergy_le_liminf_of_weak` and
`CoupledJointModel.theorem_3_1_coupledJointEnergy` for Theorem 3.1. -/
theorem jointEnergy_le_liminf (P : JointModelParams)
    {A : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {v₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_nonneg : (∃ᶠ n in atTop, ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u n x) →
      ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u₀ x)
    (htv_u : TauCeti.totalVariationOn volume P.Ω u₀ ≤
      liminf (fun n ↦ TauCeti.totalVariationOn volume P.Ω (u n)) atTop)
    (hdtv_v : dtvOn volume ⊤ A₀ v₀ ≤ liminf (fun n ↦ dtvOn volume ⊤ (A n) (v n)) atTop)
    (hq₁ : ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u₀) (y 0) (y 1) -
          v₀ y‖ₑ ^ 2 ∂volume ≤
      liminf (fun n ↦ ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u n)) (y 0) (y 1) -
          v n y‖ₑ ^ 2 ∂volume) atTop)
    (hq₂ : ∫⁻ y in P.Ω',
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u₀) (y 0) (y 1) -
          P.b y‖ₑ ^ 2 ∂volume ≤
      liminf (fun n ↦ ∫⁻ y in P.Ω',
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u n)) (y 0) (y 1) -
          P.b y‖ₑ ^ 2 ∂volume) atTop)
    (hq₃ : ∫⁻ y in P.Ω', ‖v₀ y - P.b y‖ₑ ^ 2 ∂volume ≤
      liminf (fun n ↦ ∫⁻ y in P.Ω', ‖v n y - P.b y‖ₑ ^ 2 ∂volume) atTop) :
    jointEnergy P A₀ u₀ v₀ ≤ liminf (fun n ↦ jointEnergy P (A n) (u n) (v n)) atTop := by
  classical
  let t₁ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / 2) *
    ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
      ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u n)) (y 0) (y 1) -
        v n y‖ₑ ^ 2 ∂volume
  let t₂ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (P.α₂ / 2) *
    ∫⁻ y in P.Ω',
      ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u n)) (y 0) (y 1) -
        P.b y‖ₑ ^ 2 ∂volume
  let t₃ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (P.α₃ / 2) *
    ∫⁻ y in P.Ω', ‖v n y - P.b y‖ₑ ^ 2 ∂volume
  let t₄ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal P.β₁ * TauCeti.totalVariationOn volume P.Ω (u n)
  let t₅ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal P.β₂ * dtvOn volume ⊤ (A n) (v n)
  let t₆ : ℕ → ℝ≥0∞ := fun n ↦ if ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u n x then 0 else ⊤
  have hs₁ : ENNReal.ofReal (1 / 2) *
      ∫⁻ y in sinoStrip, ENNReal.ofReal (P.α₁ y) *
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u₀) (y 0) (y 1) -
          v₀ y‖ₑ ^ 2 ∂volume ≤ liminf t₁ atTop :=
    (mul_le_mul_right hq₁ _).trans (ennreal_const_mul_le_liminf ENNReal.ofReal_ne_top _)
  have hs₂ : ENNReal.ofReal (P.α₂ / 2) *
      ∫⁻ y in P.Ω',
        ‖xrayTransform2D ((P.Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator u₀) (y 0) (y 1) -
          P.b y‖ₑ ^ 2 ∂volume ≤ liminf t₂ atTop :=
    (mul_le_mul_right hq₂ _).trans (ennreal_const_mul_le_liminf ENNReal.ofReal_ne_top _)
  have hs₃ : ENNReal.ofReal (P.α₃ / 2) *
      ∫⁻ y in P.Ω', ‖v₀ y - P.b y‖ₑ ^ 2 ∂volume ≤
      liminf t₃ atTop :=
    (mul_le_mul_right hq₃ _).trans (ennreal_const_mul_le_liminf ENNReal.ofReal_ne_top _)
  have hs₄ : ENNReal.ofReal P.β₁ * TauCeti.totalVariationOn volume P.Ω u₀ ≤
      liminf t₄ atTop :=
    (mul_le_mul_right htv_u _).trans (ennreal_const_mul_le_liminf ENNReal.ofReal_ne_top _)
  have hs₅ : ENNReal.ofReal P.β₂ * dtvOn volume ⊤ A₀ v₀ ≤
      liminf t₅ atTop :=
    (mul_le_mul_right hdtv_v _).trans (ennreal_const_mul_le_liminf ENNReal.ofReal_ne_top _)
  have hs₆ : (if ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u₀ x then (0 : ℝ≥0∞) else ⊤) ≤
      liminf t₆ atTop := by
    by_cases h0 : ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u₀ x
    · simp [h0]
    · have hev : ∀ᶠ n in atTop, ¬ ∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ u n x :=
        Filter.not_frequently.1 fun hfreq ↦ h0 (hu_nonneg hfreq)
      have hcongr : t₆ =ᶠ[atTop] fun _ ↦ (⊤ : ℝ≥0∞) :=
        hev.mono fun _ hn ↦ ite_eq_right hn
      rw [ite_eq_right h0, liminf_congr hcongr, liminf_const]
  have h12 : liminf t₁ atTop + liminf t₂ atTop ≤ liminf (fun n ↦ t₁ n + t₂ n) atTop :=
    ennreal_liminf_add_le t₁ t₂
  have h123 : liminf t₁ atTop + liminf t₂ atTop + liminf t₃ atTop ≤
      liminf (fun n ↦ t₁ n + t₂ n + t₃ n) atTop :=
    (add_le_add_left h12 _).trans (ennreal_liminf_add_le (fun n ↦ t₁ n + t₂ n) t₃)
  have h1234 : liminf t₁ atTop + liminf t₂ atTop + liminf t₃ atTop + liminf t₄ atTop ≤
      liminf (fun n ↦ t₁ n + t₂ n + t₃ n + t₄ n) atTop :=
    (add_le_add_left h123 _).trans (ennreal_liminf_add_le (fun n ↦ t₁ n + t₂ n + t₃ n) t₄)
  have h12345 : liminf t₁ atTop + liminf t₂ atTop + liminf t₃ atTop + liminf t₄ atTop +
      liminf t₅ atTop ≤ liminf (fun n ↦ t₁ n + t₂ n + t₃ n + t₄ n + t₅ n) atTop :=
    (add_le_add_left h1234 _).trans
      (ennreal_liminf_add_le (fun n ↦ t₁ n + t₂ n + t₃ n + t₄ n) t₅)
  have h123456 : liminf t₁ atTop + liminf t₂ atTop + liminf t₃ atTop + liminf t₄ atTop +
      liminf t₅ atTop + liminf t₆ atTop ≤
      liminf (fun n ↦ t₁ n + t₂ n + t₃ n + t₄ n + t₅ n + t₆ n) atTop :=
    (add_le_add_left h12345 _).trans
      (ennreal_liminf_add_le (fun n ↦ t₁ n + t₂ n + t₃ n + t₄ n + t₅ n) t₆)
  calc
    jointEnergy P A₀ u₀ v₀
        ≤ liminf t₁ atTop + liminf t₂ atTop + liminf t₃ atTop +
            liminf t₄ atTop + liminf t₅ atTop + liminf t₆ atTop := by
          unfold jointEnergy
          gcongr
    _ ≤ liminf (fun n ↦ jointEnergy P (A n) (u n) (v n)) atTop := h123456

end JointEnergy
end

end Papers.arxiv_1804_09991
