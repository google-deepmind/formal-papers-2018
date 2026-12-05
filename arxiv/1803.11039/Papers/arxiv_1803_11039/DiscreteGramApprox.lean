module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_11039.EstimatorStability
public import Papers.arxiv_1803_11039.SamplePathRegularity

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.GarsiaRodemichRumsey
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-Frequency Discrete Rough Path Estimators and Empirical Gram Approximation

This module formalizes the discrete high-frequency rough path estimators, the exact Chen
telescoping identity for the discrete cross-integral matrix, the arbitrary-exponent outer-product
Hölder estimate, and the almost-sure high-frequency Riemann-sum approximation limit for the
empirical Gram matrix from Section 5 (plus the 1D shifted discrete estimator from the
commented-out numerical study in `fOU_ActaMS.tex:1721–2150`) of Zhongmin Qian and Xingcheng Xu,
*"Lévy Area
Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory"*
(`arXiv:1803.11039v3`), proved under standard Lean axioms:

1. **Discrete rough path estimator definitions (Eq. (5.2) and 1D shifted variant)**:
   `discreteRoughGram`, `discreteRoughCross`, `discreteRoughPathEstimator`, and the 1D shifted
   discrete estimator `discreteEstimator1DShift`, together with symmetry, positive semidefiniteness,
   matrix conjugation equivariance, and the exact relation between `discreteEstimator1DShift` and
   `discreteRoughPathEstimator` when $X_0 = 0$.
2. **Exact telescoping identity (Section 5, Eq. (5.6))**:
   `discreteRoughCross_eq_fouRoughIntegralX`, equating the discrete cross-integral sum
   $\widetilde{A}_n$ to `fouRoughIntegralX X 𝕏 0 (n * h)` (and `roughCrossIntegral X 𝕏 (n * h)`)
   for any Chen-multiplicative step-two path $(X, \mathbb{X})$.
3. **Arbitrary-$\beta > 0$ outer-product Hölder bound**:
   `exists_holder_outerProd_fouOneSided1D_of_beta`, establishing a $T$-uniform bound
   $\|X_t \otimes X_t - X_s \otimes X_s\|_{\ell^1} \le C(\omega) R_T(\omega) T^\beta
   |t - s|^\alpha$ for $T \ge 1$ and any prescribed $\beta > 0$, $\alpha \in (0, H)$.
4. **High-frequency empirical Gram approximation (Eq. (5.5))**:
   `tendsto_inv_nh_mul_fouGramMatrix_sub_discreteRoughGram`, proving
   $(n h_n)^{-1}(\mathcal{L}_{n h_n} - \widetilde{\mathcal{L}}_n) \to 0$ almost surely for
   symmetric positive-definite drift $\Gamma$ and $p \in (1, (1 + H + \beta)/(1 + \beta))$.

## Source correspondence

* `arXiv:1803.11039v3`, Section 5 (Eq. (5.2), `fOU_ActaMS.tex:1636–1653`): `discreteRoughGram`,
  `discreteRoughCross`, `discreteRoughPathEstimator`.
* `arXiv:1803.11039v3`, commented-out 1D numerical study (`fOU_ActaMS.tex:1721–2150`):
  `discreteEstimator1DShift`,
  `discreteRoughPathEstimator_fin_one_eq_discreteEstimator1DShift_sub`.
* `arXiv:1803.11039v3`, Section 5 (proof of Eq. (5.6), `fOU_ActaMS.tex:1673–1689`):
  `discreteRoughCross_eq_fouRoughIntegralX`, `discreteRoughCross_eq_roughCrossIntegral`.
* `arXiv:1803.11039v3`, Section 5 (proof of Eq. (5.5), `fOU_ActaMS.tex:1690–1715`):
  `exists_holder_outerProd_fouOneSided1D_of_beta`,
  `tendsto_inv_nh_mul_fouGramMatrix_sub_discreteRoughGram`.

-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory RoughPath Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Discrete Rough Path Estimators (Eq. (5.2) and Commented-Out 1D Shifted Variant) -/

section DiscreteDefinitions

/-- Discrete empirical Gram matrix $\widetilde{\mathcal{L}}_n(X, h) =
$\sum_{\ell=0}^n (X_{\ell h} \otimes X_{\ell h}) h$ (`arXiv:1803.11039v3`, Eq. (5.2)). -/
noncomputable def discreteRoughGram {d : ℕ} (X : ℝ → Fin d → ℝ) (n : ℕ) (h : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ ℓ ∈ Finset.range (n + 1), (X ((ℓ : ℝ) * h) i * X ((ℓ : ℝ) * h) j) * h

theorem discreteRoughGram_def {d : ℕ} (X : ℝ → Fin d → ℝ) (n : ℕ) (h : ℝ) :
    discreteRoughGram X n h = Matrix.of fun i j ↦
      ∑ ℓ ∈ Finset.range (n + 1), (X ((ℓ : ℝ) * h) i * X ((ℓ : ℝ) * h) j) * h := by rfl

@[simp, grind =]
theorem discreteRoughGram_apply {d : ℕ} (X : ℝ → Fin d → ℝ) (n : ℕ) (h : ℝ) (i j : Fin d) :
    discreteRoughGram X n h i j =
      ∑ ℓ ∈ Finset.range (n + 1), (X ((ℓ : ℝ) * h) i * X ((ℓ : ℝ) * h) j) * h := by rfl

/-- Symmetry of the discrete empirical Gram matrix `discreteRoughGram X n h`. -/
theorem isSymm_discreteRoughGram {d : ℕ} (X : ℝ → Fin d → ℝ) (n : ℕ) (h : ℝ) :
    (discreteRoughGram X n h).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, discreteRoughGram_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `discreteRoughGram X n h` whenever `0 ≤ h`. -/
theorem posSemidef_discreteRoughGram {d : ℕ} (X : ℝ → Fin d → ℝ) (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (discreteRoughGram X n h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_discreteRoughGram X n h)) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (discreteRoughGram X n h).mulVec x =
      ∑ ℓ ∈ Finset.range (n + 1), (∑ i : Fin d, x i * X ((ℓ : ℝ) * h) i) ^ 2 * h := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, discreteRoughGram_apply, sq,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := Finset.univ)]
    refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := Finset.univ)]
    exact Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ by ring
  rw [hquad]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) hh

/-- Linear transformation law $\widetilde{\mathcal{L}}_n(M X, h) =
$M \widetilde{\mathcal{L}}_n(X, h) M^{\mathsf{T}}$ for `discreteRoughGram`. -/
theorem discreteRoughGram_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ → Fin d → ℝ) (n : ℕ) (h : ℝ) :
    discreteRoughGram (fun s ↦ M.mulVec (X s)) n h = M * discreteRoughGram X n h * Mᵀ := by
  ext i j
  simp only [discreteRoughGram_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Representation of `discreteRoughGram X n h` as a sum of scaled outer products. -/
theorem discreteRoughGram_eq_sum_outerProd {d : ℕ} (X : ℝ → Fin d → ℝ) (n : ℕ) (h : ℝ) :
    discreteRoughGram X n h = ∑ ℓ ∈ Finset.range (n + 1),
      h • RoughPath.matrixOuterProd (Fin d) (X ((ℓ : ℝ) * h)) (X ((ℓ : ℝ) * h)) := by
  ext i j
  simp only [discreteRoughGram_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    matrixOuterProd_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Discrete rough cross-integral matrix $\widetilde{A}_n(X, \mathbb{X}, h) =
$\sum_{\ell=0}^{n-1} (X_{\ell h} \otimes (X_{(\ell+1)h} - X_{\ell h}) +
$\mathbb{X}_{\ell h, (\ell+1)h})$ (`arXiv:1803.11039v3`, Eq. (5.2)). -/
noncomputable def discreteRoughCross {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ ℓ ∈ Finset.range n,
    (RoughPath.matrixOuterProd (Fin d) (X ((ℓ : ℝ) * h))
      (X (((ℓ + 1 : ℕ) : ℝ) * h) - X ((ℓ : ℝ) * h)) +
      𝕏 ((ℓ : ℝ) * h, ((ℓ + 1 : ℕ) : ℝ) * h))

theorem discreteRoughCross_def {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) :
    discreteRoughCross X 𝕏 n h = ∑ ℓ ∈ Finset.range n,
      (RoughPath.matrixOuterProd (Fin d) (X ((ℓ : ℝ) * h))
        (X (((ℓ + 1 : ℕ) : ℝ) * h) - X ((ℓ : ℝ) * h)) +
        𝕏 ((ℓ : ℝ) * h, ((ℓ + 1 : ℕ) : ℝ) * h)) := by rfl

@[simp, grind =]
theorem discreteRoughCross_apply {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) (i j : Fin d) :
    discreteRoughCross X 𝕏 n h i j = ∑ ℓ ∈ Finset.range n,
      (X ((ℓ : ℝ) * h) i * (X (((ℓ : ℝ) + 1) * h) j - X ((ℓ : ℝ) * h) j) +
        𝕏 ((ℓ : ℝ) * h, ((ℓ : ℝ) + 1) * h) i j) := by
  rw [discreteRoughCross_def]
  simp only [Matrix.sum_apply, Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply,
    Nat.cast_add, Nat.cast_one]

@[simp]
theorem discreteRoughCross_zero {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    discreteRoughCross X 𝕏 0 h = 0 := by
  simp [discreteRoughCross_def]

theorem discreteRoughCross_succ {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) :
    discreteRoughCross X 𝕏 (n + 1) h = discreteRoughCross X 𝕏 n h +
      (RoughPath.matrixOuterProd (Fin d) (X ((n : ℝ) * h))
        (X (((n + 1 : ℕ) : ℝ) * h) - X ((n : ℝ) * h)) +
        𝕏 ((n : ℝ) * h, ((n + 1 : ℕ) : ℝ) * h)) := by
  simp [discreteRoughCross_def, Finset.sum_range_succ]

/-- Linear transformation law for `discreteRoughCross` under $X \mapsto M X$,
$\mathbb{X} \mapsto M \mathbb{X} M^{\mathsf{T}}$. -/
theorem discreteRoughCross_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ → Fin d → ℝ) (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) :
    discreteRoughCross (fun s ↦ M.mulVec (X s)) (fun st ↦ M * 𝕏 st * Mᵀ) n h =
      M * discreteRoughCross X 𝕏 n h * Mᵀ := by
  ext i j
  simp only [discreteRoughCross_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_add,
    add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun j_1 _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ Finset.sum_congr (M := ℝ) rfl fun _ _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun j_1 _ ↦ ?_
    rw [Finset.sum_comm]

/-- High-frequency discrete rough path estimator $\widetilde{\Gamma}_n(X, \mathbb{X}, h)$
satisfying $\widetilde{\Gamma}_n^{\mathsf{T}} = -\widetilde{\mathcal{L}}_n^{-1}
\widetilde{A}_n$ (`arXiv:1803.11039v3`, Eq. (5.2)). -/
noncomputable def discreteRoughPathEstimator {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -((discreteRoughGram X n h)⁻¹ * discreteRoughCross X 𝕏 n h)ᵀ

theorem discreteRoughPathEstimator_def {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) :
    discreteRoughPathEstimator X 𝕏 n h =
      -((discreteRoughGram X n h)⁻¹ * discreteRoughCross X 𝕏 n h)ᵀ := by rfl

@[simp, grind =]
theorem discreteRoughPathEstimator_apply {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) (i j : Fin d) :
    discreteRoughPathEstimator X 𝕏 n h i j =
      -((discreteRoughGram X n h)⁻¹ * discreteRoughCross X 𝕏 n h) j i := by rfl

/-- Transpose identity matching Eq. (5.2) of `arXiv:1803.11039v3`. -/
theorem discreteRoughPathEstimator_transpose {d : ℕ} (X : ℝ → Fin d → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (h : ℝ) :
    (discreteRoughPathEstimator X 𝕏 n h)ᵀ =
      -(discreteRoughGram X n h)⁻¹ * discreteRoughCross X 𝕏 n h := by
  simp [discreteRoughPathEstimator_def]

/-- Conjugation equivariance of `discreteRoughPathEstimator` for any invertible matrix `M`
whenever `discreteRoughGram X n h` is invertible. -/
theorem discreteRoughPathEstimator_mulVec_equivariance {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) (X : ℝ → Fin d → ℝ) (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)
    (n : ℕ) (h : ℝ) (hL : IsUnit (discreteRoughGram X n h)) :
    discreteRoughPathEstimator (fun s ↦ M.mulVec (X s)) (fun st ↦ M * 𝕏 st * Mᵀ) n h =
      M * discreteRoughPathEstimator X 𝕏 n h * M⁻¹ := by
  have hMd := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hLd := (Matrix.isUnit_iff_isUnit_det _).mp hL
  rw [discreteRoughPathEstimator_def, discreteRoughGram_mulVec, discreteRoughCross_mulVec]
  have hinv : (M * discreteRoughGram X n h * Mᵀ)⁻¹ =
      (Mᵀ)⁻¹ * (discreteRoughGram X n h)⁻¹ * M⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul _ hMd, Matrix.one_mul,
      ← Matrix.mul_assoc (discreteRoughGram X n h)⁻¹ _, Matrix.nonsing_inv_mul _ hLd,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ (by simpa using hMd)]
  rw [hinv, show ((Mᵀ)⁻¹ * (discreteRoughGram X n h)⁻¹ * M⁻¹) *
        (M * discreteRoughCross X 𝕏 n h * Mᵀ) =
      (Mᵀ)⁻¹ * ((discreteRoughGram X n h)⁻¹ * discreteRoughCross X 𝕏 n h) * Mᵀ by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul _ hMd,
      Matrix.one_mul],
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, discreteRoughPathEstimator_def]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Explicit 1D discrete rough path estimator formula. -/
theorem discreteRoughPathEstimator_fin_one (X : ℝ → Fin 1 → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) (n : ℕ) (h : ℝ) :
    discreteRoughPathEstimator X 𝕏 n h 0 0 =
      -(discreteRoughCross X 𝕏 n h 0 0 / discreteRoughGram X n h 0 0) := by
  rw [discreteRoughPathEstimator_apply, Matrix.inv_def, Matrix.det_fin_one,
    Matrix.adjugate_fin_one, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Shifted 1D discrete rough path estimator $\widetilde{\gamma}_n$ summing $\ell = 1,\dots,n-1$
in the numerator and $\ell = 1,\dots,n$ in the denominator (commented-out 1D numerical study in
`fOU_ActaMS.tex:1721–2150`). -/
noncomputable def discreteEstimator1DShift (X : ℝ → Fin 1 → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  -((∑ ℓ ∈ Finset.Ico 1 n,
      (X ((ℓ : ℝ) * h) 0 * (X (((ℓ + 1 : ℕ) : ℝ) * h) 0 - X ((ℓ : ℝ) * h) 0) +
        𝕏 ((ℓ : ℝ) * h, ((ℓ + 1 : ℕ) : ℝ) * h) 0 0)) /
    ∑ ℓ ∈ Finset.Icc 1 n, X ((ℓ : ℝ) * h) 0 ^ 2 * h)

theorem discreteEstimator1DShift_def (X : ℝ → Fin 1 → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) (n : ℕ) (h : ℝ) :
    discreteEstimator1DShift X 𝕏 n h =
      -((∑ ℓ ∈ Finset.Ico 1 n,
          (X ((ℓ : ℝ) * h) 0 * (X (((ℓ + 1 : ℕ) : ℝ) * h) 0 - X ((ℓ : ℝ) * h) 0) +
            𝕏 ((ℓ : ℝ) * h, ((ℓ + 1 : ℕ) : ℝ) * h) 0 0)) /
        ∑ ℓ ∈ Finset.Icc 1 n, X ((ℓ : ℝ) * h) 0 ^ 2 * h) := by rfl

@[simp, grind =]
theorem discreteEstimator1DShift_apply (X : ℝ → Fin 1 → ℝ)
    (𝕏 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) (n : ℕ) (h : ℝ) :
    discreteEstimator1DShift X 𝕏 n h =
      -((∑ ℓ ∈ Finset.Ico 1 n,
          (X ((ℓ : ℝ) * h) 0 * (X (((ℓ : ℝ) + 1) * h) 0 - X ((ℓ : ℝ) * h) 0) +
            𝕏 ((ℓ : ℝ) * h, ((ℓ : ℝ) + 1) * h) 0 0)) /
        ∑ ℓ ∈ Finset.Icc 1 n, X ((ℓ : ℝ) * h) 0 ^ 2 * h) := by
  simp [discreteEstimator1DShift_def]

/-- When `X 0 = 0`, the denominator of `discreteRoughPathEstimator` in 1D equals the shifted sum
over `ℓ ∈ Finset.Icc 1 n` in `discreteEstimator1DShift`. -/
theorem discreteRoughGram_fin_one_eq_sum_Icc {X : ℝ → Fin 1 → ℝ} (hX0 : X 0 = 0)
    (n : ℕ) (h : ℝ) :
    discreteRoughGram X n h 0 0 = ∑ ℓ ∈ Finset.Icc 1 n, X ((ℓ : ℝ) * h) 0 ^ 2 * h := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [discreteRoughGram_apply, hrange, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_mul, hX0, Pi.zero_apply, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `X 0 = 0` and `1 ≤ n`, the numerator `discreteRoughCross X 𝕏 n h 0 0` equals
`𝕏 (0, h) 0 0` plus the shifted numerator sum over `ℓ ∈ Finset.Ico 1 n`. -/
theorem discreteRoughCross_fin_one_eq_add_sum_Ico {X : ℝ → Fin 1 → ℝ} (hX0 : X 0 = 0)
    (𝕏 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) {n : ℕ} (hn : 1 ≤ n) (h : ℝ) :
    discreteRoughCross X 𝕏 n h 0 0 = 𝕏 (0, h) 0 0 +
      ∑ ℓ ∈ Finset.Ico 1 n,
        (X ((ℓ : ℝ) * h) 0 * (X (((ℓ + 1 : ℕ) : ℝ) * h) 0 - X ((ℓ : ℝ) * h) 0) +
          𝕏 ((ℓ : ℝ) * h, ((ℓ + 1 : ℕ) : ℝ) * h) 0 0) := by
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [discreteRoughCross_apply, hrange, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_mul, hX0, Pi.zero_apply, zero_add, one_mul,
    Nat.cast_add, Nat.cast_one]

/-- Exact relation between `discreteRoughPathEstimator` and `discreteEstimator1DShift` when
`X 0 = 0` and `1 ≤ n`: denominators coincide and numerators differ solely by `𝕏 (0, h) 0 0`. -/
theorem discreteRoughPathEstimator_fin_one_eq_discreteEstimator1DShift_sub {X : ℝ → Fin 1 → ℝ}
    (hX0 : X 0 = 0) (𝕏 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) {n : ℕ} (hn : 1 ≤ n) (h : ℝ) :
    discreteRoughPathEstimator X 𝕏 n h 0 0 =
      discreteEstimator1DShift X 𝕏 n h - 𝕏 (0, h) 0 0 / discreteRoughGram X n h 0 0 := by
  rw [discreteRoughPathEstimator_fin_one, discreteRoughCross_fin_one_eq_add_sum_Ico hX0 𝕏 hn h,
    discreteRoughGram_fin_one_eq_sum_Icc hX0 n h, discreteEstimator1DShift_def, add_div, neg_add,
    add_comm (-(𝕏 (0, h) 0 0 / _)), sub_eq_add_neg]

end DiscreteDefinitions

/-! ### 2. Exact Telescoping Identity for `discreteRoughCross` (Section 5, Eq. (5.6)) -/

section TelescopingIdentity

/-- Exact telescoping identity on a subset `S ⊆ ℝ` containing all discrete grid nodes
`0, h, ..., n * h`. -/
theorem discreteRoughCross_eq_fouRoughIntegralX_of_mem {d : ℕ} {X : ℝ → Fin d → ℝ}
    {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ}
    (hchen : RoughPath.IsChenMultiplicativeOn (RoughPath.matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (RoughPath.chordalIncrement X st, 𝕏 st)) S)
    {n : ℕ} {h : ℝ} (hgrid : ∀ ℓ ≤ n, (ℓ : ℝ) * h ∈ S) :
    discreteRoughCross X 𝕏 n h = fouRoughIntegralX X 𝕏 0 ((n : ℝ) * h) := by
  induction n with
  | zero =>
    have h0 : (0 : ℝ) ∈ S := by simpa using hgrid 0 le_rfl
    have hdiag := congrArg Prod.snd (hchen.diag_eq_zero h0)
    rw [discreteRoughCross_zero, fouRoughIntegralX_apply, Nat.cast_zero, zero_mul, sub_self]
    simp only [Prod.snd_zero] at hdiag
    ext i j; simp [hdiag]
  | succ n ih =>
    have h0 : (0 : ℝ) ∈ S := by simpa using hgrid 0 (Nat.zero_le _)
    have hnh : (n : ℝ) * h ∈ S := hgrid n (Nat.le_succ n)
    have hn1h : (((n + 1 : ℕ) : ℝ) * h) ∈ S := hgrid (n + 1) le_rfl
    have hc := congrArg Prod.snd (hchen h0 hnh hn1h)
    simp only [snd_chenMul, chordalIncrement_apply, toLinearMap₁₂_matrixOuterProdCLM] at hc
    rw [discreteRoughCross_succ, ih (fun ℓ hℓ ↦ hgrid ℓ (hℓ.trans (Nat.le_succ n))),
      fouRoughIntegralX_apply, fouRoughIntegralX_apply, hc]
    ext i j
    simp only [Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply]
    ring

/-- **Exact telescoping identity (Section 5, proof of Eq. (5.6))**: for any globally
Chen-multiplicative step-two path `(X, 𝕏)`,
`discreteRoughCross X 𝕏 n h = fouRoughIntegralX X 𝕏 0 (n * h)`. -/
theorem discreteRoughCross_eq_fouRoughIntegralX {d : ℕ} {X : ℝ → Fin d → ℝ}
    {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hchen : RoughPath.IsChenMultiplicativeOn (RoughPath.matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (RoughPath.chordalIncrement X st, 𝕏 st)) Set.univ)
    (n : ℕ) (h : ℝ) :
    discreteRoughCross X 𝕏 n h = fouRoughIntegralX X 𝕏 0 ((n : ℝ) * h) :=
  discreteRoughCross_eq_fouRoughIntegralX_of_mem hchen fun _ _ ↦ Set.mem_univ _

/-- Identification of `discreteRoughCross X 𝕏 n h` with `roughCrossIntegral X 𝕏 (n * h)` for
any globally Chen-multiplicative step-two path `(X, 𝕏)`. -/
theorem discreteRoughCross_eq_roughCrossIntegral {d : ℕ} {X : ℝ → Fin d → ℝ}
    {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hchen : RoughPath.IsChenMultiplicativeOn (RoughPath.matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (RoughPath.chordalIncrement X st, 𝕏 st)) Set.univ)
    (n : ℕ) (h : ℝ) :
    discreteRoughCross X 𝕏 n h = roughCrossIntegral X 𝕏 ((n : ℝ) * h) :=
  (discreteRoughCross_eq_fouRoughIntegralX hchen n h).trans
    (roughCrossIntegral_eq_fouRoughIntegralX X 𝕏 ((n : ℝ) * h)).symm

/-- Exact telescoping identity specialized to the Itô rough path enhancement of `fouProcess`. -/
theorem discreteRoughCross_fouProcess_eq {d : ℕ} (H : ℝ) (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {b : ℝ → Fin d → ℝ} (hb : Continuous b)
    {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (h𝔹 : RoughPath.IsChenMultiplicativeOn (RoughPath.matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (RoughPath.chordalIncrement b st, 𝔹 st)) Set.univ)
    (n : ℕ) (h : ℝ) :
    discreteRoughCross (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ S x₀ b (fbmItoStepTwo H Γ 𝔹)) n h =
      roughCrossIntegral (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ S x₀ b (fbmItoStepTwo H Γ 𝔹)) ((n : ℝ) * h) :=
  discreteRoughCross_eq_roughCrossIntegral
    (isChenMultiplicativeOn_fouStepTwo Γ S x₀ hb
      ((isChenMultiplicativeOn_fbmItoStepTwo_iff H Γ b 𝔹 Set.univ).mpr h𝔹)) n h

end TelescopingIdentity

/-! ### 3. Arbitrary-$\beta > 0$ Outer-Product Hölder Bound -/

section OuterProductHolderBeta

private lemma tsum_ennreal_inv_add_one_sq_le_two' :
    ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) ≤ ENNReal.ofReal 2 := by
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  have hle (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
      2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [div_sub_div 1 1 h1.ne' h2.ne']; field_simp [h1.ne', h2.ne']; nlinarith
  have htel : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    have h := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) N
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at h
    convert h using 2; ring
  have hreal : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 :=
    (Finset.sum_le_sum fun k _ ↦ hle k).trans (by
      rw [← Finset.mul_sum, htel]
      exact mul_le_of_le_one_right zero_le_two (sub_le_self _ (by positivity)))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma measurable_rpow_div_rpow_ennreal' {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX_unc : Measurable (Function.uncurry X)) {p γ : ℝ} (hp : 0 ≤ p) (hγ : 0 ≤ γ) :
    Measurable (fun z : (ℝ × ℝ) × Ω ↦
      ENNReal.ofReal (|X z.1.1 z.2 - X z.1.2 z.2| ^ p / |z.1.1 - z.1.2| ^ (p * γ))) :=
  (((Real.continuous_rpow_const hp).measurable.comp (continuous_abs.measurable.comp
    ((hX_unc.comp (measurable_fst.fst.prodMk measurable_snd)).sub
      (hX_unc.comp (measurable_fst.snd.prodMk measurable_snd))))).div
    ((Real.continuous_rpow_const (mul_nonneg hp hγ)).measurable.comp
      (continuous_abs.measurable.comp (measurable_fst.fst.sub measurable_fst.snd)))).ennreal_ofReal

private lemma lintegral_double_setLIntegral_rpow_le' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_unc : Measurable (Function.uncurry X)) {H γ p C_p : ℝ} (hp : 0 < p) (hγ0 : 0 ≤ γ)
    (hγH : γ ≤ H) (hCp0 : 0 ≤ C_p) (hint : ∀ s t, Integrable (fun ω ↦ |X t ω - X s ω| ^ p) P)
    (hbd : ∀ s t, ∫ ω, |X t ω - X s ω| ^ p ∂P ≤ C_p * |t - s| ^ (p * H)) (k : ℕ) :
    ∫⁻ ω, (∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1),
      ENNReal.ofReal (|X t ω - X s ω| ^ p / |t - s| ^ (p * γ))) ∂P ≤ ENNReal.ofReal C_p := by
  let Φ : (ℝ × ℝ) × Ω → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (|X z.1.1 z.2 - X z.1.2 z.2| ^ p / |z.1.1 - z.1.2| ^ (p * γ))
  have hΦ_m : Measurable Φ := measurable_rpow_div_rpow_ennreal' hX_unc hp.le hγ0
  have hinner_m : Measurable (fun tω : ℝ × Ω ↦
      ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((tω.1, s), tω.2)) :=
    (hΦ_m.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).lintegral_prod_right'
  have hswap1 : ∫⁻ ω, (∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1),
        ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P =
      ∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ ω,
        (∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P :=
    lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)))
      (f := fun ω t ↦ ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω))
      (hinner_m.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
  have hswap2 (t : ℝ) : ∫⁻ ω, (∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P =
      ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ ω, Φ ((t, s), ω) ∂P :=
    lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)))
      (f := fun ω s ↦ Φ ((t, s), ω))
      (hΦ_m.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  have hpt {t s : ℝ} (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1))
      (hs : s ∈ Icc (k : ℝ) ((k : ℝ) + 1)) : ∫⁻ ω, Φ ((t, s), ω) ∂P ≤ ENNReal.ofReal C_p := by
    by_cases hts : t = s
    · subst hts; simp [Φ, Real.zero_rpow hp.ne']
    · have hdist_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
      have hdist_le : |t - s| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
      have hden_pos : 0 < |t - s| ^ (p * γ) := Real.rpow_pos_of_pos hdist_pos _
      have hfact : (fun ω ↦ Φ ((t, s), ω)) = fun ω ↦
          ENNReal.ofReal (|t - s| ^ (p * γ))⁻¹ * ENNReal.ofReal (|X t ω - X s ω| ^ p) :=
        funext fun ω ↦ by
          dsimp only [Φ]; rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
      have hmx : Measurable (fun ω ↦ ENNReal.ofReal (|X t ω - X s ω| ^ p)) :=
        ((Real.continuous_rpow_const hp.le).measurable.comp
          (continuous_abs.measurable.comp ((hX_meas t).sub (hX_meas s)))).ennreal_ofReal
      rw [hfact, lintegral_const_mul _ hmx,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ |X t ω - X s ω| ^ p) (hint s t)
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_le : (|t - s| ^ (p * γ))⁻¹ * |t - s| ^ (p * H) ≤ 1 := by
        rw [← Real.rpow_neg hdist_pos.le, ← Real.rpow_add hdist_pos,
          show -(p * γ) + p * H = p * (H - γ) by ring]
        exact Real.rpow_le_one hdist_pos.le hdist_le (mul_nonneg hp.le (sub_nonneg.mpr hγH))
      have hm := mul_le_mul_of_nonneg_left (hbd s t) (inv_nonneg.mpr hden_pos.le)
      nlinarith [mul_le_mul_of_nonneg_left hpow_le hCp0]
  rw [hswap1, setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ hswap2 t]
  refine (setLIntegral_mono' measurableSet_Icc fun t ht ↦
    setLIntegral_mono' measurableSet_Icc fun s hs ↦ hpt ht hs).trans_eq ?_
  simp [Real.volume_Icc]

private lemma grr_unit_interval_borel_cantelli' {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {γ p : ℝ} (hγ0 : 0 < γ) (hγH : γ < H)
    (hp2 : 2 < p) (hpγ : 2 / γ < p) :
    ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 0 ≤ A ω) ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ,
        |fouStationary1DCont hB σ hlam (k : ℝ) ω| ≤ A ω * ((k : ℝ) + 1) ^ (2 / p) ∧
        ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
          |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| ≤
            A ω * ((k : ℝ) + 1) ^ (2 / p) * |t - s| ^ (γ - 2 / p) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X := fouStationary1DCont hB σ hlam
  have hX_meas : ∀ t, Measurable (X t) := measurable_fouStationary1DCont hB σ hlam
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := continuous_fouStationary1DCont hB σ hlam
  have hX_unc : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hX_cont hX_meas
  have hp0 : 0 < p := lt_trans zero_lt_two hp2
  obtain ⟨C_p, hCp0, hint_sub, hbd_sub⟩ :=
    integral_abs_sub_rpow_fouStationary1DCont_le hH0 hH1 hB σ hlam hp0
  obtain ⟨C_p', _, hint_val, hbd_val⟩ := integral_abs_rpow_fouStationary1DCont_le hB σ hlam hp0
  let J (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1),
    ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), ENNReal.ofReal (|X t ω - X s ω| ^ p / |t - s| ^ (p * γ))
  let V (k : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (|X (k : ℝ) ω| ^ p)
  have hJ_m (k : ℕ) : Measurable (J k) :=
    ((((measurable_rpow_div_rpow_ennreal' hX_unc hp0.le hγ0.le).comp
      ((measurable_fst.fst.prodMk measurable_snd).prodMk
        measurable_fst.snd)).lintegral_prod_right').comp
      (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  have hV_m (k : ℕ) : Measurable (V k) :=
    ((Real.continuous_rpow_const hp0.le).measurable.comp
      (continuous_abs.measurable.comp (hX_meas (k : ℝ)))).ennreal_ofReal
  have hJ_int (k : ℕ) : ∫⁻ ω, J k ω ∂P ≤ ENNReal.ofReal C_p :=
    lintegral_double_setLIntegral_rpow_le' hX_meas hX_unc hp0 hγ0.le hγH.le hCp0 hint_sub hbd_sub k
  have hV_int (k : ℕ) : ∫⁻ ω, V k ω ∂P ≤ ENNReal.ofReal C_p' := by
    dsimp only [V]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_val (k : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (hbd_val (k : ℝ))
  let S (ω : Ω) : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * (J k ω + V k ω)
  have hS_m : Measurable S := Measurable.tsum fun k ↦ ((hJ_m k).add (hV_m k)).const_mul _
  have hS_int : ∫⁻ ω, S ω ∂P < ⊤ := by
    have hsum_eq : ∫⁻ ω, S ω ∂P =
        ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * (∫⁻ ω, J k ω ∂P + ∫⁻ ω, V k ω ∂P) := by
      dsimp only [S]
      rw [lintegral_tsum (f := fun (k : ℕ) ω ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) *
          (J k ω + V k ω)) fun k ↦ (((hJ_m k).add (hV_m k)).const_mul _).aemeasurable]
      exact tsum_congr fun k ↦ by
        rw [lintegral_const_mul (f := fun ω ↦ J k ω + V k ω) _ ((hJ_m k).add (hV_m k)),
          lintegral_add_left (hJ_m k)]
    have hle : ∫⁻ ω, S ω ∂P ≤ (∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2)) *
        (ENNReal.ofReal C_p + ENNReal.ofReal C_p') := by
      rw [hsum_eq, ← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun k ↦ by gcongr <;> [exact hJ_int k; exact hV_int k]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (lt_of_le_of_lt tsum_ennreal_inv_add_one_sq_le_two' ENNReal.ofReal_lt_top)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))
  let M : Ω → ℝ := fun ω ↦ (S ω).toReal
  let K_grr : ℝ := (8 * γ / (γ - 2 / p)) * (4 : ℝ) ^ (1 / p)
  let A : Ω → ℝ := fun ω ↦ max 1 K_grr * M ω ^ (1 / p)
  refine ⟨A, ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).measurable.comp
      hS_m.ennreal_toReal).const_mul _,
    fun ω ↦ mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _), ?_⟩
  filter_upwards [ae_lt_top hS_m hS_int.ne] with ω hω k
  have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  have hinv_le : ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * (J k ω + V k ω) ≤
      ENNReal.ofReal (M ω) := by
    rw [ENNReal.ofReal_toReal hω.ne]
    exact le_tsum (fun (j : ℕ) ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) * (J j ω + V j ω)) k
  have hJV_le : J k ω + V k ω ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ 2 * M ω) := by
    have hmul := mul_le_mul_right hinv_le (ENNReal.ofReal (((k : ℝ) + 1) ^ 2))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hk_pos.le, mul_one_div_cancel hk_pos.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hk_pos.le] at hmul
  have hM_nn : 0 ≤ M ω := ENNReal.toReal_nonneg
  have hVk_le : |X (k : ℝ) ω| ^ p ≤ ((k : ℝ) + 1) ^ 2 * M ω :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk_pos.le hM_nn)).mp (le_add_self.trans hJV_le)
  have hpow_k : (((k : ℝ) + 1) ^ 2 * M ω) ^ (1 / p) = ((k : ℝ) + 1) ^ (2 / p) * M ω ^ (1 / p) :=
    by
    rw [Real.mul_rpow hk_pos.le hM_nn, ← Real.rpow_natCast ((k : ℝ) + 1) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    congr 2; push_cast; ring
  refine ⟨?_, fun s hs t ht ↦ ?_⟩
  · have hA1 : M ω ^ (1 / p) ≤ A ω := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 K_grr)
        (Real.rpow_nonneg hM_nn (1 / p))
    calc |X (k : ℝ) ω| = (|X (k : ℝ) ω| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ ((k : ℝ) + 1) ^ (2 / p) * M ω ^ (1 / p) :=
          (Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hVk_le
            (one_div_nonneg.mpr hp0.le)).trans_eq hpow_k
      _ ≤ A ω * ((k : ℝ) + 1) ^ (2 / p) :=
          (mul_le_mul_of_nonneg_left hA1 (Real.rpow_nonneg (by positivity) _)).trans_eq
            (mul_comm _ _)
  · have hgrr := garsia_rodemich_rumsey_rpow_of_lintegral hγ0 hpγ (mul_nonneg hk_pos.le hM_nn)
      (hX_cont ω).continuousOn (le_self_add.trans hJV_le) hs ht
    rw [Real.norm_eq_abs, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hk_pos.le hM_nn),
      hpow_k] at hgrr
    have hAK : K_grr * M ω ^ (1 / p) ≤ A ω :=
      mul_le_mul_of_nonneg_right (le_max_right 1 K_grr) (Real.rpow_nonneg hM_nn _)
    exact hgrr.trans (by
      rw [show (8 * γ / (γ - 2 / p)) * ((4 : ℝ) ^ (1 / p) * (((k : ℝ) + 1) ^ (2 / p) *
        M ω ^ (1 / p))) = (K_grr * M ω ^ (1 / p)) * ((k : ℝ) + 1) ^ (2 / p) by
          dsimp only [K_grr]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAK
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma holder_split_bound_ge_one_of_grr_bc {X : ℝ → ℝ} {α β γ p A : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hp0 : 0 < p) (he : α ≤ γ - 2 / p) (hp_β : 2 / p ≤ β) (hA : 0 ≤ A)
    (hbc : ∀ k : ℕ, |X (k : ℝ)| ≤ A * ((k : ℝ) + 1) ^ (2 / p) ∧
      ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        |X t - X s| ≤ A * ((k : ℝ) + 1) ^ (2 / p) * |t - s| ^ (γ - 2 / p)) :
    ∀ T : ℝ, 1 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |X t - X s| ≤ (4 * (3 : ℝ) ^ β * A) * T ^ β * |t - s| ^ α := by
  let e : ℝ := γ - 2 / p
  have h2p0 : 0 ≤ 2 / p := div_nonneg zero_le_two hp0.le
  have hordered : ∀ T : ℝ, 1 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      |X t - X s| ≤ (4 * (3 : ℝ) ^ β * A) * T ^ β * |t - s| ^ α := by
    intro T hT1 s hs t ht hst
    have hT0 : 0 ≤ T := by linarith
    rcases hst.eq_or_lt with rfl | hst_lt
    · simp only [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
    have hts_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hst_lt.ne')
    have hrpow_e {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : d ^ e ≤ d ^ α := by
      rcases hd0.eq_or_lt with rfl | hdp
      · rw [Real.zero_rpow (by linarith : e ≠ 0), Real.zero_rpow hα.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hdp hd1 he
    have h23 : (2 : ℝ) ^ β ≤ (3 : ℝ) ^ β := Real.rpow_le_rpow zero_le_two (by norm_num) hβ.le
    rcases le_or_gt |t - s| 1 with hts1 | hts1
    · let k : ℕ := ⌊s⌋₊
      have hk_le : (k : ℝ) ≤ s := Nat.floor_le hs.1
      have hs_lt : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
      have hk1_pow : ((k : ℝ) + 1) ^ (2 / p) ≤ (2 : ℝ) ^ β * T ^ β :=
        ((Real.rpow_le_rpow (by positivity) (by linarith [hs.2, hT1]) h2p0).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_β)).trans_eq
          (Real.mul_rpow zero_le_two hT0)
      rcases le_or_gt t ((k : ℝ) + 1) with htk | htk
      · calc |X t - X s| ≤ A * ((k : ℝ) + 1) ^ (2 / p) * |t - s| ^ e :=
              (hbc k).2 s ⟨hk_le, hs_lt.le⟩ t ⟨hk_le.trans hst, htk⟩
          _ ≤ A * ((2 : ℝ) ^ β * T ^ β) * |t - s| ^ α :=
              mul_le_mul (mul_le_mul_of_nonneg_left hk1_pow hA) (hrpow_e hts_pos.le hts1)
                (by positivity) (by positivity)
          _ ≤ (4 * (3 : ℝ) ^ β * A) * T ^ β * |t - s| ^ α := by
              have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ β := by positivity
              rw [show A * ((2 : ℝ) ^ β * T ^ β) = (2 : ℝ) ^ β * A * T ^ β by ring]
              gcongr; linarith
      · let m : ℝ := (k : ℝ) + 1
        have ht_le_k2 : t ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hst)] at *; linarith
        have hk2_pow : (((k + 1 : ℕ) : ℝ) + 1) ^ (2 / p) ≤ (3 : ℝ) ^ β * T ^ β :=
          ((Real.rpow_le_rpow (by positivity) (by push_cast; linarith [hs.2, hT1]) h2p0).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_β)).trans_eq
            (Real.mul_rpow (by norm_num) hT0)
        have hinc1 := (hbc k).2 s ⟨hk_le, hs_lt.le⟩ m ⟨hk_le.trans hs_lt.le, le_rfl⟩
        have hinc2 := (hbc (k + 1)).2 m ⟨by push_cast; linarith, by push_cast; linarith⟩
          t ⟨by push_cast; exact htk.le, ht_le_k2⟩
        have hm_bd {x y : ℝ} (hxy : x ≤ y) (hx : s ≤ x) (hy : y ≤ t) :
            |y - x| ^ e ≤ |t - s| ^ α :=
          (Real.rpow_le_rpow (abs_nonneg _) (by
            rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hst)]
            linarith) (by linarith)).trans (hrpow_e hts_pos.le hts1)
        have h12_bd := add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hk2_pow hA)
            (hm_bd htk.le (by linarith) le_rfl) (by positivity) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hk1_pow hA)
            (hm_bd hs_lt.le le_rfl (by linarith)) (by positivity) (by positivity))
        calc |X t - X s| ≤ |X t - X m| + |X m - X s| := by
              simpa only [sub_add_sub_cancel] using abs_add_le (X t - X m) (X m - X s)
          _ ≤ A * (((k + 1 : ℕ) : ℝ) + 1) ^ (2 / p) * |t - m| ^ e +
                A * ((k : ℝ) + 1) ^ (2 / p) * |m - s| ^ e := add_le_add hinc2 hinc1
          _ ≤ ((3 : ℝ) ^ β + (2 : ℝ) ^ β) * A * T ^ β * |t - s| ^ α :=
              h12_bd.trans_eq (by ring)
          _ ≤ (4 * (3 : ℝ) ^ β * A) * T ^ β * |t - s| ^ α := by
              have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ β := by positivity
              gcongr; linarith
    · have hpt {u : ℝ} (hu : u ∈ Icc 0 T) : |X u| ≤ 2 * (2 : ℝ) ^ β * A * T ^ β := by
        let k : ℕ := ⌊u⌋₊
        have hku : (k : ℝ) ≤ u := Nat.floor_le hu.1
        have huk : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
        have hk1_pow : ((k : ℝ) + 1) ^ (2 / p) ≤ (2 : ℝ) ^ β * T ^ β :=
          ((Real.rpow_le_rpow (by positivity) (by linarith [hu.2, hT1]) h2p0).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_β)).trans_eq
            (Real.mul_rpow zero_le_two hT0)
        have hrpow_le : |u - (k : ℝ)| ^ e ≤ 1 := Real.rpow_le_one (abs_nonneg _)
          (by rw [abs_of_nonneg (sub_nonneg.mpr hku)]; linarith) (by linarith)
        obtain ⟨hval, hinc⟩ := hbc k
        calc |X u| ≤ |X u - X (k : ℝ)| + |X (k : ℝ)| := by
              simpa only [sub_add_cancel] using abs_add_le (X u - X (k : ℝ)) (X (k : ℝ))
          _ ≤ A * ((k : ℝ) + 1) ^ (2 / p) * |u - (k : ℝ)| ^ e + A * ((k : ℝ) + 1) ^ (2 / p) :=
              add_le_add (hinc (k : ℝ) ⟨le_rfl, by linarith⟩ u ⟨hku, huk.le⟩) hval
          _ ≤ A * ((k : ℝ) + 1) ^ (2 / p) * 1 + A * ((k : ℝ) + 1) ^ (2 / p) := by gcongr
          _ ≤ 2 * (2 : ℝ) ^ β * A * T ^ β := by
              have := mul_le_mul_of_nonneg_left hk1_pow (mul_nonneg zero_le_two hA); linarith
      have h1_le : 1 ≤ |t - s| ^ α := Real.one_le_rpow hts1.le hα.le
      exact (abs_sub _ _).trans ((add_le_add (hpt ht) (hpt hs)).trans (by
        rw [show 2 * (2 : ℝ) ^ β * A * T ^ β + 2 * (2 : ℝ) ^ β * A * T ^ β =
          4 * (2 : ℝ) ^ β * A * T ^ β * 1 by ring]; gcongr))
  intro T hT s hs t ht
  rcases le_total s t with hst | hts
  · exact hordered T hT s hs t ht hst
  · rw [abs_sub_comm (X t) (X s), abs_sub_comm t s]; exact hordered T hT t ht s hs hts

private lemma abs_exp_neg_sub_exp_neg_le_max_ge_one {lam α β T s t : ℝ} (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hT : 1 ≤ T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ max lam 1 * T ^ β * |t - s| ^ α := by
  have hTb : 1 ≤ T ^ β := Real.one_le_rpow hT hβ0.le
  rcases le_or_gt |t - s| 1 with hts1 | hts1
  · have hlip : |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ lam * |t - s| := by
      have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
        (C := 1) (s := Iic 0) (x := -lam * s) (y := -lam * t)
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx ↦ by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] using
          Real.exp_le_one_iff.mpr hx) (convex_Iic 0)
        (mem_Iic.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hs.1))
        (mem_Iic.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht.1))
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        show -lam * t - -lam * s = -(lam * (t - s)) by ring, abs_neg, abs_mul,
        abs_of_pos hlam] at hl
    rcases eq_or_ne t s with rfl | hts_ne
    · simp [Real.zero_rpow hα0.ne']
    · have hts_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts_ne)
      have hts_pow : |t - s| ≤ |t - s| ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hts_pos hts1 hα1
      calc |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ lam * |t - s| := hlip
        _ ≤ max lam 1 * T ^ β * |t - s| ^ α := by
            rw [mul_assoc]; exact mul_le_mul (le_max_left lam 1)
              (hts_pow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hts_pos.le _) hTb))
              hts_pos.le (by positivity)
  · have hbd1 : |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ 1 := by
      have ht1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, ht.1])
      have hs1 : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, ht.1])
      exact abs_le.mpr ⟨by linarith [(Real.exp_pos (-lam * t)).le],
        by linarith [(Real.exp_pos (-lam * s)).le]⟩
    have hts_pow : 1 ≤ |t - s| ^ α := Real.one_le_rpow hts1.le hα0.le
    exact hbd1.trans (((one_le_mul_of_one_le_of_one_le hTb hts_pow).trans
      (le_mul_of_one_le_left (by positivity) (le_max_right lam 1))).trans_eq (by ring))

private lemma ae_fouOneSided1D_eq_stationaryCont_add' {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (x₀ : ℝ) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s →
      fouOneSided1D σ lam x₀ B s ω = fouStationary1DCont hB σ hlam s ω +
        Real.exp (-lam * s) * (x₀ - fouStationary1DCont hB σ hlam 0 ω) := by
  filter_upwards [hB.ae_fouOneSided1D_zero_eq_stationary_sub σ hlam,
    ae_fouStationary1DCont_eq hB σ hlam] with ω hbr heq s hs
  have hdiff0 : fouOneSided1D σ lam x₀ B s ω - fouOneSided1D σ lam 0 B s ω =
      Real.exp (-lam * s) * x₀ := by simp only [fouOneSided1D_apply]; ring
  rw [hbr s hs, ← heq s, ← heq 0] at hdiff0; linarith

private lemma holder_fouOneSided1D_of_beta {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {α β₀ : ℝ} (hα : 0 < α) (hαH : α < H) (hβ₀ : 0 < β₀) :
    ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ, 1 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |fouOneSided1D σ lam 0 B t ω - fouOneSided1D σ lam 0 B s ω| ≤
          C ω * T ^ β₀ * |t - s| ^ α := by
  let γ : ℝ := (α + H) / 2
  let q : ℝ := max 3 (max (2 / (γ - α) + 1) (2 / β₀))
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγH : γ < H := by dsimp [γ]; linarith
  have hγα : 0 < γ - α := by dsimp [γ]; linarith
  have hq2 : 2 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq0 : 0 < q := lt_trans zero_lt_two hq2
  have h2q_lt : 2 / q < γ - α := by
    have hq_gt : 2 / (γ - α) < q :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
    rw [div_lt_iff₀ hq0]; rw [div_lt_iff₀ hγα] at hq_gt; linarith
  have hqγ : 2 / γ < q :=
    (div_lt_div_of_pos_left zero_lt_two hγα (by linarith)).trans
      (lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _)))
  have h2q_le : 2 / q ≤ β₀ := by
    have hq_ge : 2 / β₀ ≤ q := le_max_of_le_right (le_max_right _ _)
    rw [div_le_iff₀ hq0]; rw [div_le_iff₀ hβ₀] at hq_ge; linarith
  obtain ⟨A, hAm, hA0, hbc⟩ :=
    grr_unit_interval_borel_cantelli' hH0 hH1 hB σ hlam hγ0 hγH hq2 hqγ
  let C₀ : Ω → ℝ := fun ω ↦ 4 * (3 : ℝ) ^ β₀ * A ω
  let C : Ω → ℝ := fun ω ↦ C₀ ω + max lam 1 * |0 - fouStationary1DCont hB σ hlam 0 ω|
  have hCm : Measurable C := (hAm.const_mul _).add ((continuous_abs.measurable.comp
    (measurable_const.sub (measurable_fouStationary1DCont hB σ hlam 0))).const_mul _)
  have hC0 (ω : Ω) : 0 ≤ C ω :=
    add_nonneg (mul_nonneg (by positivity) (hA0 ω)) (mul_nonneg (by positivity) (abs_nonneg _))
  refine ⟨C, hCm, hC0, ?_⟩
  filter_upwards [ae_fouOneSided1D_eq_stationaryCont_add' hB σ hlam 0, hbc] with ω h1d hω T hT s hs
    t ht
  have hstat := holder_split_bound_ge_one_of_grr_bc (X := fun t ↦ fouStationary1DCont hB σ hlam t ω)
    hα hβ₀ hq0 (by linarith : α ≤ γ - 2 / q) h2q_le (hA0 ω) hω T hT s hs t ht
  have hexp := abs_exp_neg_sub_exp_neg_le_max_ge_one hlam hα (by linarith : α ≤ 1) hβ₀ hT hs ht
  have hdiff : fouOneSided1D σ lam 0 B t ω - fouOneSided1D σ lam 0 B s ω =
      (fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω) +
        (Real.exp (-lam * t) - Real.exp (-lam * s)) *
          (0 - fouStationary1DCont hB σ hlam 0 ω) := by rw [h1d t ht.1, h1d s hs.1]; ring
  calc |fouOneSided1D σ lam 0 B t ω - fouOneSided1D σ lam 0 B s ω|
      ≤ |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| +
          |Real.exp (-lam * t) - Real.exp (-lam * s)| *
            |0 - fouStationary1DCont hB σ hlam 0 ω| := by
        rw [hdiff, ← abs_mul]; exact abs_add_le _ _
    _ ≤ C₀ ω * T ^ β₀ * |t - s| ^ α +
          (max lam 1 * T ^ β₀ * |t - s| ^ α) * |0 - fouStationary1DCont hB σ hlam 0 ω| :=
        add_le_add hstat (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
    _ = C ω * T ^ β₀ * |t - s| ^ α := by dsimp only [C, C₀]; ring

private lemma tendsto_fouSupRatio_zero' {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (σ : ℝ) {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun T ↦ fouSupRatio σ lam B δ T ω) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    tendsto_rpow_neg_mul_sup_fouOneSided1D hH0 hH1 (hB.coord i) σ (hlam i) 0 hδ] with ω hω
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun T _ ↦ fouSupRatio_nonneg σ lam B δ T ω⟩) ?_
    (by simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦ hω i)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [fouSupRatio_apply, hT.not_ge, ↓reduceIte]
  have hfold_le : (Finset.univ.fold max (0 : ℝ) fun i : Fin d ↦
      sSup ((fun u ↦ |fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) u ω|) '' Icc 0 T) /
        T ^ δ) ≤ ∑ i : Fin d, T ^ (-δ) *
      sSup ((fun u ↦ |fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) u ω|) '' Icc 0 T) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ sSup ((fun u ↦
          |fouOneSided1D σ (lam a) 0 (fun r ω' ↦ B r ω' a) u ω|) '' Icc 0 T) / T ^ δ := by
        have hBdd := ((isCompact_Icc (a := 0) (b := T)).image_of_continuousOn
          (continuous_fouOneSided1D (hB.coord a) σ (lam a) 0 ω).abs.continuousOn).bddAbove
        exact div_nonneg (le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩))
          (Real.rpow_nonneg hT.le _)
      have hs0 : 0 ≤ ∑ i ∈ s, T ^ (-δ) * sSup ((fun u ↦
          |fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) u ω|) '' Icc 0 T) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hT.le _) (by
          have hBdd := ((isCompact_Icc (a := 0) (b := T)).image_of_continuousOn
            (continuous_fouOneSided1D (hB.coord i) σ (lam i) 0 ω).abs.continuousOn).bddAbove
          exact le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩))
      have ha_eq : sSup ((fun u ↦ |fouOneSided1D σ (lam a) 0 (fun r ω' ↦ B r ω' a) u ω|) ''
          Icc 0 T) / T ^ δ = T ^ (-δ) * sSup ((fun u ↦
          |fouOneSided1D σ (lam a) 0 (fun r ω' ↦ B r ω' a) u ω|) '' Icc 0 T) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hT.le, mul_comm]
      rw [ha_eq] at ha0 ⊢
      exact max_le (le_add_of_nonneg_right hs0) (ih.trans (le_add_of_nonneg_left ha0))
  exact hfold_le

private lemma le_fold_max_of_mem' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f ∧ ∀ i ∈ s, f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ⟨le_max_of_le_right ih.1, fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih.2 i his)⟩

/-- **Arbitrary-$\beta > 0$ outer-product Hölder bound**: for `0 < H ≤ 1 / 2`, `0 < α < H`,
arbitrary `0 < β`, `∀ i, 0 < lam i`, and `σ : ℝ`, the diagonal one-sided fOU process
$X_t^i = \sigma \int_0^t e^{-\lambda_i (t - s)} dB_s^{H, i}$ satisfies
$\|X_t \otimes X_t - X_s \otimes X_s\|_{\ell^1} \le C(\omega) R_T(\omega) T^\beta |t - s|^\alpha$
almost surely simultaneously for all $T \ge 1$ and $s, t \in [0, T]$, with $R_T \to 0$ a.s. -/
theorem exists_holder_outerProd_fouOneSided1D_of_beta {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) (σ : ℝ)
    {α : ℝ} (hα : 0 < α) (hαH : α < H) {β : ℝ} (hβ : 0 < β) :
    let X : ℝ → Ω → (Fin d → ℝ) :=
      fun t ω i ↦ fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) t ω
    ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∃ R : ℝ → Ω → ℝ, (∀ T, Measurable (R T)) ∧ (∀ T ω, 0 ≤ R T ω) ∧
        (∀ᵐ ω ∂P, Tendsto (fun T ↦ R T ω) atTop (𝓝 0)) ∧
        ∀ᵐ ω ∂P, ∀ T : ℝ, 1 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          matL1Norm (RoughPath.matrixOuterProd (Fin d) (X t ω) (X t ω) -
            RoughPath.matrixOuterProd (Fin d) (X s ω) (X s ω)) ≤
              C ω * R T ω * T ^ β * |t - s| ^ α := by
  intro X
  let β₀ : ℝ := β / 2
  let δ : ℝ := β / 2
  have hβ₀ : 0 < β₀ := half_pos hβ
  have hδ : 0 < δ := half_pos hβ
  choose Ci hCim hCi0 hCibd using
    fun i ↦ holder_fouOneSided1D_of_beta hH0 hH1 (hB.coord i) σ (hlam i) hα hαH hβ₀
  let C : Ω → ℝ := fun ω ↦ (2 * (d : ℝ)) * ∑ i : Fin d, Ci i ω
  refine ⟨C, (Finset.measurable_sum Finset.univ fun i _ ↦ hCim i).const_mul _,
    fun ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hCi0 i ω),
    fouSupRatio σ lam B δ, measurable_fouSupRatio hB σ lam δ,
    fun T ω ↦ fouSupRatio_nonneg σ lam B δ T ω,
    tendsto_fouSupRatio_zero' hH0 hH1 hB σ hlam hδ, ?_⟩
  filter_upwards [ae_all_iff.mpr hCibd] with ω hω T hT s hs t ht
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hcoord_pt {u : ℝ} (hu : u ∈ Icc 0 T) (i : Fin d) :
      |X u ω i| ≤ T ^ δ * fouSupRatio σ lam B δ T ω := by
    have hBdd := ((isCompact_Icc (a := 0) (b := T)).image_of_continuousOn
      (continuous_fouOneSided1D (hB.coord i) σ (lam i) 0 ω).abs.continuousOn).bddAbove
    have hfold : sSup ((fun v ↦ |X v ω i|) '' Icc 0 T) / T ^ δ ≤
        fouSupRatio σ lam B δ T ω := by
      simp only [fouSupRatio_apply, hT_pos.not_ge, ↓reduceIte]
      exact (le_fold_max_of_mem' Finset.univ (fun k ↦ sSup ((fun u ↦
        |fouOneSided1D σ (lam k) 0 (fun r ω' ↦ B r ω' k) u ω|) '' Icc 0 T) / T ^ δ)).2 i
        (Finset.mem_univ i)
    have hTd_pos : 0 < T ^ δ := Real.rpow_pos_of_pos hT_pos δ
    exact (le_csSup hBdd ⟨u, hu, rfl⟩).trans (((div_le_iff₀ hTd_pos).mp hfold).trans_eq
      (mul_comm _ _))
  have hsum_abs_le : (∑ i : Fin d, |X t ω i| + ∑ i : Fin d, |X s ω i|) ≤
      2 * (d : ℝ) * T ^ δ * fouSupRatio σ lam B δ T ω := by
    have hsum_pt {u : ℝ} (hu : u ∈ Icc 0 T) :
        ∑ i : Fin d, |X u ω i| ≤ (d : ℝ) * (T ^ δ * fouSupRatio σ lam B δ T ω) :=
      (Finset.sum_le_sum fun i _ ↦ hcoord_pt hu i).trans_eq (by simp [nsmul_eq_mul])
    linarith [hsum_pt ht, hsum_pt hs]
  have hsum_diff_le : (∑ i : Fin d, |X t ω i - X s ω i|) ≤
      (∑ i : Fin d, Ci i ω) * T ^ β₀ * |t - s| ^ α :=
    (Finset.sum_le_sum fun i _ ↦ hω i T hT s hs t ht).trans_eq
      (by simp_rw [← Finset.sum_mul])
  have hprod := mul_le_mul hsum_diff_le hsum_abs_le (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hCi0 i ω)
      (Real.rpow_nonneg hT_pos.le _)) (Real.rpow_nonneg (abs_nonneg _) _))
  refine (matL1Norm_outerProd_sub_le (X t ω) (X s ω)).trans (hprod.trans_eq ?_)
  dsimp only [C]; rw [show β = β₀ + δ by dsimp [β₀, δ]; ring, Real.rpow_add hT_pos]; ring

end OuterProductHolderBeta

/-! ### 4. High-Frequency Empirical Gram Approximation (Eq. (5.5)) -/

section HighFrequencyGramApprox

private lemma intervalIntegral_sum_grid {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (h : ℝ) :
    ∫ u in (0 : ℝ)..((n : ℝ) * h), f u =
      ∑ ℓ ∈ Finset.range n, ∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h), f u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_add, Nat.cast_one]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 ((n : ℝ) * h))
      (hf.intervalIntegrable ((n : ℝ) * h) (((n : ℝ) + 1) * h))).symm

private lemma abs_entry_le_matL1Norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |A i j| ≤ matL1Norm A := by
  rw [matL1Norm_apply]
  exact (Finset.single_le_sum (f := fun j' ↦ |A i j'|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin d, |A i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

private lemma diagonal_entry_diff_le {d : ℕ} {y : ℝ → Fin d → ℝ} (hy : Continuous y)
    {n : ℕ} {h C R α β : ℝ} (hh : 0 < h) (hT1 : 1 ≤ (n : ℝ) * h)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β)
    (hbd : ∀ s ∈ Icc (0 : ℝ) ((n : ℝ) * h), ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * h),
      matL1Norm (RoughPath.matrixOuterProd (Fin d) (y t) (y t) -
        RoughPath.matrixOuterProd (Fin d) (y s) (y s)) ≤
          C * R * ((n : ℝ) * h) ^ β * |t - s| ^ α)
    (i j : Fin d) :
    |((n : ℝ) * h)⁻¹ *
        (fouGramMatrix y ((n : ℝ) * h) i j - discreteRoughGram y n h i j)| ≤
      C * R * ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β) +
        (n : ℝ)⁻¹ * |y ((n : ℝ) * h) i| * |y ((n : ℝ) * h) j| := by
  have hT_pos : 0 < (n : ℝ) * h := lt_of_lt_of_le zero_lt_one hT1
  have hn_pos : 0 < (n : ℝ) := div_pos hT_pos hh |>.trans_eq (mul_div_cancel_right₀ _ hh.ne')
  have hgram_eq : discreteRoughGram y n h i j =
      (∑ ℓ ∈ Finset.range n,
        ∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h),
          y ((ℓ : ℝ) * h) i * y ((ℓ : ℝ) * h) j) +
        (y ((n : ℝ) * h) i * y ((n : ℝ) * h) j) * h := by
    rw [discreteRoughGram_apply, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    push_cast; ring
  have hint_eq : fouGramMatrix y ((n : ℝ) * h) i j =
      ∑ ℓ ∈ Finset.range n, ∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h), y u i * y u j := by
    rw [fouGramMatrix_apply]
    exact intervalIntegral_sum_grid
      (((continuous_apply i).comp hy).mul ((continuous_apply j).comp hy)) n h
  have hdiff_eq : fouGramMatrix y ((n : ℝ) * h) i j - discreteRoughGram y n h i j =
      (∑ ℓ ∈ Finset.range n, ∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h),
        (y u i * y u j - y ((ℓ : ℝ) * h) i * y ((ℓ : ℝ) * h) j)) -
        (y ((n : ℝ) * h) i * y ((n : ℝ) * h) j) * h := by
    rw [hint_eq, hgram_eq, ← sub_sub, ← Finset.sum_sub_distrib]
    have hsub : ∀ ℓ ∈ Finset.range n,
        (∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h), y u i * y u j) -
          (∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h),
            y ((ℓ : ℝ) * h) i * y ((ℓ : ℝ) * h) j) =
          ∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h),
            (y u i * y u j - y ((ℓ : ℝ) * h) i * y ((ℓ : ℝ) * h) j) := fun ℓ _ ↦ by
      rw [← intervalIntegral.integral_sub
        (f := fun u ↦ y u i * y u j) (g := fun _ ↦ y ((ℓ : ℝ) * h) i * y ((ℓ : ℝ) * h) j)
        ((((continuous_apply i).comp hy).mul ((continuous_apply j).comp hy)).intervalIntegrable
          _ _)
        intervalIntegrable_const]
    rw [Finset.sum_congr rfl hsub]
  have hterm (ℓ : ℕ) (hℓ : ℓ ∈ Finset.range n) :
      |∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h),
        (y u i * y u j - y ((ℓ : ℝ) * h) i * y ((ℓ : ℝ) * h) j)| ≤
        C * R * ((n : ℝ) * h) ^ β * h ^ (1 + α) := by
    have hℓ_lt : ℓ < n := Finset.mem_range.mp hℓ
    have ha_le_b : (ℓ : ℝ) * h ≤ ((ℓ + 1 : ℕ) : ℝ) * h := by
      push_cast; nlinarith [hh.le]
    have hsub_len : ((ℓ + 1 : ℕ) : ℝ) * h - (ℓ : ℝ) * h = h := by push_cast; ring
    have hmem_s : (ℓ : ℝ) * h ∈ Icc 0 ((n : ℝ) * h) :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
        mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ_lt.le) hh.le⟩
    have hbound_u : ∀ u ∈ Ioc ((ℓ : ℝ) * h) (((ℓ + 1 : ℕ) : ℝ) * h),
        ‖y u i * y u j - y ((ℓ : ℝ) * h) i * y ((ℓ : ℝ) * h) j‖ ≤
          C * R * ((n : ℝ) * h) ^ β * h ^ α := fun u hu ↦ by
      have hu_mem : u ∈ Icc 0 ((n : ℝ) * h) :=
        ⟨hmem_s.1.trans hu.1.le, hu.2.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hℓ_lt) hh.le)⟩
      have hL1 := abs_entry_le_matL1Norm (RoughPath.matrixOuterProd (Fin d) (y u) (y u) -
        RoughPath.matrixOuterProd (Fin d) (y ((ℓ : ℝ) * h)) (y ((ℓ : ℝ) * h))) i j
      simp only [Matrix.sub_apply, matrixOuterProd_apply] at hL1
      have hdist : |u - (ℓ : ℝ) * h| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        linarith [hu.2, hsub_len]
      have hpow : |u - (ℓ : ℝ) * h| ^ α ≤ h ^ α := Real.rpow_le_rpow (abs_nonneg _) hdist hα.le
      rw [Real.norm_eq_abs]
      exact hL1.trans ((hbd _ hmem_s _ hu_mem).trans
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hC hR)
          (Real.rpow_nonneg hT_pos.le _))))
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (ℓ : ℝ) * h)
      (b := ((ℓ + 1 : ℕ) : ℝ) * h) (C := C * R * ((n : ℝ) * h) ^ β * h ^ α)
      fun u hu ↦ hbound_u u (uIoc_of_le ha_le_b ▸ hu)
    rw [Real.norm_eq_abs, hsub_len, abs_of_pos hh] at hint
    exact hint.trans_eq (by
      rw [mul_assoc, mul_comm (h ^ α) h, ← Real.rpow_one_add' hh.le (by linarith : 1 + α ≠ 0)])
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hsum_eq : (n : ℝ) * (((n : ℝ) * h) ^ β * h ^ (1 + α)) =
      ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β) := by
    rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg hh.le _),
      ← Real.rpow_mul hh.le, div_mul_cancel₀ _ h1β.ne',
      Real.mul_rpow hn_pos.le hh.le]
    have hpow_h : h ^ (1 + α + β) = h ^ β * h ^ (1 + α) := by
      rw [show (1 + α + β : ℝ) = β + (1 + α) by ring, Real.rpow_add hh]
    have hn1 : (n : ℝ) ^ (1 + β) = (n : ℝ) * (n : ℝ) ^ β := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [hpow_h, hn1]; ring
  have hsum_le : |∑ ℓ ∈ Finset.range n, ∫ u in ((ℓ : ℝ) * h)..(((ℓ + 1 : ℕ) : ℝ) * h),
      (y u i * y u j - y ((ℓ : ℝ) * h) i * y ((ℓ : ℝ) * h) j)| ≤
      C * R * ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq
      ?_)
    rw [Finset.card_range, nsmul_eq_mul,
      show (n : ℝ) * (C * R * ((n : ℝ) * h) ^ β * h ^ (1 + α)) =
        C * R * ((n : ℝ) * (((n : ℝ) * h) ^ β * h ^ (1 + α))) by ring,
      hsum_eq]
  have htri : |fouGramMatrix y ((n : ℝ) * h) i j - discreteRoughGram y n h i j| ≤
      C * R * ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β) +
        |y ((n : ℝ) * h) i| * |y ((n : ℝ) * h) j| * h := by
    rw [hdiff_eq]
    refine (abs_sub _ _).trans (add_le_add hsum_le ?_)
    rw [abs_mul, abs_mul, abs_of_pos hh]
  have hinv_le1 : ((n : ℝ) * h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  rw [abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  have hsplit : ((n : ℝ) * h)⁻¹ * (C * R * ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β) +
      |y ((n : ℝ) * h) i| * |y ((n : ℝ) * h) j| * h) =
      ((n : ℝ) * h)⁻¹ * (C * R * ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β)) +
        ((n : ℝ)⁻¹ * |y ((n : ℝ) * h) i| * |y ((n : ℝ) * h) j|) := by
    have heq : ((n : ℝ) * h)⁻¹ * (|y ((n : ℝ) * h) i| * |y ((n : ℝ) * h) j| * h) =
        (n : ℝ)⁻¹ * |y ((n : ℝ) * h) i| * |y ((n : ℝ) * h) j| := by
      field_simp [hn_pos.ne', hh.ne']
    rw [mul_add, heq]
  have hfirst : ((n : ℝ) * h)⁻¹ * (C * R * ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β)) ≤
      C * R * ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β) := by
    have hnn : 0 ≤ C * R * ((n : ℝ) * h ^ ((1 + α + β) / (1 + β))) ^ (1 + β) := by positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_le1 hnn
  refine (mul_le_mul_of_nonneg_left htri (inv_pos.mpr hT_pos).le).trans ?_
  rw [hsplit]
  exact add_le_add hfirst le_rfl

private lemma tendsto_rpow_of_tendsto_rpow_lt {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_lim : Tendsto h atTop (𝓝 0)) {p q : ℝ} (hpq : p < q)
    (hnhp : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ p) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ q) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) ^ (q - p) = 0 := Real.zero_rpow (sub_pos.mpr hpq).ne'
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h n ^ p) * h n ^ (q - p)) atTop (𝓝 (0 * 0)) :=
    hnhp.mul (h0 ▸ (Real.continuous_rpow_const (sub_pos.mpr hpq).le).continuousAt.tendsto.comp
      hh_lim)
  rw [mul_zero] at h1
  refine h1.congr' (hh_pos.mono fun n hn ↦ ?_)
  dsimp only
  rw [mul_assoc, ← Real.rpow_add hn, add_sub_cancel]

private lemma tendsto_inv_nh_mul_fouGramMatrix_sub_discreteRoughGram_diagonal
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) (σ : ℝ) {β : ℝ} (hβ0 : 0 < β)
    {p : ℝ} (hp2 : p < (1 + H + β) / (1 + β))
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hnhp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ p) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (((n : ℝ) * h n)⁻¹) •
      (fouGramMatrix (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 B r ω) ((n : ℝ) * h n) -
        discreteRoughGram (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 B r ω) n (h n)))
      atTop (𝓝 0) := by
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hlt : (1 + H + β) / (1 + β) - p > 0 := sub_pos.mpr hp2
  let α : ℝ := max (H / 2) (H - (1 + β) * ((1 + H + β) / (1 + β) - p) / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (half_pos hH0) (le_max_left _ _)
  have hαH : α < H := max_lt (half_lt_self hH0) (by nlinarith)
  have hpq : p < (1 + α + β) / (1 + β) := by
    have hge : H - (1 + β) * ((1 + H + β) / (1 + β) - p) / 2 ≤ α := le_max_right _ _
    rw [lt_div_iff₀ h1β]
    have hmul : (1 + β) * ((1 + H + β) / (1 + β)) = 1 + H + β :=
      mul_div_cancel₀ _ h1β.ne'
    nlinarith
  let X : ℝ → Ω → (Fin d → ℝ) :=
    fun t ω i ↦ fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) t ω
  obtain ⟨C, _, hC0, R, _, hR0, hRlim, hbd⟩ :=
    exists_holder_outerProd_fouOneSided1D_of_beta hH0 hH1 hB lam hlam σ hα0 hαH hβ0
  have hpick : ∀ᵐ ω ∂P, ∀ i : Fin d,
      Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) * |X t ω i|) atTop (𝓝 0) :=
    ae_all_iff.mpr fun i ↦
      tendsto_rpow_neg_mul_abs_fouOneSided1D hH0 hH1 (hB.coord i) σ (hlam i) 0 (by norm_num)
  have hn_top : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnhq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ ((1 + α + β) / (1 + β))) atTop (𝓝 0) :=
    tendsto_rpow_of_tendsto_rpow_lt hh_pos hh_lim hpq hnhp_lim
  filter_upwards [hRlim, hbd, hpick] with ω hRω hbdω hpickω
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.zero_apply]
  have hY_eq (r : ℝ) : fouProcess (Matrix.diagonal lam) (σ • 1) 0 B r ω = X r ω :=
    funext fun k ↦ fouProcess_diagonal_apply lam σ 0 (hB.continuous_paths ω) r k
  have hY_cont : Continuous (fun r ↦ X r ω) :=
    continuous_pi fun k ↦ continuous_fouOneSided1D (hB.coord k) σ (lam k) 0 ω
  have hterm1 : Tendsto (fun n : ℕ ↦ C ω * R ((n : ℝ) * h n) ω *
      ((n : ℝ) * h n ^ ((1 + α + β) / (1 + β))) ^ (1 + β)) atTop (𝓝 0) := by
    have hR' : Tendsto (fun n : ℕ ↦ R ((n : ℝ) * h n) ω) atTop (𝓝 0) := hRω.comp hnh_top
    have hq' : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h n ^ ((1 + α + β) / (1 + β))) ^ (1 + β)) atTop
        (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (1 + β) = 0 := Real.zero_rpow h1β.ne'
      exact h0 ▸ (Real.continuous_rpow_const h1β.le).continuousAt.tendsto.comp hnhq_lim
    simpa only [mul_zero] using (tendsto_const_nhds.mul hR').mul hq'
  have hterm2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * |X ((n : ℝ) * h n) ω i| *
      |X ((n : ℝ) * h n) ω j|) atTop (𝓝 0) := by
    have hi := (hpickω i).comp hnh_top
    have hj := (hpickω j).comp hnh_top
    have hh_rpow : Tendsto (fun n : ℕ ↦ h n ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      exact h0 ▸ (Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp hh_lim
    have hn_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hn_top
    have hprod := ((hi.mul hj).mul hh_rpow).mul hn_rpow
    simp only [mul_zero] at hprod
    refine hprod.congr' ((eventually_gt_atTop 0).mp (hh_pos.mono fun n hh_pos_n hn ↦ ?_))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hT_pos : (0 : ℝ) < (n : ℝ) * h n := mul_pos hn_pos hh_pos_n
    dsimp only [Function.comp_def]
    have hpow_T : ((n : ℝ) * h n) ^ (-(1 / 4 : ℝ)) * ((n : ℝ) * h n) ^ (-(1 / 4 : ℝ)) =
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * h n ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hT_pos, show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.mul_rpow hn_pos.le hh_pos_n.le]
    have hpow_n : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_add hn_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
        Real.rpow_neg_one]
    have hpow_h : h n ^ (-(1 / 2 : ℝ)) * h n ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hh_pos_n, show -(1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 by ring, Real.rpow_zero]
    calc (((n : ℝ) * h n) ^ (-(1 / 4 : ℝ)) * |X ((n : ℝ) * h n) ω i| *
            (((n : ℝ) * h n) ^ (-(1 / 4 : ℝ)) * |X ((n : ℝ) * h n) ω j|)) *
            h n ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = (((n : ℝ) * h n) ^ (-(1 / 4 : ℝ)) * ((n : ℝ) * h n) ^ (-(1 / 4 : ℝ))) *
            (h n ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            |X ((n : ℝ) * h n) ω i| * |X ((n : ℝ) * h n) ω j| := by ring
      _ = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (h n ^ (-(1 / 2 : ℝ)) * h n ^ (1 / 2 : ℝ)) *
            |X ((n : ℝ) * h n) ω i| * |X ((n : ℝ) * h n) ω j| := by
          rw [hpow_T]; ring
      _ = (n : ℝ)⁻¹ * |X ((n : ℝ) * h n) ω i| * |X ((n : ℝ) * h n) ω j| := by
          rw [hpow_n, hpow_h, mul_one]
  refine squeeze_zero_norm' ?_ (by simpa using hterm1.add hterm2)
  filter_upwards [hh_pos, hnh_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn_pos hT1
  rw [Real.norm_eq_abs]
  simpa only [hY_eq] using diagonal_entry_diff_le hY_cont hn_pos hT1 (hC0 ω)
    (hR0 ((n : ℝ) * h n) ω) hα0 hβ0 (hbdω ((n : ℝ) * h n) hT1) i j

/-- **High-frequency empirical Gram approximation (Eq. (5.5))**: for $0 < H \le 1/2$, symmetric
positive-definite drift $\Gamma$, $\sigma \in \mathbb{R}$, $\beta > 0$,
$1 < p < (1 + H + \beta)/(1 + \beta)$, and mesh $h_n > 0$ satisfying $h_n \to 0$,
$n h_n \to \infty$, and $n h_n^p \to 0$, we have
$(n h_n)^{-1} (\mathcal{L}_{n h_n}(X) - \widetilde{\mathcal{L}}_n(X, h_n)) \to 0$ almost surely. -/
theorem tendsto_inv_nh_mul_fouGramMatrix_sub_discreteRoughGram {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (σ : ℝ) {β : ℝ} (hβ0 : 0 < β) {p : ℝ} (_hp1 : 1 < p) (hp2 : p < (1 + H + β) / (1 + β))
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hnhp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ p) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (((n : ℝ) * h n)⁻¹) •
      (fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω) ((n : ℝ) * h n) -
        discreteRoughGram (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω) n (h n)))
      atTop (𝓝 0) := by
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let B' : ℝ → Ω → (Fin d → ℝ) := fun s ω ↦ U.mulVec (B s ω)
  have hB' : IsMultiDimTwoSidedFBM d H B' P := hB.mulVec_orthogonal hU
  filter_upwards [tendsto_inv_nh_mul_fouGramMatrix_sub_discreteRoughGram_diagonal
    hH0 hH1 hB' lam hlam σ hβ0 hp2 hh_pos hh_lim hnh_top hnhp_lim] with ω hω
  let X : ℝ → Fin d → ℝ := fun r ↦ fouProcess Γ (σ • 1) 0 B r ω
  let Y : ℝ → Fin d → ℝ := fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 B' r ω
  have hY_eq (r : ℝ) : U.mulVec (X r) = Y r := by
    dsimp only [X, Y, B']
    rw [mulVec_fouProcess_orthogonal Γ σ 0 B hU r ω, Matrix.mulVec_zero, hdiag]
  have hX_cont : Continuous X := continuous_fouProcess Γ (σ • 1) 0 (hB.continuous_paths ω)
  have hconj (n : ℕ) : (((n : ℝ) * h n)⁻¹) • (fouGramMatrix X ((n : ℝ) * h n) -
      discreteRoughGram X n (h n)) =
      Uᵀ * ((((n : ℝ) * h n)⁻¹) • (fouGramMatrix Y ((n : ℝ) * h n) -
        discreteRoughGram Y n (h n))) * U := by
    have hG1 : fouGramMatrix Y ((n : ℝ) * h n) = U * fouGramMatrix X ((n : ℝ) * h n) * Uᵀ := by
      simpa [hY_eq] using fouGramMatrix_mulVec U hX_cont.continuousOn (t := (n : ℝ) * h n)
    have hG2 : discreteRoughGram Y n (h n) = U * discreteRoughGram X n (h n) * Uᵀ := by
      simpa [hY_eq] using discreteRoughGram_mulVec U X n (h n)
    rw [hG1, hG2, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hA : ∀ M : Matrix (Fin d) (Fin d) ℝ, M = Uᵀ * (U * M * Uᵀ) * U := fun M ↦ by
      calc M = (Uᵀ * U) * M * (Uᵀ * U) := by rw [hUt, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * (M * (Uᵀ * U))) := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * (U * M * Uᵀ) * U := by simp only [Matrix.mul_assoc]
    exact hA _
  have hωY : Tendsto (fun n : ℕ ↦ (((n : ℝ) * h n)⁻¹) •
      (fouGramMatrix Y ((n : ℝ) * h n) - discreteRoughGram Y n (h n))) atTop (𝓝 0) :=
    hω.congr fun _ ↦ rfl
  have hlim_conj : Tendsto (fun n : ℕ ↦
      Uᵀ * ((((n : ℝ) * h n)⁻¹) • (fouGramMatrix Y ((n : ℝ) * h n) -
        discreteRoughGram Y n (h n))) * U) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Uᵀ * M * U) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hcomp := hcont.continuousAt.tendsto.comp hωY
    simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] using hcomp
  exact hlim_conj.congr fun n ↦ (hconj n).symm

end HighFrequencyGramApprox

end Papers.arxiv_1803_11039

