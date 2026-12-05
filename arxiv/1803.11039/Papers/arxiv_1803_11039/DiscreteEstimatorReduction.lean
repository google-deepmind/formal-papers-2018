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

public import Papers.arxiv_1803_11039.DiscreteGramApprox
public import Papers.arxiv_1803_11039.ErgodicLimits

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Estimator Limit Reductions and Concrete 1D/2D Drift Models

This module proves the deterministic matrix-inversion continuity lemma, limiting rough path
estimator algebraic identities, continuous and discrete rough path estimator limit reductions, and
concrete 1D/2D drift models (from the commented-out numerical study in
`fOU_ActaMS.tex:1721–2150`), positive-definiteness proofs, and high-frequency mesh witness for
Zhongmin Qian and Xingcheng Xu, *"Lévy Area Analysis and Parameter Estimation for fOU Processes via
Non-Geometric Rough Path Theory"* (`arXiv:1803.11039v3`), under standard Lean axioms:

1. **Matrix inversion continuity and limiting estimator algebra**:
   `tendsto_matrix_inv_of_isUnit`, `fouLimitingIto_eq_neg_mul_fouLimitingGram`,
   `neg_inv_fouLimitingGram_mul_fouLimitingIto_transpose`, and
   `neg_inv_fouLimitingGram_mul_zero_transpose`.
2. **Continuous and discrete rough path estimator limit reductions**:
   `tendsto_roughPathEstimator_of_limits` and `tendsto_discreteRoughPathEstimator_of_limits`.
3. **Concrete 1D/2D drift models (commented-out numerical study in `fOU_ActaMS.tex:1721–2150`)
and high-frequency mesh witness**:
   `example1DDrift`, `posDef_example1DDrift`, `example2DDrift`, `posDef_example2DDrift`,
   `example1D_discreteRoughPathEstimator_eq`, `example2D_roughPathEstimator_apply`,
   `exampleHighFreqMesh`, and `exampleHighFreqMesh_spec`.

## Source correspondence

* `arXiv:1803.11039v3`, Section 4.2.2 (Proposition 4.3, Corollary 4.5):
  `fouLimitingIto_eq_neg_mul_fouLimitingGram`,
  `neg_inv_fouLimitingGram_mul_fouLimitingIto_transpose`,
  `tendsto_roughPathEstimator_of_limits`.
* `arXiv:1803.11039v3`, Section 5 (Theorem 5.1, `fOU_ActaMS.tex:1627–1678`):
  `tendsto_discreteRoughPathEstimator_of_limits`, `exampleHighFreqMesh`,
  `exampleHighFreqMesh_spec`.
* `arXiv:1803.11039v3`, commented-out 1D numerical study (`fOU_ActaMS.tex:1721–2150`):
  `example1DDrift`,
  `posDef_example1DDrift`, `example1D_discreteRoughPathEstimator_eq`.
* `arXiv:1803.11039v3`, commented-out 2D numerical study (`fOU_ActaMS.tex:1721–2150`):
  `example2DDrift`,
  `posDef_example2DDrift`, `example2D_roughPathEstimator_apply`.

-/

public section

namespace Papers.arxiv_1803_11039

open Filter Matrix
open scoped Topology

/-! ### 1. Matrix Inversion Continuity and Limiting Estimator Identities -/

section MatrixLimits

private lemma tendsto_matrix_det_of_entry {ι : Type*} {l : Filter ι} {d : ℕ}
    {F : ι → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j : Fin d, Tendsto (fun x ↦ F x i j) l (𝓝 (A i j))) :
    Tendsto (fun x ↦ (F x).det) l (𝓝 A.det) := by
  simp_rw [Matrix.det_apply]
  exact tendsto_finsetSum _ fun σ _ ↦
    (tendsto_finsetProd _ fun i _ ↦ hF (σ i) i).const_smul _

/-- Continuity of matrix inversion at any invertible matrix `A` under entrywise convergence. -/
theorem tendsto_matrix_inv_of_isUnit {ι : Type*} {l : Filter ι} {d : ℕ}
    {F : ι → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (hF : Tendsto F l (𝓝 A)) :
    Tendsto (fun x ↦ (F x)⁻¹) l (𝓝 A⁻¹) := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hF_entry : ∀ i j : Fin d, Tendsto (fun x ↦ F x i j) l (𝓝 (A i j)) := fun i j ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i) j
  have hdet_tend : Tendsto (fun x ↦ (F x).det) l (𝓝 A.det) :=
    tendsto_matrix_det_of_entry hF_entry
  have hadj_tend : ∀ i j : Fin d,
      Tendsto (fun x ↦ (F x).adjugate i j) l (𝓝 (A.adjugate i j)) := fun i j ↦ by
    simp_rw [Matrix.adjugate_apply]
    refine tendsto_matrix_det_of_entry fun p q ↦ ?_
    by_cases hpj : p = j
    · subst hpj; simp only [Matrix.updateRow_self]; exact tendsto_const_nhds
    · simp only [Matrix.updateRow_ne hpj]; exact hF_entry p q
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (hdet_tend.inv₀ hdet).mul (hadj_tend i j)

/-- Limiting Itô cross-integral matrix identity `C₂(H) = -Γ C₁(H)` (Corollary 4.5). -/
theorem fouLimitingIto_eq_neg_mul_fouLimitingGram {d : ℕ} (H σ : ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) :
    fouLimitingIto H σ Γ = -(Γ * fouLimitingGram H σ Γ) := rfl

/-- Exact limiting estimator identity `-(C₁(H)⁻¹ C₂(H))ᵀ = Γ` for `0 < H`, `σ ≠ 0`, and
symmetric positive-definite `Γ` (Theorem 4.6 & Theorem 5.1). -/
theorem neg_inv_fouLimitingGram_mul_fouLimitingIto_transpose {d : ℕ} {H σ : ℝ} (hH : 0 < H)
    (hσ : σ ≠ 0) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) :
    -((fouLimitingGram H σ Γ)⁻¹ * fouLimitingIto H σ Γ)ᵀ = Γ := by
  have hdet : IsUnit (fouLimitingGram H σ Γ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_fouLimitingGram hH hσ hΓ).isUnit
  have hsymm : Γᵀ = Γ := Matrix.isHermitian_iff_isSymm.mp hΓ.isHermitian
  rw [fouLimitingIto_eq_neg_mul_fouLimitingGram, commute_fouLimitingGram, Matrix.mul_neg,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.transpose_neg,
    neg_neg, hsymm]

/-- Zero cross-integral matrix collapses to zero under `-(C₁(H)⁻¹ ·)ᵀ`. -/
theorem neg_inv_fouLimitingGram_mul_zero_transpose {d : ℕ} (H σ : ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) :
    -((fouLimitingGram H σ Γ)⁻¹ * (0 : Matrix (Fin d) (Fin d) ℝ))ᵀ = 0 := by
  rw [Matrix.mul_zero, Matrix.transpose_zero, neg_zero]

end MatrixLimits

/-! ### 2. Continuous and Discrete Rough Path Estimator Limit Reductions -/

section EstimatorReductions

private lemma tendsto_matrix_mul {ι : Type*} {l : Filter ι} {d : ℕ}
    {F G : ι → Matrix (Fin d) (Fin d) ℝ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hF : Tendsto F l (𝓝 A)) (hG : Tendsto G l (𝓝 B)) :
    Tendsto (fun x ↦ F x * G x) l (𝓝 (A * B)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ ↦
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i) k).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG k) j)

private lemma tendsto_neg_matrix_transpose {ι : Type*} {l : Filter ι} {d : ℕ}
    {F : ι → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hF : Tendsto F l (𝓝 A)) :
    Tendsto (fun x ↦ -(F x)ᵀ) l (𝓝 (-Aᵀ)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF j) i).neg

private lemma tendsto_neg_inv_mul_transpose_of_scaled_limits {ι : Type*} {l : Filter ι} {d : ℕ}
    {T : ι → ℝ} {G C : ι → Matrix (Fin d) (Fin d) ℝ} {L_gram L_cross : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsUnit L_gram) (hT : ∀ᶠ x in l, 0 < T x)
    (hG : Tendsto (fun x ↦ (T x)⁻¹ • G x) l (𝓝 L_gram))
    (hC : Tendsto (fun x ↦ (T x)⁻¹ • C x) l (𝓝 L_cross)) :
    Tendsto (fun x ↦ -((G x)⁻¹ * C x)ᵀ) l (𝓝 (-(L_gram⁻¹ * L_cross)ᵀ)) := by
  have hinv := tendsto_matrix_inv_of_isUnit hL hG
  have hprod := tendsto_neg_matrix_transpose (tendsto_matrix_mul hinv hC)
  have hdet_lim : Tendsto (fun x ↦ ((T x)⁻¹ • G x).det) l (𝓝 L_gram.det) :=
    tendsto_matrix_det_of_entry fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG i) j
  have hdet_ne : ∀ᶠ x in l, ((T x)⁻¹ • G x).det ≠ 0 :=
    hdet_lim.eventually_ne ((Matrix.isUnit_iff_isUnit_det L_gram).mp hL).ne_zero
  refine hprod.congr' ?_
  filter_upwards [hT, hdet_ne] with x hx_pos hdetx
  have hT_ne : T x ≠ 0 := hx_pos.ne'
  have hGx_det : IsUnit (G x).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hdetx
    rw [Matrix.det_smul, h0, mul_zero]
  have hinv_smul : ((T x)⁻¹ • G x)⁻¹ = T x • (G x)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hT_ne, one_smul,
      Matrix.nonsing_inv_mul _ hGx_det]
  rw [hinv_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hT_ne, one_smul]

/-- **Continuous rough path estimator limit reduction**: if `t⁻¹ • fouGramMatrix X t → L_gram`
(invertible) and `t⁻¹ • roughCrossIntegral X 𝕏 t → L_cross` as `t → ∞`, then
`roughPathEstimator X 𝕏 t → -(L_gram⁻¹ * L_cross)ᵀ`. -/
theorem tendsto_roughPathEstimator_of_limits {d : ℕ} {X : ℝ → Fin d → ℝ}
    {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} {L_gram L_cross : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsUnit L_gram)
    (hG : Tendsto (fun t : ℝ ↦ t⁻¹ • fouGramMatrix X t) atTop (𝓝 L_gram))
    (hC : Tendsto (fun t : ℝ ↦ t⁻¹ • roughCrossIntegral X 𝕏 t) atTop (𝓝 L_cross)) :
    Tendsto (fun t : ℝ ↦ roughPathEstimator X 𝕏 t) atTop (𝓝 (-(L_gram⁻¹ * L_cross)ᵀ)) :=
  (tendsto_neg_inv_mul_transpose_of_scaled_limits hL (eventually_gt_atTop (0 : ℝ)) hG hC).congr
    fun t ↦ (roughPathEstimator_def X 𝕏 t).symm

/-- **Discrete rough path estimator limit reduction**: if `n * h n → ∞`,
`(n * h n)⁻¹ • fouGramMatrix X (n * h n) → L_gram` (invertible), the empirical Gram
discretization error `(n * h n)⁻¹ • (fouGramMatrix X (n * h n) - discreteRoughGram X n (h n)) → 0`,
`(n * h n)⁻¹ • roughCrossIntegral X 𝕏 (n * h n) → L_cross`, and `(X, 𝕏)` is globally
Chen-multiplicative, then `discreteRoughPathEstimator X 𝕏 n (h n) → -(L_gram⁻¹ * L_cross)ᵀ`. -/
theorem tendsto_discreteRoughPathEstimator_of_limits {d : ℕ} {X : ℝ → Fin d → ℝ}
    {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} {h : ℕ → ℝ}
    {L_gram L_cross : Matrix (Fin d) (Fin d) ℝ} (hL : IsUnit L_gram)
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hG_cont : Tendsto (fun t : ℝ ↦ t⁻¹ • fouGramMatrix X t) atTop (𝓝 L_gram))
    (hG_disc : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h n)⁻¹ •
      (fouGramMatrix X ((n : ℝ) * h n) - discreteRoughGram X n (h n))) atTop (𝓝 0))
    (hC_cont : Tendsto (fun t : ℝ ↦ t⁻¹ • roughCrossIntegral X 𝕏 t) atTop (𝓝 L_cross))
    (hchen : RoughPath.IsChenMultiplicativeOn (RoughPath.matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (RoughPath.chordalIncrement X st, 𝕏 st)) Set.univ) :
    Tendsto (fun n : ℕ ↦ discreteRoughPathEstimator X 𝕏 n (h n)) atTop
      (𝓝 (-(L_gram⁻¹ * L_cross)ᵀ)) := by
  have hG_disc_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h n)⁻¹ • discreteRoughGram X n (h n))
      atTop (𝓝 L_gram) := by
    have hsub := (hG_cont.comp hnh_top).sub hG_disc
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← smul_sub, sub_sub_cancel]
  have hC_disc_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h n)⁻¹ • discreteRoughCross X 𝕏 n (h n))
      atTop (𝓝 L_cross) := by
    refine (hC_cont.comp hnh_top).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [discreteRoughCross_eq_roughCrossIntegral hchen n (h n)]
  exact (tendsto_neg_inv_mul_transpose_of_scaled_limits hL
    (hnh_top.eventually (eventually_gt_atTop (0 : ℝ))) hG_disc_lim hC_disc_lim).congr
    fun n ↦ (discreteRoughPathEstimator_def X 𝕏 n (h n)).symm

end EstimatorReductions

/-! ### 3. Concrete 1D/2D Drift Models, Positive-Definiteness, and High-Frequency Mesh Witness -/

section NumericalModels

/-- Drift matrix `Γ = !![2]` for the 1D fOU example (commented-out numerical study in
`fOU_ActaMS.tex`). -/
def example1DDrift : Matrix (Fin 1) (Fin 1) ℝ := !![2]

theorem example1DDrift_def : example1DDrift = !![2] := by rfl

@[simp, grind =]
theorem example1DDrift_apply (i j : Fin 1) : example1DDrift i j = 2 := by
  fin_cases i; fin_cases j; rfl

/-- Positive definiteness of the 1D drift matrix `example1DDrift`. -/
theorem posDef_example1DDrift : example1DDrift.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl))
    fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  have hquad : star x ⬝ᵥ (example1DDrift *ᵥ x) = 2 * x 0 ^ 2 := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [hquad]
  exact mul_pos zero_lt_two (sq_pos_of_ne_zero hx0)

/-- Drift matrix `Γ = !![1, 2; 2, 5]` for the 2D fOU example (commented-out numerical study in
`fOU_ActaMS.tex`). -/
def example2DDrift : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 5]

theorem example2DDrift_def : example2DDrift = !![1, 2; 2, 5] := by rfl

@[grind =]
theorem example2DDrift_apply (i j : Fin 2) :
    example2DDrift i j = ![![(1 : ℝ), 2], ![2, 5]] i j := by rfl

@[simp, grind =] theorem example2DDrift_zero_zero : example2DDrift 0 0 = 1 := by rfl
@[simp, grind =] theorem example2DDrift_zero_one : example2DDrift 0 1 = 2 := by rfl
@[simp, grind =] theorem example2DDrift_one_zero : example2DDrift 1 0 = 2 := by rfl
@[simp, grind =] theorem example2DDrift_one_one : example2DDrift 1 1 = 5 := by rfl

/-- Positive definiteness of the 2D drift matrix `example2DDrift`. -/
theorem posDef_example2DDrift : example2DDrift.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (example2DDrift *ᵥ x) = (x 0 + 2 * x 1) ^ 2 + x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hquad]
  have hne : (x 0 + 2 * x 1) ^ 2 + x 1 ^ 2 ≠ 0 := by
    intro h0
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  exact lt_of_le_of_ne (by positivity) hne.symm

/-- 1D discrete estimator specialization (commented-out numerical study in `fOU_ActaMS.tex`): when
`B 0 ω = 0`, the discrete rough path estimator for `example1DDrift` satisfies
`discreteRoughPathEstimator X 𝕏 n h 0 0 = discreteEstimator1DShift X 𝕏 n h -
𝕏 (0, h) 0 0 / discreteRoughGram X n h 0 0`. -/
theorem example1D_discreteRoughPathEstimator_eq {Ω : Type*} {B : ℝ → Ω → Fin 1 → ℝ}
    {ω : Ω} (hB0 : B 0 ω = 0) (𝕏 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ)
    {n : ℕ} (hn : 1 ≤ n) (h : ℝ) :
    let X : ℝ → Fin 1 → ℝ := fun r ↦ fouProcess example1DDrift 1 0 B r ω
    discreteRoughPathEstimator X 𝕏 n h 0 0 =
      discreteEstimator1DShift X 𝕏 n h - 𝕏 (0, h) 0 0 / discreteRoughGram X n h 0 0 :=
  discreteRoughPathEstimator_fin_one_eq_discreteEstimator1DShift_sub
    (X := fun r ↦ fouProcess example1DDrift 1 0 B r ω)
    (fouProcess_zero_time example1DDrift 1 0 hB0) 𝕏 hn h

/-- Continuous 2D estimator specialization (Eqs. (4.9)–(4.11) and commented-out numerical study
in `fOU_ActaMS.tex`). -/
theorem example2D_roughPathEstimator_apply {Ω : Type*} (B : ℝ → Ω → Fin 2 → ℝ) (ω : Ω)
    (𝕏 : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (i j : Fin 2) :
    let X : ℝ → Fin 2 → ℝ := fun r ↦ fouProcess example2DDrift 1 0 B r ω
    roughPathEstimator X 𝕏 t i j =
      -((fouGramMatrix X t).det⁻¹ *
        ((∫ s in (0 : ℝ)..t, X s (j + 1) ^ 2) * roughCrossIntegral X 𝕏 t j i -
          (∫ s in (0 : ℝ)..t, X s i * X s (i + 1)) * roughCrossIntegral X 𝕏 t (j + 1) i)) :=
  roughPathEstimator_fin_two_apply _ 𝕏 t i j

/-- Explicit high-frequency observation mesh `h_n = (n + 1)^(-15/16)` witnessing the hypotheses
of Theorem 5.1 with `β = 1 / 2` and `p = 8 / 7` for all
`H > 1 / 3`. -/
noncomputable def exampleHighFreqMesh (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(15 / 16 : ℝ))

theorem exampleHighFreqMesh_def :
    exampleHighFreqMesh = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(15 / 16 : ℝ)) := by rfl

@[simp, grind =]
theorem exampleHighFreqMesh_apply (n : ℕ) :
    exampleHighFreqMesh n = ((n : ℝ) + 1) ^ (-(15 / 16 : ℝ)) := by rfl

/-- Verification of all Theorem 5.1 rate hypotheses (`β = 1 / 2`, `p = 8 / 7`, `h_n > 0`,
`h_n → 0`, `n * h_n → ∞`, `n * h_n ^ p → 0`) for `exampleHighFreqMesh` whenever `1 / 3 < H`. -/
theorem exampleHighFreqMesh_spec {H : ℝ} (hH : 1 / 3 < H) :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    (1 < (8 / 7 : ℝ) ∧ (8 / 7 : ℝ) < (1 + H + (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) ∧
    (∀ n : ℕ, 0 < exampleHighFreqMesh n) ∧
    Tendsto exampleHighFreqMesh atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * exampleHighFreqMesh n) atTop atTop ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * exampleHighFreqMesh n ^ (8 / 7 : ℝ)) atTop (𝓝 0) := by
  have h_add_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨by norm_num, ⟨by norm_num, by rw [lt_div_iff₀ (by norm_num)]; linarith⟩, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [exampleHighFreqMesh_apply]
    exact Real.rpow_pos_of_pos (by positivity) _
  · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15 / 16)).comp h_add_top |>.congr
      fun n ↦ rfl
  · have h_lower : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 16 : ℝ))
        atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp h_add_top).const_mul_atTop
        (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ h_lower
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_half : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have hpow : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(15 / 16 : ℝ)) =
        ((n : ℝ) + 1) ^ (1 / 16 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one ((n : ℝ) + 1)]
      rw [← Real.rpow_add hpos]
      norm_num
    rw [exampleHighFreqMesh_apply]
    calc (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 16 : ℝ)
        = (1 / 2 : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(15 / 16 : ℝ))) := by rw [hpow]
      _ = ((1 / 2 : ℝ) * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (-(15 / 16 : ℝ)) := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) + 1) ^ (-(15 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_half (Real.rpow_nonneg hpos.le _)
  · have h_upper : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 14 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 14)).comp h_add_top
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) h_upper
    · rw [exampleHighFreqMesh_apply]
      positivity
    · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [exampleHighFreqMesh_apply, ← Real.rpow_mul hpos.le]
      have hmul : (-(15 / 16 : ℝ)) * (8 / 7 : ℝ) = -(15 / 14 : ℝ) := by norm_num
      have hpow : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(15 / 14 : ℝ)) =
          ((n : ℝ) + 1) ^ (-(1 / 14 : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one ((n : ℝ) + 1)]
        rw [← Real.rpow_add hpos]
        norm_num
      rw [hmul, ← hpow]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hpos.le _)

end NumericalModels

end Papers.arxiv_1803_11039
