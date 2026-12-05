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

public import PaperLib.Probability.RoughPath.GaussianLift
public import Papers.arxiv_1803_11039.DiscreteEstimatorReduction
public import Papers.arxiv_1803_11039.LevyAreaAsymptotics

import Mathlib.Analysis.Matrix.PosDef

/-!
# Strong Consistency of Continuous and High-Frequency Rough Path Estimators

This module completes the formalization of the rough path consistency theorems from Zhongmin Qian
and Xingcheng Xu, *"Lévy Area Analysis and Parameter Estimation for fOU Processes via Non-Geometric
Rough Path Theory"* (`arXiv:1803.11039v3`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Remark 2.1 Brownian Itô lift consistency**:
   `fbmItoStepTwo_half`, showing that at Hurst parameter `H = 1 / 2` the non-geometric Itô rough
   path lift differs from the Stratonovich lift by the classical scalar Itô correction
   `((1 / 2) * (t - s)) • 1` independently of the drift `Γ`.
2. **Proposition 4.4**:
   `ae_tendsto_inv_smul_fouRoughIntegralXDB_ito` and its `x₀ = 0` specialization
   `ae_tendsto_inv_smul_fouRoughIntegralXDB_ito_zero`, proving
   `t⁻¹ • ∫_0^t X_s ⊗ d_{R_1} B^{H,Itô} → 0` almost surely for `1 / 3 < H ≤ 1 / 2`.
3. **Corollary 4.5**:
   `ae_tendsto_inv_smul_fouRoughIntegralX_ito` and `ae_tendsto_inv_smul_fouRoughIntegralX_ito_zero`,
   proving `t⁻¹ • ∫_0^t X_s ⊗ d_{R_1} X → C_2(H) = -Γ C_1(H)` almost surely.
4. **Theorem 4.6 and Remark 4.7**:
   `ae_tendsto_roughPathEstimator_atTop` and `ae_tendsto_roughPathEstimator_zero_atTop` proving
   strong consistency `widehat{Γ}_t → Γ` almost surely under the Itô lift, contrasted with
   `ae_tendsto_roughPathEstimator_strat_atTop` showing `widehat{Γ}_t → 0` under the Stratonovich
   lift.
5. **Theorem 5.1**:
   `ae_tendsto_discreteRoughPathEstimator_atTop`, proving strong consistency `widetilde{Γ}_n → Γ`
   almost surely for the high-frequency discrete rough path estimator.
6. **Unconditional non-degenerate joint-hypothesis witness**:
   `nonvacuity_arxiv_1803_11039`, simultaneously realizing a probability space, two-sided fBM,
   canonical Gaussian geometric rough path lift, positive-definite 2D drift `example2DDrift`, and
   high-frequency mesh satisfying all Theorem 4.6 and Theorem 5.1 hypotheses and conclusions.

## Source correspondence

* `arXiv:1803.11039v3`, Section 2.2 (Remark 2.1, `fOU_ActaMS.tex:278–279`): `fbmItoStepTwo_half`.
* `arXiv:1803.11039v3`, Section 4.2.2 (Proposition 4.4, `fOU_ActaMS.tex:1439–1498`):
  `ae_tendsto_inv_smul_fouRoughIntegralXDB_ito`,
  `ae_tendsto_inv_smul_fouRoughIntegralXDB_ito_zero`.
* `arXiv:1803.11039v3`, Section 4.2.2 (Corollary 4.5, `fOU_ActaMS.tex:1501–1528`):
  `ae_tendsto_inv_smul_fouRoughIntegralX_ito`, `ae_tendsto_inv_smul_fouRoughIntegralX_ito_zero`.
* `arXiv:1803.11039v3`, Section 4.2.2 (Theorem 4.6, `fOU_ActaMS.tex:1531–1545`):
  `ae_tendsto_roughPathEstimator_atTop`, `ae_tendsto_roughPathEstimator_zero_atTop`.
* `arXiv:1803.11039v3`, Section 4.2.2 (Remark 4.7, `fOU_ActaMS.tex:1547–1556`):
  `ae_tendsto_roughPathEstimator_strat_atTop`.
* `arXiv:1803.11039v3`, Section 5 (Theorem 5.1, `fOU_ActaMS.tex:1627–1715`):
  `ae_tendsto_discreteRoughPathEstimator_atTop`.

## Formalization notes

* Non-degeneracy hypothesis `σ ≠ 0`: Section 1 (`fOU_ActaMS.tex:149`) specifies
  non-degenerate diffusion (`Σ = σ I` with `σ ≠ 0`). Theorem 4.6 and Theorem 5.1 explicitly carry
  `hσ : σ ≠ 0` so that `C_1(H) = fouLimitingGram H σ Γ` is invertible.
-/

public section

namespace Papers.arxiv_1803_11039

open Filter Matrix MeasureTheory RoughPath
open scoped Matrix.Norms.Frobenius Topology

/-! ### 1. Remark 2.1: Brownian Consistency of the Itô Lift -/

section BrownianConsistency

/-- **Remark 2.1**: at Hurst parameter `H = 1 / 2`, for all `0 ≤ s` and
`0 ≤ t`, the fOU-adapted Itô lift `fbmItoStepTwo (1 / 2) Γ 𝔹 (s, t)` equals
`𝔹 (s, t) - ((1 / 2) * (t - s)) • 1`, matching the standard Brownian Itô rough path lift
independently of the drift `Γ`. -/
theorem fbmItoStepTwo_half {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    fbmItoStepTwo (1 / 2) Γ 𝔹 (s, t) =
      𝔹 (s, t) - ((1 / 2 : ℝ) * (t - s)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [fbmItoStepTwo_apply, fouItoCorrection_half Γ ht, fouItoCorrection_half Γ hs, ← sub_smul,
    ← mul_sub]

end BrownianConsistency

/-! ### 2. Proposition 4.4 and Corollary 4.5 -/

section ItoIntegralLimits

private lemma fouProcess_apply_unit_at {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (B : ℝ → Ω → (Fin d → ℝ)) (r : ℝ) (ω : Ω) :
    fouProcess Γ S x₀ (fun u _ ↦ B u ω) r () = fouProcess Γ S x₀ B r ω := by
  simp only [fouProcess_apply]

private lemma fouProcess_zero_drift_diff {Ω : Type*} {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (r : ℝ) (ω : Ω) :
    fouProcess Γ (0 : Matrix (Fin d) (Fin d) ℝ) 0 B r ω = 0 := by
  simp only [fouProcess_apply, Matrix.mulVec_zero, Matrix.mul_zero, Matrix.zero_mulVec,
    add_zero, intervalIntegral.integral_zero, sub_zero]

private lemma fouRoughIntegralXDB_zero_sigma_zero {Ω : Type*} {d : ℕ} (H : ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ → Ω → (Fin d → ℝ))
    (𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (ω : Ω) :
    fouRoughIntegralXDB Γ ((0 : ℝ) • 1) 0 (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t = 0 := by
  have hfn : (fun u : ℝ ↦ matrixOuterProd (Fin d)
      (Γ.mulVec (fouProcess Γ 0 0 (fun r _ ↦ B r ω) u ())) (B u ω - B 0 ω)) =
      fun _ ↦ 0 := by
    funext u
    rw [fouProcess_apply_unit_at, fouProcess_zero_drift_diff, Matrix.mulVec_zero]
    ext i j
    simp
  have hzero : (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d)
      (Γ.mulVec (fouProcess Γ 0 0 (fun r _ ↦ B r ω) u ())) (B u ω - B 0 ω)) = 0 := by
    rw [hfn, intervalIntegral.integral_zero]
  rw [fouRoughIntegralXDB_apply, zero_smul, fouProcess_apply_unit_at, fouProcess_zero_drift_diff,
    fouCrossXB_apply, Matrix.zero_mul, zero_add, fouCrossDB_apply]
  dsimp only
  rw [hzero]
  simp_rw [fouProcess_apply_unit_at, fouProcess_zero_drift_diff]
  ext i j
  simp

/-- **Proposition 4.4**: for `1 / 3 < H ≤ 1 / 2`, symmetric
positive-definite drift `Γ`, nonzero diffusion `σ`, and arbitrary initial value `x₀`,
`t⁻¹ • ∫_0^t X_s ⊗ d_{R_1} B^{H,Itô} → 0` `P`-almost surely as `t → ∞`. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralXDB_ito {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) {σ : ℝ} (hσ : σ ≠ 0) (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
      t⁻¹ • fouRoughIntegralXDB Γ (σ • 1) x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t)
      atTop (𝓝 0) := by
  have hH0 : 0 < H := by linarith
  have hsymm : Γᵀ = Γ := Matrix.isHermitian_iff_isSymm.mp hΓ.isHermitian
  have h1 : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • fouRoughIntegralX
      (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω)
      (fouStepTwo Γ (σ • 1) x₀ (B · ω) (𝔹 · ω)) 0 t) atTop (𝓝 0) :=
    ae_tendsto_inv_smul_fouRoughIntegralX_strat hH3 hH1 hB h𝔹 hΓ σ x₀
  have h2 : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
      t⁻¹ • fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω) t)
      atTop (𝓝 (fouLimitingGram H σ Γ)) :=
    tendsto_inv_smul_fouGramMatrix_fouProcess hH0 hH1 hB hΓ σ x₀
  have h3 : Tendsto (fun t : ℝ ↦ t⁻¹ • (-(σ ^ 2 • fouItoCorrection H Γ t))) atTop
      (𝓝 (fouLimitingIto H σ Γ)) :=
    tendsto_div_neg_sq_smul_fouItoCorrection hH0 σ hΓ
  have hmul_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A * Γᵀ) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_apply k).comp (continuous_apply i :
        Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i))).mul continuous_const
  filter_upwards [h1, h2] with ω hω1 hω2
  have hω2_mul : Tendsto (fun t : ℝ ↦
      t⁻¹ • (fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω) t * Γᵀ))
      atTop (𝓝 (fouLimitingGram H σ Γ * Γᵀ)) := by
    refine ((hmul_cont.tendsto _).comp hω2).congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [Matrix.smul_mul]
  have hsum : Tendsto (fun t : ℝ ↦
      t⁻¹ • (σ • fouRoughIntegralXDB Γ (σ • 1) x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t))
      atTop (𝓝 (0 + fouLimitingGram H σ Γ * Γᵀ + fouLimitingIto H σ Γ)) := by
    refine ((hω1.add hω2_mul).add h3).congr fun t ↦ ?_
    rw [← smul_add, ← smul_add]
    congr 1
    let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedSpace
    let _ : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))
    have hcr := fou_rough_chain_rule_smul_one Γ σ x₀ (hB.continuous_paths ω) (hB.eval_zero ω)
      (𝔹 · ω) t
    have hshift := fouRoughIntegralXDB_fbmItoStepTwo hH0.ne' Γ (σ • 1) x₀ (B · ω) (𝔹 · ω) t
    have hX_cont : Continuous (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω) :=
      continuous_fouProcess Γ (σ • 1) x₀ (hB.continuous_paths ω)
    have hgram : fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω) t =
        ∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (fouProcess Γ (σ • 1) x₀ B s ω)
          (fouProcess Γ (σ • 1) x₀ B s ω) := by
      have hc : Continuous (fun s ↦ matrixOuterProd (Fin d) (fouProcess Γ (σ • 1) x₀ B s ω)
          (fouProcess Γ (σ • 1) x₀ B s ω)) :=
        (matrixOuterProdCLM d).continuous₂.comp (hX_cont.prodMk hX_cont)
      ext i j
      let entry : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact entry.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    simp_rw [fouProcess_apply_unit_at] at hcr
    rw [← hgram] at hcr
    rw [hshift, smul_sub, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq]
    have hσ_term : σ • fouRoughIntegralXDB Γ (σ • 1) x₀ (B · ω) (𝔹 · ω) t =
        fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω)
          (fouStepTwo Γ (σ • 1) x₀ (B · ω) (𝔹 · ω)) 0 t +
        fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω) t * Γᵀ := by
      rw [hcr, Matrix.neg_mul]; abel
    rw [hσ_term]; abel
  have hlim0 : (0 : Matrix (Fin d) (Fin d) ℝ) + fouLimitingGram H σ Γ * Γᵀ +
      fouLimitingIto H σ Γ = 0 := by
    rw [zero_add, hsymm, fouLimitingIto_eq_neg_mul_fouLimitingGram, commute_fouLimitingGram,
      add_neg_cancel]
  rw [hlim0] at hsum
  refine ((hsum.const_smul σ⁻¹).congr fun t ↦ ?_).trans_eq (congrArg 𝓝 (smul_zero σ⁻¹))
  rw [smul_comm σ⁻¹ t⁻¹, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hσ, mul_one]

/-- **Proposition 4.4** specialized to `x₀ = 0` for arbitrary `σ : ℝ`. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralXDB_ito_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
      t⁻¹ • fouRoughIntegralXDB Γ (σ • 1) 0 (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t)
      atTop (𝓝 0) := by
  by_cases hσ : σ = 0
  · subst hσ
    refine .of_forall fun ω ↦ tendsto_const_nhds.congr fun t ↦ ?_
    rw [fouRoughIntegralXDB_zero_sigma_zero, smul_zero]
  · exact ae_tendsto_inv_smul_fouRoughIntegralXDB_ito hH3 hH1 hB h𝔹 hΓ hσ 0

/-- **Corollary 4.5**: for `1 / 3 < H ≤ 1 / 2`, symmetric
positive-definite drift `Γ`, `σ : ℝ`, and arbitrary initial value `x₀`,
`t⁻¹ • ∫_0^t X_s ⊗ d_{R_1} X → C_2(H) = -Γ C_1(H)` `P`-almost surely under the Itô lift. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_ito {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (σ : ℝ) (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • fouRoughIntegralX
      (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω)
      (fouStepTwo Γ (σ • 1) x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω))) 0 t)
      atTop (𝓝 (fouLimitingIto H σ Γ)) := by
  have hH0 : 0 < H := by linarith
  have hstrat := ae_tendsto_inv_smul_fouRoughIntegralX_strat hH3 hH1 hB h𝔹 hΓ σ x₀
  have hcorr := tendsto_div_neg_sq_smul_fouItoCorrection hH0 σ hΓ
  filter_upwards [hstrat] with ω hω
  have hadd := hω.add hcorr
  rw [zero_add] at hadd
  refine hadd.congr fun t ↦ ?_
  have hshift := fouRoughIntegralX_fbmItoStepTwo_smul_one hH0.ne' σ Γ x₀ (B · ω) (𝔹 · ω) t
  simp_rw [fouProcess_apply_unit_at] at hshift
  rw [hshift, sub_eq_add_neg, smul_add]

/-- **Corollary 4.5** specialized to `x₀ = 0`. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_ito_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • fouRoughIntegralX
      (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω)
      (fouStepTwo Γ (σ • 1) 0 (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω))) 0 t)
      atTop (𝓝 (fouLimitingIto H σ Γ)) :=
  ae_tendsto_inv_smul_fouRoughIntegralX_ito hH3 hH1 hB h𝔹 hΓ σ 0

end ItoIntegralLimits

/-! ### 3. Theorem 4.6, Remark 4.7,
  and Theorem 5.1 -/

section StrongConsistency

/-- **Theorem 4.6**: strong consistency of the continuous rough path
estimator `widehat{Γ}_t → Γ` `P`-almost surely as `t → ∞` under the Itô rough path lift for
`1 / 3 < H ≤ 1 / 2`, symmetric positive-definite `Γ`, `σ ≠ 0`, and arbitrary `x₀`. -/
theorem ae_tendsto_roughPathEstimator_atTop {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) {σ : ℝ} (hσ : σ ≠ 0) (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ roughPathEstimator
      (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω)
      (fouStepTwo Γ (σ • 1) x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω))) t)
      atTop (𝓝 Γ) := by
  have hH0 : 0 < H := by linarith
  have hunit : IsUnit (fouLimitingGram H σ Γ) := (posDef_fouLimitingGram hH0 hσ hΓ).isUnit
  have hlim_eq := neg_inv_fouLimitingGram_mul_fouLimitingIto_transpose hH0 hσ hΓ
  filter_upwards [tendsto_inv_smul_fouGramMatrix_fouProcess hH0 hH1 hB hΓ σ x₀,
    ae_tendsto_inv_smul_fouRoughIntegralX_ito hH3 hH1 hB h𝔹 hΓ σ x₀] with ω hG hC
  exact (tendsto_roughPathEstimator_of_limits hunit hG (hC.congr fun t ↦ by
    rw [roughCrossIntegral_eq_fouRoughIntegralX])).trans_eq (congrArg 𝓝 hlim_eq)

/-- **Theorem 4.6** specialized to zero initial state `x₀ = 0`. -/
theorem ae_tendsto_roughPathEstimator_zero_atTop {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ roughPathEstimator
      (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω)
      (fouStepTwo Γ (σ • 1) 0 (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω))) t)
      atTop (𝓝 Γ) :=
  ae_tendsto_roughPathEstimator_atTop hH3 hH1 hB h𝔹 hΓ hσ 0

/-- **Remark 4.7**: when the continuous rough path estimator uses the Stratonovich rough path
lift `(B, 𝔹)` rather than the Itô lift, `widehat{Γ}_t → 0` `P`-almost surely as `t → ∞`. -/
theorem ae_tendsto_roughPathEstimator_strat_atTop {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) {σ : ℝ} (hσ : σ ≠ 0) (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ roughPathEstimator
      (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω)
      (fouStepTwo Γ (σ • 1) x₀ (B · ω) (𝔹 · ω)) t)
      atTop (𝓝 0) := by
  have hH0 : 0 < H := by linarith
  have hunit : IsUnit (fouLimitingGram H σ Γ) := (posDef_fouLimitingGram hH0 hσ hΓ).isUnit
  have hlim_eq := neg_inv_fouLimitingGram_mul_zero_transpose H σ Γ
  filter_upwards [tendsto_inv_smul_fouGramMatrix_fouProcess hH0 hH1 hB hΓ σ x₀,
    ae_tendsto_inv_smul_fouRoughIntegralX_strat hH3 hH1 hB h𝔹 hΓ σ x₀] with ω hG hC
  exact (tendsto_roughPathEstimator_of_limits hunit hG (hC.congr fun t ↦ by
    rw [roughCrossIntegral_eq_fouRoughIntegralX])).trans_eq (congrArg 𝓝 hlim_eq)

/-- **Theorem 5.1**: strong consistency of the high-frequency discrete
rough path estimator `widetilde{Γ}_n → Γ` `P`-almost surely as `n → ∞`, for `1 / 3 < H ≤ 1 / 2`,
symmetric positive-definite `Γ`, `σ ≠ 0`, `0 < β < 1`, `1 < p < (1 + H + β) / (1 + β)`, and
high-frequency mesh `h n > 0` with `h n → 0`, `n * h n → ∞`, and `n * h n ^ p → 0`. -/
theorem ae_tendsto_discreteRoughPathEstimator_atTop {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) {σ : ℝ} (hσ : σ ≠ 0)
    {β : ℝ} (hβ0 : 0 < β) (_hβ1 : β < 1) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < (1 + H + β) / (1 + β)) {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_lim : Tendsto h atTop (𝓝 0)) (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop)
    (hnhp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ p) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ discreteRoughPathEstimator
      (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω)
      (fouStepTwo Γ (σ • 1) 0 (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω))) n (h n))
      atTop (𝓝 Γ) := by
  have hH0 : 0 < H := by linarith
  have hunit : IsUnit (fouLimitingGram H σ Γ) := (posDef_fouLimitingGram hH0 hσ hΓ).isUnit
  have hlim_eq := neg_inv_fouLimitingGram_mul_fouLimitingIto_transpose hH0 hσ hΓ
  filter_upwards [tendsto_inv_smul_fouGramMatrix_fouProcess_zero hH0 hH1 hB hΓ σ,
    tendsto_inv_nh_mul_fouGramMatrix_sub_discreteRoughGram hH0 hH1 hB hΓ σ hβ0 hp1 hp2
      hh_pos hh_lim hnh_top hnhp_lim,
    ae_tendsto_inv_smul_fouRoughIntegralX_ito_zero hH3 hH1 hB h𝔹 hΓ σ] with ω hG hG_disc hC
  have hchen : RoughPath.IsChenMultiplicativeOn (RoughPath.matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (RoughPath.chordalIncrement (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω) st,
        fouStepTwo Γ (σ • 1) 0 (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) st)) Set.univ := by
    have hchen_base := (isChenMultiplicativeOn_fbmItoStepTwo_iff H Γ (B · ω) (𝔹 · ω)
      Set.univ).mpr (h𝔹.isChen ω)
    simpa only [funext (fun r ↦ fouProcess_apply_unit_at Γ (σ • 1) 0 B r ω)] using
      isChenMultiplicativeOn_fouStepTwo Γ (σ • 1) 0 (hB.continuous_paths ω) hchen_base
  exact (tendsto_discreteRoughPathEstimator_of_limits hunit hnh_top hG hG_disc
    (hC.congr fun t ↦ by rw [roughCrossIntegral_eq_fouRoughIntegralX]) hchen).trans_eq
    (congrArg 𝓝 hlim_eq)

end StrongConsistency

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section NonVacuity

/-- **Unconditional non-degenerate joint-hypothesis witness** for `arXiv:1803.11039v3`: for every
`H ∈ (1 / 3, 1 / 2]`, there exist a probability space `(Ω, P)`, a 2-dimensional two-sided
fractional Brownian motion `B`, and a canonical Gaussian geometric rough path lift `𝔹` satisfying
all standing hypotheses and conclusions of Theorem 4.6 and Theorem 5.1
on the positive-definite 2D drift `example2DDrift`, diffusion `σ = 1`, and
high-frequency mesh `exampleHighFreqMesh`. -/
theorem nonvacuity_arxiv_1803_11039 {H : ℝ} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ → Ω → Fin 2 → ℝ) (𝔹 : ℝ × ℝ → Ω → Matrix (Fin 2) (Fin 2) ℝ),
      ∃ (_hB : IsMultiDimTwoSidedFBM 2 H B P) (_hP : IsGaussianRoughProcess 2 H B P)
        (_h𝔹 : IsGaussianRoughPathLift 2 H B 𝔹 P),
        example2DDrift.PosDef ∧ (1 : ℝ) ≠ 0 ∧
        ((0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
          (1 < (8 / 7 : ℝ) ∧ (8 / 7 : ℝ) < (1 + H + (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) ∧
          (∀ n : ℕ, 0 < exampleHighFreqMesh n) ∧
          Tendsto exampleHighFreqMesh atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) * exampleHighFreqMesh n) atTop atTop ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) * exampleHighFreqMesh n ^ (8 / 7 : ℝ)) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ roughPathEstimator
          (fun r ↦ fouProcess example2DDrift ((1 : ℝ) • 1) 0 B r ω)
          (fouStepTwo example2DDrift ((1 : ℝ) • 1) 0 (B · ω)
            (fbmItoStepTwo H example2DDrift (𝔹 · ω))) t) atTop (𝓝 example2DDrift)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ discreteRoughPathEstimator
          (fun r ↦ fouProcess example2DDrift ((1 : ℝ) • 1) 0 B r ω)
          (fouStepTwo example2DDrift ((1 : ℝ) • 1) 0 (B · ω)
            (fbmItoStepTwo H example2DDrift (𝔹 · ω))) n (exampleHighFreqMesh n))
          atTop (𝓝 example2DDrift)) := by
  have hH0 : 0 < H := by linarith
  have hHle1 : H ≤ 1 := by linarith
  obtain ⟨Ω, mΩ, P, hP, B, hB⟩ := exists_isMultiDimTwoSidedFBM 2 hH0 hHle1
  have hProc : IsGaussianRoughProcess 2 H B P := hB.toIsGaussianRoughProcess hH3 hH1
  obtain ⟨𝔹, h𝔹⟩ := exists_isGaussianRoughPathLift hProc
  have hspec := exampleHighFreqMesh_spec hH3
  have hcont := ae_tendsto_roughPathEstimator_zero_atTop hH3 hH1 hB h𝔹 posDef_example2DDrift
    (one_ne_zero : (1 : ℝ) ≠ 0)
  have hdisc := ae_tendsto_discreteRoughPathEstimator_atTop hH3 hH1 hB h𝔹 posDef_example2DDrift
    (one_ne_zero : (1 : ℝ) ≠ 0) hspec.1.1 hspec.1.2 hspec.2.1.1 hspec.2.1.2
    (Eventually.of_forall hspec.2.2.1) hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2
  exact ⟨Ω, mΩ, P, hP, B, 𝔹, hB, hProc, h𝔹, posDef_example2DDrift, one_ne_zero, hspec, hcont,
    hdisc⟩

end NonVacuity

end Papers.arxiv_1803_11039
