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

public import Papers.arxiv_1804_09991.JointModel

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# General `C^k` Mollification Compactness and Weak-Limit Helper Lemmas (Section 3 & Appendix B)

This module provides the higher-order mollification compactness lemma of Appendix B (`Lemma B.1`)
and weak-limit / lower-semicontinuity helper lemmas used in the proof of Theorem 3.1
(`arXiv:1804.09991v2`, `Tovey et al., 2018`); the genuine coupled Theorem 3.1 lives in
`Papers.arxiv_1804_09991.CoupledJointModel`:

1. **Higher-order mollification compactness (`C^k` for all `k : ℕ`, Appendix B, Lemma B.1)**:
   * `Papers.arxiv_1804_09991.dirDerivFun` and `Papers.arxiv_1804_09991.iterDirDerivFun`:
     directional and iterated directional derivatives of compactly supported smooth mollifiers.
   * `Papers.arxiv_1804_09991.fderiv_convolution_apply` and
     `Papers.arxiv_1804_09991.iteratedFDeriv_convolution_apply`: differentiation under the
     integral sign for `w ⋆ φ`.
   * `Papers.arxiv_1804_09991.tendstoUniformlyOn_iteratedFDeriv_convolution`: uniform
     convergence of all derivatives `iteratedFDeriv ℝ m (w_n ⋆ φ)` (`m ≤ k`) on compact sets.
2. **Convergence of weighted divergence under `C¹` tensor convergence**:
   * `Papers.arxiv_1804_09991.tendstoUniformlyOn_weightedDiv_of_tendstoUniformlyOn_C1`.
3. **Weak-limit and lower-semicontinuity helpers**:
   * `Papers.arxiv_1804_09991.bounded_linear_norm_sq_sub_le_liminf_of_weak` and
     `Papers.arxiv_1804_09991.ofReal_bounded_linear_norm_sq_sub_le_liminf_of_weak`.
   * `Papers.arxiv_1804_09991.dtvOn_le_liminf_of_tendsto_weightedDiv_L2`.
   * `Papers.arxiv_1804_09991.weak_limit_nonneg_of_frequently_nonneg`,
     `Papers.arxiv_1804_09991.weak_limit_totalVariationOn_le_liminf`,
     `Papers.arxiv_1804_09991.continuous_weightedDiv_of_contDiff`,
     `Papers.arxiv_1804_09991.ofReal_lp2_norm_sq`,
     `Papers.arxiv_1804_09991.ofReal_norm_sq_le_liminf_of_tendsto_inner`, and
     `Papers.arxiv_1804_09991.continuousLinearMap_tendsto_inner_of_weak`.

All proofs use standard Lean axioms only.
-/

@[expose] public section

namespace Papers.arxiv_1804_09991

open Filter MeasureTheory Metric Set TopologicalSpace Topology TestFunction
open scoped ContDiff Convolution Distributions ENNReal Matrix NNReal Pointwise
  RealInnerProductSpace Topology

/-! ### 1. Higher-Order Mollification Compactness (`C^k` for all `k : ℕ`, Lemma B.1) -/

section MollificationCk

/-- Directional derivative `y ↦ Dφ(y)(h)` of `φ : ℝ² → ℝ` along `h ∈ ℝ²`. -/
noncomputable def dirDerivFun (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ φ y h

theorem contDiff_dirDerivFun {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (h : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (dirDerivFun φ h) :=
  (hφ.fderiv_right le_rfl).clm_apply contDiff_const

theorem tsupport_dirDerivFun_subset (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) :
    tsupport (dirDerivFun φ h) ⊆ tsupport φ := by
  refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport φ)
  by_contra hy_not
  have hev : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy_not
  have hf0 : dirDerivFun φ h y = 0 := by
    simp [dirDerivFun, hev.fderiv_eq]
  exact hy hf0

theorem hasCompactSupport_dirDerivFun {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cs : HasCompactSupport φ) (h : EuclideanSpace ℝ (Fin 2)) :
    HasCompactSupport (dirDerivFun φ h) :=
  HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact
    ((subset_tsupport _).trans (tsupport_dirDerivFun_subset φ h))

theorem exists_lipschitzWith_dirDerivFun {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (h : EuclideanSpace ℝ (Fin 2)) :
    ∃ L : ℝ≥0, LipschitzWith L (dirDerivFun φ h) := by
  let ψ := dirDerivFun φ h
  have hψ_cd : ContDiff ℝ 1 ψ := (contDiff_dirDerivFun hφ h).of_le (by simp)
  have hψ_cs : HasCompactSupport ψ := hasCompactSupport_dirDerivFun hφ_cs h
  obtain ⟨C₀, hC₀⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn
    (hψ_cd.continuous_fderiv one_ne_zero).norm.continuousOn
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right C₀ 0
  have hbound : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ ψ z‖ ≤ C := by
    intro z
    by_cases hz : z ∈ tsupport ψ
    · have h1 : ‖fderiv ℝ ψ z‖ ≤ C₀ := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC₀ z hz
      exact h1.trans (le_max_left C₀ 0)
    · have hev : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
      simp [hev.fderiv_eq, hC]
  refine ⟨⟨C, hC⟩, ?_⟩
  refine lipschitzWith_of_nnNorm_fderiv_le (hψ_cd.differentiable one_ne_zero) fun z ↦ ?_
  change ‖fderiv ℝ ψ z‖ ≤ C
  exact hbound z

/-- Differentiation under the convolution integral for `w ⋆ φ` when `w` is locally integrable
and `φ ∈ C_c^∞(ℝ², ℝ)`. -/
theorem hasFDerivAt_convolution_right
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : LocallyIntegrable w volume)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cs : HasCompactSupport φ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ)
      (∫ z : EuclideanSpace ℝ (Fin 2), w z • fderiv ℝ φ (x - z)) x := by
  obtain ⟨R₀, hR₀⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn continuous_norm.continuousOn
  let Rφ : ℝ := max R₀ 0
  have hRφ : ∀ y ∈ tsupport φ, ‖y‖ ≤ Rφ := by
    intro y hy
    have h1 : ‖y‖ ≤ R₀ := by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hR₀ y hy
    exact h1.trans (le_max_left R₀ 0)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨M₀, hM₀⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn
    (hφ1.continuous_fderiv one_ne_zero).norm.continuousOn
  let Mf : ℝ := max M₀ 0
  have hMf_nonneg : 0 ≤ Mf := le_max_right M₀ 0
  have hMf : ∀ y : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ φ y‖ ≤ Mf := by
    intro y
    by_cases hy : y ∈ tsupport φ
    · have h1 : ‖fderiv ℝ φ y‖ ≤ M₀ := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₀ y hy
      exact h1.trans (le_max_left M₀ 0)
    · have hev : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      simp [hev.fderiv_eq, hMf_nonneg]
  let Kz : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall x (1 + Rφ)
  have hKz_comp : IsCompact Kz := isCompact_closedBall x (1 + Rφ)
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ :=
    Kz.indicator (fun z ↦ Mf * |w z|)
  have hbound_int : Integrable bound volume :=
    IntegrableOn.integrable_indicator ((hw.integrableOn_isCompact hKz_comp).norm.const_mul Mf)
      hKz_comp.measurableSet
  have hmeas_at : ∀ x' : EuclideanSpace ℝ (Fin 2),
      AEStronglyMeasurable (fun z ↦ w z * φ (x' - z)) volume := fun x' ↦
    hw.aestronglyMeasurable.mul
      (hφ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint_x : Integrable (fun z ↦ w z * φ (x - z)) volume := by
    have hcs : HasCompactSupport (fun z ↦ φ (x - z)) :=
      hφ_cs.comp_homeomorph (Homeomorph.subLeft x)
    have hcont : Continuous (fun z ↦ φ (x - z)) :=
      hφ.continuous.comp (continuous_const.sub continuous_id)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((hw.integrableOn_isCompact hcs.isCompact).mul_continuousOn hcont.continuousOn hcs.isCompact)
      fun z hzt ↦ by simp [image_eq_zero_of_notMem_tsupport hzt]
  have hmeas_deriv : AEStronglyMeasurable (fun z ↦ w z • fderiv ℝ φ (x - z)) volume :=
    hw.aestronglyMeasurable.smul
      ((hφ1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_deriv : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun y ↦ w z * φ (y - z)) (w z • fderiv ℝ φ (x' - z)) x' := by
    intro z x' _
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y - z))
        (fderiv ℝ φ (x' - z)) x' :=
      ((hφ1.differentiable one_ne_zero (x' - z)).hasFDerivAt).comp x'
        ((hasFDerivAt_id x').sub_const z)
    simpa [smul_eq_mul] using hd1.const_mul (w z)
  have hF_bound : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ x' ∈ Metric.ball x 1,
      ‖w z • fderiv ℝ φ (x' - z)‖ ≤ bound z := by
    intro z x' hx'
    by_cases hmem : x' - z ∈ tsupport φ
    · have hzKz : z ∈ Kz := by
        rw [mem_closedBall, dist_eq_norm]
        have hx'x : ‖x' - x‖ ≤ 1 := by rw [← dist_eq_norm]; exact (mem_ball.1 hx').le
        calc ‖z - x‖ = ‖(x' - x) - (x' - z)‖ := by congr 1; abel
          _ ≤ ‖x' - x‖ + ‖x' - z‖ := norm_sub_le _ _
          _ ≤ 1 + Rφ := add_le_add hx'x (hRφ _ hmem)
      simp only [bound, Set.indicator_of_mem hzKz, norm_smul, Real.norm_eq_abs]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hMf _) (abs_nonneg _)
    · have hev : φ =ᶠ[𝓝 (x' - z)] 0 := notMem_tsupport_iff_eventuallyEq.1 hmem
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, smul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall hmeas_at)
    hint_x
    hmeas_deriv
    (ae_of_all _ hF_bound)
    hbound_int
    (ae_of_all _ hF_deriv)
  convert hmain using 1
  ext y
  simp [convolution_def, ContinuousLinearMap.lsmul_apply]

theorem fderiv_convolution_apply
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : LocallyIntegrable w volume)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cs : HasCompactSupport φ) (x h : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x h =
      (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (dirDerivFun φ h)) x := by
  rw [(hasFDerivAt_convolution_right hw hφ hφ_cs x).fderiv]
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨M₀, hM₀⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn
    (hφ1.continuous_fderiv one_ne_zero).norm.continuousOn
  let Mf : ℝ := max M₀ 0
  have hMf : ∀ y : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ φ y‖ ≤ Mf := by
    intro y
    by_cases hy : y ∈ tsupport φ
    · have h1 : ‖fderiv ℝ φ y‖ ≤ M₀ := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₀ y hy
      exact h1.trans (le_max_left M₀ 0)
    · have hev : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right M₀ 0
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ w z • fderiv ℝ φ (x - z)) volume := by
    have hcs : HasCompactSupport (fun z ↦ fderiv ℝ φ (x - z)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hφ_cs.comp_homeomorph (Homeomorph.subLeft x)).isCompact fun z hz ↦ ?_
      by_contra hzt
      have hev_comp : (fun y ↦ φ (x - y)) =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hzt
      have hev : φ =ᶠ[𝓝 (x - z)] 0 := by
        have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ x - y) (x - z) :=
          (continuous_const.sub continuous_id).continuousAt
        have h1 := hev_comp.comp_tendsto (by simpa using hc.tendsto)
        exact h1.mono fun y hy ↦ by simpa [sub_sub_cancel] using hy
      exact hz (by simp [hev.fderiv_eq])
    refine (IntegrableOn.integrable_indicator
      ((hw.integrableOn_isCompact hcs.isCompact).norm.const_mul Mf)
      hcs.isCompact.measurableSet).mono'
      (hw.aestronglyMeasurable.smul
        ((hφ1.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
      ?_
    filter_upwards with z
    by_cases hzt : z ∈ tsupport (fun z ↦ fderiv ℝ φ (x - z))
    · simp only [Set.indicator_of_mem hzt, norm_smul, Real.norm_eq_abs]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hMf _) (abs_nonneg _)
    · have hev : (fun z ↦ fderiv ℝ φ (x - z)) =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hzt
      have h0 : fderiv ℝ φ (x - z) = 0 := hev.eq_of_nhds
      rw [h0, smul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_apply,
    smul_eq_mul, dirDerivFun]

/-- Iterated directional derivative of `φ : ℝ² → ℝ` along `v : Fin m → ℝ²`. -/
noncomputable def iterDirDerivFun :
    (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin 2)) →
    (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ)
  | 0, _, φ => φ
  | m + 1, v, φ => dirDerivFun (iterDirDerivFun m (Fin.tail v) φ) (v 0)

theorem contDiff_iterDirDerivFun {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (iterDirDerivFun m v φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih => exact contDiff_dirDerivFun (ih (Fin.tail v)) (v 0)

theorem tsupport_iterDirDerivFun_subset (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    tsupport (iterDirDerivFun m v φ) ⊆ tsupport φ := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih => exact (tsupport_dirDerivFun_subset _ _).trans (ih (Fin.tail v))

theorem hasCompactSupport_iterDirDerivFun {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cs : HasCompactSupport φ) (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    HasCompactSupport (iterDirDerivFun m v φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact
    ((subset_tsupport _).trans (tsupport_iterDirDerivFun_subset φ m v))

theorem iteratedFDeriv_convolution_apply
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : LocallyIntegrable w volume)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cs : HasCompactSupport φ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ m (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x v =
      (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (iterDirDerivFun m v φ)) x := by
  have hconv_cd : ContDiff ℝ (⊤ : ℕ∞) (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) :=
    HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) hφ_cs hw hφ
  induction m generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply, iterDirDerivFun]
  | succ m ih =>
    have hdiff_m : DifferentiableAt ℝ
        (iteratedFDeriv ℝ m (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ)) x :=
      hconv_cd.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m)) x
    rw [hdiff_m.iteratedFDeriv_succ_apply_left']
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        iteratedFDeriv ℝ m (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y (Fin.tail v)) =
        (w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (iterDirDerivFun m (Fin.tail v) φ)) := by
      ext y; exact ih y (Fin.tail v)
    rw [hfun]
    exact fderiv_convolution_apply hw (contDiff_iterDirDerivFun hφ m (Fin.tail v))
      (hasCompactSupport_iterDirDerivFun hφ_cs m (Fin.tail v)) x (v 0)

/-- Standard basis tuple `i ↦ e_{α(i)}` in `ℝ²` indexed by `α : Fin m → Fin 2`. -/
noncomputable def fin2BasisTuple {m : ℕ} (α : Fin m → Fin 2) :
    Fin m → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ EuclideanSpace.single (α i) 1

private lemma multilinear_eval_fin2_expansion {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin 2)) :
    M u = ∑ α : Fin m → Fin 2,
      (∏ i : Fin m, (u i).ofLp (α i)) * M (fin2BasisTuple α) := by
  have hvec : ∀ i : Fin m, u i = ∑ j : Fin 2, (u i).ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    intro i; ext a; fin_cases a <;> simp [Fin.sum_univ_two]
  have hexp : M (fun i ↦ ∑ j : Fin 2, (u i).ofLp j • EuclideanSpace.single j (1 : ℝ)) =
      ∑ α : Fin m → Fin 2, (∏ i : Fin m, (u i).ofLp (α i)) * M (fin2BasisTuple α) := by
    rw [M.map_sum_finset (fun i (j : Fin 2) ↦ (u i).ofLp j • EuclideanSpace.single j (1 : ℝ))
      (fun _ ↦ (Finset.univ : Finset (Fin 2)))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change M (fun i ↦ (u i).ofLp (α i) • fin2BasisTuple α i) = _
    rw [M.map_smul_univ (fun i ↦ (u i).ofLp (α i)) (fin2BasisTuple α)]
    simp [smul_eq_mul]
  calc M u = M (fun i ↦ ∑ j : Fin 2, (u i).ofLp j • EuclideanSpace.single j (1 : ℝ)) :=
        congrArg M (funext hvec)
    _ = ∑ α : Fin m → Fin 2, (∏ i : Fin m, (u i).ofLp (α i)) * M (fin2BasisTuple α) := hexp

private lemma norm_multilinear_le_sum_fin2 {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) ℝ) :
    ‖M‖ ≤ ∑ α : Fin m → Fin 2, |M (fin2BasisTuple α)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun u ↦ ?_
  rw [Real.norm_eq_abs, multilinear_eval_fin2_expansion]
  calc |∑ α : Fin m → Fin 2, (∏ i : Fin m, (u i).ofLp (α i)) * M (fin2BasisTuple α)|
    _ ≤ ∑ α : Fin m → Fin 2,
          |(∏ i : Fin m, (u i).ofLp (α i)) * M (fin2BasisTuple α)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α : Fin m → Fin 2, |M (fin2BasisTuple α)| * ∏ i : Fin m, ‖u i‖ := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [abs_mul, Finset.abs_prod, mul_comm]
        gcongr with i _
        exact PiLp.norm_apply_le (u i) (α i)
    _ = (∑ α : Fin m → Fin 2, |M (fin2BasisTuple α)|) * ∏ i : Fin m, ‖u i‖ := by
        rw [← Finset.sum_mul]

/-- **Appendix B, Lemma B.1 for arbitrary `k : ℕ` (`w_n ⋆ φ → w₀ ⋆ φ` in `C^k(K, ℝ)`)**:
if `K ⊂ ℝ²` is compact, `φ ∈ C_c^∞(ℝ², ℝ)`, `w_n` have uniformly bounded `L¹`-norm on
`K - tsupport φ`, and `(w_n ⋆ ψ) x → (w₀ ⋆ ψ) x` pointwise on `K` for every `ψ ∈ C_c^∞(ℝ², ℝ)`
with `tsupport ψ ⊆ tsupport φ`, then for every `m ≤ k`, `iteratedFDeriv ℝ m (w_n ⋆ φ)` converges
uniformly on `K` to `iteratedFDeriv ℝ m (w₀ ⋆ φ)`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_convolution
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cs : HasCompactSupport φ)
    {w : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {w₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_loc : ∀ n, LocallyIntegrable (w n) volume)
    (hw₀_loc : LocallyIntegrable w₀ volume)
    {W : ℝ} (hW_nonneg : 0 ≤ W)
    (hW : ∀ n, ∫ z in K - tsupport φ, |w n z| ≤ W)
    (hpt_all : ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ tsupport φ →
      ∀ x ∈ K, Tendsto (fun n ↦ (w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x)
        atTop (𝓝 ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x)))
    (k : ℕ) :
    ∀ m ≤ k, TendstoUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ m (w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ))
      (iteratedFDeriv ℝ m (w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ)) atTop K := by
  intro m _
  have hcomp_unif : ∀ α : Fin m → Fin 2,
      TendstoUniformlyOn
        (fun n ↦ (w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (iterDirDerivFun m (fin2BasisTuple α) φ)))
        (w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (iterDirDerivFun m (fin2BasisTuple α) φ)) atTop K := by
    intro α
    let ψ := iterDirDerivFun m (fin2BasisTuple α) φ
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_iterDirDerivFun hφ m (fin2BasisTuple α)
    have hψ_cs : HasCompactSupport ψ := hasCompactSupport_iterDirDerivFun hφ_cs m (fin2BasisTuple α)
    have hψ_sub : tsupport ψ ⊆ tsupport φ := tsupport_iterDirDerivFun_subset φ m (fin2BasisTuple α)
    have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
    obtain ⟨M₀, hM₀⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn
      (hψ1.continuous_fderiv one_ne_zero).norm.continuousOn
    let Mψ : ℝ := max M₀ 0
    have hMψ : 0 ≤ Mψ := le_max_right M₀ 0
    have hψ_lip : LipschitzWith (⟨Mψ, hMψ⟩ : ℝ≥0) ψ := by
      refine lipschitzWith_of_nnNorm_fderiv_le (hψ1.differentiable one_ne_zero) fun z ↦ ?_
      change ‖fderiv ℝ ψ z‖ ≤ Mψ
      by_cases hz : z ∈ tsupport ψ
      · have h1 : ‖fderiv ℝ ψ z‖ ≤ M₀ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM₀ z hz
        exact h1.trans (le_max_left M₀ 0)
      · have hev : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
        simp [hev.fderiv_eq, hMψ]
    have hW_ψ : ∀ n, ∫ z in K - tsupport ψ, |w n z| ≤ W := by
      intro n
      have hsub : K - tsupport ψ ⊆ K - tsupport φ :=
        Set.sub_subset_sub_left hψ_sub
      have hK_sub_comp : IsCompact (K - tsupport φ) := by
        have heq : K - tsupport φ =
            (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 - p.2) ''
              (K ×ˢ tsupport φ) := by
          ext z
          simp [Set.mem_sub]
        rw [heq]
        exact (hK.prod hφ_cs.isCompact).image (continuous_fst.sub continuous_snd)
      exact (setIntegral_mono_set ((hw_loc n).integrableOn_isCompact hK_sub_comp).norm
        (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub)).trans (hW n)
    exact tendstoUniformlyOn_convolution_of_tendsto_apply hK hψ_cd.continuous hψ_cs
      hψ_lip hw_loc hW_nonneg hW_ψ (hpt_all ψ hψ_cd hψ_cs hψ_sub)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let Nα : ℝ := (Fintype.card (Fin m → Fin 2) : ℝ) + 1
  have hNα_pos : 0 < Nα := by positivity
  have hev_all : ∀ᶠ n in atTop, ∀ α : Fin m → Fin 2, ∀ x ∈ K,
      dist ((w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (iterDirDerivFun m (fin2BasisTuple α) φ)) x)
        ((w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (iterDirDerivFun m (fin2BasisTuple α) φ)) x) < ε / Nα :=
    eventually_all.2 fun α ↦ Metric.tendstoUniformlyOn_iff.1 (hcomp_unif α) (ε / Nα)
      (div_pos hε hNα_pos)
  filter_upwards [hev_all] with n hn x hxK
  rw [dist_eq_norm]
  have hnorm_le := norm_multilinear_le_sum_fin2
    (iteratedFDeriv ℝ m (w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x -
      iteratedFDeriv ℝ m (w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
  calc ‖iteratedFDeriv ℝ m (w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x -
        iteratedFDeriv ℝ m (w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x‖
    _ ≤ ∑ α : Fin m → Fin 2,
          |(iteratedFDeriv ℝ m (w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x -
            iteratedFDeriv ℝ m (w n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
            (fin2BasisTuple α)| := hnorm_le
    _ ≤ ∑ _α : Fin m → Fin 2, (ε / Nα) := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [sub_apply,
          iteratedFDeriv_convolution_apply (w := w n) (hw_loc n) hφ hφ_cs m x (fin2BasisTuple α),
          iteratedFDeriv_convolution_apply hw₀_loc hφ hφ_cs m x (fin2BasisTuple α),
          ← Real.dist_eq]
        exact (hn α x hxK).le
    _ = (Fintype.card (Fin m → Fin 2) : ℝ) * (ε / Nα) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hNα_pos]
        dsimp [Nα]
        nlinarith

end MollificationCk

/-! ### 2. Convergence of Weighted Divergence under `C¹` Tensor Convergence -/

section WeightedDivConvergence

private lemma weightedDiv_eq_sum {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hA : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ A y j i) x)
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) :
    weightedDiv A φ x =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (A x j i * fderiv ℝ (fun y ↦ (φ y).ofLp j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ A y j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j) := by
  rw [weightedDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmulvec :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Matrix.transpose (A y)).mulVec (φ y).ofLp i) =
      fun y ↦ ∑ j : Fin 2, A y j i * (φ y).ofLp j := by
    ext y
    simp [Matrix.mulVec, dotProduct]
  rw [hmulvec]
  have hφ_diff :
      ∀ j : Fin 2, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (φ y).ofLp j) x := by
    intro j
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).differentiableAt).comp x
      (φ.contDiff.differentiable (by simp) x)
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ A y j i * (φ y).ofLp j)
        (A x j i • fderiv ℝ (fun y ↦ (φ y).ofLp j) x +
          (φ x).ofLp j • fderiv ℝ (fun y ↦ A y j i) x) x := by
    intro j _
    have hprod := (hA i j).hasFDerivAt.mul (hφ_diff j).hasFDerivAt
    refine hprod.congr_fderiv ?_
    ext h
    simp [add_comm]
  have hsum := HasFDerivAt.sum hterm
  have hsum_fn : (∑ j : Fin 2, fun y : EuclideanSpace ℝ (Fin 2) ↦ A y j i * (φ y).ofLp j) =
      fun y ↦ ∑ j : Fin 2, A y j i * (φ y).ofLp j := by
    ext y
    simp
  rw [hsum_fn] at hsum
  rw [hsum.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Uniform convergence of `weightedDiv (A n) φ → weightedDiv A₀ φ` under `C¹` convergence of
`A n → A₀` on `tsupport φ`** (used in Theorem 3.1 / Appendix B eq. (664)). -/
theorem tendstoUniformlyOn_weightedDiv_of_tendstoUniformlyOn_C1
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {A : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hA_diff : ∀ n (i j : Fin 2), Differentiable ℝ (fun y ↦ A n y j i))
    (hA₀_diff : ∀ i j : Fin 2, Differentiable ℝ (fun y ↦ A₀ y j i))
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)))
    (hA_unif : ∀ i j : Fin 2,
      TendstoUniformlyOn (fun n y ↦ A n y j i) (fun y ↦ A₀ y j i) atTop (tsupport φ))
    (hdA_unif : ∀ i j : Fin 2,
      TendstoUniformlyOn (fun n y ↦ fderiv ℝ (fun z ↦ A n z j i) y)
        (fun y ↦ fderiv ℝ (fun z ↦ A₀ z j i) y) atTop (tsupport φ)) :
    TendstoUniformlyOn (fun n ↦ weightedDiv (A n) φ) (weightedDiv A₀ φ) atTop (tsupport φ) := by
  set K := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  have hφ_cont : ∀ j : Fin 2, Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ (φ y).ofLp j) := by
    intro j
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous.comp φ.continuous
  have hdφ_cont : ∀ (i j : Fin 2),
      Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z ↦ (φ z).ofLp j) y (EuclideanSpace.single i 1)) := by
    intro i j
    have hcd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ (φ z).ofLp j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff).comp (φ.contDiff.of_le (by simp))
    exact ((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hφ_bdd : ∀ j : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |(φ x).ofLp j| ≤ M := by
    intro j
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hφ_cont j).continuousOn
    exact ⟨max M₀ 0, le_max_right _ _, fun x hx ↦
      (Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_max_left _ _)⟩
  have hdφ_bdd : ∀ (i j : Fin 2), ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K,
      |fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1)| ≤ M := by
    intro i j
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hdφ_cont i j).continuousOn
    exact ⟨max M₀ 0, le_max_right _ _, fun x hx ↦
      (Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_max_left _ _)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hterm_unif : ∀ (i j : Fin 2), ∀ᶠ n in atTop, ∀ x ∈ K,
      |(A₀ x j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j) -
       (A n x j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j)| < ε / 8 := by
    intro i j
    obtain ⟨M1, hM1_0, hM1⟩ := hdφ_bdd i j
    obtain ⟨M2, hM2_0, hM2⟩ := hφ_bdd j
    let C1 := M1 + 1
    let C2 := M2 + 1
    have hC1 : 0 < C1 := by positivity
    have hC2 : 0 < C2 := by positivity
    have h1 := Metric.tendstoUniformlyOn_iff.1 (hA_unif i j) (ε / (16 * C1)) (by positivity)
    have h2 := Metric.tendstoUniformlyOn_iff.1 (hdA_unif i j) (ε / (16 * C2)) (by positivity)
    filter_upwards [h1, h2] with n hn1 hn2 x hx
    have ha_le : |A₀ x j i - A n x j i| ≤ ε / (16 * C1) := by
      simpa [Real.dist_eq] using (hn1 x hx).le
    have hda_le : |fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1)| ≤ ε / (16 * C2) := by
      have hop := (hn2 x hx).le
      rw [dist_eq_norm] at hop
      calc |fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1)|
        _ = ‖(fderiv ℝ (fun z ↦ A₀ z j i) x - fderiv ℝ (fun z ↦ A n z j i) x)
              (EuclideanSpace.single i 1)‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ (fun z ↦ A₀ z j i) x - fderiv ℝ (fun z ↦ A n z j i) x‖ *
              ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            (fderiv ℝ (fun z ↦ A₀ z j i) x - fderiv ℝ (fun z ↦ A n z j i) x).le_opNorm _
        _ ≤ (ε / (16 * C2)) * 1 := by
              have hsing : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
              rw [hsing]
              exact mul_le_mul_of_nonneg_right hop zero_le_one
        _ = ε / (16 * C2) := mul_one _
    have hid :
        (A₀ x j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j) -
         (A n x j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j) =
        (A₀ x j i - A n x j i) * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1) +
          (fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1)) * (φ x).ofLp j := by
      ring
    rw [hid]
    calc |(A₀ x j i - A n x j i) * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1) +
          (fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1)) * (φ x).ofLp j|
      _ ≤ |(A₀ x j i - A n x j i) * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1)| +
          |(fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1)) * (φ x).ofLp j| :=
          abs_add_le _ _
      _ = |A₀ x j i - A n x j i| * |fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1)| +
          |fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1)| * |(φ x).ofLp j| := by
          rw [abs_mul, abs_mul]
      _ ≤ (ε / (16 * C1)) * M1 + (ε / (16 * C2)) * M2 := by
          gcongr
          · exact hM1 x hx
          · exact hM2 x hx
      _ < ε / 16 + ε / 16 := by
          have hb1 : (ε / (16 * C1)) * M1 < ε / 16 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            dsimp [C1]
            nlinarith
          have hb2 : (ε / (16 * C2)) * M2 < ε / 16 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            dsimp [C2]
            nlinarith
          linarith
      _ = ε / 8 := by ring
  have hall : ∀ᶠ n in atTop, ∀ i j : Fin 2, ∀ x ∈ K,
      |(A₀ x j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ A₀ z j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j) -
       (A n x j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ A n z j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j)| < ε / 8 :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hterm_unif i j
  filter_upwards [hall] with n hn x hx
  rw [Real.dist_eq, weightedDiv_eq_sum (fun i j ↦ hA₀_diff i j x) φ,
    weightedDiv_eq_sum (fun i j ↦ hA_diff n i j x) φ, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin 2, (∑ j : Fin 2,
          (A₀ x j i * fderiv ℝ (fun y ↦ (φ y).ofLp j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fun y ↦ A₀ y j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j) -
        ∑ j : Fin 2,
          (A n x j i * fderiv ℝ (fun y ↦ (φ y).ofLp j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fun y ↦ A n y j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j))|
    _ ≤ ∑ i : Fin 2, |∑ j : Fin 2,
          ((A₀ x j i * fderiv ℝ (fun y ↦ (φ y).ofLp j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fun y ↦ A₀ y j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j) -
           (A n x j i * fderiv ℝ (fun y ↦ (φ y).ofLp j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fun y ↦ A n y j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j))| := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
          |(A₀ x j i * fderiv ℝ (fun y ↦ (φ y).ofLp j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fun y ↦ A₀ y j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j) -
           (A n x j i * fderiv ℝ (fun y ↦ (φ y).ofLp j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (fun y ↦ A n y j i) x (EuclideanSpace.single i 1) * (φ x).ofLp j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (ε / 8 : ℝ) :=
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun i _ ↦
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun j _ ↦ (hn i j x hx).le
    _ = ε / 2 := by simp; ring
    _ < ε := half_lt_self hε

end WeightedDivConvergence

/-! ### 3. Weak-Limit and Lower-Semicontinuity Helper Lemmas -/

section WeakLimitHelpers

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
  rw [weightedDiv_def]
  simp [hf0, hf1]

/-- **Weak lower semicontinuity of `x ↦ ‖T x - b‖²`** for any bounded linear operator
`T : H₁ →L[ℝ] H₂` between real Hilbert spaces and any target `b : H₂`. -/
theorem bounded_linear_norm_sq_sub_le_liminf_of_weak {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℝ] H₂) (b : H₂) {x : ℕ → H₁} {x₀ : H₁}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖T (x n) - b‖ ^ 2))
    (hweak : ∀ y : H₁, Tendsto (fun n ↦ inner ℝ y (x n)) atTop (𝓝 (inner ℝ y x₀))) :
    ‖T x₀ - b‖ ^ 2 ≤ liminf (fun n ↦ ‖T (x n) - b‖ ^ 2) atTop := by
  let y₀ : H₂ := T x₀ - b
  have hinner : Tendsto (fun n ↦ inner ℝ y₀ (T (x n) - b)) atTop (𝓝 (‖y₀‖ ^ 2)) := by
    have hadj : ∀ n, inner ℝ y₀ (T (x n) - b) =
        inner ℝ (T.adjoint y₀) (x n) - inner ℝ y₀ b := fun n ↦ by
      rw [inner_sub_right, T.adjoint_inner_left]
    have hlim : Tendsto (fun n ↦ inner ℝ (T.adjoint y₀) (x n) - inner ℝ y₀ b) atTop
        (𝓝 (inner ℝ (T.adjoint y₀) x₀ - inner ℝ y₀ b)) :=
      (hweak (T.adjoint y₀)).sub tendsto_const_nhds
    have heq0 : inner ℝ (T.adjoint y₀) x₀ - inner ℝ y₀ b = ‖y₀‖ ^ 2 := by
      rw [T.adjoint_inner_left, ← inner_sub_right, real_inner_self_eq_norm_sq]
    simpa only [hadj, heq0] using hlim
  have hlin : Tendsto (fun n ↦ 2 * inner ℝ y₀ (T (x n) - b) - ‖y₀‖ ^ 2) atTop (𝓝 (‖y₀‖ ^ 2)) := by
    have h1 : Tendsto (fun n ↦ 2 * inner ℝ y₀ (T (x n) - b) - ‖y₀‖ ^ 2) atTop
        (𝓝 (2 * ‖y₀‖ ^ 2 - ‖y₀‖ ^ 2)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinner).sub (tendsto_const_nhds (x := ‖y₀‖ ^ 2))
    have h2 : 2 * ‖y₀‖ ^ 2 - ‖y₀‖ ^ 2 = ‖y₀‖ ^ 2 := by ring
    rwa [h2] at h1
  rw [← hlin.liminf_eq]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_) hlin.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
  have hnonneg : 0 ≤ ‖(T (x n) - b) - y₀‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm] at hnonneg
  linarith

/-- **`ℝ≥0∞`-valued weak lower semicontinuity of `x ↦ ENNReal.ofReal (‖T x - b‖²)`**
(requires no boundedness assumption, handling `liminf = ⊤` automatically). -/
theorem ofReal_bounded_linear_norm_sq_sub_le_liminf_of_weak {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℝ] H₂) (b : H₂) {x : ℕ → H₁} {x₀ : H₁}
    (hweak : ∀ y : H₁, Tendsto (fun n ↦ inner ℝ y (x n)) atTop (𝓝 (inner ℝ y x₀))) :
    ENNReal.ofReal (‖T x₀ - b‖ ^ 2) ≤
      liminf (fun n ↦ ENNReal.ofReal (‖T (x n) - b‖ ^ 2)) atTop := by
  rw [le_liminf_iff]
  intro c hc
  have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hc
  have hc_lt_real : c.toReal < ‖T x₀ - b‖ ^ 2 := by
    have h1 := (ENNReal.toReal_lt_toReal hc_ne_top ENNReal.ofReal_ne_top).2 hc
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
  let r : ℝ := (c.toReal + ‖T x₀ - b‖ ^ 2) / 2
  have hr_pos : 0 < r := by
    have h0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    dsimp [r]; linarith
  have hcr : c < ENNReal.ofReal r := by
    calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_ne_top).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).2 (by dsimp [r]; linarith)
  have hlt_sq : r < ‖T x₀ - b‖ ^ 2 := by dsimp [r]; linarith
  let y₀ : H₂ := T x₀ - b
  have hinner : Tendsto (fun n ↦ inner ℝ y₀ (T (x n) - b)) atTop (𝓝 (‖y₀‖ ^ 2)) := by
    have hadj : ∀ n, inner ℝ y₀ (T (x n) - b) =
        inner ℝ (T.adjoint y₀) (x n) - inner ℝ y₀ b := fun n ↦ by
      rw [inner_sub_right, T.adjoint_inner_left]
    have hlim : Tendsto (fun n ↦ inner ℝ (T.adjoint y₀) (x n) - inner ℝ y₀ b) atTop
        (𝓝 (inner ℝ (T.adjoint y₀) x₀ - inner ℝ y₀ b)) :=
      (hweak (T.adjoint y₀)).sub tendsto_const_nhds
    have heq0 : inner ℝ (T.adjoint y₀) x₀ - inner ℝ y₀ b = ‖y₀‖ ^ 2 := by
      rw [T.adjoint_inner_left, ← inner_sub_right, real_inner_self_eq_norm_sq]
    simpa only [hadj, heq0] using hlim
  have hlin : Tendsto (fun n ↦ 2 * inner ℝ y₀ (T (x n) - b) - ‖y₀‖ ^ 2) atTop (𝓝 (‖y₀‖ ^ 2)) := by
    have h1 : Tendsto (fun n ↦ 2 * inner ℝ y₀ (T (x n) - b) - ‖y₀‖ ^ 2) atTop
        (𝓝 (2 * ‖y₀‖ ^ 2 - ‖y₀‖ ^ 2)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinner).sub (tendsto_const_nhds (x := ‖y₀‖ ^ 2))
    have h2 : 2 * ‖y₀‖ ^ 2 - ‖y₀‖ ^ 2 = ‖y₀‖ ^ 2 := by ring
    rwa [h2] at h1
  filter_upwards [(tendsto_order.1 hlin).1 r hlt_sq] with n hn
  have hsq_le : 2 * inner ℝ y₀ (T (x n) - b) - ‖y₀‖ ^ 2 ≤ ‖T (x n) - b‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖(T (x n) - b) - y₀‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_comm] at hnonneg
    linarith
  exact hcr.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).2 (hn.trans_le hsq_le))

/-- **Joint lower semicontinuity of `dtvOn` for `L²`-bounded weakly convergent sequences**
`v_n ⇀ v₀` in `Lp ℝ 2 volume` when `weightedDiv (A n) φ → weightedDiv A₀ φ` uniformly on
`tsupport φ` (Appendix B, eq. (664)). -/
theorem dtvOn_le_liminf_of_tendsto_weightedDiv_L2
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {A : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {v : ℕ → Lp ℝ 2 volume} {v₀ : Lp ℝ 2 volume}
    {Rv : ℝ} (hRv_nonneg : 0 ≤ Rv) (hRv : ∀ n, ‖v n‖ ≤ Rv)
    (hdiv_unif : ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)),
      TendstoUniformlyOn (fun n ↦ weightedDiv (A n) φ) (weightedDiv A₀ φ) atTop (tsupport φ))
    (hdiv_cont : ∀ n (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))), Continuous (weightedDiv (A n) φ))
    (hdiv₀_cont : ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)), Continuous (weightedDiv A₀ φ))
    (hweak : ∀ w : Lp ℝ 2 volume,
      Tendsto (fun n ↦ inner ℝ w (v n)) atTop (𝓝 (inner ℝ w v₀))) :
    dtvOn volume Ω A₀ (v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) ≤
      liminf (fun n ↦ dtvOn volume Ω (A n) (v n : EuclideanSpace ℝ (Fin 2) → ℝ)) atTop := by
  refine dtvOn_le_iff.2 fun φ hφ ↦ ?_
  set K := tsupport φ
  have hK_comp : IsCompact K := φ.hasCompactSupport.isCompact
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have hsupp₀ : HasCompactSupport (weightedDiv A₀ φ) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ by
      by_contra hxK
      exact hx (weightedDiv_eq_zero_of_notMem_tsupport A₀ φ hxK)
  have hmem₀ : MemLp (weightedDiv A₀ φ) 2 volume :=
    (hdiv₀_cont φ).memLp_of_hasCompactSupport hsupp₀
  let g₀ : Lp ℝ 2 volume := hmem₀.toLp _
  have ht1 : Tendsto (fun n ↦ ∫ x, weightedDiv A₀ φ x * (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      atTop (𝓝 (∫ x, weightedDiv A₀ φ x * (v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) := by
    have heq_n : ∀ n, ∫ x, weightedDiv A₀ φ x * (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        inner ℝ g₀ (v n) := fun n ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem₀] with x hx
      dsimp only [g₀]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have heq₀ : ∫ x, weightedDiv A₀ φ x * (v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        inner ℝ g₀ v₀ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem₀] with x hx
      dsimp only [g₀]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    simpa only [heq_n, heq₀] using hweak g₀
  have ht2 : Tendsto
      (fun n ↦ ∫ x, (weightedDiv (A n) φ x - weightedDiv A₀ φ x) *
        (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := Real.sqrt ((volume K).toReal) * Rv + 1
    have hM_pos : 0 < M := by positivity
    have hunif := Metric.tendstoUniformlyOn_iff.1 (hdiv_unif φ) (ε / M) (div_pos hε hM_pos)
    filter_upwards [hunif] with n hn
    rw [Real.dist_eq, sub_zero]
    let dfn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weightedDiv (A n) φ x - weightedDiv A₀ φ x
    have hdf_cont : Continuous dfn := (hdiv_cont n φ).sub (hdiv₀_cont φ)
    have hdf_cs : HasCompactSupport dfn :=
      HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ by
        by_contra hxK
        exact hx (by simp [dfn, weightedDiv_eq_zero_of_notMem_tsupport (A n) φ hxK,
          weightedDiv_eq_zero_of_notMem_tsupport A₀ φ hxK])
    have hmem_df : MemLp dfn 2 volume := hdf_cont.memLp_of_hasCompactSupport hdf_cs
    let dL2 : Lp ℝ 2 volume := hmem_df.toLp dfn
    have hinner_eq : ∫ x, dfn x * (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x = inner ℝ dL2 (v n) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem_df] with x hx
      dsimp only [dL2]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have hdL2_sq : ‖dL2‖ ^ 2 ≤ (ε / M) ^ 2 * (volume K).toReal := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x ↦ inner ℝ (dL2 x) (dL2 x)) =ᵐ[volume] fun x ↦ dfn x ^ 2 := by
        filter_upwards [MemLp.coeFn_toLp hmem_df] with x hx
        dsimp only [dL2]; simp only [RCLike.inner_apply, conj_trivial, sq]; rw [hx]
      rw [integral_congr_ae hae, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
        fun x hxK ↦ by simp [dfn, weightedDiv_eq_zero_of_notMem_tsupport (A n) φ hxK,
          weightedDiv_eq_zero_of_notMem_tsupport A₀ φ hxK]]
      calc ∫ x in K, dfn x ^ 2
        _ ≤ ∫ _x in K, (ε / M) ^ 2 := by
              refine setIntegral_mono_on
                ((hdf_cont.pow 2).continuousOn.integrableOn_compact hK_comp :
                  IntegrableOn (fun x ↦ dfn x ^ 2) K volume)
                (integrableOn_const (hs := hK_comp.measure_lt_top.ne)) hK_meas fun x hxK ↦ ?_
              have hle : |dfn x| ≤ ε / M := by
                simpa [dfn, Real.dist_eq, abs_sub_comm] using (hn x hxK).le
              have hsq := mul_self_le_mul_self (abs_nonneg _) hle
              simpa [sq, abs_mul_abs_self] using hsq
        _ = (ε / M) ^ 2 * (volume K).toReal := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have hdL2_le : ‖dL2‖ ≤ (ε / M) * Real.sqrt ((volume K).toReal) := by
      have hrhs_sq : ((ε / M) * Real.sqrt ((volume K).toReal)) ^ 2 =
          (ε / M) ^ 2 * (volume K).toReal := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      have hsq_le : ‖dL2‖ ^ 2 ≤ ((ε / M) * Real.sqrt ((volume K).toReal)) ^ 2 := by
        rw [hrhs_sq]; exact hdL2_sq
      have hd0 : 0 ≤ ‖dL2‖ := norm_nonneg dL2
      have hc0 : 0 ≤ (ε / M) * Real.sqrt ((volume K).toReal) := by positivity
      have hprod : 0 ≤ ((ε / M) * Real.sqrt ((volume K).toReal) - ‖dL2‖) *
          ((ε / M) * Real.sqrt ((volume K).toReal) + ‖dL2‖) := by nlinarith
      rcases mul_nonneg_iff.mp hprod with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    calc |∫ x, dfn x * (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x|
      _ = |inner ℝ dL2 (v n)| := by rw [hinner_eq]
      _ ≤ ‖dL2‖ * ‖v n‖ := abs_real_inner_le_norm _ _
      _ ≤ ((ε / M) * Real.sqrt ((volume K).toReal)) * Rv := by gcongr; exact hRv n
      _ < ε := by
            have hmul : ((ε / M) * Real.sqrt ((volume K).toReal)) * Rv =
                (ε * (Real.sqrt ((volume K).toReal) * Rv)) / M := by ring
            rw [hmul, div_lt_iff₀ hM_pos]; dsimp [M]
            nlinarith [div_nonneg hε.le hM_pos.le]
  have hsum : Tendsto (fun n ↦ ∫ x, weightedDiv (A n) φ x * (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      atTop (𝓝 (∫ x, weightedDiv A₀ φ x * (v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) := by
    have heq : (fun n ↦ ∫ x, weightedDiv (A n) φ x * (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        fun n ↦ (∫ x, (weightedDiv (A n) φ x - weightedDiv A₀ φ x) *
            (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x) +
          (∫ x, weightedDiv A₀ φ x * (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
      ext n
      have hv_loc : LocallyIntegrable (v n : EuclideanSpace ℝ (Fin 2) → ℝ) volume :=
        (Lp.memLp (v n)).locallyIntegrable (by norm_num)
      have hvK : IntegrableOn (v n : EuclideanSpace ℝ (Fin 2) → ℝ) K volume :=
        hv_loc.integrableOn_isCompact hK_comp
      have h1 : Integrable
          (fun x ↦ (weightedDiv (A n) φ x - weightedDiv A₀ φ x) *
            (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x) volume := by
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
      have h2 : Integrable
          (fun x ↦ weightedDiv A₀ φ x * (v n : EuclideanSpace ℝ (Fin 2) → ℝ) x) volume := by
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
      rw [← integral_add h1 h2]; congr 1 with x; ring
    rw [heq]; simpa using ht2.add ht1
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hsum).liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦ ofReal_integral_le_dtvOn φ hφ)

/-- Weak limits in `L²(Ω)` preserve almost-everywhere nonnegativity when a sequence is
frequently nonnegative a.e. on `Ω`. -/
theorem weak_limit_nonneg_of_frequently_nonneg
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : ℕ → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω)}
    {u₀ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω)}
    {uExt : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {u₀Ext : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huExt_eq : ∀ n, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω,
      uExt n x = (u n : EuclideanSpace ℝ (Fin 2) → ℝ) x)
    (hu₀Ext_eq : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω,
      u₀Ext x = (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
    (hweak_u : ∀ w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω),
      Tendsto (fun n ↦ inner ℝ w (u n)) atTop (𝓝 (inner ℝ w u₀)))
    (hfreq : ∃ᶠ n in atTop,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω, 0 ≤ uExt n x) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω, 0 ≤ u₀Ext x := by
  by_contra hneg
  let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω
  have hpos_meas : (0 : ℝ≥0∞) < μΩ {x | (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x < 0} := by
    rw [ae_iff] at hneg
    have hae_set : {x | ¬ 0 ≤ u₀Ext x} =ᵐ[μΩ]
        {x | (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x < 0} := by
      filter_upwards [hu₀Ext_eq] with x hx; simp [hx]
    rw [measure_congr hae_set] at hneg
    exact pos_iff_ne_zero.2 hneg
  have hunion : {x : EuclideanSpace ℝ (Fin 2) | (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x < 0} =
      ⋃ p : ℕ × ℕ,
        ({x | (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x < -1 / ((p.1 : ℝ) + 1)} ∩
          Metric.ball 0 ((p.2 : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball,
      dist_zero_right]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_gt (-1 / (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      obtain ⟨r, hr⟩ := exists_nat_gt ‖x‖
      refine ⟨⟨k, r⟩, ?_, by linarith⟩
      have hpos : 0 < -(u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x := neg_pos.2 hx
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hk' : 1 / (-(u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x) < (k : ℝ) + 1 := by
        have : -1 / (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x =
            1 / (-(u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by ring
        linarith
      rw [div_lt_iff₀ hpos, mul_comm] at hk'
      have hlt1 : 1 / ((k : ℝ) + 1) < -(u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
        rw [div_lt_iff₀ hk1]; exact hk'
      have hneg_div : -1 / ((k : ℝ) + 1) = -(1 / ((k : ℝ) + 1)) := by ring
      linarith
    · rintro ⟨⟨k, _⟩, hk, _⟩
      have : -1 / ((k : ℝ) + 1) < 0 := by rw [neg_div, neg_lt_zero]; positivity
      linarith
  rw [hunion] at hpos_meas
  obtain ⟨⟨k, r⟩, hk_pos⟩ : ∃ p : ℕ × ℕ, (0 : ℝ≥0∞) <
      μΩ ({x | (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x < -1 / ((p.1 : ℝ) + 1)} ∩
        Metric.ball 0 ((p.2 : ℝ) + 1)) := by
    by_contra hall0; push Not at hall0
    have h0 : μΩ (⋃ p : ℕ × ℕ,
        ({x | (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x < -1 / ((p.1 : ℝ) + 1)} ∩
          Metric.ball 0 ((p.2 : ℝ) + 1))) = 0 :=
      measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.1 (hall0 p)
    exact (ne_of_gt hpos_meas) h0
  let E : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x < -1 / ((k : ℝ) + 1)} ∩
      Metric.ball 0 ((r : ℝ) + 1)
  have hE_meas : MeasurableSet E :=
    ((Lp.stronglyMeasurable u₀).measurable measurableSet_Iio).inter
      Metric.isOpen_ball.measurableSet
  have hE_pos : (0 : ℝ≥0∞) < μΩ E := hk_pos
  have hE_lt_top : μΩ E < ⊤ := by
    calc μΩ E ≤ volume E := Measure.restrict_apply_le _ _
      _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((r : ℝ) + 1)) :=
          measure_mono Set.inter_subset_right
      _ < ⊤ := measure_ball_lt_top
  have hE_memLp : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 μΩ :=
    memLp_indicator_const 2 hE_meas.nullMeasurableSet (1 : ℝ) (Or.inr hE_lt_top.ne)
  let wE : Lp ℝ 2 μΩ := hE_memLp.toLp _
  have hinner_n : ∀ n, (∀ᵐ x ∂μΩ, 0 ≤ uExt n x) → 0 ≤ inner ℝ wE (u n) := by
    intro n hn
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp hE_memLp, huExt_eq n, hn] with x hx1 hx2 hx3
    dsimp only [wE]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx1, ← hx2]
    by_cases hxE : x ∈ E
    · simp [hxE, hx3]
    · simp [hxE]
  have hinner_0 : inner ℝ wE u₀ < 0 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ inner ℝ (wE x) ((u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x))
        =ᵐ[μΩ] E.indicator (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      filter_upwards [MemLp.coeFn_toLp hE_memLp] with x hx1
      dsimp only [wE]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hx1]
      by_cases hxE : x ∈ E
      · simp [hxE]
      · simp [hxE]
    rw [integral_congr_ae hae, integral_indicator hE_meas]
    have : IsFiniteMeasure (μΩ.restrict E) := ⟨by simp [hE_lt_top]⟩
    have hint_E : IntegrableOn (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) E μΩ :=
      ((Lp.memLp u₀).restrict E).integrable one_le_two
    have hlt_const :
        ∫ x in E, (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂μΩ ≤
        ∫ _x in E, (-1 / ((k : ℝ) + 1)) ∂μΩ := by
      refine setIntegral_mono_on hint_E (integrableOn_const (hs := hE_lt_top.ne)) hE_meas ?_
      intro x hxE
      exact hxE.1.le
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hlt_const
    have hprod_neg : (μΩ E).toReal * (-1 / ((k : ℝ) + 1)) < 0 := by
      have hm_pos : 0 < (μΩ E).toReal := ENNReal.toReal_pos (ne_of_gt hE_pos) hE_lt_top.ne
      have hc_neg : -1 / ((k : ℝ) + 1) < 0 := by rw [neg_div, neg_lt_zero]; positivity
      exact mul_neg_of_pos_of_neg hm_pos hc_neg
    linarith
  have hfreq_pos : ∃ᶠ n in atTop, 0 ≤ inner ℝ wE (u n) := hfreq.mono fun n hn ↦ hinner_n n hn
  have hev_neg : ∀ᶠ n in atTop, inner ℝ wE (u n) < 0 :=
    (tendsto_order.1 (hweak_u wE)).2 (0 : ℝ) hinner_0
  obtain ⟨n, hn1, hn2⟩ := (hfreq_pos.and_eventually hev_neg).exists
  linarith

/-- Weak lower semicontinuity of `TauCeti.totalVariationOn` in `L²(Ω)`. -/
theorem weak_limit_totalVariationOn_le_liminf
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : ℕ → Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω)}
    {u₀ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω)}
    {uExt : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {u₀Ext : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huExt_eq : ∀ n, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω,
      uExt n x = (u n : EuclideanSpace ℝ (Fin 2) → ℝ) x)
    (hu₀Ext_eq : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω,
      u₀Ext x = (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
    (hweak_u : ∀ w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω),
      Tendsto (fun n ↦ inner ℝ w (u n)) atTop (𝓝 (inner ℝ w u₀))) :
    TauCeti.totalVariationOn volume Ω u₀Ext ≤
      liminf (fun n ↦ TauCeti.totalVariationOn volume Ω (uExt n)) atTop := by
  rw [TauCeti.totalVariationOn_def, iSup₂_le_iff]
  intro φ hφ
  set K := tsupport φ
  have hK_comp : IsCompact K := φ.hasCompactSupport.isCompact
  have hdiv_cont : Continuous (divergenceCLM φ) := (divergenceCLM φ).continuous
  have hdiv_cs : HasCompactSupport (divergenceCLM φ) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx ↦ by
      by_contra hxK
      have hev : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hxK
      have h1 : divergenceCLM φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        simp [divergenceCLM_apply, hy.fderiv_eq]
      exact hx h1.self_of_nhds
  have hmem_div : MemLp (divergenceCLM φ) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) :=
    (hdiv_cont.memLp_of_hasCompactSupport hdiv_cs).restrict (Ω : Set _)
  let gφ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) := hmem_div.toLp _
  have hsupp_div : Function.support (divergenceCLM φ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    by_contra hxΩ
    have hxK : x ∉ K := fun hm ↦ hxΩ (φ.tsupport_subset hm)
    have hev : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 hxK
    have h1 : divergenceCLM φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      simp [divergenceCLM_apply, hy.fderiv_eq]
    exact hx h1.self_of_nhds
  have hint_eq_inner : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (fL2 : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω)),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω,
        f x = (fL2 : EuclideanSpace ℝ (Fin 2) → ℝ) x) →
      ∫ x, divergenceCLM φ x * f x = inner ℝ gφ fL2 := by
    intro f fL2 hfeq
    have hset : ∫ x, divergenceCLM φ x * f x = ∫ x in Ω, divergenceCLM φ x * f x := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      congr 1 with x
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      · simp [hxΩ]
      · have hd0 : divergenceCLM φ x = 0 := by
          by_contra hne
          exact hxΩ (hsupp_div hne)
        simp [hxΩ, hd0]
    rw [hset, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem_div, hfeq] with x hx1 hx2
    dsimp only [gφ]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx1, hx2]
    ring
  have hlim_φ : Tendsto (fun n ↦ ∫ x, divergenceCLM φ x * uExt n x) atTop
      (𝓝 (∫ x, divergenceCLM φ x * u₀Ext x)) := by
    simp_rw [fun n ↦ hint_eq_inner (uExt n) (u n) (huExt_eq n),
      hint_eq_inner u₀Ext u₀ hu₀Ext_eq]
    exact hweak_u gφ
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hlim_φ).liminf_eq]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_)
  rw [TauCeti.totalVariationOn_def]
  exact le_iSup₂ (f := fun (ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (_ : ∀ x, ‖ψ x‖ ≤ 1) ↦
    ENNReal.ofReal (∫ x, divergenceCLM ψ x * uExt n x)) φ hφ

/-- Continuity of `weightedDiv B φ` for any `C¹` matrix field `B`. -/
theorem continuous_weightedDiv_of_contDiff
    {B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_cd : ∀ i j : Fin 2, ContDiff ℝ 1 (fun y ↦ B y j i))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2))) :
    Continuous (weightedDiv B φ) := by
  have heq : weightedDiv B φ = fun y ↦
      ∑ i : Fin 2, ∑ j : Fin 2,
        (B y j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ B z j i) y (EuclideanSpace.single i 1) * (φ y).ofLp j) := by
    ext y
    exact weightedDiv_eq_sum (fun i j ↦ (hB_cd i j).differentiable one_ne_zero y) φ
  rw [heq]
  simp only [Fin.sum_univ_two]
  have hterm : ∀ i j : Fin 2, Continuous (fun y ↦
      B y j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) y (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ B z j i) y (EuclideanSpace.single i 1) * (φ y).ofLp j) := by
    intro i j
    have hφ_cd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ (φ z).ofLp j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff).comp (φ.contDiff.of_le (by simp))
    have hc1 : Continuous (fun y ↦
        B y j i * fderiv ℝ (fun z ↦ (φ z).ofLp j) y (EuclideanSpace.single i 1)) :=
      (hB_cd i j).continuous.mul
        ((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hc2 : Continuous (fun y ↦
        fderiv ℝ (fun z ↦ B z j i) y (EuclideanSpace.single i 1) * (φ y).ofLp j) :=
      (((hB_cd i j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous.comp φ.continuous)
    exact hc1.add hc2
  exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))

/-- Identification of `ENNReal.ofReal (‖f‖²)` with the `L²` Lebesgue integral for `f : Lp ℝ 2 μ`. -/
theorem ofReal_lp2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℝ 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖(f : α → ℝ) x‖ₑ ^ 2 ∂μ := by
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `ℝ≥0∞`-valued lower semicontinuity of squared norm from inner-product convergence
`⟪z₀, z_n⟫ → ‖z₀‖²`. -/
theorem ofReal_norm_sq_le_liminf_of_tendsto_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {z : ℕ → H} {z₀ : H}
    (hinner : Tendsto (fun n ↦ inner ℝ z₀ (z n)) atTop (𝓝 (‖z₀‖ ^ 2))) :
    ENNReal.ofReal (‖z₀‖ ^ 2) ≤ liminf (fun n ↦ ENNReal.ofReal (‖z n‖ ^ 2)) atTop := by
  rw [le_liminf_iff]
  intro c hc
  have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hc
  have hc_lt_real : c.toReal < ‖z₀‖ ^ 2 := by
    have h1 := (ENNReal.toReal_lt_toReal hc_ne_top ENNReal.ofReal_ne_top).2 hc
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
  let r : ℝ := (c.toReal + ‖z₀‖ ^ 2) / 2
  have hr_pos : 0 < r := by
    have h0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    dsimp [r]
    linarith
  have hcr : c < ENNReal.ofReal r := by
    calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_ne_top).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).2 (by dsimp [r]; linarith)
  have hlt_sq : r < ‖z₀‖ ^ 2 := by dsimp [r]; linarith
  have hlin : Tendsto (fun n ↦ 2 * inner ℝ z₀ (z n) - ‖z₀‖ ^ 2) atTop (𝓝 (‖z₀‖ ^ 2)) := by
    have h1 : Tendsto (fun n ↦ 2 * inner ℝ z₀ (z n) - ‖z₀‖ ^ 2) atTop
        (𝓝 (2 * ‖z₀‖ ^ 2 - ‖z₀‖ ^ 2)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinner).sub (tendsto_const_nhds (x := ‖z₀‖ ^ 2))
    have h2 : 2 * ‖z₀‖ ^ 2 - ‖z₀‖ ^ 2 = ‖z₀‖ ^ 2 := by ring
    rwa [h2] at h1
  filter_upwards [(tendsto_order.1 hlin).1 r hlt_sq] with n hn
  have hsq_le : 2 * inner ℝ z₀ (z n) - ‖z₀‖ ^ 2 ≤ ‖z n‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖z n - z₀‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_comm] at hnonneg
    linarith
  exact hcr.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).2 (hn.trans_le hsq_le))

/-- Bounded linear operators between real Hilbert spaces preserve weak convergence. -/
theorem continuousLinearMap_tendsto_inner_of_weak
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℝ] H₂) (y : H₂) {x : ℕ → H₁} {x₀ : H₁}
    (hx : ∀ w : H₁, Tendsto (fun n ↦ inner ℝ w (x n)) atTop (𝓝 (inner ℝ w x₀))) :
    Tendsto (fun n ↦ inner ℝ y (T (x n))) atTop (𝓝 (inner ℝ y (T x₀))) := by
  simpa only [ContinuousLinearMap.adjoint_inner_left] using hx (T.adjoint y)

end WeakLimitHelpers

end Papers.arxiv_1804_09991
