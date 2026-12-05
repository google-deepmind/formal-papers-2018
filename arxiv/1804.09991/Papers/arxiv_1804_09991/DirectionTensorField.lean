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

public import Papers.arxiv_1804_09991.StructureTensorRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Direction Tensor `k ≥ 2` Matrix Counterexample and `C^{1,1}` Taylor Bounds

This module establishes the matrix-level sharpness of Theorem 2.1 (`master.tex:205-213, 580-617`)
and the `C^{1,1}` Lipschitz-derivative and quadratic Taylor
remainder bounds needed for the coupled discretized joint model in Section 4:

1. **Sharpness of `k = 1` in Theorem 2.1 (`not_contDiffAt_two_directionTensor_sq_coherence`)**:
   verifies that for `c₁(Δ, Σ) = Δ²` and `c₂(Δ, Σ) = 0` (`C^∞` weights satisfying all odd-order
   vanishing conditions `∂_Δ^{2j-1} c_i(0, Σ) = 0` for every `j ≥ 1`), the curve
   `t ↦ directionTensor c₁ c₂ !![1 + t, 0; 0, 1 - t] 0 0 = 2t² + 2t|t|` is `C¹` at `0` but not
   `C²` at `0`. (The genuine `L¹(ℝ²)` heat-kernel `C¹` theorem and `k ≥ 2` counterexample live in
   `Papers.arxiv_1804_09991.HeatStructureTensor`.)
2. **Global `C^{1,1}` regularity and quadratic Taylor bounds for Section 5.1 weights**:
   proves that `v ↦ ‖v‖ • v` on `EuclideanSpace ℝ (Fin 2)` is `C¹` with globally `4`-Lipschitz
   Fréchet derivative (`lipschitz_fderiv_normSmulSelf`), expresses
   `directionTensor (paperWeight₁ β₃) paperWeight₂` globally via `normSmulSelf`, proves local
   Lipschitz continuity of its Fréchet derivative on every closed ball
   (`lipschitz_fderiv_directionTensor_paperWeights`), and deduces uniform quadratic Taylor
   remainder bounds (`quad_bound_directionTensor_paperWeights`).

## Main declarations

* `Papers.arxiv_1804_09991.not_contDiffAt_two_directionTensor_sq_coherence`
* `Papers.arxiv_1804_09991.norm_sub_fderiv_le_of_lipschitz_fderiv`
* `Papers.arxiv_1804_09991.normSmulSelf`,
  `Papers.arxiv_1804_09991.lipschitz_fderiv_normSmulSelf`,
  `Papers.arxiv_1804_09991.lipschitz_fderiv_directionTensor_paperWeights`,
  `Papers.arxiv_1804_09991.quad_bound_directionTensor_paperWeights`
-/

@[expose] public section

namespace Papers.arxiv_1804_09991

open Filter Matrix MeasureTheory Metric Set Topology

private noncomputable def euclidCoordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))

/-! ### 1. Sharp `k ≥ 2` Counterexample to Theorem 2.1 (`master.tex:212, 616`) -/

section CounterexampleK2

/-- **Counterexample to Theorem 2.1 for `k ≥ 2` (`master.tex:205-213, 614-617`)**:
taking `c₁(Δ, Σ) = Δ²` and `c₂(Δ, Σ) = 0` (`C^∞` weights satisfying `c₁(0, Σ) = c₂(0, Σ) = 0`
and `∂_Δ^{2j-1} c_i(0, Σ) = 0` for every `j ≥ 1`), the `(0, 0)`-entry of `directionTensor c₁ c₂`
along the smooth symmetric family `M(t) = diag(1 + t, 1 - t)` equals `2t² + 2t|t|`, which is `C¹`
at `t = 0` but **not** `C²` (`ContDiffAt ℝ 2`) at `t = 0`. -/
theorem not_contDiffAt_two_directionTensor_sq_coherence :
    let c₁ : ℝ → ℝ → ℝ := fun δ _ ↦ δ ^ 2
    let c₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let curve : ℝ → ℝ := fun t ↦ directionTensor c₁ c₂ !![1 + t, 0; 0, 1 - t] 0 0
    (∀ t : ℝ, curve t = 2 * t ^ 2 + 2 * t * |t|) ∧ ¬ ContDiffAt ℝ 2 curve 0 := by
  intro c₁ c₂ curve
  have hformula : ∀ t : ℝ, curve t = 2 * t ^ 2 + 2 * t * |t| := by
    intro t
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1 + t, 0; 0, 1 - t]
    have hM : M.IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    have htr : symmTrace M = 2 := by
      rw [symmTrace_def]
      simp [M]
      ring
    have hcoh : symmCoherence M = 2 * |t| := by
      rw [symmCoherence_def, symmCoherenceSq_def]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      have hsq : (1 + t - (1 - t)) ^ 2 + 4 * 0 ^ 2 = (2 * |t|) ^ 2 := by
        have habs : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hmatch0 :
        c₁ 0 (symmTrace M) = c₂ 0 (symmTrace M) := by
      simp [c₁, c₂]
    have halg := congr_fun (congr_fun
      (directionTensor_eq_algebraic (c₁ := c₁) (c₂ := c₂) hM hmatch0) 0) 0
    change curve t = _ at halg
    rw [halg]
    by_cases ht : t = 0
    · subst ht
      simp [htr, hcoh, c₁, c₂]
    · have hcoh_ne : symmCoherence M ≠ 0 := by
        rw [hcoh]
        exact mul_ne_zero two_ne_zero (abs_ne_zero.2 ht)
      rw [ite_eq_right hcoh_ne]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        ↓reduceIte, smul_eq_mul, mul_one, c₁, c₂, htr, hcoh]
      have hM00 : M 0 0 = 1 + t := rfl
      rw [hM00]
      have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
      have habs_ne : |t| ≠ 0 := abs_ne_zero.2 ht
      field_simp [habs_ne]
      calc |t| * (2 ^ 2 * |t| ^ 2 + 0) + (2 ^ 2 * |t| ^ 2 - 0) * (1 + t - 1)
        _ = 4 * |t| * (|t| ^ 2 + t * |t|) := by ring
        _ = 4 * |t| * (t ^ 2 + t * |t|) := by rw [habs2]
        _ = 2 ^ 2 * |t| * t * (t + |t|) := by ring
  refine ⟨hformula, fun hcd ↦ ?_⟩
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ curve) 0 :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hderiv_eq : deriv curve = fun t : ℝ ↦ fderiv ℝ curve t 1 := by
    ext t; rfl
  have hderiv_diff : DifferentiableAt ℝ (deriv curve) 0 := by
    rw [hderiv_eq]
    exact hfderiv_diff.clm_apply (differentiableAt_const (1 : ℝ))
  have hderiv_pos : ∀ {t : ℝ}, 0 < t → deriv curve t = 8 * t := by
    intro t ht
    have hev : curve =ᶠ[𝓝 t] fun s : ℝ ↦ 4 * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hformula s, abs_of_pos hs]
      ring
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2) (8 * t) t := by
      convert ((hasDerivAt_id t).pow 2).const_mul 4 using 1
      · ext s; simp [sq]
      · simp; ring
    exact hd.deriv
  have hderiv_neg : ∀ {t : ℝ}, t < 0 → deriv curve t = 0 := by
    intro t ht
    have hev : curve =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [hformula s, abs_of_neg hs]
      ring
    rw [hev.deriv_eq, deriv_const]
  have hderiv0 : deriv curve 0 = 0 := by
    have hcont : ContinuousAt (deriv curve) 0 := hderiv_diff.continuousAt
    have hlim_neg : Tendsto (deriv curve) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hderiv_neg ht).symm
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim_neg
  have hsecond := hderiv_diff.hasDerivAt
  have hlim_right : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ • (deriv curve t - deriv curve 0))
      (𝓝[>] 0) (𝓝 8) := by
    have hcongr : (fun t : ℝ ↦ (t - 0)⁻¹ • (deriv curve t - deriv curve 0)) =ᶠ[𝓝[>] 0]
        fun _ : ℝ ↦ (8 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hderiv_pos ht, hderiv0, sub_zero, sub_zero, smul_eq_mul, mul_comm 8 t,
        inv_mul_cancel_left₀ ht.ne']
    exact tendsto_const_nhds.congr' hcongr.symm
  have hlim_left : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ • (deriv curve t - deriv curve 0))
      (𝓝[<] 0) (𝓝 0) := by
    have hcongr : (fun t : ℝ ↦ (t - 0)⁻¹ • (deriv curve t - deriv curve 0)) =ᶠ[𝓝[<] 0]
        fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [hderiv_neg ht, hderiv0, sub_zero, sub_zero, smul_eq_mul, mul_zero]
    exact tendsto_const_nhds.congr' hcongr.symm
  have h8 := tendsto_nhds_unique
    (hsecond.tendsto_slope.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi 0) ↦ ne_of_gt hx))
    hlim_right
  have h0 := tendsto_nhds_unique
    (hsecond.tendsto_slope.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Iio 0) ↦ ne_of_lt hx))
    hlim_left
  linarith

end CounterexampleK2

/-! ### 2. General `C^{1,1}` Quadratic Taylor Bound and `paperWeight` Regularity -/

section C11TaylorBounds

/-- If `F : E → G` is differentiable on a convex set `K` and `fderiv ℝ F` is `L`-Lipschitz on `K`,
then `‖F (x + dx) - F x - fderiv ℝ F x dx‖ ≤ (L / 2) * ‖dx‖ ^ 2` for all `x ∈ K` with
`x + dx ∈ K`. -/
theorem norm_sub_fderiv_le_of_lipschitz_fderiv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {F : E → G} {K : Set E} (hK : Convex ℝ K)
    (hdiff : ∀ z ∈ K, DifferentiableAt ℝ F z)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖fderiv ℝ F z₁ - fderiv ℝ F z₂‖ ≤ L * ‖z₁ - z₂‖)
    {x : E} (hx : x ∈ K) {dx : E} (hxdx : x + dx ∈ K) :
    ‖F (x + dx) - F x - fderiv ℝ F x dx‖ ≤ (L / 2) * ‖dx‖ ^ 2 := by
  let φ : ℝ → G := fun t ↦ F (x + t • dx) - t • fderiv ℝ F x dx
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • dx ∈ K := fun t ht ↦ by
    convert hK hx hxdx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t) using 1
    simp only [smul_add]; module
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt φ ((fderiv ℝ F (x + t • dx) - fderiv ℝ F x) dx) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • dx) dx t := by
      simpa using ((hasDerivAt_id t).smul_const dx).const_add x
    have hF := ((hdiff _ (hseg t ht)).hasFDerivAt).comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F x dx) (fderiv ℝ F x dx) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ F x dx)
    exact hF.sub hlin
  have hint_deriv : IntervalIntegrable
      (fun t : ℝ ↦ (fderiv ℝ F (x + t • dx) - fderiv ℝ F x) dx) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    intro t ht
    refine ContinuousWithinAt.clm_apply ?_ continuousWithinAt_const
    have hcont_fderiv : ContinuousOn (fderiv ℝ F) K := by
      refine (LipschitzOnWith.continuousOn (K := Real.toNNReal L) fun z₁ hz₁ z₂ hz₂ ↦ ?_)
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal L hL,
        ← ENNReal.ofReal_mul hL]
      exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using hlip z₁ hz₁ z₂ hz₂)
    have hline_cont : ContinuousOn (fun s : ℝ ↦ x + s • dx) (Icc (0 : ℝ) 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact ((hcont_fderiv.comp hline_cont
      (fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ hseg s hs)) t ht).sub continuousWithinAt_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
  have heval1 : φ 1 - φ 0 = F (x + dx) - F x - fderiv ℝ F x dx := by
    simp only [φ, one_smul, zero_smul, add_zero, sub_zero]; abel
  rw [← heval1, ← hftc]
  have hbound_int : ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ‖(fderiv ℝ F (x + t • dx) - fderiv ℝ F x) dx‖ ≤ (L * ‖dx‖ ^ 2) * t := by
    filter_upwards with t ht
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖(fderiv ℝ F (x + t • dx) - fderiv ℝ F x) dx‖
      _ ≤ ‖fderiv ℝ F (x + t • dx) - fderiv ℝ F x‖ * ‖dx‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖(x + t • dx) - x‖) * ‖dx‖ :=
          mul_le_mul_of_nonneg_right (hlip _ (hseg t ⟨ht0, ht.2⟩) x hx) (norm_nonneg _)
      _ = (L * ‖dx‖ ^ 2) * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]; ring
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (L * ‖dx‖ ^ 2) * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hint_t : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
    have hftc_t := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2 / 2)
      (fun t _ ↦ by convert (hasDerivAt_pow 2 t).div_const 2 using 1; simp)
      (continuous_id.intervalIntegrable 0 1)
    simpa [one_div] using hftc_t
  calc ‖∫ t in (0 : ℝ)..1, (fderiv ℝ F (x + t • dx) - fderiv ℝ F x) dx‖
    _ ≤ ∫ t in (0 : ℝ)..1, (L * ‖dx‖ ^ 2) * t :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound_int hint_rhs
    _ = (L * ‖dx‖ ^ 2) * ∫ t in (0 : ℝ)..1, t := intervalIntegral.integral_const_mul _ _
    _ = (L / 2) * ‖dx‖ ^ 2 := by rw [hint_t]; ring

/-- Radial quadratic-like map `v ↦ ‖v‖ • v` on `EuclideanSpace ℝ (Fin 2)`, which is `C^{1,1}`
(continuously differentiable with globally `4`-Lipschitz Fréchet derivative). -/
noncomputable def normSmulSelf (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖v‖ • v

/-- Explicit Fréchet derivative of `normSmulSelf` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def normSmulSelfDeriv (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if v = 0 then 0
  else ‖v‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (‖v‖⁻¹) • (innerSL ℝ v).smulRight v

theorem hasFDerivAt_normSmulSelf (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt normSmulSelf (normSmulSelfDeriv v) v := by
  by_cases hv : v = 0
  · subst hv
    dsimp [normSmulSelfDeriv]
    rw [ite_eq_left rfl, hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [normSmulSelf, zero_add, norm_zero, zero_smul, sub_zero,
      zero_apply, norm_smul, Real.norm_eq_abs, abs_norm]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg (h : EuclideanSpace ℝ (Fin 2)))
  · dsimp [normSmulSelfDeriv]
    rw [ite_eq_right hv]
    have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hnsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ v) v := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
      rw [mem_ball_zero_iff] at hh
      have hdiff : ‖v + h‖ ^ 2 - ‖v‖ ^ 2 - ((2 : ℝ) • innerSL ℝ v) h = ‖h‖ ^ 2 := by
        simp only [norm_add_sq_real, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
      rw [hdiff, Real.norm_eq_abs, abs_pow, abs_norm]
      calc ‖h‖ ^ 2 = ‖h‖ * ‖h‖ := sq ‖h‖
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
    have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
        (‖v‖⁻¹ • innerSL ℝ v) v := by
      convert hnsq.sqrt (pow_ne_zero 2 hv_ne) using 1
      · ext x; exact (Real.sqrt_sq (norm_nonneg x)).symm
      · ext h
        rw [Real.sqrt_sq (norm_nonneg v)]
        simp only [smul_apply, smul_eq_mul, one_div]
        field_simp [hv_ne]
    exact (hnorm.smul (hasFDerivAt_id v)).congr_fderiv (by ext h i; simp; ring)

/-- Global `4`-Lipschitz bound on the Fréchet derivative of `normSmulSelf`. -/
theorem lipschitz_fderiv_normSmulSelf (v w : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ normSmulSelf v - fderiv ℝ normSmulSelf w‖ ≤ 4 * ‖v - w‖ := by
  rw [(hasFDerivAt_normSmulSelf v).fderiv, (hasFDerivAt_normSmulSelf w).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hsingle : ∀ u : EuclideanSpace ℝ (Fin 2), ‖normSmulSelfDeriv u h‖ ≤ 4 * ‖u‖ * ‖h‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu, normSmulSelfDeriv]
    · dsimp [normSmulSelfDeriv]
      rw [ite_eq_right hu]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
      calc ‖‖u‖ • h + ‖u‖⁻¹ • (inner ℝ u h • u)‖
        _ ≤ ‖‖u‖ • h‖ + ‖‖u‖⁻¹ • (inner ℝ u h • u)‖ := norm_add_le _ _
        _ = ‖u‖ * ‖h‖ + ‖u‖⁻¹ * (|inner ℝ u h| * ‖u‖) := by simp [norm_smul]
        _ ≤ ‖u‖ * ‖h‖ + ‖u‖⁻¹ * ((‖u‖ * ‖h‖) * ‖u‖) := by gcongr; exact abs_real_inner_le_norm u h
        _ = 2 * ‖u‖ * ‖h‖ := by field_simp [hu_ne]; ring
        _ ≤ 4 * ‖u‖ * ‖h‖ := by nlinarith [norm_nonneg u, norm_nonneg h]
  by_cases hv : v = 0
  · subst hv
    simpa [normSmulSelfDeriv] using hsingle w
  · by_cases hw : w = 0
    · subst hw
      simpa [normSmulSelfDeriv] using hsingle v
    · dsimp [normSmulSelfDeriv]
      rw [ite_eq_right hv, ite_eq_right hw]
      simp only [sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      have hdecomp :
          (‖v‖ • h + ‖v‖⁻¹ • (inner ℝ v h • v)) - (‖w‖ • h + ‖w‖⁻¹ • (inner ℝ w h • w)) =
          (‖v‖ - ‖w‖) • h + (‖v‖⁻¹ * inner ℝ (v - w) h) • v +
          (‖w‖⁻¹ * inner ℝ w h) • (v - w) + ((‖v‖⁻¹ - ‖w‖⁻¹) * inner ℝ w h) • v := by
        rw [inner_sub_left]; module
      rw [hdecomp]
      have ht1 : ‖(‖v‖ - ‖w‖) • h‖ ≤ ‖v - w‖ * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le v w) (norm_nonneg _)
      have ht2 : ‖(‖v‖⁻¹ * inner ℝ (v - w) h) • v‖ ≤ ‖v - w‖ * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, mul_assoc,
          mul_comm |inner ℝ (v - w) h| _, ← mul_assoc, inv_mul_cancel₀ hv_ne, one_mul]
        exact abs_real_inner_le_norm (v - w) h
      have ht3 : ‖(‖w‖⁻¹ * inner ℝ w h) • (v - w)‖ ≤ ‖v - w‖ * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm]
        calc ‖w‖⁻¹ * |inner ℝ w h| * ‖v - w‖
          _ ≤ ‖w‖⁻¹ * (‖w‖ * ‖h‖) * ‖v - w‖ := by gcongr; exact abs_real_inner_le_norm w h
          _ = ‖v - w‖ * ‖h‖ := by field_simp [hw_ne]
      have ht4 : ‖((‖v‖⁻¹ - ‖w‖⁻¹) * inner ℝ w h) • v‖ ≤ ‖v - w‖ * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hinv : |‖v‖⁻¹ - ‖w‖⁻¹| * ‖w‖ * ‖v‖ = |‖w‖ - ‖v‖| := by
          have hsub : ‖v‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖v‖) * (‖v‖⁻¹ * ‖w‖⁻¹) := by
            field_simp [hv_ne, hw_ne]
          rw [hsub, abs_mul, abs_mul, abs_inv, abs_inv, abs_norm, abs_norm]
          field_simp [hv_ne, hw_ne]
        calc |‖v‖⁻¹ - ‖w‖⁻¹| * |inner ℝ w h| * ‖v‖
          _ ≤ |‖v‖⁻¹ - ‖w‖⁻¹| * (‖w‖ * ‖h‖) * ‖v‖ := by gcongr; exact abs_real_inner_le_norm w h
          _ = (|‖v‖⁻¹ - ‖w‖⁻¹| * ‖w‖ * ‖v‖) * ‖h‖ := by ring
          _ = |‖w‖ - ‖v‖| * ‖h‖ := by rw [hinv]
          _ ≤ ‖w - v‖ * ‖h‖ :=
              mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le w v) (norm_nonneg _)
          _ = ‖v - w‖ * ‖h‖ := by rw [norm_sub_rev]
      calc ‖(‖v‖ - ‖w‖) • h + (‖v‖⁻¹ * inner ℝ (v - w) h) • v +
            (‖w‖⁻¹ * inner ℝ w h) • (v - w) + ((‖v‖⁻¹ - ‖w‖⁻¹) * inner ℝ w h) • v‖
        _ ≤ ‖(‖v‖ - ‖w‖) • h‖ + ‖(‖v‖⁻¹ * inner ℝ (v - w) h) • v‖ +
            ‖(‖w‖⁻¹ * inner ℝ w h) • (v - w)‖ +
            ‖((‖v‖⁻¹ - ‖w‖⁻¹) * inner ℝ w h) • v‖ := by
            grw [norm_add_le, norm_add_le, norm_add_le]
        _ ≤ ‖v - w‖ * ‖h‖ + ‖v - w‖ * ‖h‖ + ‖v - w‖ * ‖h‖ + ‖v - w‖ * ‖h‖ := by gcongr
        _ = 4 * ‖v - w‖ * ‖h‖ := by ring

private noncomputable def matTracelessVecCLM :
    (Fin 2 → Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun M := !₂[(M 0 0 - M 1 1) / 2, (M 0 1 + M 1 0) / 2]
  map_add' M N := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r M := by
    ext i; fin_cases i <;> simp <;> ring
  cont := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    have hc : ∀ a b : Fin 2, Continuous (fun M : Fin 2 → Fin 2 → ℝ ↦ M a b) :=
      fun a b ↦ (continuous_apply b).comp (continuous_apply a)
    fin_cases i
    · exact ((hc 0 0).sub (hc 1 1)).div_const 2
    · exact ((hc 0 1).add (hc 1 0)).div_const 2

private lemma directionTensor_paperWeights_eq_normSmulSelf {β₃ : ℝ} (hβ : 0 ≤ β₃)
    (M : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    directionTensor (paperWeight₁ β₃) paperWeight₂
      ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j =
    ((10 : ℝ) ^ (-6 : ℤ) + Real.tanh (M 0 0 + M 1 1) / 2 +
      Real.tanh (M 0 0 + M 1 1) /
        (2 * (1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2)))) * (if i = j then 1 else 0) +
    (2 * (-β₃ * Real.tanh (M 0 0 + M 1 1) /
        (1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2)))) *
      (if i = 0 ∧ j = 0 then normSmulSelf (matTracelessVecCLM M) 0
       else if i = 1 ∧ j = 1 then -normSmulSelf (matTracelessVecCLM M) 0
       else normSmulSelf (matTracelessVecCLM M) 1) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)
  have hS : S.IsSymm := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [S] <;> ring
  have htr : symmTrace S = M 0 0 + M 1 1 := by
    rw [symmTrace_def]
    simp [S]
    ring
  have hv_sq : 4 * ‖matTracelessVecCLM M‖ ^ 2 = symmCoherenceSq S := by
    rw [EuclideanSpace.norm_sq_eq, symmCoherenceSq_def]
    simp [Fin.sum_univ_two, matTracelessVecCLM, S, Real.norm_eq_abs, sq_abs]
    ring
  have hv_norm : 2 * ‖matTracelessVecCLM M‖ = symmCoherence S := by
    rw [symmCoherence_def, ← hv_sq, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)]
  have halg := congr_fun (congr_fun
    (directionTensor_eq_algebraic hS (paperWeight₁_eq_paperWeight₂_at_zero β₃ _)) i) j
  rw [halg]
  by_cases hcoh : symmCoherence S = 0
  · rw [ite_eq_left hcoh]
    have hv0 : matTracelessVecCLM M = 0 := by
      have : ‖matTracelessVecCLM M‖ = 0 := by linarith [hv_norm]
      exact norm_eq_zero.1 this
    rw [paperWeight₁_def, paperWeight₂_def]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hcoh, hv0, normSmulSelf, norm_zero, zero_smul, PiLp.zero_apply, neg_zero, ite_self,
      mul_zero, add_zero, htr]
    ring
  · rw [ite_eq_right hcoh]
    have hS00 : S 0 0 = M 0 0 := by simp [S]; ring
    have hS01 : S 0 1 = (M 0 1 + M 1 0) / 2 := by simp [S]; ring
    have hS10 : S 1 0 = (M 1 0 + M 0 1) / 2 := by simp [S]; ring
    have hS11 : S 1 1 = M 1 1 := by simp [S]; ring
    have hv0_eq : normSmulSelf (matTracelessVecCLM M) 0 =
        ‖matTracelessVecCLM M‖ * ((M 0 0 - M 1 1) / 2) := rfl
    have hv1_eq : normSmulSelf (matTracelessVecCLM M) 1 =
        ‖matTracelessVecCLM M‖ * ((M 0 1 + M 1 0) / 2) := rfl
    have hden_ne : 1 + β₃ * symmCoherence S ^ 2 ≠ 0 := by positivity
    have hden_v : 1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2) ≠ 0 := by positivity
    rw [← hv_norm] at hcoh hden_ne ⊢
    set r := ‖matTracelessVecCLM M‖
    have hr_ne : r ≠ 0 := by
      intro h0
      apply hcoh
      rw [h0, mul_zero]
    rw [paperWeight₁_def, paperWeight₂_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, htr]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one]
       try rw [hS00]
       try rw [hS01]
       try rw [hS10]
       try rw [hS11]
       rw [hv0_eq, hv1_eq]
       simp only [↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false, false_and]
       field_simp [hcoh, hden_ne, hden_v, hr_ne]
       ring)

private lemma lipschitz_on_ball_of_contDiff_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖ := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ f) z‖) (Metric.closedBall (0 : E) R) :=
    ((h2.continuous_fderiv one_ne_zero).norm).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hcont
  let C' : ℝ := max C 0
  refine ⟨C', le_max_right C 0, fun x hx y hy ↦ ?_⟩
  have hbound : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C' := fun z hz ↦
    (le_abs_self _).trans ((hC z hz).trans (le_max_left C 0))
  exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h2.differentiable one_ne_zero z) hbound hy hx

private lemma mul_lipschitz_fderiv_on_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {a b : E → ℝ} (ha : ContDiff ℝ 2 a)
    (hb_diff : Differentiable ℝ b)
    (hb_lip_fderiv : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
        ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖)
    (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ‖fderiv ℝ (fun z ↦ a z * b z) x - fderiv ℝ (fun z ↦ a z * b z) y‖ ≤ L * ‖x - y‖ := by
  have hK : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hconv : Convex ℝ (Metric.closedBall (0 : E) R) := convex_closedBall 0 R
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hb_cont_fderiv : Continuous (fderiv ℝ b) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨L, hL, hlip⟩ := hb_lip_fderiv (‖x₀‖ + 1)
    exact Metric.continuousAt_iff.2 fun ε hε ↦
      ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun x hx ↦ by
        rw [dist_eq_norm] at hx ⊢
        have hx₀_mem : x₀ ∈ Metric.closedBall (0 : E) (‖x₀‖ + 1) := by
          simp only [Metric.mem_closedBall, dist_zero_right]; linarith
        have hx_mem : x ∈ Metric.closedBall (0 : E) (‖x₀‖ + 1) := by
          simp only [Metric.mem_closedBall, dist_zero_right]
          have : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by simpa using norm_add_le x₀ (x - x₀)
          linarith [hx.trans_le (min_le_left _ _)]
        calc ‖fderiv ℝ b x - fderiv ℝ b x₀‖
          _ ≤ L * ‖x - x₀‖ := hlip x hx_mem x₀ hx₀_mem
          _ ≤ (L + 1) * ‖x - x₀‖ := by gcongr; linarith
          _ < (L + 1) * (ε / (L + 1)) :=
              mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  have hb_cont : Continuous b := hb_diff.continuous
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn ha.continuous.norm.continuousOn
  obtain ⟨Mda, hMda⟩ :=
    hK.exists_bound_of_continuousOn (ha1.continuous_fderiv one_ne_zero).norm.continuousOn
  obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hb_cont.norm.continuousOn
  obtain ⟨Mdb, hMdb⟩ := hK.exists_bound_of_continuousOn hb_cont_fderiv.norm.continuousOn
  obtain ⟨La, hLa0, hLa⟩ := lipschitz_on_ball_of_contDiff_two ha R
  obtain ⟨Lb, hLb0, hLb⟩ := hb_lip_fderiv R
  let Ma' := max Ma 0
  let Mda' := max Mda 0
  let Mb' := max Mb 0
  let Mdb' := max Mdb 0
  have ha_lip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      |a x - a y| ≤ Mda' * ‖x - y‖ := by
    intro x hx y hy
    have hbnd : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ a z‖ ≤ Mda' := fun z hz ↦
      (le_abs_self _).trans ((hMda z hz).trans (le_max_left Mda 0))
    simpa [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ ha1.differentiable one_ne_zero z) hbnd hy hx
  have hb_lip : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      |b x - b y| ≤ Mdb' * ‖x - y‖ := by
    intro x hx y hy
    have hbnd : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ b z‖ ≤ Mdb' := fun z hz ↦
      (le_abs_self _).trans ((hMdb z hz).trans (le_max_left Mdb 0))
    simpa [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hb_diff z) hbnd hy hx
  refine ⟨Mb' * La + Mda' * Mdb' + Ma' * Lb + Mdb' * Mda', by positivity, fun x hx y hy ↦ ?_⟩
  have hfx : fderiv ℝ (fun z ↦ a z * b z) x =
      b x • fderiv ℝ a x + a x • fderiv ℝ b x := by
    rw [fderiv_fun_mul (ha1.differentiable one_ne_zero x) (hb_diff x), add_comm]
  have hfy : fderiv ℝ (fun z ↦ a z * b z) y =
      b y • fderiv ℝ a y + a y • fderiv ℝ b y := by
    rw [fderiv_fun_mul (ha1.differentiable one_ne_zero y) (hb_diff y), add_comm]
  rw [hfx, hfy]
  have hdecomp : (b x • fderiv ℝ a x + a x • fderiv ℝ b x) -
      (b y • fderiv ℝ a y + a y • fderiv ℝ b y) =
      b x • (fderiv ℝ a x - fderiv ℝ a y) +
      (b x - b y) • fderiv ℝ a y +
      a x • (fderiv ℝ b x - fderiv ℝ b y) +
      (a x - a y) • fderiv ℝ b y := by
    module
  rw [hdecomp]
  have hax_b : |a x| ≤ Ma' := by
    have h1 : |a x| ≤ Ma := by simpa [Real.norm_eq_abs] using hMa x hx
    exact h1.trans (le_max_left Ma 0)
  have hbx_b : |b x| ≤ Mb' := by
    have h1 : |b x| ≤ Mb := by simpa [Real.norm_eq_abs] using hMb x hx
    exact h1.trans (le_max_left Mb 0)
  have hday_b : ‖fderiv ℝ a y‖ ≤ Mda' :=
    (le_abs_self _).trans ((hMda y hy).trans (le_max_left Mda 0))
  have hdby_b : ‖fderiv ℝ b y‖ ≤ Mdb' :=
    (le_abs_self _).trans ((hMdb y hy).trans (le_max_left Mdb 0))
  calc ‖b x • (fderiv ℝ a x - fderiv ℝ a y) + (b x - b y) • fderiv ℝ a y +
        a x • (fderiv ℝ b x - fderiv ℝ b y) + (a x - a y) • fderiv ℝ b y‖
    _ ≤ ‖b x • (fderiv ℝ a x - fderiv ℝ a y)‖ + ‖(b x - b y) • fderiv ℝ a y‖ +
        ‖a x • (fderiv ℝ b x - fderiv ℝ b y)‖ + ‖(a x - a y) • fderiv ℝ b y‖ := by
        grw [norm_add_le, norm_add_le, norm_add_le]
    _ = |b x| * ‖fderiv ℝ a x - fderiv ℝ a y‖ + |b x - b y| * ‖fderiv ℝ a y‖ +
        |a x| * ‖fderiv ℝ b x - fderiv ℝ b y‖ + |a x - a y| * ‖fderiv ℝ b y‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ Mb' * (La * ‖x - y‖) + (Mdb' * ‖x - y‖) * Mda' +
        Ma' * (Lb * ‖x - y‖) + (Mda' * ‖x - y‖) * Mdb' := by
        gcongr
        · exact hLa x hx y hy
        · exact hb_lip x hx y hy
        · exact hLb x hx y hy
        · exact ha_lip x hx y hy
    _ = (Mb' * La + Mda' * Mdb' + Ma' * Lb + Mdb' * Mda') * ‖x - y‖ := by ring

private lemma contDiff_tanh_real : ContDiff ℝ (⊤ : ℕ∞) Real.tanh := by
  have heq : Real.tanh =
      fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
  rw [heq]
  have hexp_neg : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.exp (-x)) :=
    Real.contDiff_exp.comp contDiff_neg
  exact (Real.contDiff_exp.sub hexp_neg).div (Real.contDiff_exp.add hexp_neg) fun x ↦ by
    linarith [Real.exp_pos x, Real.exp_pos (-x)]

private noncomputable def matEntryCLM (i j : Fin 2) : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

/-- Local Lipschitz bound on the Fréchet derivative of
`M ↦ directionTensor (paperWeight₁ β₃) paperWeight₂ ((1/2) • (M + Mᵀ))` on every closed ball
`Metric.closedBall 0 R` (`β₃ ≥ 0`). -/
theorem lipschitz_fderiv_directionTensor_paperWeights {β₃ : ℝ} (hβ : 0 ≤ β₃) (R : ℝ) :
    let A : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) :=
      fun M i j ↦ directionTensor (paperWeight₁ β₃) paperWeight₂
        ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j
    ∃ L : ℝ, 0 ≤ L ∧ ∀ M₁ ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R,
      ∀ M₂ ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R,
      ‖fderiv ℝ A M₁ - fderiv ℝ A M₂‖ ≤ L * ‖M₁ - M₂‖ := by
  intro A
  have htr_cd : ContDiff ℝ (⊤ : ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ ↦ M 0 0 + M 1 1) :=
    (matEntryCLM 0 0).contDiff.add (matEntryCLM 1 1).contDiff
  have hv_sq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ ↦ ‖matTracelessVecCLM M‖ ^ 2) := by
    have heq : (fun M : Fin 2 → Fin 2 → ℝ ↦ ‖matTracelessVecCLM M‖ ^ 2) =
        fun M ↦ ((M 0 0 - M 1 1) / 2) ^ 2 + ((M 0 1 + M 1 0) / 2) ^ 2 := by
      ext M; rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, matTracelessVecCLM, Real.norm_eq_abs, sq_abs]
    rw [heq]
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ ↦ (M 0 0 - M 1 1) / 2) :=
      (euclidCoordCLM 0).contDiff.comp matTracelessVecCLM.contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ ↦ (M 0 1 + M 1 0) / 2) :=
      (euclidCoordCLM 1).contDiff.comp matTracelessVecCLM.contDiff
    exact (h0.pow 2).add (h1.pow 2)
  have hden_cd : ContDiff ℝ (⊤ : ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ ↦
      1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul hv_sq_cd))
  have hden_ne : ∀ M : Fin 2 → Fin 2 → ℝ, 1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2) ≠ 0 :=
    fun M ↦ by positivity
  have hiso_cd : ContDiff ℝ 2 (fun M : Fin 2 → Fin 2 → ℝ ↦
      (10 : ℝ) ^ (-6 : ℤ) + Real.tanh (M 0 0 + M 1 1) / 2 +
        Real.tanh (M 0 0 + M 1 1) / (2 * (1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2)))) := by
    refine ((contDiff_const.add ((contDiff_tanh_real.comp htr_cd).div_const 2)).add ?_).of_le
      (by simp)
    exact (contDiff_tanh_real.comp htr_cd).div (contDiff_const.mul hden_cd)
      (fun M ↦ mul_ne_zero two_ne_zero (hden_ne M))
  have hani_cd : ContDiff ℝ 2 (fun M : Fin 2 → Fin 2 → ℝ ↦
      2 * (-β₃ * Real.tanh (M 0 0 + M 1 1) /
        (1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2)))) := by
    refine (contDiff_const.mul ((contDiff_const.mul (contDiff_tanh_real.comp htr_cd)).div
      hden_cd hden_ne)).of_le (by simp)
  have hcomp_c11 : ∀ k : Fin 2,
      Differentiable ℝ (fun M : Fin 2 → Fin 2 → ℝ ↦ normSmulSelf (matTracelessVecCLM M) k) ∧
      ∀ R' : ℝ, ∃ L : ℝ, 0 ≤ L ∧
        ∀ x ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R',
        ∀ y ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R',
          ‖fderiv ℝ (fun M ↦ normSmulSelf (matTracelessVecCLM M) k) x -
            fderiv ℝ (fun M ↦ normSmulSelf (matTracelessVecCLM M) k) y‖ ≤ L * ‖x - y‖ := by
    intro k
    let pk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := euclidCoordCLM k
    have hdiff_all : Differentiable ℝ (fun M : Fin 2 → Fin 2 → ℝ ↦
        normSmulSelf (matTracelessVecCLM M) k) := fun M ↦
      pk.differentiableAt.comp M ((hasFDerivAt_normSmulSelf _).differentiableAt.comp M
        matTracelessVecCLM.differentiableAt)
    refine ⟨hdiff_all, fun R' ↦ ⟨4 * ‖matTracelessVecCLM‖ ^ 2, by positivity, fun x _ y _ ↦ ?_⟩⟩
    have hf_eq : ∀ z : Fin 2 → Fin 2 → ℝ,
        fderiv ℝ (fun M ↦ normSmulSelf (matTracelessVecCLM M) k) z =
        pk.comp ((fderiv ℝ normSmulSelf (matTracelessVecCLM z)).comp matTracelessVecCLM) :=
      fun z ↦ (pk.hasFDerivAt.comp z
        (((hasFDerivAt_normSmulSelf (matTracelessVecCLM z)).differentiableAt.hasFDerivAt).comp z
          matTracelessVecCLM.hasFDerivAt)).fderiv
    rw [hf_eq x, hf_eq y, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    calc ‖pk.comp ((fderiv ℝ normSmulSelf (matTracelessVecCLM x) -
            fderiv ℝ normSmulSelf (matTracelessVecCLM y)).comp matTracelessVecCLM)‖
      _ ≤ ‖pk‖ * ‖(fderiv ℝ normSmulSelf (matTracelessVecCLM x) -
            fderiv ℝ normSmulSelf (matTracelessVecCLM y)).comp matTracelessVecCLM‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ normSmulSelf (matTracelessVecCLM x) -
            fderiv ℝ normSmulSelf (matTracelessVecCLM y)‖ * ‖matTracelessVecCLM‖) := by
          gcongr
          · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              change |v.ofLp k| ≤ 1 * ‖v‖; rw [one_mul]; exact PiLp.norm_apply_le v k
          · exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ((4 * ‖matTracelessVecCLM x - matTracelessVecCLM y‖) * ‖matTracelessVecCLM‖) := by
          gcongr; exact lipschitz_fderiv_normSmulSelf _ _
      _ ≤ 1 * ((4 * (‖matTracelessVecCLM‖ * ‖x - y‖)) * ‖matTracelessVecCLM‖) := by
          gcongr; rw [← map_sub]; exact ContinuousLinearMap.le_opNorm _ _
      _ = (4 * ‖matTracelessVecCLM‖ ^ 2) * ‖x - y‖ := by ring
  have hentry_c11 : ∀ i j : Fin 2,
      Differentiable ℝ (fun M : Fin 2 → Fin 2 → ℝ ↦ A M i j) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R,
        ∀ y ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R,
          ‖fderiv ℝ (fun M ↦ A M i j) x - fderiv ℝ (fun M ↦ A M i j) y‖ ≤ L * ‖x - y‖ := by
    intro i j
    let f1 : (Fin 2 → Fin 2 → ℝ) → ℝ := fun M ↦
      ((10 : ℝ) ^ (-6 : ℤ) + Real.tanh (M 0 0 + M 1 1) / 2 +
        Real.tanh (M 0 0 + M 1 1) /
          (2 * (1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2)))) * (if i = j then 1 else 0)
    let f2a : (Fin 2 → Fin 2 → ℝ) → ℝ := fun M ↦
      2 * (-β₃ * Real.tanh (M 0 0 + M 1 1) /
        (1 + β₃ * (4 * ‖matTracelessVecCLM M‖ ^ 2)))
    let f2b : (Fin 2 → Fin 2 → ℝ) → ℝ := fun M ↦
      if i = 0 ∧ j = 0 then normSmulSelf (matTracelessVecCLM M) 0
      else if i = 1 ∧ j = 1 then -normSmulSelf (matTracelessVecCLM M) 0
      else normSmulSelf (matTracelessVecCLM M) 1
    have heq : (fun M : Fin 2 → Fin 2 → ℝ ↦ A M i j) = fun M ↦ f1 M + f2a M * f2b M := by
      ext M; exact directionTensor_paperWeights_eq_normSmulSelf hβ M i j
    rw [heq]
    have hterm1 : ContDiff ℝ 2 f1 := hiso_cd.mul contDiff_const
    have hfactor2 : Differentiable ℝ f2b ∧
        ∀ R' : ℝ, ∃ L : ℝ, 0 ≤ L ∧
          ∀ x ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R',
          ∀ y ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R',
            ‖fderiv ℝ f2b x - fderiv ℝ f2b y‖ ≤ L * ‖x - y‖ := by
      dsimp [f2b]
      split_ifs with h00 h11
      · exact hcomp_c11 0
      · obtain ⟨hd0, hlip0⟩ := hcomp_c11 0
        refine ⟨hd0.neg, fun R' ↦ ?_⟩
        obtain ⟨L, hL0, hlip⟩ := hlip0 R'
        refine ⟨L, hL0, fun x hx y hy ↦ ?_⟩
        rw [fderiv_fun_neg, fderiv_fun_neg, neg_sub_neg, norm_sub_rev]
        exact hlip x hx y hy
      · exact hcomp_c11 1
    obtain ⟨L1, hL1_0, hlip1⟩ := lipschitz_on_ball_of_contDiff_two hterm1 R
    obtain ⟨L2, hL2_0, hlip2⟩ := mul_lipschitz_fderiv_on_ball hani_cd hfactor2.1 hfactor2.2 R
    have hdiff_sum : Differentiable ℝ (fun M ↦ f1 M + f2a M * f2b M) :=
      (hterm1.differentiable (by norm_num)).add
        ((hani_cd.differentiable (by norm_num)).mul hfactor2.1)
    refine ⟨hdiff_sum, L1 + L2, add_nonneg hL1_0 hL2_0, fun x hx y hy ↦ ?_⟩
    rw [fderiv_fun_add (f := f1) (g := fun M ↦ f2a M * f2b M)
          (hterm1.differentiable (by norm_num) x)
          ((hani_cd.differentiable (by norm_num) x).mul (hfactor2.1 x)),
        fderiv_fun_add (f := f1) (g := fun M ↦ f2a M * f2b M)
          (hterm1.differentiable (by norm_num) y)
          ((hani_cd.differentiable (by norm_num) y).mul (hfactor2.1 y)),
        add_sub_add_comm]
    calc ‖(fderiv ℝ f1 x - fderiv ℝ f1 y) +
          (fderiv ℝ (fun z ↦ f2a z * f2b z) x - fderiv ℝ (fun z ↦ f2a z * f2b z) y)‖
      _ ≤ ‖fderiv ℝ f1 x - fderiv ℝ f1 y‖ +
          ‖fderiv ℝ (fun z ↦ f2a z * f2b z) x - fderiv ℝ (fun z ↦ f2a z * f2b z) y‖ :=
          norm_add_le _ _
      _ ≤ L1 * ‖x - y‖ + L2 * ‖x - y‖ := add_le_add (hlip1 x hx y hy) (hlip2 x hx y hy)
      _ = (L1 + L2) * ‖x - y‖ := by ring
  choose hentry_diff Lij hLij_nonneg hLij using hentry_c11
  let Ltot : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, Lij i j
  have hLtot_nonneg : 0 ≤ Ltot :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hLij_nonneg i j
  have hA_diff : Differentiable ℝ A := by
    rw [differentiable_pi]; intro i; rw [differentiable_pi]; intro j; exact hentry_diff i j
  refine ⟨Ltot, hLtot_nonneg, fun x hx y hy ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  have hproj : ((fderiv ℝ A x - fderiv ℝ A y) h) i j =
      (fderiv ℝ (fun M ↦ A M i j) x - fderiv ℝ (fun M ↦ A M i j) y) h := by
    have hpx := (matEntryCLM i j).hasFDerivAt.comp x (hA_diff x).hasFDerivAt
    have hpy := (matEntryCLM i j).hasFDerivAt.comp y (hA_diff y).hasFDerivAt
    have hfx : fderiv ℝ (fun M ↦ A M i j) x h = ((fderiv ℝ A x) h) i j :=
      congr_arg (fun L ↦ L h) hpx.fderiv
    have hfy : fderiv ℝ (fun M ↦ A M i j) y h = ((fderiv ℝ A y) h) i j :=
      congr_arg (fun L ↦ L h) hpy.fderiv
    change ((fderiv ℝ A x) h) i j - ((fderiv ℝ A y) h) i j =
      fderiv ℝ (fun M ↦ A M i j) x h - fderiv ℝ (fun M ↦ A M i j) y h
    rw [hfx, hfy]
  rw [hproj]
  have hij_le : Lij i j ≤ Ltot :=
    (Finset.single_le_sum (fun j' _ ↦ hLij_nonneg i j') (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hLij_nonneg i' j')
        (Finset.mem_univ i))
  calc ‖(fderiv ℝ (fun M ↦ A M i j) x - fderiv ℝ (fun M ↦ A M i j) y) h‖
    _ ≤ ‖fderiv ℝ (fun M ↦ A M i j) x - fderiv ℝ (fun M ↦ A M i j) y‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Lij i j * ‖x - y‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (hLij i j x hx y hy) (norm_nonneg _)
    _ ≤ (Ltot * ‖x - y‖) * ‖h‖ := by gcongr

/-- Uniform quadratic Taylor remainder bound for
`M ↦ directionTensor (paperWeight₁ β₃) paperWeight₂ ((1/2) • (M + Mᵀ))` on every closed ball
`Metric.closedBall 0 R` (`β₃ ≥ 0`). -/
theorem quad_bound_directionTensor_paperWeights {β₃ : ℝ} (hβ : 0 ≤ β₃) (R : ℝ) :
    let A : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) :=
      fun M i j ↦ directionTensor (paperWeight₁ β₃) paperWeight₂
        ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) i j
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R,
      ∀ dM : Fin 2 → Fin 2 → ℝ, M + dM ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) R →
      ‖A (M + dM) - A M - fderiv ℝ A M dM‖ ≤ C * ‖dM‖ ^ 2 := by
  intro A
  obtain ⟨L, hL0, hLip⟩ := lipschitz_fderiv_directionTensor_paperWeights hβ R
  have hA_diff : Differentiable ℝ A :=
    (contDiff_one_directionTensor_paperWeights hβ).differentiable one_ne_zero
  exact ⟨L / 2, by positivity, fun M hM dM hMdM ↦
    norm_sub_fderiv_le_of_lipschitz_fderiv (convex_closedBall 0 R)
      (fun z _ ↦ hA_diff z) hL0 hLip hM hMdM⟩

end C11TaylorBounds

end Papers.arxiv_1804_09991
