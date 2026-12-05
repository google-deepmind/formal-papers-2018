module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein,
   "Adaptive Newton-Type Schemes Based on Projections", arXiv:1809.04337v2,
   https://arxiv.org/abs/1809.04337. Original paper copyright (c) 2018 Mario Amrein,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1809_04337.ContinuousNewton
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Error Analysis, Adaptive Step-Size Control, and Local Quadratic Convergence

Formalization of Section 3 of Mario Amrein's *Adaptive Newton-Type Schemes Based on Projections*
(`arXiv:1809.04337v2`), building on `Papers.arxiv_1809_04337.Defs` and
`Papers.arxiv_1809_04337.ContinuousNewton`:

## Main declarations

- **Affine-field projection identities**: `orthoProjVec_sub_self_of_ne`,
  `orthoProjVec_add_remainder`, `orthoProjVec_sub_self_field`.
- **Second-order Taylor and local truncation error bounds**: `hasDerivAt_comp_odeSol`,
  `tendsto_slope_comp_eulerStep`, `norm_f_eulerStep_sub_linear_le`,
  `norm_odeSol_sub_eulerStep_sub_half_sq_le`, `norm_trapezoidal_quad_err_le`,
  `norm_sub_adaptiveProjStep_cubic_bound`.
- **Step-size prediction, reduction, and backtracking (`Algorithm 1`)**: `predictedStepSize`,
  `predictedStepSize_def`, `predictedStepSize_of_eq_zero`, `predictedStepSize_of_ne_zero`,
  `predictedStepSize_pos`, `predictedStepSize_le_one`, `halvingStep`, `halvingStep_def`,
  `halvingStep_zero`, `halvingStep_succ`, `halvingStep_eq_iterate`, `halvingStep_pos`,
  `halvingStep_le`, `halvingStep_antitone`, `iterate_pos_of_pos`, `iterate_le_pow_mul`,
  `iterate_antitone_of_le_self`, `exists_inner_termination`, `innerBacktrackStep`,
  `innerBacktrackStep_def`, `innerBacktrackStep_eq_some_zero_of_le`,
  `innerBacktrackStep_spec`, `innerBacktrack_accepts_of_continuousAt`.
- **Outer adaptive state machine (`Algorithm 1`)**: `AdaptiveState`, `adaptiveInit`,
  `adaptiveInit_def`, `adaptiveStep`, `adaptiveStep_def`, `adaptiveRun`, `adaptiveRun_def`,
  `adaptiveRun_zero`, `adaptiveRun_succ`, `adaptiveStep_converged_of_norm_le`,
  `adaptiveStep_stopped_of_inner_none`, `adaptiveStep_running_of_inner_some`,
  `adaptiveStep_step_bounds`, `adaptiveRun_running_mem_Icc`.
- **Local quadratic convergence preservation (`Remark 3.3`)**:
  `projErrorIndicator_eulerStep_one_le_sharp`, `projErrorIndicator_eulerStep_one_le`,
  `local_quadratic_convergence_adaptiveProj`, `adaptiveStep_quadratic_step_near_root`.

## Source correspondence

- `arXiv:1809.04337v2`, Section 3:
  - Eq. (9): `orthoProjVec_sub_self_of_ne`, `orthoProjVec_add_remainder`,
    `orthoProjVec_sub_self_field`.
  - Eqs. (12)–(15): `hasDerivAt_comp_odeSol`, `tendsto_slope_comp_eulerStep`,
    `norm_f_eulerStep_sub_linear_le`, `norm_odeSol_sub_eulerStep_sub_half_sq_le`,
    `norm_trapezoidal_quad_err_le`, `norm_sub_adaptiveProjStep_cubic_bound`.
  - Algorithm 1 & Section 4 halving strategy (`R(t) = t / 2`):
    `initialStepSize`, `predictedStepSize`, `halvingStep`, `exists_inner_termination`,
    `innerBacktrackStep`, `innerBacktrack_accepts_of_continuousAt`, `AdaptiveState`,
    `adaptiveInit`, `adaptiveStep`, `adaptiveRun`, `adaptiveStep_step_bounds`.
  - Remark 3.3: `projErrorIndicator_eulerStep_one_le_sharp`,
    `projErrorIndicator_eulerStep_one_le`, `local_quadratic_convergence_adaptiveProj`,
    `adaptiveStep_quadratic_step_near_root`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_1809_04337

/-! ### 1. Projection Identity on an Affine Linear Vector Field -/

section AffineFieldProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `x ≠ x_inf`, projecting the affine field `x_inf - x` onto itself yields `x_inf - x`. -/
theorem orthoProjVec_sub_self_of_ne {x x_inf : E} (hx : x ≠ x_inf) :
    orthoProjVec (x_inf - x) (x_inf - x) = x_inf - x :=
  orthoProjVec_self (sub_ne_zero.mpr hx.symm)

/-- Orthogonal projection of `(x_inf - x) + R` onto `x_inf - x` decomposes as `(x_inf - x)` plus
the projection of the remainder `R` onto `x_inf - x` whenever `x ≠ x_inf`. -/
theorem orthoProjVec_add_remainder {x x_inf : E} (hx : x ≠ x_inf) (R : E) :
    orthoProjVec (x_inf - x) ((x_inf - x) + R) = (x_inf - x) + orthoProjVec (x_inf - x) R := by
  rw [orthoProjVec_add_left, orthoProjVec_sub_self_of_ne hx]

/-- Decomposition of `orthoProjVec (x_inf - x) (F x)` around the affine linear field
`x ↦ x_inf - x` for any vector field `F : E → E` and `x ≠ x_inf`. -/
theorem orthoProjVec_sub_self_field (F : E → E) {x x_inf : E} (hx : x ≠ x_inf) :
    orthoProjVec (x_inf - x) (F x) =
      (x_inf - x) + orthoProjVec (x_inf - x) (F x - (x_inf - x)) := by
  conv_lhs => rw [← add_sub_cancel (x_inf - x) (F x)]
  exact orthoProjVec_add_remainder hx (F x - (x_inf - x))

end AffineFieldProjection

/-! ### 2. Second-Order ODE and Vector-Field Taylor Error Bounds -/

section TaylorErrorAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along an ODE solution `x'(t) = F (x t)` on `s ∈ 𝓝 t`, if `F` has Fréchet derivative `DF` at
`x t`, then `τ ↦ F (x τ)` has derivative `DF (F (x t))` at `t`. -/
theorem hasDerivAt_comp_odeSol {F : E → E} {Ω : Set E} {x₀ : E} {s : Set ℝ} {x : ℝ → E}
    {DF : E →L[ℝ] E} {t : ℝ} (hx : IsODESolOn F Ω x₀ s x) (hts : s ∈ 𝓝 t)
    (hF : HasFDerivAt F DF (x t)) :
    HasDerivAt (fun τ ↦ F (x τ)) (DF (F (x t))) t :=
  hF.comp_hasDerivAt t (hx.hasDerivAt hts)

/-- Directional difference quotient `t⁻¹ • (F (eulerStep F t x₀) - F x₀)` converges to
`DF (F x₀)` as `t → 0` (`t ≠ 0`) when `F` has Fréchet derivative `DF` at `x₀`. -/
theorem tendsto_slope_comp_eulerStep {F : E → E} {DF : E →L[ℝ] E} {x₀ : E}
    (hF : HasFDerivAt F DF x₀) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (F (eulerStep F t x₀) - F x₀))
      (𝓝[≠] 0) (𝓝 (DF (F x₀))) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • F x₀) (F x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (F x₀)).const_add x₀
  have hF0 : HasFDerivAt F DF (x₀ + (0 : ℝ) • F x₀) := by simpa using hF
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (x₀ + t • F x₀)) (DF (F x₀)) 0 :=
    hF0.comp_hasDerivAt 0 hline
  simpa [eulerStep_apply] using hasDerivAt_iff_tendsto_slope_zero.mp hcomp

/-- Second-order remainder bound for `F` along a forward Euler step: if `DF` is `L₂`-Lipschitz on
a convex set `U` containing `x₀` and `eulerStep F t x₀`, then
`‖F (eulerStep F t x₀) - F x₀ - t • DF x₀ (F x₀)‖ ≤ (L₂ / 2) * t ^ 2 * ‖F x₀‖ ^ 2`. -/
theorem norm_f_eulerStep_sub_linear_le {F : E → E} {DF : E → E →L[ℝ] E} {U : Set E}
    {x₀ : E} {t L₂ : ℝ} (hU : Convex ℝ U) (hx₀ : x₀ ∈ U) (hx₁ : eulerStep F t x₀ ∈ U)
    (hF : ∀ y ∈ U, HasFDerivAt F (DF y) y)
    (hL₂ : ∀ y ∈ U, ∀ z ∈ U, ‖DF y - DF z‖ ≤ L₂ * ‖y - z‖) :
    ‖F (eulerStep F t x₀) - F x₀ - t • DF x₀ (F x₀)‖ ≤ (L₂ / 2) * t ^ 2 * ‖F x₀‖ ^ 2 := by
  set v : E := t • F x₀
  have hx₁' : x₀ + v ∈ U := by simpa [eulerStep_apply, v] using hx₁
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • v ∈ U := by
    intro s hs
    have hcomb : x₀ + s • v = (1 - s) • x₀ + s • (x₀ + v) := by module
    rw [hcomb]
    exact hU hx₀ hx₁' (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  let g : ℝ → E := fun s ↦ F (x₀ + s • v) - F x₀ - s • DF x₀ v
  let g' : ℝ → E := fun s ↦ (DF (x₀ + s • v) - DF x₀) v
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    have hline : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x₀
    have hcomp : HasDerivAt (fun τ : ℝ ↦ F (x₀ + τ • v)) (DF (x₀ + s • v) v) s :=
      (hF _ (hseg s hs)).comp_hasDerivAt s hline
    have hlin : HasDerivAt (fun τ : ℝ ↦ F x₀ + τ • DF x₀ v) (DF x₀ v) s := by
      simpa using ((hasDerivAt_id s).smul_const (DF x₀ v)).const_add (F x₀)
    have hsub := hcomp.sub hlin
    have hfun : (fun τ : ℝ ↦ F (x₀ + τ • v)) - (fun τ : ℝ ↦ F x₀ + τ • DF x₀ v) = g := by
      funext τ
      simp only [Pi.sub_apply, g]
      abel
    rwa [hfun] at hsub
  let B : ℝ → ℝ := fun s ↦ (L₂ * ‖v‖ ^ 2 / 2) * s ^ 2
  let B' : ℝ → ℝ := fun s ↦ (L₂ * ‖v‖ ^ 2) * s
  have hB : ∀ s, HasDerivAt B (B' s) s := by
    intro s
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := by
      convert (hasDerivAt_id s).mul (hasDerivAt_id s) using 1
      · funext τ
        simp only [Pi.mul_apply, id_eq, sq]
      · simp [two_mul]
    convert hsq.const_mul (L₂ * ‖v‖ ^ 2 / 2) using 1
    simp only [B']
    ring
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ B' s := by
    intro s hs
    have hmem : x₀ + s • v ∈ U := hseg s (Ico_subset_Icc_self hs)
    calc
      ‖g' s‖ = ‖(DF (x₀ + s • v) - DF x₀) v‖ := rfl
      _ ≤ ‖DF (x₀ + s • v) - DF x₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L₂ * ‖(x₀ + s • v) - x₀‖) * ‖v‖ := by
          gcongr
          exact hL₂ _ hmem _ hx₀
      _ = (L₂ * ‖v‖ ^ 2) * s := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
          ring
  have ha : ‖g 0‖ ≤ B 0 := by simp [g, B]
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    ha hB hbound (right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = F (eulerStep F t x₀) - F x₀ - t • DF x₀ (F x₀) := by
    simp [g, v, eulerStep_apply]
  have hv_sq : ‖v‖ ^ 2 = t ^ 2 * ‖F x₀‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hg1] at hres
  calc
    ‖F (eulerStep F t x₀) - F x₀ - t • DF x₀ (F x₀)‖
      ≤ B 1 := hres
    _ = (L₂ / 2) * t ^ 2 * ‖F x₀‖ ^ 2 := by
        simp only [B, hv_sq]
        ring

/-- Second-order Taylor remainder bound for an ODE solution `x : ℝ → E` on `Set.Icc 0 T`:
when `x''(t) = DF (x t) (F (x t))` varies `M₃`-Lipschitzly from `t = 0`, we have
`‖x t - eulerStep F t x₀ - (t ^ 2 / 2) • DF x₀ (F x₀)‖ ≤ (M₃ / 6) * t ^ 3`. -/
theorem norm_odeSol_sub_eulerStep_sub_half_sq_le {F : E → E} {Ω : Set E} {x₀ : E}
    {DF : E → E →L[ℝ] E} {T M₃ : ℝ} {x : ℝ → E}
    (hx : IsODESolOn F Ω x₀ (Set.Icc 0 T) x)
    (hx'' : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F (x τ)) (DF (x t) (F (x t))) (Set.Icc 0 T) t)
    (hM₃ : ∀ t ∈ Set.Icc 0 T, ‖DF (x t) (F (x t)) - DF x₀ (F x₀)‖ ≤ M₃ * |t|)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖x t - eulerStep F t x₀ - (t ^ 2 / 2) • DF x₀ (F x₀)‖ ≤ (M₃ / 6) * t ^ 3 := by
  let g₁ : ℝ → E := fun τ ↦ F (x τ) - F x₀ - τ • DF x₀ (F x₀)
  let g₁' : ℝ → E := fun τ ↦ DF (x τ) (F (x τ)) - DF x₀ (F x₀)
  have hg₁_deriv : ∀ τ ∈ Ico 0 T, HasDerivWithinAt g₁ (g₁' τ) (Ici τ) τ := by
    intro τ hτ
    have h1 : HasDerivWithinAt (fun s ↦ F (x s)) (DF (x τ) (F (x τ))) (Ici τ) τ :=
      (hx'' τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ)
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ F x₀ + s • DF x₀ (F x₀)) (DF x₀ (F x₀)) (Ici τ) τ := by
      simpa using (((hasDerivAt_id τ).smul_const (DF x₀ (F x₀))).const_add (F x₀)).hasDerivWithinAt
    have hsub := h1.sub h2
    have hfun : (fun s ↦ F (x s)) - (fun s : ℝ ↦ F x₀ + s • DF x₀ (F x₀)) = g₁ := by
      funext s
      simp only [Pi.sub_apply, g₁]
      abel
    rwa [hfun] at hsub
  have hg₁_cont : ContinuousOn g₁ (Icc 0 T) := by
    have h1 : ContinuousOn (fun τ ↦ F (x τ)) (Icc 0 T) :=
      fun τ hτ ↦ (hx'' τ hτ).continuousWithinAt
    have h2 : ContinuousOn (fun τ : ℝ ↦ F x₀ + τ • DF x₀ (F x₀)) (Icc 0 T) :=
      (Continuous.add continuous_const
        (Continuous.smul continuous_id continuous_const)).continuousOn
    have hsub := h1.sub h2
    have hfun : (fun τ ↦ F (x τ)) - (fun τ : ℝ ↦ F x₀ + τ • DF x₀ (F x₀)) = g₁ := by
      funext τ
      simp only [Pi.sub_apply, g₁]
      abel
    rwa [hfun] at hsub
  let B₁ : ℝ → ℝ := fun τ ↦ (M₃ / 2) * τ ^ 2
  let B₁' : ℝ → ℝ := fun τ ↦ M₃ * τ
  have hB₁ : ∀ τ, HasDerivAt B₁ (B₁' τ) τ := by
    intro τ
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
      convert (hasDerivAt_id τ).mul (hasDerivAt_id τ) using 1
      · funext s
        simp only [Pi.mul_apply, id_eq, sq]
      · simp [two_mul]
    convert hsq.const_mul (M₃ / 2) using 1
    simp only [B₁']
    ring
  have hg₁_le : ∀ τ ∈ Icc 0 T, ‖g₁ τ‖ ≤ (M₃ / 2) * τ ^ 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary hg₁_cont hg₁_deriv ?_ hB₁ ?_
    · simp [g₁, hx.apply_zero]
    · intro τ hτ
      have hb := hM₃ τ (Ico_subset_Icc_self hτ)
      rwa [abs_of_nonneg hτ.1] at hb
  let g₂ : ℝ → E := fun τ ↦ x τ - eulerStep F τ x₀ - (τ ^ 2 / 2) • DF x₀ (F x₀)
  have hg₂_deriv : ∀ τ ∈ Ico 0 T, HasDerivWithinAt g₂ (g₁ τ) (Ici τ) τ := by
    intro τ hτ
    have hx_right : HasDerivWithinAt x (F (x τ)) (Ici τ) τ :=
      (hx.hasDerivWithinAt (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hτ)
    have hpoly : HasDerivAt (fun s : ℝ ↦ eulerStep F s x₀ + (s ^ 2 / 2) • DF x₀ (F x₀))
        (F x₀ + τ • DF x₀ (F x₀)) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ eulerStep F s x₀) (F x₀) τ := by
        simpa [eulerStep_apply] using ((hasDerivAt_id τ).smul_const (F x₀)).const_add x₀
      have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • DF x₀ (F x₀)) (τ • DF x₀ (F x₀)) τ := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) τ τ := by
          have hsq0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
            convert (hasDerivAt_id τ).mul (hasDerivAt_id τ) using 1
            · funext s
              simp only [Pi.mul_apply, id_eq, sq]
            · simp [two_mul]
          convert hsq0.div_const 2 using 1
          ring
        exact hsq.smul_const (DF x₀ (F x₀))
      exact h1.add h2
    have hsub := hx_right.sub hpoly.hasDerivWithinAt
    have hfun : x - (fun s : ℝ ↦ eulerStep F s x₀ + (s ^ 2 / 2) • DF x₀ (F x₀)) = g₂ := by
      funext s
      simp only [Pi.sub_apply, g₂]
      abel
    rw [hfun] at hsub
    convert hsub using 1
    simp only [g₁]
    abel
  have hg₂_cont : ContinuousOn g₂ (Icc 0 T) := by
    have h1 : ContinuousOn (fun τ : ℝ ↦ eulerStep F τ x₀) (Icc 0 T) := by
      intro τ _
      have hd : HasDerivAt (fun s : ℝ ↦ eulerStep F s x₀) (F x₀) τ := by
        simpa [eulerStep_apply] using ((hasDerivAt_id τ).smul_const (F x₀)).const_add x₀
      exact hd.continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun τ : ℝ ↦ (τ ^ 2 / 2) • DF x₀ (F x₀)) (Icc 0 T) :=
      (((Continuous.pow continuous_id 2).div_const 2).smul continuous_const).continuousOn
    have hsub := (hx.continuousOn.sub h1).sub h2
    have hfun : (x - fun τ : ℝ ↦ eulerStep F τ x₀) -
        (fun τ : ℝ ↦ (τ ^ 2 / 2) • DF x₀ (F x₀)) = g₂ := by
      funext τ
      simp only [Pi.sub_apply, g₂]
    rwa [hfun] at hsub
  let B₂ : ℝ → ℝ := fun τ ↦ (M₃ / 6) * τ ^ 3
  let B₂' : ℝ → ℝ := fun τ ↦ (M₃ / 2) * τ ^ 2
  have hB₂ : ∀ τ, HasDerivAt B₂ (B₂' τ) τ := by
    intro τ
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
      convert (hasDerivAt_id τ).mul (hasDerivAt_id τ) using 1
      · funext s
        simp only [Pi.mul_apply, id_eq, sq]
      · simp [two_mul]
    have hcub : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * τ ^ 2) τ := by
      convert hsq.mul (hasDerivAt_id τ) using 1
      · funext s
        simp only [Pi.mul_apply, id_eq]
        ring
      · simp only [id_eq]
        ring
    convert hcub.const_mul (M₃ / 6) using 1
    simp only [B₂']
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hg₂_cont hg₂_deriv
    (by simp [g₂, B₂, hx.apply_zero, eulerStep_apply]) hB₂
    (fun τ hτ ↦ hg₁_le τ (Ico_subset_Icc_self hτ)) ht

/-- Cubic local truncation error bound (Eq. (14)) for the trapezoidal-like correction
`eulerStep F t x₀ + (t / 2) • (F (eulerStep F t x₀) - F x₀)` against the exact ODE solution. -/
theorem norm_trapezoidal_quad_err_le {F : E → E} {Ω : Set E} {x₀ : E}
    {DF : E → E →L[ℝ] E} {U : Set E} {T M₃ L₂ : ℝ} {x : ℝ → E}
    (hU : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hF : ∀ y ∈ U, HasFDerivAt F (DF y) y)
    (hL₂ : ∀ y ∈ U, ∀ z ∈ U, ‖DF y - DF z‖ ≤ L₂ * ‖y - z‖)
    (hx : IsODESolOn F Ω x₀ (Set.Icc 0 T) x)
    (hx'' : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F (x τ)) (DF (x t) (F (x t))) (Set.Icc 0 T) t)
    (hM₃ : ∀ t ∈ Set.Icc 0 T, ‖DF (x t) (F (x t)) - DF x₀ (F x₀)‖ ≤ M₃ * |t|)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hx₁ : eulerStep F t x₀ ∈ U) :
    ‖x t - eulerStep F t x₀ - (t / 2) • (F (eulerStep F t x₀) - F x₀)‖ ≤
      (M₃ / 6 + L₂ * ‖F x₀‖ ^ 2 / 4) * t ^ 3 := by
  have h1 := norm_odeSol_sub_eulerStep_sub_half_sq_le hx hx'' hM₃ ht
  have h2 := norm_f_eulerStep_sub_linear_le hU hx₀ hx₁ hF hL₂
  have hsplit : x t - eulerStep F t x₀ - (t / 2) • (F (eulerStep F t x₀) - F x₀) =
      (x t - eulerStep F t x₀ - (t ^ 2 / 2) • DF x₀ (F x₀)) -
        (t / 2) • (F (eulerStep F t x₀) - F x₀ - t • DF x₀ (F x₀)) := by
    module
  have ht2 : 0 ≤ t / 2 := div_nonneg ht.1 (by norm_num)
  rw [hsplit]
  calc
    ‖(x t - eulerStep F t x₀ - (t ^ 2 / 2) • DF x₀ (F x₀)) -
        (t / 2) • (F (eulerStep F t x₀) - F x₀ - t • DF x₀ (F x₀))‖
      ≤ ‖x t - eulerStep F t x₀ - (t ^ 2 / 2) • DF x₀ (F x₀)‖ +
          ‖(t / 2) • (F (eulerStep F t x₀) - F x₀ - t • DF x₀ (F x₀))‖ := norm_sub_le _ _
    _ = ‖x t - eulerStep F t x₀ - (t ^ 2 / 2) • DF x₀ (F x₀)‖ +
          (t / 2) * ‖F (eulerStep F t x₀) - F x₀ - t • DF x₀ (F x₀)‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht2]
    _ ≤ (M₃ / 6) * t ^ 3 + (t / 2) * ((L₂ / 2) * t ^ 2 * ‖F x₀‖ ^ 2) := by gcongr
    _ = (M₃ / 6 + L₂ * ‖F x₀‖ ^ 2 / 4) * t ^ 3 := by ring

end TaylorErrorAnalysis

section AdaptiveCubicBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fundamental local error estimate (Eq. (15)) bounding `‖x t - adaptiveProjStep F t x₀‖`
by `t * projErrorIndicator F x₀ (eulerStep F t x₀)` plus an `O(t³)` remainder term. -/
theorem norm_sub_adaptiveProjStep_cubic_bound {F : E → E} {Ω : Set E} {x₀ : E}
    {DF : E → E →L[ℝ] E} {U : Set E} {T M₃ L₂ : ℝ} {x : ℝ → E}
    (hU : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hF : ∀ y ∈ U, HasFDerivAt F (DF y) y)
    (hL₂ : ∀ y ∈ U, ∀ z ∈ U, ‖DF y - DF z‖ ≤ L₂ * ‖y - z‖)
    (hx : IsODESolOn F Ω x₀ (Set.Icc 0 T) x)
    (hx'' : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F (x τ)) (DF (x t) (F (x t))) (Set.Icc 0 T) t)
    (hM₃ : ∀ t ∈ Set.Icc 0 T, ‖DF (x t) (F (x t)) - DF x₀ (F x₀)‖ ≤ M₃ * |t|)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hx₁ : eulerStep F t x₀ ∈ U) :
    ‖x t - adaptiveProjStep F t x₀‖ ≤
      t * projErrorIndicator F x₀ (eulerStep F t x₀) +
        (M₃ / 6 + L₂ * ‖F x₀‖ ^ 2 / 4) * t ^ 3 := by
  have hbase := norm_sub_adaptiveProjStep_le x F t x₀
  have hquad := norm_trapezoidal_quad_err_le hU hx₀ hF hL₂ hx hx'' hM₃ ht hx₁
  rw [abs_of_nonneg ht.1] at hbase
  linarith

end AdaptiveCubicBound

/-! ### 3. Step-Size Prediction, Reduction, and Backtracking (`Algorithm 1`) -/

section StepReduction

/-- Step-size halving sequence `t / 2 ^ m` corresponding to `R(t) = t / 2` in Section 4. -/
noncomputable def halvingStep (t : ℝ) (m : ℕ) : ℝ := t / 2 ^ m

/-- Defining formula for `halvingStep`. -/
theorem halvingStep_def (t : ℝ) (m : ℕ) : halvingStep t m = t / 2 ^ m := by
  unfold halvingStep
  rfl

/-- Zero-step halving leaves `t` unchanged. -/
@[simp, grind =]
theorem halvingStep_zero (t : ℝ) : halvingStep t 0 = t := by
  simp [halvingStep_def]

/-- Successor step of `halvingStep` divides by `2`. -/
@[simp, grind =]
theorem halvingStep_succ (t : ℝ) (m : ℕ) : halvingStep t (m + 1) = halvingStep t m / 2 := by
  simp [halvingStep_def, pow_succ, div_div]

/-- `halvingStep t m` equals `m`-fold iteration of `s ↦ s / 2` starting at `t`. -/
theorem halvingStep_eq_iterate (t : ℝ) (m : ℕ) :
    halvingStep t m = (fun s : ℝ ↦ s / 2)^[m] t := by
  induction m with
  | zero => simp
  | succ k ih => rw [halvingStep_succ, Function.iterate_succ_apply', ih]

/-- `halvingStep t m` is strictly positive whenever `0 < t`. -/
theorem halvingStep_pos {t : ℝ} (ht : 0 < t) (m : ℕ) : 0 < halvingStep t m := by
  rw [halvingStep_def]
  positivity

/-- `halvingStep t m` is at most `t` whenever `0 ≤ t`. -/
theorem halvingStep_le {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : halvingStep t m ≤ t := by
  rw [halvingStep_def]
  exact div_le_self ht (one_le_pow₀ (by norm_num))

/-- `halvingStep t` is antitone in `m` whenever `0 ≤ t`. -/
theorem halvingStep_antitone {t : ℝ} (ht : 0 ≤ t) : Antitone (halvingStep t) := by
  intro m n hmn
  rw [halvingStep_def, halvingStep_def]
  gcongr
  norm_num

/-- Positivity along iterates `R^[m] t₀` for a positive step-size reduction `R`. -/
theorem iterate_pos_of_pos {R : ℝ → ℝ} (hR : ∀ t > 0, 0 < R t) {t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ) :
    0 < R^[m] t₀ := by
  induction m with
  | zero => exact ht₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hR _ ih

/-- Geometric upper bound `R^[m] t₀ ≤ ρ ^ m * t₀` for a contractive reduction `R`. -/
theorem iterate_le_pow_mul {R : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hR : ∀ t > 0, 0 < R t ∧ R t ≤ ρ * t) {t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ) :
    R^[m] t₀ ≤ ρ ^ m * t₀ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hpos : 0 < R^[k] t₀ := iterate_pos_of_pos (fun t ht ↦ (hR t ht).1) ht₀ k
    calc
      R (R^[k] t₀) ≤ ρ * R^[k] t₀ := (hR _ hpos).2
      _ ≤ ρ * (ρ ^ k * t₀) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * t₀ := by rw [pow_succ']; ring

/-- Monotonicity (antitone) along `R^[m] t₀` whenever `0 < R t ≤ t` for `t > 0`. -/
theorem iterate_antitone_of_le_self {R : ℝ → ℝ}
    (hR : ∀ t > 0, 0 < R t ∧ R t ≤ t) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Antitone (fun m : ℕ ↦ R^[m] t₀) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Function.iterate_succ_apply']
  have hpos : 0 < R^[k] t₀ := iterate_pos_of_pos (fun t ht ↦ (hR t ht).1) ht₀ k
  exact (hR _ hpos).2

/-- Finite inner-loop termination bound: for any `t₀ > 0`, `tLower > 0`, and contractive reduction
`R` with `0 < ρ < 1`, there exists `m : ℕ` with `R^[m] t₀ < tLower`. -/
theorem exists_inner_termination {R : ℝ → ℝ} {ρ t₀ tLower : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hR : ∀ t > 0, 0 < R t ∧ R t ≤ ρ * t)
    (ht₀ : 0 < t₀) (htLower : 0 < tLower) :
    ∃ m : ℕ, R^[m] t₀ < tLower := by
  have htend : Tendsto (fun m : ℕ ↦ ρ ^ m * t₀) atTop (𝓝 (0 * t₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const t₀
  rw [zero_mul] at htend
  obtain ⟨m, hm⟩ := ((tendsto_order.mp htend).2 tLower htLower).exists
  exact ⟨m, (iterate_le_pow_mul hρ0.le hR ht₀ m).trans_lt hm⟩

end StepReduction

section StepSizeAndBacktracking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicted next step size `min 1 (τ / γ(x₀, x₁))` in Step 25 of Algorithm 1, guarded so that
`γ(x₀, x₁) = 0` yields step size `1` in accordance with Remark 3.3. -/
noncomputable def predictedStepSize (F : E → E) (τ : ℝ) (x₀ x₁ : E) : ℝ :=
  if projErrorIndicator F x₀ x₁ = 0 then 1 else min 1 (τ / projErrorIndicator F x₀ x₁)

/-- Defining formula for `predictedStepSize`. -/
theorem predictedStepSize_def (F : E → E) (τ : ℝ) (x₀ x₁ : E) :
    predictedStepSize F τ x₀ x₁ =
      if projErrorIndicator F x₀ x₁ = 0 then 1
      else min 1 (τ / projErrorIndicator F x₀ x₁) := by
  unfold predictedStepSize
  rfl

/-- When `projErrorIndicator F x₀ x₁ = 0`, `predictedStepSize` returns `1`. -/
@[simp]
theorem predictedStepSize_of_eq_zero {F : E → E} (τ : ℝ) {x₀ x₁ : E}
    (h : projErrorIndicator F x₀ x₁ = 0) :
    predictedStepSize F τ x₀ x₁ = 1 := by
  simp [predictedStepSize_def, h]

/-- When `projErrorIndicator F x₀ x₁ ≠ 0`, `predictedStepSize` equals
`min 1 (τ / projErrorIndicator F x₀ x₁)`. -/
theorem predictedStepSize_of_ne_zero {F : E → E} (τ : ℝ) {x₀ x₁ : E}
    (h : projErrorIndicator F x₀ x₁ ≠ 0) :
    predictedStepSize F τ x₀ x₁ = min 1 (τ / projErrorIndicator F x₀ x₁) := by
  simp [predictedStepSize_def, h]

/-- `predictedStepSize` is strictly positive whenever `0 < τ`. -/
theorem predictedStepSize_pos {F : E → E} {τ : ℝ} (hτ : 0 < τ) (x₀ x₁ : E) :
    0 < predictedStepSize F τ x₀ x₁ := by
  by_cases h0 : projErrorIndicator F x₀ x₁ = 0
  · simp [h0]
  · rw [predictedStepSize_of_ne_zero τ h0]
    have hpos : 0 < projErrorIndicator F x₀ x₁ :=
      lt_of_le_of_ne (projErrorIndicator_nonneg F x₀ x₁) (Ne.symm h0)
    exact lt_min zero_lt_one (div_pos hτ hpos)

/-- `predictedStepSize` is always at most `1`. -/
theorem predictedStepSize_le_one (F : E → E) (τ : ℝ) (x₀ x₁ : E) :
    predictedStepSize F τ x₀ x₁ ≤ 1 := by
  by_cases h0 : projErrorIndicator F x₀ x₁ = 0
  · simp [h0]
  · rw [predictedStepSize_of_ne_zero τ h0]
    exact min_le_left _ _

/-- Inner backtracking loop (`Steps 8–22` of Algorithm 1): searches `m = 0, 1, ...` along
`t_m = R^[m] t₀` for the first iterate where either `t_m < tLower` (returning `none`) or
`t_m * projErrorIndicator F x₀ (eulerStep F t_m x₀) ≤ τ` (returning `some t_m`). -/
noncomputable def innerBacktrackStep (F : E → E) (R : ℝ → ℝ) (tLower τ : ℝ) (x₀ : E)
    (t₀ : ℝ) : Option ℝ := by
  classical
  let P : ℕ → Prop := fun m ↦
    R^[m] t₀ < tLower ∨
      R^[m] t₀ * projErrorIndicator F x₀ (eulerStep F (R^[m] t₀) x₀) ≤ τ
  exact if h : ∃ m : ℕ, P m then
    let m₀ := Nat.find h
    if R^[m₀] t₀ < tLower then none else some (R^[m₀] t₀)
  else
    none

/-- Defining formula for `innerBacktrackStep`. -/
theorem innerBacktrackStep_def (F : E → E) (R : ℝ → ℝ) (tLower τ : ℝ) (x₀ : E) (t₀ : ℝ) :
    innerBacktrackStep F R tLower τ x₀ t₀ = by
      classical
      let P : ℕ → Prop := fun m ↦
        R^[m] t₀ < tLower ∨
          R^[m] t₀ * projErrorIndicator F x₀ (eulerStep F (R^[m] t₀) x₀) ≤ τ
      exact if h : ∃ m : ℕ, P m then
        let m₀ := Nat.find h
        if R^[m₀] t₀ < tLower then none else some (R^[m₀] t₀)
      else
        none := by
  unfold innerBacktrackStep
  rfl

/-- Immediate acceptance at `m = 0` when `tLower ≤ t₀` and
`t₀ * projErrorIndicator F x₀ (eulerStep F t₀ x₀) ≤ τ`. -/
theorem innerBacktrackStep_eq_some_zero_of_le {F : E → E} {R : ℝ → ℝ} {tLower τ t₀ : ℝ}
    {x₀ : E} (hlow : tLower ≤ t₀)
    (hacc : t₀ * projErrorIndicator F x₀ (eulerStep F t₀ x₀) ≤ τ) :
    innerBacktrackStep F R tLower τ x₀ t₀ = some t₀ := by
  have hex : ∃ m : ℕ, R^[m] t₀ < tLower ∨
      R^[m] t₀ * projErrorIndicator F x₀ (eulerStep F (R^[m] t₀) x₀) ≤ τ :=
    ⟨0, Or.inr (by simpa using hacc)⟩
  rw [innerBacktrackStep_def]
  dsimp only
  split_ifs with hlt
  · have hfind : Nat.find hex = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_le (Or.inr (by simpa using hacc)))
    rw [hfind, Function.iterate_zero_apply] at hlt
    exact False.elim (not_lt.mpr hlow hlt)
  · have hfind : Nat.find hex = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_le (Or.inr (by simpa using hacc)))
    rw [hfind, Function.iterate_zero_apply]

/-- Characterization of an accepted step `innerBacktrackStep F R tLower τ x₀ t₀ = some t`:
`t = R^[m] t₀` for the minimal `m` satisfying the tolerance criterion, with `tLower ≤ R^[k] t₀`
and `τ < R^[k] t₀ * projErrorIndicator ...` for all `k < m`. -/
theorem innerBacktrackStep_spec {F : E → E} {R : ℝ → ℝ} {tLower τ t₀ t : ℝ} {x₀ : E}
    (h : innerBacktrackStep F R tLower τ x₀ t₀ = some t) :
    ∃ m : ℕ, t = R^[m] t₀ ∧ tLower ≤ t ∧
      t * projErrorIndicator F x₀ (eulerStep F t x₀) ≤ τ ∧
      ∀ k < m, tLower ≤ R^[k] t₀ ∧
        τ < R^[k] t₀ * projErrorIndicator F x₀ (eulerStep F (R^[k] t₀) x₀) := by
  rw [innerBacktrackStep_def] at h
  dsimp only at h
  split_ifs at h with hex hlow
  injection h with hEq
  subst hEq
  set m₀ := Nat.find hex
  have hspec := Nat.find_spec hex
  have hlow' : tLower ≤ R^[m₀] t₀ := not_lt.mp hlow
  have hacc : R^[m₀] t₀ * projErrorIndicator F x₀ (eulerStep F (R^[m₀] t₀) x₀) ≤ τ :=
    hspec.resolve_left hlow
  refine ⟨m₀, rfl, hlow', hacc, fun k hk ↦ ?_⟩
  have hnot := Nat.find_min hex hk
  push Not at hnot
  exact hnot

/-- Acceptance guarantee for inner backtracking when `F` is continuous at `x₀`: for any `τ > 0`,
`t₀ > 0`, and contractive reduction `R`, for all sufficiently small `tLower > 0` the inner
backtracking loop accepts some step `t ∈ [tLower, t₀]` satisfying
`t * γ(x₀, eulerStep F t x₀) ≤ τ`. -/
theorem innerBacktrack_accepts_of_continuousAt {F : E → E} {R : ℝ → ℝ} {ρ τ t₀ : ℝ}
    {x₀ : E} (hF : ContinuousAt F x₀) (hτ : 0 < τ) (ht₀ : 0 < t₀)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hR : ∀ s > 0, 0 < R s ∧ R s ≤ ρ * s) :
    ∃ δ > 0, ∀ tLower, 0 < tLower → tLower ≤ δ →
      ∃ t, innerBacktrackStep F R tLower τ x₀ t₀ = some t ∧
        tLower ≤ t ∧ t ≤ t₀ ∧ t * projErrorIndicator F x₀ (eulerStep F t x₀) ≤ τ := by
  have hcont_step : ContinuousAt (fun s : ℝ ↦ F (eulerStep F s x₀)) 0 := by
    have h1 : ContinuousAt (fun s : ℝ ↦ eulerStep F s x₀) 0 := by
      have hd : HasDerivAt (fun s : ℝ ↦ eulerStep F s x₀) (F x₀) 0 := by
        simpa [eulerStep_apply] using ((hasDerivAt_id (0 : ℝ)).smul_const (F x₀)).const_add x₀
      exact hd.continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ ↦ eulerStep F s x₀)
      (by simpa [eulerStep_zero_step] using hF) h1
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont_step 1 zero_lt_one
  have hR_le : ∀ s > 0, 0 < R s ∧ R s ≤ s := fun s hs ↦
    ⟨(hR s hs).1, (hR s hs).2.trans (mul_le_of_le_one_left hs.le hρ1.le)⟩
  have hη : 0 < min δ₁ (2 * τ) := lt_min hδ₁ (by positivity)
  obtain ⟨m, hm⟩ := exists_inner_termination hρ0 hρ1 hR ht₀ hη
  refine ⟨R^[m] t₀, iterate_pos_of_pos (fun s hs ↦ (hR s hs).1) ht₀ m, fun tLower _ htL_le ↦ ?_⟩
  have hm_pos : 0 < R^[m] t₀ := iterate_pos_of_pos (fun s hs ↦ (hR s hs).1) ht₀ m
  have hm_lt1 : R^[m] t₀ < δ₁ := lt_of_lt_of_le hm (min_le_left _ _)
  have hm_lt2 : R^[m] t₀ < 2 * τ := lt_of_lt_of_le hm (min_le_right _ _)
  have hdist : dist (F (eulerStep F (R^[m] t₀) x₀)) (F (eulerStep F 0 x₀)) < 1 := by
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hm_pos]
    exact hm_lt1
  have hnorm_diff : ‖F x₀ - F (eulerStep F (R^[m] t₀) x₀)‖ ≤ 1 := by
    rw [norm_sub_rev, ← dist_eq_norm]
    simpa [eulerStep_zero_step] using hdist.le
  have hind_le : projErrorIndicator F x₀ (eulerStep F (R^[m] t₀) x₀) ≤ 2⁻¹ := by
    calc
      projErrorIndicator F x₀ (eulerStep F (R^[m] t₀) x₀)
        ≤ 2⁻¹ * ‖F x₀ - F (eulerStep F (R^[m] t₀) x₀)‖ := projErrorIndicator_le_half_norm_sub _ _ _
      _ ≤ 2⁻¹ * 1 := by gcongr
      _ = 2⁻¹ := mul_one _
  have hm_acc : R^[m] t₀ * projErrorIndicator F x₀ (eulerStep F (R^[m] t₀) x₀) ≤ τ := by
    calc
      R^[m] t₀ * projErrorIndicator F x₀ (eulerStep F (R^[m] t₀) x₀)
        ≤ R^[m] t₀ * 2⁻¹ := mul_le_mul_of_nonneg_left hind_le hm_pos.le
      _ ≤ (2 * τ) * 2⁻¹ := by gcongr
      _ = τ := by ring
  have hex : ∃ k : ℕ, R^[k] t₀ < tLower ∨
      R^[k] t₀ * projErrorIndicator F x₀ (eulerStep F (R^[k] t₀) x₀) ≤ τ :=
    ⟨m, Or.inr hm_acc⟩
  have hanti := iterate_antitone_of_le_self hR_le ht₀
  have hres : innerBacktrackStep F R tLower τ x₀ t₀ = some (R^[Nat.find hex] t₀) := by
    rw [innerBacktrackStep_def]
    dsimp only
    split_ifs with hlt
    · have hm₀_le_m : Nat.find hex ≤ m := Nat.find_le (Or.inr hm_acc)
      have hlow_m₀ : tLower ≤ R^[Nat.find hex] t₀ := htL_le.trans (hanti hm₀_le_m)
      exact False.elim (not_lt.mpr hlow_m₀ hlt)
    · rfl
  obtain ⟨k, _, hk_low, hk_acc, _⟩ := innerBacktrackStep_spec hres
  exact ⟨R^[Nat.find hex] t₀, hres, hk_low, hanti (Nat.zero_le _), hk_acc⟩

end StepSizeAndBacktracking

/-! ### 4. Outer State Machine for Algorithm 1 -/

section OuterInit

/-- Execution state of Algorithm 1: either actively running at `(x, t)`,
converged with approximate root `x`, or stopped because the step size dropped below `tLower`. -/
inductive AdaptiveState (E : Type*) where
  | running (x : E) (t : ℝ)
  | converged (x : E)
  | stopped (x : E) (t : ℝ)

/-- Initial state of Algorithm 1 (`Steps 2–3`): `x ← x₀` and `t ← initialStepSize F τ x₀`. -/
noncomputable def adaptiveInit {E : Type*} [NormedAddCommGroup E] (F : E → E) (τ : ℝ) (x₀ : E) :
    AdaptiveState E :=
  .running x₀ (initialStepSize F τ x₀)

/-- Defining formula for `adaptiveInit`. -/
theorem adaptiveInit_def {E : Type*} [NormedAddCommGroup E] (F : E → E) (τ : ℝ) (x₀ : E) :
    adaptiveInit F τ x₀ = .running x₀ (initialStepSize F τ x₀) := by
  unfold adaptiveInit
  rfl

end OuterInit

section OuterAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single outer iteration (`Steps 5–26`) of Algorithm 1. -/
noncomputable def adaptiveStep (F : E → E) (R : ℝ → ℝ) (tLower τ ε : ℝ) :
    AdaptiveState E → AdaptiveState E
  | .converged x => .converged x
  | .stopped x t => .stopped x t
  | .running x t =>
    if ‖F x‖ ≤ ε then
      .converged x
    else
      match innerBacktrackStep F R tLower τ x t with
      | none => .stopped x t
      | some tAcc =>
        .running (adaptiveProjStep F tAcc x) (predictedStepSize F τ x (eulerStep F tAcc x))

/-- Defining formula for `adaptiveStep`. -/
theorem adaptiveStep_def (F : E → E) (R : ℝ → ℝ) (tLower τ ε : ℝ) (st : AdaptiveState E) :
    adaptiveStep F R tLower τ ε st =
      match st with
      | .converged x => .converged x
      | .stopped x t => .stopped x t
      | .running x t =>
        if ‖F x‖ ≤ ε then
          .converged x
        else
          match innerBacktrackStep F R tLower τ x t with
          | none => .stopped x t
          | some tAcc =>
            .running (adaptiveProjStep F tAcc x)
              (predictedStepSize F τ x (eulerStep F tAcc x)) := by
  unfold adaptiveStep
  cases st <;> rfl

/-- `k`-step outer iteration sequence generated by Algorithm 1 starting from `x₀`. -/
noncomputable def adaptiveRun (F : E → E) (R : ℝ → ℝ) (tLower τ ε : ℝ) (x₀ : E) :
    ℕ → AdaptiveState E
  | 0 => adaptiveInit F τ x₀
  | k + 1 => adaptiveStep F R tLower τ ε (adaptiveRun F R tLower τ ε x₀ k)

/-- Initial state of `adaptiveRun` at `k = 0`. -/
@[simp, grind =]
theorem adaptiveRun_zero (F : E → E) (R : ℝ → ℝ) (tLower τ ε : ℝ) (x₀ : E) :
    adaptiveRun F R tLower τ ε x₀ 0 = adaptiveInit F τ x₀ := by
  rw [adaptiveRun]

/-- One-step recursion for `adaptiveRun`. -/
@[simp, grind =]
theorem adaptiveRun_succ (F : E → E) (R : ℝ → ℝ) (tLower τ ε : ℝ) (x₀ : E) (k : ℕ) :
    adaptiveRun F R tLower τ ε x₀ (k + 1) =
      adaptiveStep F R tLower τ ε (adaptiveRun F R tLower τ ε x₀ k) := by
  rw [adaptiveRun]

/-- Defining formula for `adaptiveRun` via `Nat.rec`. -/
theorem adaptiveRun_def (F : E → E) (R : ℝ → ℝ) (tLower τ ε : ℝ) (x₀ : E) (k : ℕ) :
    adaptiveRun F R tLower τ ε x₀ k =
      Nat.rec (adaptiveInit F τ x₀) (fun _ st ↦ adaptiveStep F R tLower τ ε st) k := by
  induction k with
  | zero => exact adaptiveRun_zero F R tLower τ ε x₀
  | succ n ih => rw [adaptiveRun_succ, ih]

/-- When `‖F x‖ ≤ ε`, `adaptiveStep` terminates in `.converged x` (`Steps 5–6`). -/
theorem adaptiveStep_converged_of_norm_le {F : E → E} {R : ℝ → ℝ} {tLower τ ε t : ℝ}
    {x : E} (hx : ‖F x‖ ≤ ε) :
    adaptiveStep F R tLower τ ε (.running x t) = .converged x := by
  simp [adaptiveStep_def, hx]

/-- When `ε < ‖F x‖` and inner backtracking fails (`none`), `adaptiveStep` transitions to
`.stopped x t` (`Step 10`). -/
theorem adaptiveStep_stopped_of_inner_none {F : E → E} {R : ℝ → ℝ} {tLower τ ε t : ℝ}
    {x : E} (hx : ε < ‖F x‖) (hback : innerBacktrackStep F R tLower τ x t = none) :
    adaptiveStep F R tLower τ ε (.running x t) = .stopped x t := by
  simp [adaptiveStep_def, not_le.mpr hx, hback]

/-- When `ε < ‖F x‖` and inner backtracking accepts `some tAcc`, `adaptiveStep` updates
`x` via `adaptiveProjStep F tAcc x` and predicts the next step via `predictedStepSize`
(`Steps 23–25`). -/
theorem adaptiveStep_running_of_inner_some {F : E → E} {R : ℝ → ℝ} {tLower τ ε t tAcc : ℝ}
    {x : E} (hx : ε < ‖F x‖) (hback : innerBacktrackStep F R tLower τ x t = some tAcc) :
    adaptiveStep F R tLower τ ε (.running x t) =
      .running (adaptiveProjStep F tAcc x) (predictedStepSize F τ x (eulerStep F tAcc x)) := by
  simp [adaptiveStep_def, not_le.mpr hx, hback]

/-- Active-transition invariants of `adaptiveStep`: whenever `.running x t` advances to
`.running x' t'`, `x' = adaptiveProjStep F tAcc x` for an accepted `tAcc ∈ [tLower, t]` with
`tAcc * projErrorIndicator F x (eulerStep F tAcc x) ≤ τ`, and `0 < t' ∧ t' ≤ 1`. -/
theorem adaptiveStep_step_bounds {F : E → E} {R : ℝ → ℝ} {tLower τ ε t t' : ℝ}
    {x x' : E} (hτ : 0 < τ) (ht : 0 < t) (hR : ∀ s > 0, 0 < R s ∧ R s ≤ s)
    (hstep : adaptiveStep F R tLower τ ε (.running x t) = .running x' t') :
    ∃ tAcc, innerBacktrackStep F R tLower τ x t = some tAcc ∧
      tLower ≤ tAcc ∧ tAcc ≤ t ∧ 0 < tAcc ∧
      tAcc * projErrorIndicator F x (eulerStep F tAcc x) ≤ τ ∧
      x' = adaptiveProjStep F tAcc x ∧
      t' = predictedStepSize F τ x (eulerStep F tAcc x) ∧
      0 < t' ∧ t' ≤ 1 := by
  rw [adaptiveStep_def] at hstep
  dsimp only at hstep
  split_ifs at hstep with hnorm
  obtain ⟨tAcc, hback⟩ : ∃ tAcc, innerBacktrackStep F R tLower τ x t = some tAcc := by
    cases h : innerBacktrackStep F R tLower τ x t with
    | none =>
      rw [h] at hstep
      cases hstep
    | some tAcc =>
      exact ⟨tAcc, rfl⟩
  rw [hback] at hstep
  injection hstep with hx' ht'
  obtain ⟨m, hm_eq, hm_low, hm_acc, _⟩ := innerBacktrackStep_spec hback
  have hm_pos : 0 < tAcc := by
    rw [hm_eq]
    exact iterate_pos_of_pos (fun s hs ↦ (hR s hs).1) ht m
  have hm_le : tAcc ≤ t := by
    rw [hm_eq]
    exact iterate_antitone_of_le_self hR ht (Nat.zero_le m)
  refine ⟨tAcc, hback, hm_low, hm_le, hm_pos, hm_acc, hx'.symm, ht'.symm, ?_, ?_⟩
  · rw [← ht']
    exact predictedStepSize_pos hτ _ _
  · rw [← ht']
    exact predictedStepSize_le_one _ _ _ _

/-- Step-size invariant along `adaptiveRun`: every running state `(x, t)` satisfies
`t ∈ Set.Icc 0 1` whenever `0 < τ`. -/
theorem adaptiveRun_running_mem_Icc {F : E → E} {R : ℝ → ℝ} {tLower τ ε : ℝ} {x₀ x : E}
    {t : ℝ} (hτ : 0 < τ) (k : ℕ)
    (hrun : adaptiveRun F R tLower τ ε x₀ k = .running x t) :
    t ∈ Set.Icc (0 : ℝ) 1 := by
  induction k generalizing x t with
  | zero =>
    rw [adaptiveRun_zero, adaptiveInit_def] at hrun
    injection hrun with _ ht
    subst ht
    exact ⟨initialStepSize_nonneg F τ x₀, initialStepSize_le_one F τ x₀⟩
  | succ n ih =>
    rw [adaptiveRun_succ] at hrun
    cases hprev : adaptiveRun F R tLower τ ε x₀ n with
    | converged xPrev =>
      rw [hprev, adaptiveStep_def] at hrun
      cases hrun
    | stopped xPrev tPrev =>
      rw [hprev, adaptiveStep_def] at hrun
      cases hrun
    | running xPrev tPrev =>
      rw [hprev, adaptiveStep_def] at hrun
      dsimp only at hrun
      split_ifs at hrun with hnorm
      cases hback : innerBacktrackStep F R tLower τ xPrev tPrev with
      | none =>
        rw [hback] at hrun
        cases hrun
      | some tAcc =>
        rw [hback] at hrun
        injection hrun with _ ht
        subst ht
        exact ⟨(predictedStepSize_pos hτ _ _).le, predictedStepSize_le_one _ _ _ _⟩

end OuterAlgorithm

/-! ### 5. Local Quadratic Convergence Preservation near a Simple Root (`Remark 3.3`) -/

section QuadraticConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sharp upper bound on the unit-step projection error indicator near a root `x_inf`:
`projErrorIndicator F x (eulerStep F 1 x) ≤ (L₁ / 2) * (‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2)`. -/
theorem projErrorIndicator_eulerStep_one_le_sharp {F : E → E} {x_inf x : E} {r L₁ C₂ : ℝ}
    (hL₁_nonneg : 0 ≤ L₁) (hx : x ∈ Metric.ball x_inf r)
    (hx1 : eulerStep F 1 x ∈ Metric.ball x_inf r)
    (hL₁ : ∀ y ∈ Metric.ball x_inf r, ‖F y‖ ≤ L₁ * ‖y - x_inf‖)
    (hC₂ : ‖x + F x - x_inf‖ ≤ C₂ * ‖x - x_inf‖ ^ 2) :
    projErrorIndicator F x (eulerStep F 1 x) ≤
      (L₁ / 2) * (‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2) := by
  have hx_norm : ‖F x‖ ≤ L₁ * ‖x - x_inf‖ := hL₁ x hx
  have hx1_eq : eulerStep F 1 x = x + F x := by simp [eulerStep_apply]
  have hx1_norm : ‖F (eulerStep F 1 x)‖ ≤ L₁ * (C₂ * ‖x - x_inf‖ ^ 2) := by
    calc
      ‖F (eulerStep F 1 x)‖ ≤ L₁ * ‖eulerStep F 1 x - x_inf‖ := hL₁ _ hx1
      _ = L₁ * ‖x + F x - x_inf‖ := by rw [hx1_eq]
      _ ≤ L₁ * (C₂ * ‖x - x_inf‖ ^ 2) := mul_le_mul_of_nonneg_left hC₂ hL₁_nonneg
  calc
    projErrorIndicator F x (eulerStep F 1 x)
      ≤ 2⁻¹ * (‖F x‖ + ‖F (eulerStep F 1 x)‖) := projErrorIndicator_le_half_norm_add _ _ _
    _ ≤ 2⁻¹ * (L₁ * ‖x - x_inf‖ + L₁ * (C₂ * ‖x - x_inf‖ ^ 2)) := by gcongr
    _ = (L₁ / 2) * (‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2) := by ring

/-- Upper bound on the unit-step projection error indicator near a simple root (`1 ≤ L₁`):
`projErrorIndicator F x (eulerStep F 1 x) ≤
  (L₁ / 2) * (‖x - x_inf‖ + L₁ * C₂ * ‖x - x_inf‖ ^ 2)`. -/
theorem projErrorIndicator_eulerStep_one_le {F : E → E} {x_inf x : E} {r L₁ C₂ : ℝ}
    (hL₁_one : 1 ≤ L₁) (hC₂_nonneg : 0 ≤ C₂) (hx : x ∈ Metric.ball x_inf r)
    (hx1 : eulerStep F 1 x ∈ Metric.ball x_inf r)
    (hL₁ : ∀ y ∈ Metric.ball x_inf r, ‖F y‖ ≤ L₁ * ‖y - x_inf‖)
    (hC₂ : ‖x + F x - x_inf‖ ≤ C₂ * ‖x - x_inf‖ ^ 2) :
    projErrorIndicator F x (eulerStep F 1 x) ≤
      (L₁ / 2) * (‖x - x_inf‖ + L₁ * C₂ * ‖x - x_inf‖ ^ 2) := by
  have hL₁_nonneg : 0 ≤ L₁ := zero_le_one.trans hL₁_one
  refine (projErrorIndicator_eulerStep_one_le_sharp hL₁_nonneg hx hx1 hL₁ hC₂).trans ?_
  have hterm : C₂ * ‖x - x_inf‖ ^ 2 ≤ L₁ * C₂ * ‖x - x_inf‖ ^ 2 := by
    calc
      C₂ * ‖x - x_inf‖ ^ 2 = 1 * (C₂ * ‖x - x_inf‖ ^ 2) := (one_mul _).symm
      _ ≤ L₁ * (C₂ * ‖x - x_inf‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hL₁_one (by positivity)
      _ = L₁ * C₂ * ‖x - x_inf‖ ^ 2 := by ring
  gcongr

/-- Local quadratic convergence preservation (`Remark 3.3`): near a regular root `x_inf` where
`‖F y‖ ≤ L₁ * ‖y - x_inf‖` and `‖y + F y - x_inf‖ ≤ C₂ * ‖y - x_inf‖ ^ 2` on
`Metric.ball x_inf r` (`r > 0`, `L₁ > 0`, `C₂ ≥ 0`), there exists `δ ∈ (0, r]` such that for every
`x ∈ Metric.ball x_inf δ` (with `tLower ≤ 1` and `τ > 0`):
1. `projErrorIndicator F x (eulerStep F 1 x) ≤ (L₁ / 2) * (‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2)`;
2. the unit step `t = 1` satisfies `1 * projErrorIndicator F x (eulerStep F 1 x) ≤ τ`, is
   accepted immediately by `innerBacktrackStep`, and yields `predictedStepSize = 1`;
3. `‖adaptiveProjStep F 1 x - x_inf‖ ≤ C₂ * (1 + L₁) * ‖x - x_inf‖ ^ 2 ≤ (1 / 2) * ‖x - x_inf‖`. -/
theorem local_quadratic_convergence_adaptiveProj {F : E → E} {R : ℝ → ℝ} {x_inf : E}
    {r L₁ C₂ tLower τ : ℝ} (hr : 0 < r) (hL₁_pos : 0 < L₁) (hC₂_nonneg : 0 ≤ C₂)
    (htLower : tLower ≤ 1) (hτ : 0 < τ)
    (hL₁ : ∀ y ∈ Metric.ball x_inf r, ‖F y‖ ≤ L₁ * ‖y - x_inf‖)
    (hC₂ : ∀ y ∈ Metric.ball x_inf r, ‖y + F y - x_inf‖ ≤ C₂ * ‖y - x_inf‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ x ∈ Metric.ball x_inf δ,
      projErrorIndicator F x (eulerStep F 1 x) ≤
        (L₁ / 2) * (‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2) ∧
      1 * projErrorIndicator F x (eulerStep F 1 x) ≤ τ ∧
      innerBacktrackStep F R tLower τ x 1 = some 1 ∧
      predictedStepSize F τ x (eulerStep F 1 x) = 1 ∧
      ‖adaptiveProjStep F 1 x - x_inf‖ ≤ C₂ * (1 + L₁) * ‖x - x_inf‖ ^ 2 ∧
      ‖adaptiveProjStep F 1 x - x_inf‖ ≤ (1 / 2) * ‖x - x_inf‖ := by
  let δ := min 1 (min (r / (C₂ + 1))
    (min (2 * τ / (L₁ * (1 + C₂))) (1 / (2 * (C₂ * (1 + L₁) + 1)))))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_r_div : δ ≤ r / (C₂ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_r : δ ≤ r := hδ_le_r_div.trans (div_le_self hr.le (by linarith))
  have hδ_le_τ : δ ≤ 2 * τ / (L₁ * (1 + C₂)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_half : δ ≤ 1 / (2 * (C₂ * (1 + L₁) + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ_pos, hδ_le_r, fun x hx ↦ ?_⟩
  have hx_dist : ‖x - x_inf‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hx_nonneg : 0 ≤ ‖x - x_inf‖ := norm_nonneg _
  have hx_r : x ∈ Metric.ball x_inf r := Metric.ball_subset_ball hδ_le_r hx
  have hx_le_one : ‖x - x_inf‖ ≤ 1 := hx_dist.le.trans hδ_le_one
  have hx_sq_le : ‖x - x_inf‖ ^ 2 ≤ ‖x - x_inf‖ := by nlinarith
  have hx1_eq : eulerStep F 1 x = x + F x := by simp [eulerStep_apply]
  have hx1_dist : ‖eulerStep F 1 x - x_inf‖ ≤ C₂ * ‖x - x_inf‖ ^ 2 := by
    rw [hx1_eq]
    exact hC₂ x hx_r
  have hx1_r : eulerStep F 1 x ∈ Metric.ball x_inf r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : C₂ * ‖x - x_inf‖ ^ 2 ≤ C₂ * δ := by
      gcongr
      exact hx_sq_le.trans hx_dist.le
    have h2 : C₂ * δ < (C₂ + 1) * δ := by nlinarith
    have h3 : (C₂ + 1) * δ ≤ r := (le_div_iff₀' (by linarith)).mp hδ_le_r_div
    linarith
  have hind := projErrorIndicator_eulerStep_one_le_sharp hL₁_pos.le hx_r hx1_r hL₁ (hC₂ x hx_r)
  have hacc : 1 * projErrorIndicator F x (eulerStep F 1 x) ≤ τ := by
    rw [one_mul]
    have hpoly : (L₁ / 2) * (‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2) ≤
        (L₁ / 2) * (1 + C₂) * δ := by
      have hinner : ‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2 ≤ (1 + C₂) * δ := by
        calc
          ‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2
            ≤ δ + C₂ * δ := by
              have hsqδ : ‖x - x_inf‖ ^ 2 ≤ δ := hx_sq_le.trans hx_dist.le
              nlinarith
          _ = (1 + C₂) * δ := by ring
      have : 0 ≤ L₁ / 2 := by positivity
      calc
        (L₁ / 2) * (‖x - x_inf‖ + C₂ * ‖x - x_inf‖ ^ 2)
          ≤ (L₁ / 2) * ((1 + C₂) * δ) := mul_le_mul_of_nonneg_left hinner this
        _ = (L₁ / 2) * (1 + C₂) * δ := by ring
    have hτ' : (L₁ / 2) * (1 + C₂) * δ ≤ τ := by
      have hden : 0 < L₁ * (1 + C₂) := by positivity
      have hmul : L₁ * (1 + C₂) * δ ≤ 2 * τ := (le_div_iff₀' hden).mp hδ_le_τ
      linarith
    exact hind.trans (hpoly.trans hτ')
  have hback : innerBacktrackStep F R tLower τ x 1 = some 1 :=
    innerBacktrackStep_eq_some_zero_of_le htLower hacc
  have hpred : predictedStepSize F τ x (eulerStep F 1 x) = 1 := by
    by_cases h0 : projErrorIndicator F x (eulerStep F 1 x) = 0
    · exact predictedStepSize_of_eq_zero τ h0
    · rw [predictedStepSize_of_ne_zero τ h0]
      have hpos : 0 < projErrorIndicator F x (eulerStep F 1 x) :=
        lt_of_le_of_ne (projErrorIndicator_nonneg _ _ _) (Ne.symm h0)
      have hge1 : 1 ≤ τ / projErrorIndicator F x (eulerStep F 1 x) := by
        rw [one_le_div hpos]
        simpa using hacc
      exact min_eq_left hge1
  have hproj_diff : ‖eulerStep F 1 x - adaptiveProjStep F 1 x‖ ≤ ‖F (eulerStep F 1 x)‖ := by
    rw [eulerStep_sub_adaptiveProjStep, one_smul, adaptiveProjDir_apply]
    exact norm_sub_orthoProjVec_adaptiveProjDir_le F x (eulerStep F 1 x)
  have hquad : ‖adaptiveProjStep F 1 x - x_inf‖ ≤ C₂ * (1 + L₁) * ‖x - x_inf‖ ^ 2 := by
    have hsplit : adaptiveProjStep F 1 x - x_inf =
        (eulerStep F 1 x - x_inf) - (eulerStep F 1 x - adaptiveProjStep F 1 x) := by abel
    have hFx1 : ‖F (eulerStep F 1 x)‖ ≤ L₁ * (C₂ * ‖x - x_inf‖ ^ 2) :=
      (hL₁ _ hx1_r).trans (mul_le_mul_of_nonneg_left hx1_dist hL₁_pos.le)
    rw [hsplit]
    calc
      ‖(eulerStep F 1 x - x_inf) - (eulerStep F 1 x - adaptiveProjStep F 1 x)‖
        ≤ ‖eulerStep F 1 x - x_inf‖ + ‖eulerStep F 1 x - adaptiveProjStep F 1 x‖ :=
          norm_sub_le _ _
      _ ≤ C₂ * ‖x - x_inf‖ ^ 2 + L₁ * (C₂ * ‖x - x_inf‖ ^ 2) := by linarith
      _ = C₂ * (1 + L₁) * ‖x - x_inf‖ ^ 2 := by ring
  have hhalf : ‖adaptiveProjStep F 1 x - x_inf‖ ≤ (1 / 2) * ‖x - x_inf‖ := by
    have hcoeff : C₂ * (1 + L₁) * ‖x - x_inf‖ ≤ 1 / 2 := by
      have h1 : C₂ * (1 + L₁) * ‖x - x_inf‖ ≤ (C₂ * (1 + L₁) + 1) * δ := by
        have : 0 ≤ C₂ * (1 + L₁) := by positivity
        nlinarith
      have h2 : (C₂ * (1 + L₁) + 1) * δ ≤ 1 / 2 := by
        have hden : 0 < 2 * (C₂ * (1 + L₁) + 1) := by positivity
        have hmul := (le_div_iff₀' hden).mp hδ_le_half
        linarith
      exact h1.trans h2
    calc
      ‖adaptiveProjStep F 1 x - x_inf‖
        ≤ C₂ * (1 + L₁) * ‖x - x_inf‖ ^ 2 := hquad
      _ = (C₂ * (1 + L₁) * ‖x - x_inf‖) * ‖x - x_inf‖ := by ring
      _ ≤ (1 / 2) * ‖x - x_inf‖ := mul_le_mul_of_nonneg_right hcoeff hx_nonneg
  exact ⟨hind, hacc, hback, hpred, hquad, hhalf⟩

/-- Outer-algorithm unit-step lock-in near a simple root: there exists a uniform neighborhood
`Metric.ball x_inf δ` (`0 < δ ≤ r`) such that for every `x ∈ Metric.ball x_inf δ` with
`ε < ‖F x‖`, `adaptiveStep` from `.running x 1` takes an un-damped unit step
`x' = adaptiveProjStep F 1 x`, keeps step size `t' = 1`, and stays strictly inside
`Metric.ball x_inf δ` with quadratic error reduction. -/
theorem adaptiveStep_quadratic_step_near_root {F : E → E} {R : ℝ → ℝ} {x_inf : E}
    {r L₁ C₂ tLower τ ε : ℝ} (hr : 0 < r) (hL₁_pos : 0 < L₁) (hC₂_nonneg : 0 ≤ C₂)
    (htLower : tLower ≤ 1) (hτ : 0 < τ)
    (hL₁ : ∀ y ∈ Metric.ball x_inf r, ‖F y‖ ≤ L₁ * ‖y - x_inf‖)
    (hC₂ : ∀ y ∈ Metric.ball x_inf r, ‖y + F y - x_inf‖ ≤ C₂ * ‖y - x_inf‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ x ∈ Metric.ball x_inf δ, ε < ‖F x‖ →
      adaptiveStep F R tLower τ ε (.running x 1) = .running (adaptiveProjStep F 1 x) 1 ∧
      adaptiveProjStep F 1 x ∈ Metric.ball x_inf δ ∧
      ‖adaptiveProjStep F 1 x - x_inf‖ ≤ C₂ * (1 + L₁) * ‖x - x_inf‖ ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ_r, hloc⟩ :=
    local_quadratic_convergence_adaptiveProj (R := R) hr hL₁_pos hC₂_nonneg htLower hτ hL₁ hC₂
  refine ⟨δ, hδ_pos, hδ_r, fun x hx hx_norm ↦ ?_⟩
  obtain ⟨_, _, hback, hpred, hquad, hhalf⟩ := hloc x hx
  have hstep : adaptiveStep F R tLower τ ε (.running x 1) =
      .running (adaptiveProjStep F 1 x) 1 := by
    rw [adaptiveStep_running_of_inner_some hx_norm hback, hpred]
  have hx'_mem : adaptiveProjStep F 1 x ∈ Metric.ball x_inf δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    linarith [norm_nonneg (x - x_inf)]
  exact ⟨hstep, hx'_mem, hquad⟩

end QuadraticConvergence

end Papers.arxiv_1809_04337
