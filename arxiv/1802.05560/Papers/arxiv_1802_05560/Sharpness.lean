module

public import Papers.arxiv_1802_05560.Hypersurface
public import Papers.arxiv_1802_05560.ProperExtension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Sphere.Connected

/-!
# Regularity Sharpness Counterexample for Theorem 1 (`arXiv:1802.05560v1`)

Genuine-carrier formal counterexample showing that the $C^2$ regularity assumption ($k \ge 2$)
cannot be omitted from Theorem 1 in R. Duduchava, E. Shargorodsky, and G. Tephnadze,
*Extension of the unit normal vector field from a hypersurface*, `arXiv:1802.05560v1`:

- **Compact $C^1$ hypersurface without $C^1$ proper extension (`cuspC1Surface`)**:
  the curve $x_1^2 + x_2^2 - 1 - \frac{1}{10}|x_1|^{3/2} = 0$ in the annulus $\{x \in \mathbb{R}^2
  \mid 1/2 < \|x\| < 2\}$ is a compact $C^1$ implicit hypersurface
  (`cuspC1Surface_isImplicitHypersurface`), yet its unit normal fails to be differentiable at
  $(0, 1)$, so `cuspC1Surface` admits no $C^1$ proper extension (`cuspC1Surface_no_properExtension`)
  and no $C^2$ solution to the eikonal boundary value problem (`cuspC1Surface_no_eikonalBVP`) on
  any open neighborhood $W \supseteq \mathrm{cuspC1Surface}$.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.cuspC1Psi`, `Papers.arxiv_1802_05560.cuspC1Psi_def`,
  `Papers.arxiv_1802_05560.cuspC1Surface`, `Papers.arxiv_1802_05560.cuspC1Surface_def`,
  `Papers.arxiv_1802_05560.cuspC1Surface_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.cuspC1Surface_no_properExtension`,
  `Papers.arxiv_1802_05560.cuspC1Surface_no_eikonalBVP`: compact $C^1$ implicit hypersurface
  proving that $k \ge 2$ is sharp in Theorem 1.

## Source correspondence

- Theorem 1 regularity sharpness ($k = 1$ counterexample):
  `Papers.arxiv_1802_05560.cuspC1Surface_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.cuspC1Surface_no_properExtension`,
  `Papers.arxiv_1802_05560.cuspC1Surface_no_eikonalBVP`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### $C^1$ regularity insufficiency for Theorem 1 -/

section C1RegularitySharpness

/-- Defining function $\Psi(x_1, x_2) = x_1^2 + x_2^2 - 1 - \frac{1}{10}|x_1|^{3/2}$ on
the annulus $\{x \in \mathbb{R}^2 \mid 1/2 < \|x\| < 2\}$. -/
noncomputable def cuspC1Psi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 - 1 - (1 / 10 : ℝ) * |x 0| ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `cuspC1Psi`. -/
lemma cuspC1Psi_def (x : EuclideanSpace ℝ (Fin 2)) :
    cuspC1Psi x = x 0 ^ 2 + x 1 ^ 2 - 1 - (1 / 10 : ℝ) * |x 0| ^ (3 / 2 : ℝ) := rfl

/-- Compact $C^1$ implicit hypersurface $S = \{x \in \mathbb{R}^2 \mid 1/2 < \|x\| < 2,\;
\Psi(x) = 0\}$ whose unit normal fails to be differentiable at $(0, 1)$. -/
def cuspC1Surface : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ {y : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) < ‖y‖ ∧ ‖y‖ < 2} | cuspC1Psi x = 0}

/-- Unfolding lemma for `cuspC1Surface`. -/
lemma cuspC1Surface_def :
    cuspC1Surface =
      {x ∈ {y : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) < ‖y‖ ∧ ‖y‖ < 2} | cuspC1Psi x = 0} :=
  rfl

private noncomputable def signedSqrt (t : ℝ) : ℝ :=
  if 0 ≤ t then √t else -√(-t)

private lemma continuous_signedSqrt : Continuous signedSqrt := by
  rw [continuous_iff_continuousAt]
  intro a
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · have hev : signedSqrt =ᶠ[𝓝 a] fun t ↦ -√(-t) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t (ht : t < 0)
      simp [signedSqrt, ht.not_ge]
    exact ((Real.continuous_sqrt.comp continuous_neg).neg.continuousAt).congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨(ε ^ 2), pow_pos hε 2, fun {x} hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, show signedSqrt 0 = 0 by simp [signedSqrt], sub_zero]
    have h_abs : |signedSqrt x| = √|x| := by
      dsimp only [signedSqrt]
      split_ifs with h
      · rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h]
      · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg (not_le.mp h)]
    rw [h_abs]
    calc √|x| < √(ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg x) hx
      _ = ε := Real.sqrt_sq hε.le
  · have hev : signedSqrt =ᶠ[𝓝 a] fun t ↦ √t := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t (ht : 0 < t)
      simp [signedSqrt, ht.le]
    exact (Real.continuous_sqrt.continuousAt).congr hev.symm

private lemma hasDerivAt_abs_rpow_three_halves (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * signedSqrt a) a := by
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · have hev : (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) =ᶠ[𝓝 a] fun t ↦ (-t) ^ (3 / 2 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t (ht : t < 0)
      rw [abs_of_neg ht]
    have hneg := (hasDerivAt_id' a).neg
    have hpow := Real.hasDerivAt_rpow_const (x := -a) (p := (3 / 2 : ℝ))
      (Or.inl (neg_ne_zero.mpr hlt.ne))
    have hcomp := hpow.comp a hneg
    have heq : signedSqrt a = -√(-a) := by simp [signedSqrt, hlt.not_ge]
    rw [heq]
    refine hcomp.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  · have heq : signedSqrt 0 = 0 := by simp [signedSqrt]
    rw [heq, mul_zero, hasDerivAt_iff_tendsto_slope]
    have h0 : slope (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) 0 = fun t ↦ t⁻¹ * (|t| * √|t|) := by
      ext t
      by_cases ht : t = 0
      · simp [ht]
      · simp only [slope_def_field, sub_zero, abs_zero,
          Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (abs_pos.mpr ht),
          Real.rpow_one, Real.sqrt_eq_rpow, div_eq_inv_mul]
    have hbd : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, ‖t⁻¹ * (|t| * √|t|)‖ ≤ √|t| := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      by_cases ht : t = 0
      · simp [ht]
      · rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    have hsqrt : Filter.Tendsto (fun t : ℝ ↦ √|t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ √|t|) 0 :=
        (Real.continuous_sqrt.comp continuous_abs).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [h0]
    exact squeeze_zero_norm' hbd hsqrt
  · have hev : (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) =ᶠ[𝓝 a] fun t ↦ t ^ (3 / 2 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t (ht : 0 < t)
      rw [abs_of_pos ht]
    have hpow := Real.hasDerivAt_rpow_const (x := a) (p := (3 / 2 : ℝ)) (Or.inl hgt.ne')
    have heq : signedSqrt a = √a := by simp [signedSqrt, hgt.le]
    rw [heq]
    refine hpow.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private lemma contDiff_cuspC1Psi : ContDiff ℝ 1 cuspC1Psi := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2 - 1) :=
    ((p₀.contDiff.pow 2).add (p₁.contDiff.pow 2)).sub contDiff_const
  have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun t ↦ (hasDerivAt_abs_rpow_three_halves t).differentiableAt, ?_, ?_⟩
    · simp
    · rw [contDiff_zero]
      have hfd : fderiv ℝ (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) =
          fun t ↦ ((3 / 2 : ℝ) * signedSqrt t) • ContinuousLinearMap.id ℝ ℝ :=
        funext fun t ↦ by
          rw [(hasDerivAt_abs_rpow_three_halves t).hasFDerivAt.fderiv]
          exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
      rw [hfd]
      exact (continuous_const.mul continuous_signedSqrt).smul continuous_const
  exact h1.sub (contDiff_const.mul (h2.comp p₀.contDiff))

private lemma hasGradientAt_cuspC1Psi (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt cuspC1Psi
      (WithLp.toLp 2 ![2 * x 0 - (3 / 20 : ℝ) * signedSqrt (x 0), 2 * x 1]) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • p₀) x := by
    refine ((p₀.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext v; simp [p₀]
  have hp₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • p₁) x := by
    refine ((p₁.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext v; simp [p₁]
  have hcusp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * |y 0| ^ (3 / 2 : ℝ))
      (((3 / 20 : ℝ) * signedSqrt (x 0)) • p₀) x := by
    have hcomp := ((hasDerivAt_abs_rpow_three_halves (x 0)).comp_hasFDerivAt x
      p₀.hasFDerivAt).const_mul (1 / 10 : ℝ)
    refine hcomp.congr_fderiv ?_
    ext v; simp [p₀]; ring
  have hfd : HasFDerivAt cuspC1Psi
      (((2 * x 0) • p₀ + (2 * x 1) • p₁) - ((3 / 20 : ℝ) * signedSqrt (x 0)) • p₀) x := by
    change HasFDerivAt (fun y ↦ (y 0 ^ 2 + y 1 ^ 2 - 1) - (1 / 10 : ℝ) * |y 0| ^ (3 / 2 : ℝ)) _ x
    exact ((hp₀.fun_add hp₁).sub_const 1).fun_sub hcusp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, p₀, p₁, PiLp.proj_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma gradient_cuspC1Psi (x : EuclideanSpace ℝ (Fin 2)) :
    gradient cuspC1Psi x =
      WithLp.toLp 2 ![2 * x 0 - (3 / 20 : ℝ) * signedSqrt (x 0), 2 * x 1] :=
  (hasGradientAt_cuspC1Psi x).gradient

/-- `cuspC1Surface` is a compact $C^1$ implicit hypersurface in $\mathbb{R}^2$. -/
theorem cuspC1Surface_isImplicitHypersurface :
    IsImplicitHypersurface 2 1 cuspC1Surface ∧ IsCompact cuspC1Surface := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {y | (1 / 2 : ℝ) < ‖y‖ ∧ ‖y‖ < 2}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hΩ_pre : IsPreconnected Ω := by
    let y₀ : EuclideanSpace ℝ (Fin 2) := stdBasisVec 0
    have hy₀ : y₀ ∈ Ω := by simp [Ω, y₀]; norm_num
    refine isPreconnected_of_forall y₀ fun x hx ↦ ?_
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith [hx.1])
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let y : EuclideanSpace ℝ (Fin 2) := (‖x‖)⁻¹ • x
    have hy_sph : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    let seg : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ t • y) '' Ioo (1 / 2 : ℝ) 2
    have hseg_sub : seg ⊆ Ω := by
      rintro _ ⟨t, ht, rfl⟩
      have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy_sph
      rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hy_norm, mul_one]
      exact ht
    have hsph_conn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [isConnected_iff_connectedSpace]
      exact TauCeti.connectedSpace_euclideanSphere (by norm_num : 1 < 2)
    have hsph_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Ω := fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact ⟨by linarith, by linarith⟩
    refine ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪ seg, union_subset hsph_sub hseg_sub,
      Or.inl (by simp [y₀]), Or.inr ⟨‖x‖, hx, ?_⟩, ?_⟩
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    · exact hsph_conn.isPreconnected.union'
        ⟨y, hy_sph, 1, ⟨by norm_num, by norm_num⟩, one_smul ℝ y⟩
        (isPreconnected_Ioo.image _ (continuous_id.smul continuous_const).continuousOn)
  have hΩ_ne : Ω.Nonempty := ⟨stdBasisVec 0, by simp [Ω]; norm_num⟩
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun x hx ↦ by simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have hgrad : ∀ t ∈ Ω, gradient cuspC1Psi t ≠ 0 := by
    intro t ht h0
    have hgx := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    have hgy := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    rw [gradient_cuspC1Psi] at hgx hgy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hgx hgy
    have ht1 : t 1 = 0 := by linarith
    have ht0_norm : |t 0| = ‖t‖ := by
      have hsq : ‖t‖ ^ 2 = t 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ht1]
        simp [sq_abs]
      nlinarith [norm_nonneg t, abs_nonneg (t 0), sq_abs (t 0)]
    have ht0_lo : (1 / 2 : ℝ) < |t 0| := ht0_norm ▸ ht.1
    have h_abs_eq : 2 * |t 0| = (3 / 20 : ℝ) * √|t 0| := by
      rcases lt_or_gt_of_ne (abs_pos.mp (by linarith) : t 0 ≠ 0) with hlt | hgt
      · have hs : signedSqrt (t 0) = -√(-t 0) := by simp [signedSqrt, hlt.not_ge]
        rw [hs] at hgx
        rw [abs_of_neg hlt]
        linarith
      · have hs : signedSqrt (t 0) = √(t 0) := by simp [signedSqrt, hgt.le]
        rw [hs] at hgx
        rw [abs_of_pos hgt]
        linarith
    have hsq_eq := congrArg (fun r : ℝ ↦ r ^ 2) h_abs_eq
    dsimp only at hsq_eq
    rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg (t 0))] at hsq_eq
    nlinarith
  refine ⟨⟨Ω, cuspC1Psi, hΩ_open, hΩ_pre, hΩ_ne, hΩ_bdd, contDiff_cuspC1Psi.contDiffOn,
    hgrad, rfl⟩, ?_⟩
  let S' : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) | cuspC1Psi x = 0}
  have hSS' : cuspC1Surface = S' := by
    ext x
    simp only [cuspC1Surface_def, S', mem_sep_iff, Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
    constructor
    · rintro ⟨hxΩ, hxψ⟩
      have h01 : x 0 ^ 2 + x 1 ^ 2 = 1 + (1 / 10 : ℝ) * |x 0| ^ (3 / 2 : ℝ) := by
        linarith [cuspC1Psi_def x ▸ hxψ]
      have hx0_le : |x 0| ≤ 2 := by
        have hlt2 : ‖x‖ < 2 := hxΩ.2
        nlinarith [sq_abs (x 0), sq_nonneg (x 1), norm_nonneg x]
      have hrpow_le : |x 0| ^ (3 / 2 : ℝ) ≤ 4 := by
        have h1 : |x 0| ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)
        have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        norm_num at h2
        linarith
      have hsq_le : ‖x‖ ^ 2 ≤ 9 / 4 := by linarith
      exact ⟨by nlinarith [norm_nonneg x], hxψ⟩
    · rintro ⟨hx_ball, hxψ⟩
      have h01 : x 0 ^ 2 + x 1 ^ 2 = 1 + (1 / 10 : ℝ) * |x 0| ^ (3 / 2 : ℝ) := by
        linarith [cuspC1Psi_def x ▸ hxψ]
      have hrpow_nn : 0 ≤ |x 0| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      have hlo : 1 / 4 < ‖x‖ ^ 2 := by linarith
      have hx0_le : |x 0| ≤ 3 / 2 := by
        have : |x 0| ≤ ‖x‖ := by
          nlinarith [sq_abs (x 0), sq_nonneg (x 1), norm_nonneg x]
        linarith
      have hrpow_le : |x 0| ^ (3 / 2 : ℝ) ≤ 4 := by
        have h1 : |x 0| ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)
        have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        norm_num at h2
        linarith
      have hhi : ‖x‖ ^ 2 < 4 := by linarith
      exact ⟨⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg x]⟩, hxψ⟩
  rw [hSS']
  exact (isCompact_closedBall 0 (3 / 2)).of_isClosed_subset
    (Metric.isClosed_closedBall.inter (isClosed_eq contDiff_cuspC1Psi.continuous continuous_const))
    (fun _ hx ↦ hx.1)

/-- `cuspC1Surface` admits **no** $C^1$ proper extension on any open neighborhood
$W \supseteq \mathrm{cuspC1Surface}$, showing that $k \ge 2$ cannot be omitted from
Theorem 1. -/
theorem cuspC1Surface_no_properExtension :
    ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
      ∀ N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ¬ IsProperExtensionOn cuspC1Surface W (implicitNormal cuspC1Psi) N := by
  intro W N hprop
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
    nlinarith [norm_nonneg x₀]
  have hx₀_S : x₀ ∈ cuspC1Surface :=
    ⟨⟨by linarith, by linarith⟩, by simp [cuspC1Psi_def, x₀]⟩
  have hx₀_W : x₀ ∈ W := hprop.1.2.1 hx₀_S
  have hN_diff : DifferentiableAt ℝ N x₀ :=
    ((hprop.1.2.2.1 x₀ hx₀_W).contDiffAt (hprop.1.1.mem_nhds hx₀_W)).differentiableAt one_ne_zero
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![t, √(1 + (1 / 10 : ℝ) * |t| ^ (3 / 2 : ℝ) - t ^ 2)]
  have hγ0 : γ 0 = x₀ := by ext i; fin_cases i <;> simp [γ, x₀]
  have hrad_pos : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      1 / 2 < 1 + (1 / 10 : ℝ) * |t| ^ (3 / 2 : ℝ) - t ^ 2 := by
    intro t ht
    have ht_sq : t ^ 2 < 1 / 4 := by nlinarith [ht.1, ht.2]
    linarith [Real.rpow_nonneg (abs_nonneg t) (3 / 2 : ℝ)]
  have hγ_mem : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), γ t ∈ cuspC1Surface := by
    intro t ht
    have hrp := hrad_pos t ⟨by linarith [ht.1], ht.2⟩
    have hsq : (γ t) 0 ^ 2 + (γ t) 1 ^ 2 = 1 + (1 / 10 : ℝ) * |t| ^ (3 / 2 : ℝ) := by
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sq_sqrt (by linarith)]
      ring
    have hnorm_sq : ‖γ t‖ ^ 2 = 1 + (1 / 10 : ℝ) * |t| ^ (3 / 2 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hrpow_le : |t| ^ (3 / 2 : ℝ) ≤ 1 := by
      have ht_le : |t| ≤ 1 := by rw [abs_of_pos ht.1]; linarith [ht.2]
      exact Real.rpow_le_one (abs_nonneg t) ht_le (by norm_num)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith [norm_nonneg (γ t), Real.rpow_nonneg (abs_nonneg t) (3 / 2 : ℝ)]
    · nlinarith [norm_nonneg (γ t)]
    · simp only [cuspC1Psi_def, γ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sq_sqrt (by linarith)]
      ring
  have hγ_deriv : HasDerivAt γ (stdBasisVec 0) 0 := by
    have hrad_deriv :
        HasDerivAt (fun t : ℝ ↦ 1 + (1 / 10 : ℝ) * |t| ^ (3 / 2 : ℝ) - t ^ 2) 0 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) 0 0 := by
        simpa [signedSqrt] using hasDerivAt_abs_rpow_three_halves 0
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
        refine ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv (by ring)
      exact (((h0.const_mul (1 / 10 : ℝ)).const_add 1).fun_sub hsq).congr_deriv (by ring)
    have hsqrt_deriv : HasDerivAt
        (fun t : ℝ ↦ √(1 + (1 / 10 : ℝ) * |t| ^ (3 / 2 : ℝ) - t ^ 2)) 0 0 := by
      have hval : 1 + (1 / 10 : ℝ) * |(0 : ℝ)| ^ (3 / 2 : ℝ) - (0 : ℝ) ^ 2 = 1 := by
        rw [abs_zero, Real.zero_rpow (by norm_num)]
        norm_num
      have h1 := (Real.hasDerivAt_sqrt (by rw [hval]; norm_num)).comp 0 hrad_deriv
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp)
    let e2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    have hpi : HasFDerivAt (fun t : ℝ ↦ fun i : Fin 2 ↦ γ t i)
        (ContinuousLinearMap.pi fun i ↦ match i with
          | 0 => ContinuousLinearMap.id ℝ ℝ
          | 1 => 0) 0 := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact hasFDerivAt_id (0 : ℝ)
      · exact hsqrt_deriv.hasFDerivAt.congr_fderiv (by ext; simp)
    have hcomp := (e2.toContinuousLinearMap.hasFDerivAt.comp 0 hpi).hasDerivAt
    refine hcomp.congr_deriv ?_
    ext i
    fin_cases i <;> simp [e2, stdBasisVec_apply]
  let φ : ℝ → ℝ := fun t ↦ N (γ t) 0
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hφ_deriv : HasDerivAt φ (fderiv ℝ N x₀ (stdBasisVec 0) 0) 0 := by
    have hN_at : HasFDerivAt (p₀ ∘ N) (p₀.comp (fderiv ℝ N x₀)) (γ 0) := by
      rw [hγ0]
      exact p₀.hasFDerivAt.comp x₀ hN_diff.hasFDerivAt
    have h1 := hN_at.comp_hasDerivAt 0 hγ_deriv
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]
    rw [hγ0, hprop.1.2.2.2.2 hx₀_S, implicitNormal_apply, gradient_cuspC1Psi]
    simp [x₀, signedSqrt]
  have hslope_tend : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Ioo (0 : ℝ) (1 / 2000)))
      (𝓝 (fderiv ℝ N x₀ (stdBasisVec 0) 0)) :=
    hφ_deriv.tendsto_slope.mono_left (nhdsWithin_mono 0 fun t ht ↦ ht.1.ne')
  have hsqrt_tend : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Ioo (0 : ℝ) (1 / 2000))) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hprod_tend : Filter.Tendsto (fun t ↦ -√t * slope φ 0 t)
      (nhdsWithin 0 (Ioo (0 : ℝ) (1 / 2000))) (𝓝 0) := by
    simpa using hsqrt_tend.neg.mul hslope_tend
  have h_large : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioo (0 : ℝ) (1 / 2000)),
      (1 / 100 : ℝ) ≤ -√t * slope φ 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_hi : t < 1 / 2000 := ht.2
    have hmem : γ t ∈ cuspC1Surface := hγ_mem t ⟨ht_pos, by linarith⟩
    have hφt : φ t = (‖gradient cuspC1Psi (γ t)‖)⁻¹ *
        (2 * t - (3 / 20 : ℝ) * √t) := by
      dsimp [φ]
      rw [hprop.1.2.2.2.2 hmem, implicitNormal_apply, gradient_cuspC1Psi]
      simp [γ, signedSqrt, ht_pos.le]
    have hsqrt_pos : 0 < √t := Real.sqrt_pos.mpr ht_pos
    have hsqrt_lt : √t < 1 / 40 := by
      calc √t < √(1 / 1600) := Real.sqrt_lt_sqrt ht_pos.le (by linarith)
        _ = 1 / 40 := by
          rw [show (1 / 1600 : ℝ) = (1 / 40) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hnum_neg : 2 * t - (3 / 20 : ℝ) * √t ≤ -(1 / 10 : ℝ) * √t := by
      have hsq : t = √t * √t := (Real.mul_self_sqrt ht_pos.le).symm
      nlinarith
    have hgrad_le : ‖gradient cuspC1Psi (γ t)‖ ≤ 3 := by
      have hrpow_le : |t| ^ (3 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg t) (by rw [abs_of_pos ht_pos]; linarith) (by norm_num)
      have hy_le : (γ t) 1 ^ 2 ≤ 11 / 10 := by
        simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Real.sq_sqrt (by linarith [hrad_pos t ⟨by linarith, by linarith⟩])]
        nlinarith [sq_nonneg t]
      have hgx_sq : (2 * t - (3 / 20 : ℝ) * √t) ^ 2 ≤ 1 := by nlinarith
      have hgnorm_sq : ‖gradient cuspC1Psi (γ t)‖ ^ 2 ≤ 9 := by
        rw [gradient_cuspC1Psi, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
          γ, signedSqrt, ht_pos.le, ↓reduceIte]
        rw [mul_pow, Real.sq_sqrt (by linarith [hrad_pos t ⟨by linarith, by linarith⟩])]
        nlinarith
      nlinarith [norm_nonneg (gradient cuspC1Psi (γ t))]
    have hgrad_pos : 0 < ‖gradient cuspC1Psi (γ t)‖ := by
      rw [norm_pos_iff, gradient_cuspC1Psi]
      intro h0
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      simp only [Matrix.cons_val_zero, PiLp.zero_apply, γ, signedSqrt, ht_pos.le,
        ↓reduceIte] at h1
      linarith
    have hinv_ge : (1 / 3 : ℝ) ≤ (‖gradient cuspC1Psi (γ t)‖)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hgrad_pos hgrad_le
    have hφt_le : φ t ≤ -(1 / 30 : ℝ) * √t := by
      rw [hφt]
      calc (‖gradient cuspC1Psi (γ t)‖)⁻¹ * (2 * t - (3 / 20 : ℝ) * √t)
          ≤ (‖gradient cuspC1Psi (γ t)‖)⁻¹ * (-(1 / 10 : ℝ) * √t) :=
            mul_le_mul_of_nonneg_left hnum_neg (inv_nonneg.mpr hgrad_pos.le)
        _ ≤ (1 / 3 : ℝ) * (-(1 / 10 : ℝ) * √t) := by nlinarith
        _ = -(1 / 30 : ℝ) * √t := by ring
    have hsl : -√t * slope φ 0 t = (-φ t) / √t := by
      rw [slope_def_field, hφ0, sub_zero, sub_zero]
      have ht_sq : t = √t * √t := (Real.mul_self_sqrt ht_pos.le).symm
      calc -√t * (φ t / t) = (-φ t) * (√t / (√t * √t)) := by rw [← ht_sq]; ring
        _ = (-φ t) / √t := by
          rw [div_mul_eq_div_div, div_self hsqrt_pos.ne', one_div, div_eq_mul_inv]
    rw [hsl]
    have hneg_ge : (1 / 30 : ℝ) * √t ≤ -φ t := by linarith
    have hdiv : (1 / 30 : ℝ) ≤ (-φ t) / √t := by
      exact (le_div_iff₀ hsqrt_pos).mpr hneg_ge
    linarith
  have hnb : (nhdsWithin (0 : ℝ) (Ioo (0 : ℝ) (1 / 2000))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨min (ε / 2) (1 / 4000), ⟨by positivity, ?_⟩, ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlim_ge : (1 / 100 : ℝ) ≤ 0 :=
    ge_of_tendsto hprod_tend h_large
  norm_num at hlim_ge

/-- `cuspC1Surface` admits **no** $C^2$ solution to the eikonal boundary value problem on any
open neighborhood $W \supseteq \mathrm{cuspC1Surface}$. -/
theorem cuspC1Surface_no_eikonalBVP :
    ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
      ∀ Φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ¬ IsEikonalBVP cuspC1Surface W (implicitNormal cuspC1Psi) Φ := by
  intro W Φ heik
  exact cuspC1Surface_no_properExtension W (gradient Φ)
    (gradient_isProperExtensionOn_of_isEikonalBVP heik)

end C1RegularitySharpness

end Papers.arxiv_1802_05560
