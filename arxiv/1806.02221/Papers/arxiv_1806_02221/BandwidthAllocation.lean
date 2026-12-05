module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Mohammad
   Shikh-Bahaei, Wei Xu, Ming Chen, Maged Elkashlan, Arumugam Nallanathan, "Joint Altitude,
   Beamwidth, Location and Bandwidth Optimization for UAV-Enabled Communications",
   arXiv:1806.02221 (v1), https://arxiv.org/abs/1806.02221. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_1806_02221.SystemModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Bandwidth Allocation for Uplink UAV Communications

This module formalizes Section III.C of Yang et al., *Joint Altitude, Beamwidth, Location and
Bandwidth Optimization for UAV-Enabled Communications* (`arXiv:1806.02221v1`), analyzing the
bandwidth-allocation subproblem with fixed UAV altitude, half-beamwidth, and horizontal location
via convexity and Karush-Kuhn-Tucker (KKT) optimality conditions.

## Main declarations

- `Papers.arxiv_1806_02221.UavSystem.bwRateCost`: bandwidth rate-cost function
  $u_k(x) = x(2^{R_k/x} - 1)$ for $x > 0$.
- `Papers.arxiv_1806_02221.UavSystem.hasDerivAt_bwRateCost`,
  `Papers.arxiv_1806_02221.UavSystem.hasDerivAt_bwRateCost_deriv`: first and second derivatives
  of $u_k(x)$.
- `Papers.arxiv_1806_02221.UavSystem.strictConvexOn_bwRateCost`,
  `Papers.arxiv_1806_02221.UavSystem.strictAntiOn_bwRateCost`: strict convexity and strict
  antitonicity of $u_k(x)$ on $(0, +\infty)$.
- `Papers.arxiv_1806_02221.UavSystem.subproblem3Coeff`,
  `Papers.arxiv_1806_02221.UavSystem.minReqBandwidth`: subproblem coefficients $F_k > 0$ and
  minimal feasible terminal bandwidths $W_k = u_k^{-1}(P_k / F_k)$.
- `Papers.arxiv_1806_02221.UavSystem.kktAux`,
  `Papers.arxiv_1806_02221.UavSystem.kktAuxInv`: KKT auxiliary function $u(x) = x e^x - e^x + 1$
  on $[0, +\infty)$ and its inverse $u^{-1}$.
- `Papers.arxiv_1806_02221.UavSystem.optBandwidthAt`,
  `Papers.arxiv_1806_02221.UavSystem.totalOptBandwidth`: closed-form KKT bandwidth candidate and
  total bandwidth function $\hat{u}(\lambda)$.
- `Papers.arxiv_1806_02221.UavSystem.existsUnique_multiplier_eq_bandwidth`: existence and
  uniqueness of the positive Lagrange multiplier $\lambda > 0$ satisfying $\hat{u}(\lambda) = B$.
- `Papers.arxiv_1806_02221.UavSystem.kktBandwidth_isUniqueGlobalMin`: global optimality and
  uniqueness of the KKT bandwidth allocation for the bandwidth subproblem.

## Source correspondence

- `UavSystem.bwRateCost`, `hasDerivAt_bwRateCost`, `hasDerivAt_bwRateCost_deriv`: Section III.C,
  Eq. (20).
- `UavSystem.subproblem3Coeff`, `UavSystem.minReqBandwidth`: Section III.C, Problem (21).
- `UavSystem.kktAux`, `UavSystem.bwRateCost_deriv_eq_neg_kktAux`: Section III.C, Eqs. (23)–(24).
- `UavSystem.optBandwidthAt`, `UavSystem.totalOptBandwidth`,
  `existsUnique_multiplier_eq_bandwidth`: Section III.C, Eqs. (25)–(26).
- `UavSystem.kktBandwidth_isUniqueGlobalMin`: Section III.C, global KKT optimality of Eq. (25).
-/

public section

namespace Papers.arxiv_1806_02221

namespace UavSystem

/-! ### KKT Auxiliary Function `u(x) = x e^x - e^x + 1` and Its Inverse -/

/-- KKT auxiliary function `u(x) = x e^x - e^x + 1` for `x ≥ 0`. -/
noncomputable def kktAux (x : ℝ) : ℝ :=
  x * Real.exp x - Real.exp x + 1

theorem kktAux_def (x : ℝ) :
    kktAux x = x * Real.exp x - Real.exp x + 1 := by
  unfold kktAux
  rfl

@[simp]
theorem kktAux_zero : kktAux 0 = 0 := by
  rw [kktAux_def]
  simp

theorem hasDerivAt_kktAux (x : ℝ) :
    HasDerivAt kktAux (x * Real.exp x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.exp t - Real.exp t + 1)
      ((1 * Real.exp x + x * Real.exp x) - Real.exp x) x :=
    (((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).sub (Real.hasDerivAt_exp x)).add_const 1
  have hfun : kktAux = fun t : ℝ ↦ t * Real.exp t - Real.exp t + 1 := by
    ext t
    exact kktAux_def t
  rw [hfun]
  convert h1 using 1
  ring

theorem strictMonoOn_kktAux : StrictMonoOn kktAux (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) ?_ ?_
  · intro x _
    exact (hasDerivAt_kktAux x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_kktAux x).deriv]
    exact mul_pos hx (Real.exp_pos x)

theorem kktAux_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < kktAux x := by
  rw [← kktAux_zero]
  exact strictMonoOn_kktAux (le_refl 0) hx.le hx

theorem kktAux_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kktAux x := by
  rcases hx.eq_or_lt with rfl | hlt
  · exact kktAux_zero.ge
  · exact (kktAux_pos_of_pos hlt).le

theorem tendsto_kktAux_atTop :
    Filter.Tendsto kktAux Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Real.tendsto_exp_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [kktAux_def]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  nlinarith

private theorem exists_nonneg_kktAux_eq {y : ℝ} (hy : 0 ≤ y) :
    ∃ x : ℝ, 0 ≤ x ∧ kktAux x = y := by
  rcases hy.eq_or_lt with rfl | hlt
  · exact ⟨0, le_refl 0, kktAux_zero⟩
  · have hcont : ContinuousOn kktAux (Set.Ici 0) :=
      fun x _ ↦ (hasDerivAt_kktAux x).continuousAt.continuousWithinAt
    have hy_mem : y ∈ Set.Ioi (kktAux 0) := by
      rw [kktAux_zero]
      exact hlt
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Ioi hcont tendsto_kktAux_atTop hy_mem
    exact ⟨x, hx_mem.le, hx_eq⟩

/-- Inverse `u⁻¹(y)` of `u(x) = x e^x - e^x + 1` on `[0, +∞)`. -/
noncomputable def kktAuxInv (y : ℝ) : ℝ := by
  classical
  exact if hy : 0 ≤ y then Classical.choose (exists_nonneg_kktAux_eq hy) else 0

theorem kktAuxInv_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ kktAuxInv y := by
  unfold kktAuxInv
  split_ifs
  exact (Classical.choose_spec (exists_nonneg_kktAux_eq hy)).1

theorem kktAux_kktAuxInv {y : ℝ} (hy : 0 ≤ y) : kktAux (kktAuxInv y) = y := by
  unfold kktAuxInv
  split_ifs
  exact (Classical.choose_spec (exists_nonneg_kktAux_eq hy)).2

theorem kktAuxInv_kktAux {x : ℝ} (hx : 0 ≤ x) : kktAuxInv (kktAux x) = x := by
  have hy : 0 ≤ kktAux x := kktAux_nonneg_of_nonneg hx
  have heq : kktAux (kktAuxInv (kktAux x)) = kktAux x := kktAux_kktAuxInv hy
  exact strictMonoOn_kktAux.injOn (kktAuxInv_nonneg hy) hx heq

@[simp]
theorem kktAuxInv_zero : kktAuxInv 0 = 0 := by
  simpa [kktAux_zero] using kktAuxInv_kktAux (le_refl (0 : ℝ))

theorem kktAuxInv_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < kktAuxInv y := by
  rcases (kktAuxInv_nonneg hy.le).eq_or_lt with h0 | hpos
  · have : y = 0 := by
      rw [← kktAux_kktAuxInv hy.le, ← h0, kktAux_zero]
    linarith
  · exact hpos

theorem strictMonoOn_kktAuxInv : StrictMonoOn kktAuxInv (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_kktAux.monotoneOn (kktAuxInv_nonneg hy₂) (kktAuxInv_nonneg hy₁) hle
  rw [kktAux_kktAuxInv hy₂, kktAux_kktAuxInv hy₁] at hmono
  linarith

theorem continuousOn_kktAuxInv : ContinuousOn kktAuxInv (Set.Ici 0) := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set x₀ : ℝ := kktAuxInv y₀
  have hx₀ : 0 ≤ x₀ := by
    dsimp [x₀]
    exact kktAuxInv_nonneg hy₀
  rcases hx₀.eq_or_lt with hx₀_eq | hx₀_pos
  · have hy₀_eq : y₀ = 0 := by
      rw [← kktAux_kktAuxInv hy₀]
      change kktAux x₀ = 0
      rw [← hx₀_eq, kktAux_zero]
    refine ⟨kktAux (ε / 2), kktAux_pos_of_pos (half_pos hε), ?_⟩
    intro y hy hdist
    rw [Real.dist_eq, hy₀_eq, sub_zero, abs_of_nonneg hy] at hdist
    rw [Real.dist_eq, ← hx₀_eq, sub_zero, abs_of_nonneg (kktAuxInv_nonneg hy)]
    have hle : kktAuxInv y ≤ kktAuxInv (kktAux (ε / 2)) :=
      strictMonoOn_kktAuxInv.monotoneOn hy (kktAux_nonneg_of_nonneg (half_pos hε).le) hdist.le
    rw [kktAuxInv_kktAux (half_pos hε).le] at hle
    linarith
  · set r : ℝ := min (ε / 2) (x₀ / 2)
    have hr : 0 < r := lt_min (half_pos hε) (half_pos hx₀_pos)
    have hr_le_x₀ : r ≤ x₀ / 2 := min_le_right _ _
    have hr_le_ε : r ≤ ε / 2 := min_le_left _ _
    have hsub_pos : 0 < x₀ - r := sub_pos.mpr (lt_of_le_of_lt hr_le_x₀ (half_lt_self hx₀_pos))
    have hsub_lt : x₀ - r < x₀ := sub_lt_self x₀ hr
    have hadd_gt : x₀ < x₀ + r := lt_add_of_pos_right x₀ hr
    have hlt₁ : kktAux (x₀ - r) < y₀ := by
      have h1 : kktAux (x₀ - r) < kktAux x₀ :=
        strictMonoOn_kktAux hsub_pos.le hx₀ hsub_lt
      rwa [kktAux_kktAuxInv hy₀] at h1
    have hlt₂ : y₀ < kktAux (x₀ + r) := by
      have h2 : kktAux x₀ < kktAux (x₀ + r) :=
        strictMonoOn_kktAux hx₀ (lt_trans hx₀_pos hadd_gt).le hadd_gt
      rwa [kktAux_kktAuxInv hy₀] at h2
    refine ⟨min (y₀ - kktAux (x₀ - r)) (kktAux (x₀ + r) - y₀),
      lt_min (sub_pos.mpr hlt₁) (sub_pos.mpr hlt₂), ?_⟩
    intro y hy hdist
    rw [Real.dist_eq, abs_lt] at hdist
    have hlow : kktAux (x₀ - r) < y := by
      have := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hdist.1
      linarith
    have hhigh : y < kktAux (x₀ + r) := by
      have := lt_of_lt_of_le hdist.2 (min_le_right _ _)
      linarith
    have hinv_low : x₀ - r < kktAuxInv y := by
      have := strictMonoOn_kktAuxInv (kktAux_nonneg_of_nonneg hsub_pos.le) hy hlow
      rwa [kktAuxInv_kktAux hsub_pos.le] at this
    have hinv_high : kktAuxInv y < x₀ + r := by
      have := strictMonoOn_kktAuxInv hy
        (kktAux_nonneg_of_nonneg (lt_trans hx₀_pos hadd_gt).le) hhigh
      rwa [kktAuxInv_kktAux (lt_trans hx₀_pos hadd_gt).le] at this
    rw [Real.dist_eq, abs_lt]
    change -(ε) < kktAuxInv y - x₀ ∧ kktAuxInv y - x₀ < ε
    constructor <;> linarith

theorem tendsto_kktAuxInv_zero :
    Filter.Tendsto kktAuxInv (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : ContinuousWithinAt kktAuxInv (Set.Ici 0) 0 :=
      continuousOn_kktAuxInv 0 (le_refl 0)
    rw [ContinuousWithinAt, kktAuxInv_zero] at hcont
    exact hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact kktAuxInv_pos_of_pos hy

theorem tendsto_kktAuxInv_atTop :
    Filter.Tendsto kktAuxInv Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  set M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right B 0
  filter_upwards [Filter.eventually_ge_atTop (kktAux M)] with y hy
  have hy0 : 0 ≤ y := le_trans (kktAux_nonneg_of_nonneg hM) hy
  have hle : M ≤ kktAuxInv y := by
    have := strictMonoOn_kktAuxInv.monotoneOn (kktAux_nonneg_of_nonneg hM) hy0 hy
    rwa [kktAuxInv_kktAux hM] at this
  exact le_trans (le_max_left B 0) hle

/-! ### Bandwidth Rate-Cost Function `u_k(x) = x (2^{R/x} - 1)` -/

/-- Bandwidth rate-cost function `u_k(x) = x (2^{R/x} - 1)` for `x > 0`. -/
noncomputable def bwRateCost (R x : ℝ) : ℝ :=
  x * ((2 : ℝ) ^ (R / x) - 1)

theorem bwRateCost_def (R x : ℝ) :
    bwRateCost R x = x * ((2 : ℝ) ^ (R / x) - 1) := by
  unfold bwRateCost
  rfl

theorem bwRateCost_pos {R x : ℝ} (hR : 0 < R) (hx : 0 < x) : 0 < bwRateCost R x := by
  rw [bwRateCost_def]
  have h1 : 1 < (2 : ℝ) ^ (R / x) := Real.one_lt_rpow one_lt_two (div_pos hR hx)
  exact mul_pos hx (sub_pos.mpr h1)

private theorem hasDerivAt_div_const_left (R : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ R / t) (-R / x ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ R * t⁻¹) (R * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_inv hx).const_mul R
  have hfun : (fun t : ℝ ↦ R / t) = fun t : ℝ ↦ R * t⁻¹ := by
    ext t
    exact div_eq_mul_inv R t
  rw [hfun]
  convert h1 using 1
  ring

private theorem hasDerivAt_two_rpow_div (R : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (R / t))
      (Real.log 2 * (-R / x ^ 2) * (2 : ℝ) ^ (R / x)) x :=
  (hasDerivAt_div_const_left R hx).const_rpow zero_lt_two

/-- First derivative of `bwRateCost R` at any `x ≠ 0` (Eq. (20)). -/
theorem hasDerivAt_bwRateCost (R : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (bwRateCost R)
      ((2 : ℝ) ^ (R / x) - Real.log 2 * R * (2 : ℝ) ^ (R / x) / x - 1) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (R / t) - 1)
      (Real.log 2 * (-R / x ^ 2) * (2 : ℝ) ^ (R / x)) x :=
    (hasDerivAt_two_rpow_div R hx).sub_const 1
  have hmul : HasDerivAt (fun t : ℝ ↦ t * ((2 : ℝ) ^ (R / t) - 1))
      (1 * ((2 : ℝ) ^ (R / x) - 1) +
        x * (Real.log 2 * (-R / x ^ 2) * (2 : ℝ) ^ (R / x))) x :=
    (hasDerivAt_id x).mul hsub
  have hfun : bwRateCost R = fun t : ℝ ↦ t * ((2 : ℝ) ^ (R / t) - 1) := by
    ext t
    exact bwRateCost_def R t
  rw [hfun]
  convert hmul using 1
  field_simp [hx]
  ring

/-- Second derivative of `bwRateCost R` at any `x ≠ 0` (Eq. (20)). -/
theorem hasDerivAt_bwRateCost_deriv (R : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (R / t) - Real.log 2 * R * (2 : ℝ) ^ (R / t) / t - 1)
      ((Real.log 2) ^ 2 * R ^ 2 * (2 : ℝ) ^ (R / x) / x ^ 3) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (R / t))
      (Real.log 2 * (-R / x ^ 2) * (2 : ℝ) ^ (R / x)) x :=
    hasDerivAt_two_rpow_div R hx
  have hprod : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (R / t) * t⁻¹)
      ((Real.log 2 * (-R / x ^ 2) * (2 : ℝ) ^ (R / x)) * x⁻¹ +
        (2 : ℝ) ^ (R / x) * (-(x ^ 2)⁻¹)) x :=
    hpow.mul (hasDerivAt_inv hx)
  have hmid : HasDerivAt (fun t : ℝ ↦ (Real.log 2 * R) * ((2 : ℝ) ^ (R / t) * t⁻¹))
      ((Real.log 2 * R) * ((Real.log 2 * (-R / x ^ 2) * (2 : ℝ) ^ (R / x)) * x⁻¹ +
        (2 : ℝ) ^ (R / x) * (-(x ^ 2)⁻¹))) x :=
    hprod.const_mul (Real.log 2 * R)
  have hall : HasDerivAt
      (fun t : ℝ ↦ (2 : ℝ) ^ (R / t) -
        (Real.log 2 * R) * ((2 : ℝ) ^ (R / t) * t⁻¹) - 1)
      (Real.log 2 * (-R / x ^ 2) * (2 : ℝ) ^ (R / x) -
        (Real.log 2 * R) * ((Real.log 2 * (-R / x ^ 2) * (2 : ℝ) ^ (R / x)) * x⁻¹ +
          (2 : ℝ) ^ (R / x) * (-(x ^ 2)⁻¹))) x :=
    (hpow.sub hmid).sub_const 1
  have hfun :
      (fun t : ℝ ↦ (2 : ℝ) ^ (R / t) - Real.log 2 * R * (2 : ℝ) ^ (R / t) / t - 1) =
        fun t : ℝ ↦ (2 : ℝ) ^ (R / t) -
          (Real.log 2 * R) * ((2 : ℝ) ^ (R / t) * t⁻¹) - 1 := by
    ext t
    ring
  rw [hfun]
  convert hall using 1
  field_simp [hx]
  ring

/-- Identity (24) relating the derivative of `bwRateCost R` to `- kktAux`. -/
theorem bwRateCost_deriv_eq_neg_kktAux (R w : ℝ) :
    (2 : ℝ) ^ (R / w) - Real.log 2 * R * (2 : ℝ) ^ (R / w) / w - 1 =
      - kktAux (Real.log 2 * R / w) := by
  rw [kktAux_def, Real.rpow_def_of_pos zero_lt_two]
  have harg : Real.log 2 * (R / w) = Real.log 2 * R / w := by ring
  rw [harg]
  ring

/-- Strict convexity of `bwRateCost R` on `(0, +∞)` for `R > 0`. -/
theorem strictConvexOn_bwRateCost {R : ℝ} (hR : 0 < R) :
    StrictConvexOn ℝ (Set.Ioi 0) (bwRateCost R) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_bwRateCost R (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hderiv_eq : Set.EqOn (deriv (bwRateCost R))
        (fun t : ℝ ↦ (2 : ℝ) ^ (R / t) - Real.log 2 * R * (2 : ℝ) ^ (R / t) / t - 1)
        (Set.Ioi 0) :=
      fun t ht ↦ (hasDerivAt_bwRateCost R (ne_of_gt ht)).deriv
    have hderiv2 : deriv (deriv (bwRateCost R)) x =
        deriv (fun t : ℝ ↦ (2 : ℝ) ^ (R / t) - Real.log 2 * R * (2 : ℝ) ^ (R / t) / t - 1) x :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) hderiv_eq)
    change 0 < deriv (deriv (bwRateCost R)) x
    rw [hderiv2, (hasDerivAt_bwRateCost_deriv R (ne_of_gt hx_pos)).deriv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpow : 0 < (2 : ℝ) ^ (R / x) := Real.rpow_pos_of_pos zero_lt_two _
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hlog2) (sq_pos_of_pos hR)) hpow)
      (pow_pos hx_pos 3)

/-- Strict antitonicity of `bwRateCost R` on `(0, +∞)` for `R > 0`. -/
theorem strictAntiOn_bwRateCost {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (bwRateCost R) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_bwRateCost R (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_bwRateCost R (ne_of_gt hx)).deriv, bwRateCost_deriv_eq_neg_kktAux]
    have hz : 0 < Real.log 2 * R / x :=
      div_pos (mul_pos (Real.log_pos one_lt_two) hR) hx
    linarith [kktAux_pos_of_pos hz]

/-- Limit of `bwRateCost R x` as `x → 0⁺` is `+∞` for `R > 0`. -/
theorem tendsto_bwRateCost_zero {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto (bwRateCost R) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  set b : ℝ := R * Real.log 2
  have hb : 0 < b := mul_pos hR (Real.log_pos one_lt_two)
  have h1 : Filter.Tendsto (fun u : ℝ ↦ Real.exp (b * u) / u) Filter.atTop Filter.atTop := by
    simpa [Real.rpow_one] using tendsto_exp_mul_div_rpow_atTop 1 b hb
  have h2 : Filter.Tendsto (fun u : ℝ ↦ Real.exp (b * u) / u + -u⁻¹) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add h1 tendsto_inv_atTop_zero.neg
  have hcomp := h2.comp tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx_ne : x ≠ 0 := ne_of_gt hx
  dsimp [Function.comp]
  rw [inv_inv, bwRateCost_def, Real.rpow_def_of_pos zero_lt_two]
  have harg : Real.log 2 * (R / x) = b * x⁻¹ := by
    dsimp [b]
    ring
  rw [harg]
  field_simp [hx_ne]
  ring

/-- Limit of `bwRateCost R x` as `x → +∞` is `(ln 2) R`. -/
theorem tendsto_bwRateCost_atTop (R : ℝ) :
    Filter.Tendsto (bwRateCost R) Filter.atTop (nhds (Real.log 2 * R)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp ((Real.log 2 * R) * t)) (Real.log 2 * R) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log 2 * R)).exp
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero ?_
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with x hx
    exact inv_ne_zero hx
  have hcomp := hd.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp, smul_eq_mul]
  rw [inv_inv, zero_add, mul_zero, Real.exp_zero, bwRateCost_def,
    Real.rpow_def_of_pos zero_lt_two]
  have harg : Real.log 2 * R * x⁻¹ = Real.log 2 * (R / x) := by ring
  rw [harg]

/-! ### Subproblem Coefficients `F_k` and Minimal Bandwidth `W_k` -/

section Subproblem

variable {K : ℕ} (sys : UavSystem K)

/-- Subproblem coefficient `F_k = a \Theta^2 (\|y - x_k\|^2 + H^2)^{\alpha / 2}` in
Problem (21). -/
noncomputable def subproblem3Coeff (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (k : Fin K) : ℝ :=
  sys.normNoiseFactor * Θ ^ 2 * (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)

theorem subproblem3Coeff_def (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    sys.subproblem3Coeff H Θ y k =
      sys.normNoiseFactor * Θ ^ 2 * (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2) := by
  unfold subproblem3Coeff
  rfl

theorem subproblem3Coeff_pos {H Θ : ℝ} (hH : 0 < H) (hΘ : 0 < Θ)
    (y : EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    0 < sys.subproblem3Coeff H Θ y k := by
  rw [subproblem3Coeff_def]
  have ha : 0 < sys.normNoiseFactor := sys.normNoiseFactor_pos
  have hdist : 0 < (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

theorem minReqPower_eq_subproblem3Coeff_mul_bwRateCost (H Θ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (k : Fin K) :
    sys.minReqPower H Θ y w k =
      sys.subproblem3Coeff H Θ y k * bwRateCost (sys.rateDemand k) (w k) := by
  rw [minReqPower_def, subproblem3Coeff_def, bwRateCost_def]
  ring

private theorem exists_pos_bwRateCost_eq {R c : ℝ} (hR : 0 < R) (hc : Real.log 2 * R < c) :
    ∃ W : ℝ, 0 < W ∧ bwRateCost R W = c := by
  have hlim0 := (Filter.tendsto_atTop.mp (tendsto_bwRateCost_zero hR)) (c + 1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim0
  obtain ⟨δ, hδ, hδ_prop⟩ := hlim0
  have ha : 0 < δ / 2 := half_pos hδ
  have hca : c < bwRateCost R (δ / 2) := by
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha]
      linarith
    linarith [hδ_prop hdist ha]
  have hlimTop := tendsto_bwRateCost_atTop R
  rw [tendsto_nhds] at hlimTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlimTop (Set.Iio c) isOpen_Iio hc)
  set b : ℝ := max (δ / 2 + 1) M
  have hab : δ / 2 ≤ b := le_trans (by linarith) (le_max_left _ _)
  have hcb : bwRateCost R b < c := hM b (le_max_right _ _)
  have hcont : ContinuousOn (bwRateCost R) (Set.Icc (δ / 2) b) := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact (hasDerivAt_bwRateCost R hx_ne).continuousAt.continuousWithinAt
  obtain ⟨W, hW_mem, hW_eq⟩ := intermediate_value_Icc' hab hcont ⟨hcb.le, hca.le⟩
  exact ⟨W, lt_of_lt_of_le ha hW_mem.1, hW_eq⟩

/-- Minimal required terminal bandwidth `W_k = u_k^{-1}(P_k / F_k)` needed for ground terminal `k`
to meet its power budget `P_k` at fixed `(H, \Theta, y)`. -/
noncomputable def minReqBandwidth (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (k : Fin K) : ℝ := by
  classical
  exact if h : Real.log 2 * sys.rateDemand k < sys.maxPower k / sys.subproblem3Coeff H Θ y k then
    Classical.choose (exists_pos_bwRateCost_eq (sys.hR k) h)
  else 0

theorem minReqBandwidth_pos {H Θ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {k : Fin K}
    (hfeas : Real.log 2 * sys.rateDemand k < sys.maxPower k / sys.subproblem3Coeff H Θ y k) :
    0 < sys.minReqBandwidth H Θ y k := by
  unfold minReqBandwidth
  split_ifs
  · exact (Classical.choose_spec (exists_pos_bwRateCost_eq (sys.hR k) hfeas)).1
  · contradiction

theorem bwRateCost_minReqBandwidth {H Θ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {k : Fin K}
    (hfeas : Real.log 2 * sys.rateDemand k < sys.maxPower k / sys.subproblem3Coeff H Θ y k) :
    bwRateCost (sys.rateDemand k) (sys.minReqBandwidth H Θ y k) =
      sys.maxPower k / sys.subproblem3Coeff H Θ y k := by
  unfold minReqBandwidth
  split_ifs
  · exact (Classical.choose_spec (exists_pos_bwRateCost_eq (sys.hR k) hfeas)).2
  · contradiction

/-- Equivalence between the individual transmit power constraint `p_k^{\min} \le P_k` and the
bandwidth lower bound `W_k \le w_k` in Problem (21c). -/
theorem minReqPower_le_iff_ge_minReqBandwidth {H Θ : ℝ} (hH : 0 < H) (hΘ : 0 < Θ)
    (y : EuclideanSpace ℝ (Fin 2)) {w : Fin K → ℝ} {k : Fin K} (hw : 0 < w k)
    (hfeas : Real.log 2 * sys.rateDemand k < sys.maxPower k / sys.subproblem3Coeff H Θ y k) :
    sys.minReqPower H Θ y w k ≤ sys.maxPower k ↔ sys.minReqBandwidth H Θ y k ≤ w k := by
  have hF : 0 < sys.subproblem3Coeff H Θ y k := sys.subproblem3Coeff_pos hH hΘ y k
  have hW : 0 < sys.minReqBandwidth H Θ y k := sys.minReqBandwidth_pos hfeas
  rw [sys.minReqPower_eq_subproblem3Coeff_mul_bwRateCost, mul_comm, ← le_div_iff₀ hF,
    ← sys.bwRateCost_minReqBandwidth hfeas]
  exact (strictAntiOn_bwRateCost (sys.hR k)).le_iff_ge hw hW

/-! ### Closed-Form KKT Multiplier Candidate and Global Optimality -/

/-- Closed-form KKT bandwidth candidate for terminal `k` at multiplier `\lambda > 0`
(Eq. (25)). -/
noncomputable def optBandwidthAt (F R W lam : ℝ) : ℝ :=
  max (Real.log 2 * R / kktAuxInv (lam / F)) W

theorem optBandwidthAt_def (F R W lam : ℝ) :
    optBandwidthAt F R W lam = max (Real.log 2 * R / kktAuxInv (lam / F)) W := by
  unfold optBandwidthAt
  rfl

/-- Total KKT bandwidth `\hat u(\lambda) = \sum_{k=1}^K w_k(\lambda)` (Eq. (26)). -/
noncomputable def totalOptBandwidth (F W : Fin K → ℝ) (lam : ℝ) : ℝ :=
  ∑ k : Fin K, optBandwidthAt (F k) (sys.rateDemand k) (W k) lam

theorem totalOptBandwidth_def (F W : Fin K → ℝ) (lam : ℝ) :
    sys.totalOptBandwidth F W lam =
      ∑ k : Fin K, optBandwidthAt (F k) (sys.rateDemand k) (W k) lam := by
  unfold totalOptBandwidth
  rfl

private theorem continuousOn_optBandwidthAt {F : ℝ} (hF : 0 < F) (R W : ℝ) :
    ContinuousOn (optBandwidthAt F R W) (Set.Ioi 0) := by
  have hdiv : ContinuousOn (fun lam : ℝ ↦ lam / F) (Set.Ioi 0) :=
    continuousOn_id.div_const F
  have hmaps : Set.MapsTo (fun lam : ℝ ↦ lam / F) (Set.Ioi 0) (Set.Ici 0) :=
    fun _ hlam ↦ (div_pos hlam hF).le
  have hinv : ContinuousOn (fun lam : ℝ ↦ kktAuxInv (lam / F)) (Set.Ioi 0) :=
    continuousOn_kktAuxInv.comp hdiv hmaps
  have hne : ∀ lam ∈ Set.Ioi (0 : ℝ), kktAuxInv (lam / F) ≠ 0 :=
    fun _ hlam ↦ (kktAuxInv_pos_of_pos (div_pos hlam hF)).ne'
  have hquot : ContinuousOn (fun lam : ℝ ↦ Real.log 2 * R / kktAuxInv (lam / F)) (Set.Ioi 0) :=
    continuousOn_const.div hinv hne
  have hfun : optBandwidthAt F R W =
      fun lam : ℝ ↦ (Real.log 2 * R / kktAuxInv (lam / F) + W +
        |Real.log 2 * R / kktAuxInv (lam / F) - W|) / 2 := by
    ext lam
    rw [optBandwidthAt_def, max_def]
    split_ifs with hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · push Not at hle
      rw [abs_of_pos (sub_pos.mpr hle)]
      ring
  rw [hfun]
  exact ((hquot.add continuousOn_const).add (hquot.sub continuousOn_const).abs).div_const 2

private theorem continuousOn_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) t)
  | insert a s ha ih =>
    have h1 : ContinuousOn (f a) t := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact ContinuousOn.add h1 h2

/-- Continuity of `\hat u(\lambda)` on `(0, +∞)`. -/
theorem continuousOn_totalOptBandwidth {F : Fin K → ℝ} (hF : ∀ k, 0 < F k) (W : Fin K → ℝ) :
    ContinuousOn (sys.totalOptBandwidth F W) (Set.Ioi 0) := by
  have hfun : sys.totalOptBandwidth F W =
      fun lam : ℝ ↦ ∑ k : Fin K, optBandwidthAt (F k) (sys.rateDemand k) (W k) lam := by
    ext lam
    exact sys.totalOptBandwidth_def F W lam
  rw [hfun]
  exact continuousOn_finset_sum_real Finset.univ
    (fun k _ ↦ continuousOn_optBandwidthAt (hF k) (sys.rateDemand k) (W k))

private theorem antitoneOn_optBandwidthAt {F R : ℝ} (hF : 0 < F) (hR : 0 < R) (W : ℝ) :
    AntitoneOn (optBandwidthAt F R W) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rw [optBandwidthAt_def, optBandwidthAt_def]
  have hdiv : lam₁ / F ≤ lam₂ / F := div_le_div_of_nonneg_right hle hF.le
  have hinv_pos : 0 < kktAuxInv (lam₁ / F) := kktAuxInv_pos_of_pos (div_pos hlam₁ hF)
  have hinv_le : kktAuxInv (lam₁ / F) ≤ kktAuxInv (lam₂ / F) :=
    strictMonoOn_kktAuxInv.monotoneOn (div_pos hlam₁ hF).le (div_pos hlam₂ hF).le hdiv
  have hnum : 0 ≤ Real.log 2 * R := (mul_pos (Real.log_pos one_lt_two) hR).le
  have hquot : Real.log 2 * R / kktAuxInv (lam₂ / F) ≤ Real.log 2 * R / kktAuxInv (lam₁ / F) :=
    div_le_div_of_nonneg_left hnum hinv_pos hinv_le
  exact max_le_max_right W hquot

/-- Antitonicity of `\hat u(\lambda)` on `(0, +∞)`. -/
theorem antitoneOn_totalOptBandwidth {F : Fin K → ℝ} (hF : ∀ k, 0 < F k) (W : Fin K → ℝ) :
    AntitoneOn (sys.totalOptBandwidth F W) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rw [sys.totalOptBandwidth_def, sys.totalOptBandwidth_def]
  exact Finset.sum_le_sum fun k _ ↦
    antitoneOn_optBandwidthAt (hF k) (sys.hR k) (W k) hlam₁ hlam₂ hle

private theorem tendsto_optBandwidthAt_zero {F R : ℝ} (hF : 0 < F) (hR : 0 < R) (W : ℝ) :
    Filter.Tendsto (optBandwidthAt F R W) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hdiv : Filter.Tendsto (fun lam : ℝ ↦ lam / F)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : (0 : ℝ) / F = 0 := zero_div F
      have htend : Filter.Tendsto (fun lam : ℝ ↦ lam / F) (nhds 0) (nhds 0) := by
        nth_rw 2 [← h0]
        exact ((continuousAt_id (x := (0 : ℝ))).div_const F).tendsto
      exact htend.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact div_pos hlam hF
  have hinv : Filter.Tendsto (fun lam : ℝ ↦ kktAuxInv (lam / F))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_kktAuxInv_zero.comp hdiv
  have hquot : Filter.Tendsto (fun lam : ℝ ↦ Real.log 2 * R / kktAuxInv (lam / F))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hnum : 0 < Real.log 2 * R := mul_pos (Real.log_pos one_lt_two) hR
    have hmul : Filter.Tendsto (fun u : ℝ ↦ (Real.log 2 * R) * u⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hnum (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    refine (hmul.comp hinv).congr fun lam ↦ ?_
    dsimp [Function.comp]
    ring
  refine Filter.tendsto_atTop_mono (fun lam : ℝ ↦ ?_) hquot
  rw [optBandwidthAt_def]
  exact le_max_left _ _

/-- Limit `\lim_{\lambda \to 0^+} \hat u(\lambda) = +\infty`. -/
theorem tendsto_totalOptBandwidth_zero {F W : Fin K → ℝ}
    (hF : ∀ k, 0 < F k) (hW : ∀ k, 0 < W k) :
    Filter.Tendsto (sys.totalOptBandwidth F W) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  let k₀ : Fin K := ⟨0, sys.hK⟩
  refine Filter.tendsto_atTop_mono (fun lam : ℝ ↦ ?_)
    (tendsto_optBandwidthAt_zero (hF k₀) (sys.hR k₀) (W k₀))
  rw [sys.totalOptBandwidth_def]
  refine Finset.single_le_sum
    (f := fun k : Fin K ↦ optBandwidthAt (F k) (sys.rateDemand k) (W k) lam)
    (fun k _ ↦ ?_) (Finset.mem_univ k₀)
  rw [optBandwidthAt_def]
  exact le_trans (hW k).le (le_max_right _ _)

private theorem tendsto_optBandwidthAt_atTop {F : ℝ} (hF : 0 < F) (R : ℝ)
    {W : ℝ} (hW : 0 ≤ W) :
    Filter.Tendsto (optBandwidthAt F R W) Filter.atTop (nhds W) := by
  have hdiv : Filter.Tendsto (fun lam : ℝ ↦ lam / F) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hF Filter.tendsto_id
  have hinv : Filter.Tendsto (fun lam : ℝ ↦ kktAuxInv (lam / F)) Filter.atTop Filter.atTop :=
    tendsto_kktAuxInv_atTop.comp hdiv
  have hquot : Filter.Tendsto (fun lam : ℝ ↦ Real.log 2 * R / kktAuxInv (lam / F))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hinv
  have hmax : Filter.Tendsto (fun lam : ℝ ↦ max (Real.log 2 * R / kktAuxInv (lam / F)) W)
      Filter.atTop (nhds (max 0 W)) :=
    hquot.max tendsto_const_nhds
  rw [max_eq_right hW] at hmax
  refine hmax.congr fun lam ↦ ?_
  exact (optBandwidthAt_def F R W lam).symm

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {l : Filter ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have h1 : Filter.Tendsto (f a) l (nhds (c a)) := hf a (Finset.mem_insert_self a s)
    have h2 : Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Limit `\lim_{\lambda \to +\infty} \hat u(\lambda) = \sum_{k=1}^K W_k`. -/
theorem tendsto_totalOptBandwidth_atTop {F W : Fin K → ℝ}
    (hF : ∀ k, 0 < F k) (hW : ∀ k, 0 ≤ W k) :
    Filter.Tendsto (sys.totalOptBandwidth F W) Filter.atTop (nhds (∑ k : Fin K, W k)) := by
  have hfun : sys.totalOptBandwidth F W =
      fun lam : ℝ ↦ ∑ k : Fin K, optBandwidthAt (F k) (sys.rateDemand k) (W k) lam := by
    ext lam
    exact sys.totalOptBandwidth_def F W lam
  rw [hfun]
  exact tendsto_finset_sum_real Finset.univ
    (fun k _ ↦ tendsto_optBandwidthAt_atTop (hF k) (sys.rateDemand k) (hW k))

private theorem exists_multiplier_eq_bandwidth {F W : Fin K → ℝ}
    (hF : ∀ k, 0 < F k) (hW : ∀ k, 0 < W k)
    (hB : ∑ k : Fin K, W k < sys.maxBandwidth) :
    ∃ lam : ℝ, 0 < lam ∧ sys.totalOptBandwidth F W lam = sys.maxBandwidth := by
  have hlim0 := (Filter.tendsto_atTop.mp
    (sys.tendsto_totalOptBandwidth_zero hF hW)) (sys.maxBandwidth + 1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim0
  obtain ⟨δ, hδ, hδ_prop⟩ := hlim0
  have ha : 0 < δ / 2 := half_pos hδ
  have hBa : sys.maxBandwidth < sys.totalOptBandwidth F W (δ / 2) := by
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha]
      linarith
    linarith [hδ_prop hdist ha]
  have hlimTop := sys.tendsto_totalOptBandwidth_atTop hF (fun k ↦ (hW k).le)
  rw [tendsto_nhds] at hlimTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlimTop (Set.Iio sys.maxBandwidth) isOpen_Iio hB)
  set b : ℝ := max (δ / 2 + 1) M
  have hab : δ / 2 ≤ b := le_trans (by linarith) (le_max_left _ _)
  have hBb : sys.totalOptBandwidth F W b < sys.maxBandwidth := hM b (le_max_right _ _)
  have hcont : ContinuousOn (sys.totalOptBandwidth F W) (Set.Icc (δ / 2) b) :=
    (sys.continuousOn_totalOptBandwidth hF W).mono
      (fun x hx ↦ lt_of_lt_of_le ha hx.1)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hab hcont ⟨hBb.le, hBa.le⟩
  exact ⟨lam, lt_of_lt_of_le ha hlam_mem.1, hlam_eq⟩

/-- Existence and uniqueness of the positive Lagrange multiplier `\lambda > 0` satisfying
`\hat u(\lambda) = B` (Eq. (26)) when `\sum_{k=1}^K W_k < B`. -/
theorem existsUnique_multiplier_eq_bandwidth {F W : Fin K → ℝ}
    (hF : ∀ k, 0 < F k) (hW : ∀ k, 0 < W k)
    (hB : ∑ k : Fin K, W k < sys.maxBandwidth) :
    ∃! lam : ℝ, 0 < lam ∧ sys.totalOptBandwidth F W lam = sys.maxBandwidth := by
  have hex_lam := exists_multiplier_eq_bandwidth sys hF hW hB
  refine ⟨Classical.choose hex_lam, Classical.choose_spec hex_lam, ?_⟩
  suffices hmono_inj : ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → 0 < lam₂ → lam₁ < lam₂ →
      sys.totalOptBandwidth F W lam₁ = sys.maxBandwidth →
      sys.totalOptBandwidth F W lam₂ = sys.maxBandwidth → False by
    intro lam₁ ⟨hlam₁, heq₁⟩
    rcases lt_trichotomy lam₁ (Classical.choose hex_lam) with hlt | heq | hgt
    · exact False.elim (hmono_inj lam₁ (Classical.choose hex_lam) hlam₁
        (Classical.choose_spec hex_lam).1 hlt heq₁ (Classical.choose_spec hex_lam).2)
    · exact heq
    · exact False.elim (hmono_inj (Classical.choose hex_lam) lam₁
        (Classical.choose_spec hex_lam).1 hlam₁ hgt (Classical.choose_spec hex_lam).2 heq₁)
  intro lam₁ lam₂ hlam₁ hlam₂ hlt heq₁ heq₂
  have hex : ∃ k ∈ (Finset.univ : Finset (Fin K)),
      W k < optBandwidthAt (F k) (sys.rateDemand k) (W k) lam₂ := by
    by_contra hall
    push Not at hall
    have hsum_le : sys.totalOptBandwidth F W lam₂ ≤ ∑ k : Fin K, W k := by
      rw [sys.totalOptBandwidth_def]
      exact Finset.sum_le_sum fun k _ ↦ hall k (Finset.mem_univ k)
    linarith
  obtain ⟨k₀, _, hk₀⟩ := hex
  have hk₀_gt : W k₀ < Real.log 2 * sys.rateDemand k₀ / kktAuxInv (lam₂ / F k₀) := by
    rw [optBandwidthAt_def] at hk₀
    exact (lt_max_iff.mp hk₀).resolve_right (lt_irrefl _)
  have hlt_k₀ : optBandwidthAt (F k₀) (sys.rateDemand k₀) (W k₀) lam₂ <
      optBandwidthAt (F k₀) (sys.rateDemand k₀) (W k₀) lam₁ := by
    have hmax₂ : optBandwidthAt (F k₀) (sys.rateDemand k₀) (W k₀) lam₂ =
        Real.log 2 * sys.rateDemand k₀ / kktAuxInv (lam₂ / F k₀) := by
      rw [optBandwidthAt_def]
      exact max_eq_left hk₀_gt.le
    rw [hmax₂, optBandwidthAt_def]
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have hdiv_lt : lam₁ / F k₀ < lam₂ / F k₀ := div_lt_div_of_pos_right hlt (hF k₀)
    have hinv_pos : 0 < kktAuxInv (lam₁ / F k₀) := kktAuxInv_pos_of_pos (div_pos hlam₁ (hF k₀))
    have hinv_lt : kktAuxInv (lam₁ / F k₀) < kktAuxInv (lam₂ / F k₀) :=
      strictMonoOn_kktAuxInv (div_pos hlam₁ (hF k₀)).le (div_pos hlam₂ (hF k₀)).le hdiv_lt
    have hnum : 0 < Real.log 2 * sys.rateDemand k₀ :=
      mul_pos (Real.log_pos one_lt_two) (sys.hR k₀)
    exact div_lt_div_of_pos_left hnum hinv_pos hinv_lt
  have hsum_lt : sys.totalOptBandwidth F W lam₂ < sys.totalOptBandwidth F W lam₁ := by
    rw [sys.totalOptBandwidth_def, sys.totalOptBandwidth_def]
    exact Finset.sum_lt_sum
      (fun k _ ↦ antitoneOn_optBandwidthAt (hF k) (sys.hR k) (W k) hlam₁ hlam₂ hlt.le)
      ⟨k₀, Finset.mem_univ k₀, hlt_k₀⟩
  linarith

private theorem kkt_coord_ineq {F R W lam w : ℝ}
    (hF : 0 < F) (hR : 0 < R) (hW : 0 < W) (hlam : 0 < lam) (hw : W ≤ w) :
    let wStar := optBandwidthAt F R W lam
    (F * bwRateCost R wStar - lam * (w - wStar) ≤ F * bwRateCost R w) ∧
    (w ≠ wStar → F * bwRateCost R wStar - lam * (w - wStar) < F * bwRateCost R w) := by
  intro wStar
  have hwStar_ge_W : W ≤ wStar := by
    dsimp [wStar]
    rw [optBandwidthAt_def]
    exact le_max_right _ _
  have hwStar_pos : 0 < wStar := lt_of_lt_of_le hW hwStar_ge_W
  have hw_pos : 0 < w := lt_of_lt_of_le hW hw
  set g : ℝ := (2 : ℝ) ^ (R / wStar) - Real.log 2 * R * (2 : ℝ) ^ (R / wStar) / wStar - 1
  have hd : HasDerivAt (bwRateCost R) g wStar := hasDerivAt_bwRateCost R hwStar_pos.ne'
  have hconv : StrictConvexOn ℝ (Set.Ioi 0) (bwRateCost R) := strictConvexOn_bwRateCost hR
  have hsupp_le : bwRateCost R wStar + g * (w - wStar) ≤ bwRateCost R w := by
    rcases lt_trichotomy wStar w with hlt | rfl | hgt
    · have hsl := hconv.lt_slope_of_hasDerivAt hwStar_pos hw_pos hlt hd
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl
      linarith
    · simp
    · have hsl := hconv.slope_lt_of_hasDerivAt hw_pos hwStar_pos hgt hd
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl
      linarith
  have hsupp_lt : w ≠ wStar → bwRateCost R wStar + g * (w - wStar) < bwRateCost R w := by
    intro hne
    rcases lt_trichotomy wStar w with hlt | rfl | hgt
    · have hsl := hconv.lt_slope_of_hasDerivAt hwStar_pos hw_pos hlt hd
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl
      linarith
    · exact False.elim (hne rfl)
    · have hsl := hconv.slope_lt_of_hasDerivAt hw_pos hwStar_pos hgt hd
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl
      linarith
  set z : ℝ := Real.log 2 * R / kktAuxInv (lam / F)
  have hinv_pos : 0 < kktAuxInv (lam / F) := kktAuxInv_pos_of_pos (div_pos hlam hF)
  have hz_pos : 0 < z := div_pos (mul_pos (Real.log_pos one_lt_two) hR) hinv_pos
  have hgrad_ineq : -lam * (w - wStar) ≤ F * g * (w - wStar) := by
    by_cases hcase : W ≤ z
    · have hwStar_eq : wStar = z := by
        dsimp [wStar]
        rw [optBandwidthAt_def, max_eq_left hcase]
      have harg : Real.log 2 * R / wStar = kktAuxInv (lam / F) := by
        rw [hwStar_eq]
        dsimp [z]
        field_simp [hinv_pos.ne']
      have hg_eq : F * g = -lam := by
        dsimp [g]
        rw [bwRateCost_deriv_eq_neg_kktAux, harg, kktAux_kktAuxInv (div_pos hlam hF).le]
        field_simp [hF.ne']
      rw [hg_eq]
    · push Not at hcase
      have hwStar_eq : wStar = W := by
        dsimp [wStar]
        rw [optBandwidthAt_def, max_eq_right hcase.le]
      have harg_lt : Real.log 2 * R / W < kktAuxInv (lam / F) := by
        have h1 : Real.log 2 * R / W < Real.log 2 * R / z :=
          div_lt_div_of_pos_left (mul_pos (Real.log_pos one_lt_two) hR) hz_pos hcase
        have h2 : Real.log 2 * R / z = kktAuxInv (lam / F) := by
          dsimp [z]
          field_simp [hinv_pos.ne']
        rwa [h2] at h1
      have hkkt_lt : kktAux (Real.log 2 * R / W) < lam / F := by
        have := strictMonoOn_kktAux
          (div_pos (mul_pos (Real.log_pos one_lt_two) hR) hW).le hinv_pos.le harg_lt
        rwa [kktAux_kktAuxInv (div_pos hlam hF).le] at this
      have hg_gt : -lam < F * g := by
        dsimp [g]
        rw [hwStar_eq, bwRateCost_deriv_eq_neg_kktAux]
        have hmul_lt : F * kktAux (Real.log 2 * R / W) < lam := by
          rwa [lt_div_iff₀ hF, mul_comm] at hkkt_lt
        linarith
      have hdiff_nn : 0 ≤ w - wStar := by
        rw [hwStar_eq]
        exact sub_nonneg.mpr hw
      exact mul_le_mul_of_nonneg_right hg_gt.le hdiff_nn
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hsupp_le hF.le
    linarith
  · intro hne
    have hmul := mul_lt_mul_of_pos_left (hsupp_lt hne) hF
    linarith

/-- Global KKT optimality and uniqueness for the bandwidth-allocation subproblem (21):
the closed-form KKT allocation `w_k^* = \max\{(\ln 2) R_k / u^{-1}(\lambda / F_k), W_k\}` is
feasible and uniquely minimizes `\sum_{k=1}^K F_k w_k (2^{R_k/w_k} - 1)` over all feasible
bandwidth allocations. -/
theorem kktBandwidth_isUniqueGlobalMin {F W : Fin K → ℝ} {lam : ℝ}
    (hF : ∀ k, 0 < F k) (hW : ∀ k, 0 < W k) (hlam : 0 < lam)
    (hlam_eq : sys.totalOptBandwidth F W lam = sys.maxBandwidth) :
    (∀ k, W k ≤ optBandwidthAt (F k) (sys.rateDemand k) (W k) lam) ∧
    (∑ k : Fin K, optBandwidthAt (F k) (sys.rateDemand k) (W k) lam = sys.maxBandwidth) ∧
    (∀ w : Fin K → ℝ, (∀ k, W k ≤ w k) → (∑ k : Fin K, w k ≤ sys.maxBandwidth) →
      (∑ k : Fin K, F k * bwRateCost (sys.rateDemand k)
        (optBandwidthAt (F k) (sys.rateDemand k) (W k) lam) ≤
        ∑ k : Fin K, F k * bwRateCost (sys.rateDemand k) (w k)) ∧
      (w ≠ (fun k ↦ optBandwidthAt (F k) (sys.rateDemand k) (W k) lam) →
        ∑ k : Fin K, F k * bwRateCost (sys.rateDemand k)
          (optBandwidthAt (F k) (sys.rateDemand k) (W k) lam) <
          ∑ k : Fin K, F k * bwRateCost (sys.rateDemand k) (w k))) := by
  let wStar : Fin K → ℝ := fun k ↦ optBandwidthAt (F k) (sys.rateDemand k) (W k) lam
  have hwStar_ge : ∀ k, W k ≤ wStar k := by
    intro k
    dsimp [wStar]
    rw [optBandwidthAt_def]
    exact le_max_right _ _
  have hwStar_sum : ∑ k : Fin K, wStar k = sys.maxBandwidth := by
    rw [← hlam_eq, sys.totalOptBandwidth_def]
  refine ⟨hwStar_ge, hwStar_sum, ?_⟩
  intro w hw_ge hw_sum
  have hcoord : ∀ k : Fin K,
      (F k * bwRateCost (sys.rateDemand k) (wStar k) - lam * (w k - wStar k) ≤
        F k * bwRateCost (sys.rateDemand k) (w k)) ∧
      (w k ≠ wStar k →
        F k * bwRateCost (sys.rateDemand k) (wStar k) - lam * (w k - wStar k) <
          F k * bwRateCost (sys.rateDemand k) (w k)) :=
    fun k ↦ kkt_coord_ineq (hF k) (sys.hR k) (hW k) hlam (hw_ge k)
  have hlag_shift :
      ∑ k : Fin K, F k * bwRateCost (sys.rateDemand k) (wStar k) ≤
        ∑ k : Fin K,
          (F k * bwRateCost (sys.rateDemand k) (wStar k) - lam * (w k - wStar k)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hwStar_sum]
    have hdiff_le : ∑ k : Fin K, w k - sys.maxBandwidth ≤ 0 := sub_nonpos.mpr hw_sum
    have hprod_le : lam * (∑ k : Fin K, w k - sys.maxBandwidth) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam.le hdiff_le
    linarith
  refine ⟨?_, ?_⟩
  · exact le_trans hlag_shift (Finset.sum_le_sum fun k _ ↦ (hcoord k).1)
  · intro hne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have hsum_lt :
        ∑ k : Fin K,
          (F k * bwRateCost (sys.rateDemand k) (wStar k) - lam * (w k - wStar k)) <
          ∑ k : Fin K, F k * bwRateCost (sys.rateDemand k) (w k) :=
      Finset.sum_lt_sum (fun k _ ↦ (hcoord k).1) ⟨k₀, Finset.mem_univ k₀, (hcoord k₀).2 hk₀⟩
    exact lt_of_le_of_lt hlag_shift hsum_lt

end Subproblem

end UavSystem

end Papers.arxiv_1806_02221
