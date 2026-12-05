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

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Probability.StochasticProcess.TwoSidedFbm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Two-Sided and Multi-Dimensional Fractional Brownian Motion

This module formalizes the fractional Brownian motion carriers and regularity properties for
Zhongmin Qian and Xingcheng Xu, *"Lévy Area Analysis and Parameter Estimation for fOU Processes via
Non-Geometric Rough Path Theory"* (`arXiv:1803.11039v3`), proved under standard Lean axioms:

1. **Two-sided fBM covariance (`twoSidedFBMCov`)**: recalls canonical
   `ProbabilityTheory.twoSidedFbmCov` and `ProbabilityTheory.isCovarianceKernel_twoSidedFbmCov`
   from `PaperLib.Probability.StochasticProcess.TwoSidedFbm` for `0 < H ≤ 1`.
2. **One-dimensional and `d`-dimensional fBM structures**: `IsTwoSidedFBM` (extending canonical
   `ProbabilityTheory.IsTwoSidedFBM`), `IsMultiDimTwoSidedFBM`, and `IsMultiDimFBM`, with
   stationary increments (`shift`), coordinate independence (`iIndepFun_coords`), orthogonal
   invariance (`mulVec_orthogonal`), and exponential integrability.
3. **Kolmogorov–Chentsov existence**: `exists_isTwoSidedFBM` and `exists_isMultiDimTwoSidedFBM`.

## Source correspondence

* `arXiv:1803.11039v3`, Section 1 and Section 3.1.1:
  `twoSidedFBMCov`, `isCovarianceKernel_twoSidedFBMCov`, `IsTwoSidedFBM`, `IsMultiDimTwoSidedFBM`,
  `IsMultiDimFBM`, `exists_isTwoSidedFBM`, `exists_isMultiDimTwoSidedFBM`.
* `arXiv:1803.11039v3`, Section 3.2:
  `IsMultiDimTwoSidedFBM.iIndepFun_coords`, `IsMultiDimTwoSidedFBM.mulVec_orthogonal`.

-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Two-Sided Fractional Brownian Motion Covariance Kernel -/

/-- The **two-sided fractional Brownian motion covariance kernel** on `ℝ`:
`twoSidedFBMCov H s t = (1 / 2) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))`.
Recalls `ProbabilityTheory.twoSidedFbmCov` from
`PaperLib.Probability.StochasticProcess.TwoSidedFbm`. -/
public noncomputable abbrev twoSidedFBMCov : ℝ → ℝ → ℝ → ℝ := ProbabilityTheory.twoSidedFbmCov

theorem twoSidedFBMCov_def (H : ℝ) :
    twoSidedFBMCov H = fun s t : ℝ ↦
      (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) :=
  ProbabilityTheory.twoSidedFbmCov_def H

@[grind =]
theorem twoSidedFBMCov_apply (H s t : ℝ) :
    twoSidedFBMCov H s t =
      (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) :=
  ProbabilityTheory.twoSidedFbmCov_apply H s t

/-- Symmetry of the two-sided fBM covariance kernel. -/
theorem twoSidedFBMCov_symm (H s t : ℝ) : twoSidedFBMCov H s t = twoSidedFBMCov H t s :=
  ProbabilityTheory.twoSidedFbmCov_symm H s t

theorem twoSidedFBMCov_self {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    twoSidedFBMCov H t t = |t| ^ (2 * H) :=
  ProbabilityTheory.twoSidedFbmCov_self hH t

theorem twoSidedFBMCov_zero_left {H : ℝ} (hH : H ≠ 0) (t : ℝ) : twoSidedFBMCov H 0 t = 0 :=
  ProbabilityTheory.twoSidedFbmCov_zero_left hH t

theorem twoSidedFBMCov_zero_right {H : ℝ} (hH : H ≠ 0) (s : ℝ) : twoSidedFBMCov H s 0 = 0 :=
  ProbabilityTheory.twoSidedFbmCov_zero_right hH s

theorem twoSidedFBMCov_neg (H s t : ℝ) : twoSidedFBMCov H (-s) (-t) = twoSidedFBMCov H s t :=
  ProbabilityTheory.twoSidedFbmCov_neg H s t

/-- For nonnegative times, `twoSidedFBMCov H s t` agrees with `ProbabilityTheory.fbmCov H`. -/
theorem twoSidedFBMCov_of_nonneg (H : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    twoSidedFBMCov H s t = fbmCov H s.toNNReal t.toNNReal := by
  rw [twoSidedFBMCov_apply, fbmCov_apply, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht,
    abs_of_nonneg hs, abs_of_nonneg ht]

@[simp]
theorem twoSidedFBMCov_coe_nnreal (H : ℝ) (s t : ℝ≥0) :
    twoSidedFBMCov H (s : ℝ) (t : ℝ) = fbmCov H s t :=
  ProbabilityTheory.twoSidedFbmCov_coe_nnreal H s t

/-- Second-moment increment identity for `twoSidedFBMCov`. -/
theorem twoSidedFBMCov_increment_sq {H : ℝ} (hH : H ≠ 0) (s t : ℝ) :
    twoSidedFBMCov H t t + twoSidedFBMCov H s s - 2 * twoSidedFBMCov H s t =
      |t - s| ^ (2 * H) := by
  rw [twoSidedFBMCov_self hH, twoSidedFBMCov_self hH, twoSidedFBMCov_apply]; ring

/-- General rectangular increment covariance identity for `twoSidedFBMCov`. -/
theorem twoSidedFBMCov_increment (H s₁ t₁ s₂ t₂ : ℝ) :
    twoSidedFBMCov H t₁ t₂ - twoSidedFBMCov H t₁ s₂ -
        twoSidedFBMCov H s₁ t₂ + twoSidedFBMCov H s₁ s₂ =
      (1 / 2 : ℝ) *
        (|t₂ - s₁| ^ (2 * H) + |s₂ - t₁| ^ (2 * H) -
          |t₂ - t₁| ^ (2 * H) - |s₂ - s₁| ^ (2 * H)) := by
  simp only [twoSidedFBMCov_apply]; ring

/-- **Positive semidefiniteness of `twoSidedFBMCov`**: for every `0 < H ≤ 1`, `twoSidedFBMCov H`
is a positive-semidefinite covariance kernel on `ℝ`. -/
theorem isCovarianceKernel_twoSidedFBMCov {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsCovarianceKernel (twoSidedFBMCov H) :=
  ProbabilityTheory.isCovarianceKernel_twoSidedFbmCov hH0 hH1

/-! ### 2. One-Dimensional and Multi-Dimensional Two-Sided fBM -/

/-- A real-valued stochastic process `B : ℝ → Ω → ℝ` on `(Ω, P)` is a **two-sided fractional
Brownian motion** with Hurst parameter `H` if it extends canonical
`ProbabilityTheory.IsTwoSidedFBM H B P` with `0 < H ≤ 1`, measurable coordinate evaluations,
and everywhere continuous paths vanishing at `0`. -/
structure IsTwoSidedFBM {Ω : Type*} [MeasurableSpace Ω] (H : ℝ) (B : ℝ → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop extends ProbabilityTheory.IsTwoSidedFBM H B P where
  /-- Strict positivity of the Hurst parameter: `0 < H`. -/
  hurst_pos : 0 < H
  /-- Upper bound on the Hurst parameter: `H ≤ 1`. -/
  hurst_le_one : H ≤ 1
  /-- Every coordinate evaluation `B t` is measurable on `Ω`. -/
  measurable_eval : ∀ t : ℝ, Measurable (B t)
  /-- Every sample path `t ↦ B t ω` is continuous on `ℝ`. -/
  continuous_paths : ∀ ω : Ω, Continuous (fun t ↦ B t ω)
  /-- Every sample path vanishes at `0`. -/
  eval_zero : ∀ ω : Ω, B 0 ω = 0

/-- Exponential-polynomial integrability on `(-∞, t]` for `0 < H ≤ 1` and `lam > 0`. -/
theorem integrableOn_exp_rpow_Iic {H lam : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (hlam : 0 < lam)
    (t : ℝ) : IntegrableOn (fun s ↦ Real.exp (-lam * (t - s)) * |s| ^ (2 * H)) (Iic t) := by
  have hw {c : ℝ} (hc : 0 < c) : IntegrableOn (fun s ↦ Real.exp (-c * (t - s))) (Iic t) :=
    ((integrableOn_exp_mul_Iic hc t).const_mul (Real.exp (-c * t))).congr
      (.of_forall fun s ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hH2 : 0 < 2 * H := mul_pos two_pos hH0
  refine (((hw hlam).const_mul (1 + 2 * |t| ^ 2)).add
    ((hw (half_pos hlam)).const_mul (32 / lam ^ 2))).mono'
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr hH2.le)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s (hs : s ≤ t)
  rw [Real.norm_of_nonneg (by positivity)]
  have hu0 : 0 ≤ t - s := sub_nonneg.mpr hs
  have hs_le : |s| ≤ |t| + (t - s) := by
    have h1 : |s| ≤ |t| + |s - t| := by simpa [sub_eq_add_neg] using abs_add_le t (s - t)
    rwa [abs_sub_comm, abs_of_nonneg hu0] at h1
  have hrpow : |s| ^ (2 * H) ≤ 1 + 2 * |t| ^ 2 + 2 * (t - s) ^ 2 := by
    have hsq : |s| ^ 2 ≤ 2 * |t| ^ 2 + 2 * (t - s) ^ 2 := by
      have : |s| ^ 2 ≤ (|t| + (t - s)) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg s) hs_le
      nlinarith [sq_nonneg (|t| - (t - s))]
    rcases le_or_gt |s| 1 with h1 | h1
    · linarith [Real.rpow_le_one (abs_nonneg s) h1 hH2.le, sq_nonneg |t|, sq_nonneg (t - s)]
    · have h2 := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : 2 * H ≤ 2)
      rw [Real.rpow_two] at h2; linarith
  have h3e : (t - s) ^ 2 * Real.exp (-lam * (t - s)) ≤
      (16 / lam ^ 2) * Real.exp (-(lam / 2) * (t - s)) := by
    have h1 : (lam / 4) * (t - s) ≤ Real.exp ((lam / 4) * (t - s)) := by
      linarith [Real.add_one_le_exp ((lam / 4) * (t - s))]
    have h2 : ((lam / 4) * (t - s)) ^ 2 ≤ Real.exp ((lam / 2) * (t - s)) := by
      calc ((lam / 4) * (t - s)) ^ 2 ≤ (Real.exp ((lam / 4) * (t - s))) ^ 2 := by
            rw [sq, sq]; exact mul_self_le_mul_self (by positivity) h1
        _ = Real.exp ((lam / 2) * (t - s)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hts : (t - s) ^ 2 ≤ (16 / lam ^ 2) * Real.exp ((lam / 2) * (t - s)) := by
      rw [show (t - s) ^ 2 = (16 / lam ^ 2) * ((lam / 4) * (t - s)) ^ 2 by
        field_simp [hlam.ne']; ring]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (t - s) ^ 2 * Real.exp (-lam * (t - s))
        ≤ (16 / lam ^ 2) * Real.exp ((lam / 2) * (t - s)) * Real.exp (-lam * (t - s)) :=
          mul_le_mul_of_nonneg_right hts (Real.exp_nonneg _)
      _ = (16 / lam ^ 2) * Real.exp (-(lam / 2) * (t - s)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmul : Real.exp (-lam * (t - s)) * |s| ^ (2 * H) ≤
      (1 + 2 * |t| ^ 2) * Real.exp (-lam * (t - s)) +
        2 * ((t - s) ^ 2 * Real.exp (-lam * (t - s))) := by
    have := mul_le_mul_of_nonneg_left hrpow (Real.exp_nonneg (-lam * (t - s))); linarith
  dsimp only [Pi.add_apply]
  have h32 : 2 * ((16 / lam ^ 2) * Real.exp (-(lam / 2) * (t - s))) =
      (32 / lam ^ 2) * Real.exp (-(lam / 2) * (t - s)) := by ring
  linarith

namespace IsTwoSidedFBM

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω}

theorem isProbabilityMeasure (hB : IsTwoSidedFBM H B P) : IsProbabilityMeasure P :=
  hB.toIsTwoSidedFBM.isProbabilityMeasure

theorem memLp_two (hB : IsTwoSidedFBM H B P) (t : ℝ) : MemLp (B t) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

theorem integrable_eval (hB : IsTwoSidedFBM H B P) (t : ℝ) : Integrable (B t) P :=
  hB.toIsTwoSidedFBM.integrable_eval t

theorem measurable_uncurry (hB : IsTwoSidedFBM H B P) : Measurable (Function.uncurry B) :=
  measurable_uncurry_of_continuous_of_measurable hB.continuous_paths hB.measurable_eval

theorem cov_eval (hB : IsTwoSidedFBM H B P) (s t : ℝ) :
    ∫ ω, B s ω * B t ω ∂P = twoSidedFBMCov H s t := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hcov := hB.covariance_eval s t
  rw [covariance_eq_sub (hB.memLp_two s) (hB.memLp_two t), hB.integral_eval s,
    hB.integral_eval t, mul_zero, sub_zero] at hcov
  exact hcov

theorem variance_eval (hB : IsTwoSidedFBM H B P) (t : ℝ) : Var[B t; P] = |t| ^ (2 * H) :=
  hB.toIsTwoSidedFBM.variance_eval hB.hurst_pos.ne' t

theorem integral_sq (hB : IsTwoSidedFBM H B P) (t : ℝ) : ∫ ω, B t ω ^ 2 ∂P = |t| ^ (2 * H) := by
  simpa only [sq] using (hB.cov_eval t t).trans (twoSidedFBMCov_self hB.hurst_pos.ne' t)

/-- Restricting a two-sided fBM to `ℝ≥0` yields `ProbabilityTheory.IsFractionalBrownianMotion H`. -/
theorem toIsFractionalBrownianMotion (hB : IsTwoSidedFBM H B P) :
    IsFractionalBrownianMotion H (fun t : ℝ≥0 ↦ B t) P :=
  hB.toIsTwoSidedFBM.isFractionalBrownianMotion_nnreal

/-- Second moment of an increment `B t - B s` equals `|t - s| ^ (2 * H)`. -/
theorem integral_sub_sq (hB : IsTwoSidedFBM H B P) (s t : ℝ) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P = |t - s| ^ (2 * H) :=
  hB.toIsTwoSidedFBM.integral_sub_sq hB.hurst_pos.ne' s t

/-- Stationary Gaussian increment law: `B t - B s ∼ N(0, |t - s| ^ (2 * H))`. -/
theorem hasLaw_sub (hB : IsTwoSidedFBM H B P) (s t : ℝ) :
    HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 ((|t - s| ^ (2 * H)).toNNReal)) P :=
  hB.toIsTwoSidedFBM.hasLaw_sub hB.hurst_pos.ne' s t

/-- **Stationary increment process**: for any shift `u : ℝ`, `t ↦ B (u + t) - B u` is again a
two-sided fractional Brownian motion with Hurst parameter `H`. -/
theorem shift (hB : IsTwoSidedFBM H B P) (u : ℝ) :
    IsTwoSidedFBM H (fun t ω ↦ B (u + t) ω - B u ω) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hgp : IsGaussianProcess (fun t ω ↦ B (u + t) ω - B u ω) P := by
    classical
    refine hB.isGaussianProcess.of_isGaussianProcess fun t ↦
      ⟨{u + t, u},
        { toFun := fun f ↦ f ⟨u + t, by simp⟩ - f ⟨u, by simp⟩
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun _ ↦ rfl⟩
  have hint (t : ℝ) : ∫ ω, (B (u + t) ω - B u ω) ∂P = 0 := by
    rw [integral_sub (hB.integrable_eval (u + t)) (hB.integrable_eval u),
      hB.integral_eval (u + t), hB.integral_eval u, sub_self]
  have hcov (s t : ℝ) : cov[fun ω ↦ B (u + s) ω - B u ω, fun ω ↦ B (u + t) ω - B u ω; P] =
      twoSidedFBMCov H s t := by
    have hm (a b : ℝ) : Integrable (fun ω ↦ B a ω * B b ω) P :=
      (hB.memLp_two a).integrable_mul (hB.memLp_two b)
    have h12 : Integrable (fun ω ↦ B (u + s) ω * B (u + t) ω - B (u + s) ω * B u ω) P :=
      (hm _ _).sub (hm _ _)
    have h123 : Integrable (fun ω ↦ (B (u + s) ω * B (u + t) ω - B (u + s) ω * B u ω) -
        B u ω * B (u + t) ω) P := h12.sub (hm _ _)
    have hexp : (fun ω ↦ (B (u + s) ω - B u ω) * (B (u + t) ω - B u ω)) =
        fun ω ↦ ((B (u + s) ω * B (u + t) ω - B (u + s) ω * B u ω) - B u ω * B (u + t) ω) +
          B u ω * B u ω := by ext ω; ring
    have hmem (a : ℝ) : MemLp (fun ω ↦ B (u + a) ω - B u ω) 2 P :=
      (hB.memLp_two (u + a)).sub (hB.memLp_two u)
    rw [covariance_eq_sub (hmem s) (hmem t), hint s, hint t, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    rw [hexp, integral_add h123 (hm _ _), integral_sub h12 (hm _ _),
      integral_sub (hm _ _) (hm _ _), hB.cov_eval, hB.cov_eval, hB.cov_eval, hB.cov_eval,
      twoSidedFBMCov_increment H u (u + s) u (u + t)]
    simp only [twoSidedFBMCov_apply, add_sub_cancel_left,
      show u - (u + s) = -s by ring, show u + t - (u + s) = t - s by ring,
      sub_self, abs_neg, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hB.hurst_pos.ne')]
    ring
  have hcont : ∀ ω : Ω, Continuous (fun t ↦ B (u + t) ω - B u ω) := fun ω ↦
    ((hB.continuous_paths ω).comp (continuous_const.add continuous_id)).sub continuous_const
  exact
    { toIsTwoSidedFBM :=
        { isGaussianProcess := hgp
          integral_eval := hint
          covariance_eval := hcov
          ae_continuous := .of_forall hcont }
      hurst_pos := hB.hurst_pos
      hurst_le_one := hB.hurst_le_one
      measurable_eval := fun t ↦ (hB.measurable_eval (u + t)).sub (hB.measurable_eval u)
      continuous_paths := hcont
      eval_zero := fun ω ↦ by simp }

/-- **Almost-sure exponential integrability on `(-∞, 0]`**: for `lam > 0`,
`s ↦ exp (lam * s) * |B s ω|` is `P`-almost surely integrable on `Set.Iic 0`. -/
theorem ae_integrableOn_exp_mul_abs_Iic (hB : IsTwoSidedFBM H B P) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) * |B s ω|) (Iic 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let F : ℝ → Ω → ℝ≥0∞ := fun s ω ↦ ENNReal.ofReal (Real.exp (lam * s) * |B s ω|)
  have hF_meas : Measurable (Function.uncurry F) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (continuous_abs.measurable.comp hB.measurable_uncurry)).ennreal_ofReal
  have hinner (s : ℝ) : ∫⁻ ω, F s ω ∂P ≤
      ENNReal.ofReal (Real.exp (lam * s) * ((1 + |s| ^ (2 * H)) / 2)) := by
    have hdom : Integrable (fun ω ↦ Real.exp (lam * s) * ((1 + B s ω ^ 2) / 2)) P :=
      (((integrable_const (1 : ℝ)).add (hB.memLp_two s).integrable_sq).div_const 2).const_mul _
    calc ∫⁻ ω, F s ω ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * s) * ((1 + B s ω ^ 2) / 2)) ∂P :=
          lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (|B s ω| - 1), sq_abs (B s ω)]) (Real.exp_nonneg _))
      _ = ENNReal.ofReal (∫ ω, Real.exp (lam * s) * ((1 + B s ω ^ 2) / 2) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (Real.exp (lam * s) * ((1 + |s| ^ (2 * H)) / 2)) := by
          rw [integral_const_mul, integral_div,
            integral_add (integrable_const 1) (hB.memLp_two s).integrable_sq,
            integral_const, probReal_univ, one_smul, hB.integral_sq s]
  have houter : IntegrableOn (fun s ↦ Real.exp (lam * s) * ((1 + |s| ^ (2 * H)) / 2)) (Iic 0) := by
    have hr : IntegrableOn (fun s ↦ Real.exp (lam * s) * |s| ^ (2 * H)) (Iic 0) :=
      (integrableOn_exp_rpow_Iic hB.hurst_pos hB.hurst_le_one hlam 0).congr
        (.of_forall fun s ↦ by dsimp only; congr 2; ring)
    exact (((integrableOn_exp_mul_Iic hlam 0).add hr).div_const 2).congr
      (.of_forall fun s ↦ by dsimp only [Pi.add_apply]; ring)
  have hlt : ∫⁻ ω, ∫⁻ s, F s ω ∂(volume.restrict (Iic 0)) ∂P < ⊤ := by
    rw [(lintegral_lintegral_swap hF_meas.aemeasurable).symm]
    exact (lintegral_mono hinner).trans_lt houter.setLIntegral_lt_top
  filter_upwards [ae_lt_top (hF_meas.lintegral_prod_left') hlt.ne] with ω hω
  refine ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (hB.continuous_paths ω).abs).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_congr fun s ↦ ?_).trans_lt hω
  exact Real.eNorm_eq_ofReal (by positivity)

/-- Simultaneous a.s. integrability of `s ↦ exp (-lam * (t - s)) * B s ω` on `Set.Iic t`. -/
theorem ae_integrableOn_exp_mul_Iic (hB : IsTwoSidedFBM H B P) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * (t - s)) * B s ω) (Iic t) := by
  filter_upwards [hB.ae_integrableOn_exp_mul_abs_Iic hlam] with ω hω t
  have hneg : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * (t - s)) * B s ω) (Iic 0) := by
    refine (hω.const_mul (Real.exp (-lam * t))).mono'
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (hB.continuous_paths ω)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show -lam * (t - s) = -lam * t + lam * s by ring, Real.exp_add, mul_assoc]
  rcases le_or_gt t 0 with ht | ht
  · exact hneg.mono_set (Iic_subset_Iic.mpr ht)
  · rw [← Iic_union_Ioc_eq_Iic ht.le]
    exact hneg.union ((((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (hB.continuous_paths ω)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)

/-- Joint product-measure integrability of `(s, ω) ↦ exp (-lam * (t - s)) * B s ω` on
`Set.Iic t × Ω`. -/
theorem integrable_exp_mul_prod_Iic (hB : IsTwoSidedFBM H B P) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) :
    Integrable (Function.uncurry fun s ω ↦ Real.exp (-lam * (t - s)) * B s ω)
      ((volume.restrict (Iic t)).prod P) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let f : ℝ → Ω → ℝ := fun s ω ↦ Real.exp (-lam * (t - s)) * B s ω
  have hm : Measurable (Function.uncurry f) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_fst))).mul hB.measurable_uncurry
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
  have hstep (s : ℝ) : ∫⁻ ω, ‖f s ω‖ₑ ∂P ≤
      ENNReal.ofReal (Real.exp (-lam * (t - s)) * ((1 + |s| ^ (2 * H)) / 2)) := by
    have hdom : Integrable (fun ω ↦ Real.exp (-lam * (t - s)) * ((1 + B s ω ^ 2) / 2)) P :=
      (((integrable_const (1 : ℝ)).add (hB.memLp_two s).integrable_sq).div_const 2).const_mul _
    calc ∫⁻ ω, ‖f s ω‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * (t - s)) * ((1 + B s ω ^ 2) / 2)) ∂P :=
          lintegral_mono fun ω ↦ by
            dsimp only [f]; rw [← ofReal_norm, Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (by nlinarith [sq_nonneg (|B s ω| - 1), sq_abs (B s ω)]) (Real.exp_nonneg _))
      _ = ENNReal.ofReal (Real.exp (-lam * (t - s)) * ((1 + |s| ^ (2 * H)) / 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity),
            integral_const_mul, integral_div,
            integral_add (integrable_const 1) (hB.memLp_two s).integrable_sq,
            integral_const, probReal_univ, one_smul, hB.integral_sq s]
  have hw : IntegrableOn (fun s ↦ Real.exp (-lam * (t - s))) (Iic t) :=
    ((integrableOn_exp_mul_Iic hlam t).const_mul (Real.exp (-lam * t))).congr
      (.of_forall fun s ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have houter : IntegrableOn (fun s ↦ Real.exp (-lam * (t - s)) * ((1 + |s| ^ (2 * H)) / 2))
      (Iic t) :=
    ((hw.add (integrableOn_exp_rpow_Iic hB.hurst_pos hB.hurst_le_one hlam t)).div_const 2).congr
      (.of_forall fun s ↦ by simp only [Pi.add_apply]; ring)
  exact (lintegral_mono hstep).trans_lt houter.setLIntegral_lt_top

end IsTwoSidedFBM

/-- A `d`-dimensional **two-sided fractional Brownian motion** on `ℝ` with Hurst parameter `H`. -/
structure IsMultiDimTwoSidedFBM {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (H : ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (P : Measure Ω := by volume_tac) : Prop where
  /-- Strict positivity of `H`. -/
  hurst_pos : 0 < H
  /-- Upper bound `H ≤ 1`. -/
  hurst_le_one : H ≤ 1
  /-- `B` is a jointly Gaussian process on `ℝ`. -/
  isGaussianProcess : IsGaussianProcess B P
  /-- Every evaluation `B t` is measurable. -/
  measurable_eval : ∀ t : ℝ, Measurable (B t)
  /-- Every sample path `t ↦ B t ω` is continuous on `ℝ`. -/
  continuous_paths : ∀ ω : Ω, Continuous (fun t ↦ B t ω)
  /-- Every sample path vanishes at `0`. -/
  eval_zero : ∀ ω : Ω, B 0 ω = 0
  /-- Every coordinate has zero expectation. -/
  integral_eval : ∀ (t : ℝ) (i : Fin d), ∫ ω, B t ω i ∂P = 0
  /-- Cross-moment between coordinates `i` and `j`. -/
  cov_eval : ∀ (s t : ℝ) (i j : Fin d),
    ∫ ω, B s ω i * B t ω j ∂P = if i = j then twoSidedFBMCov H s t else 0

/-- One-sided `d`-dimensional fractional Brownian motion on `ℝ≥0`. -/
structure IsMultiDimFBM {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (H : ℝ)
    (B : ℝ≥0 → Ω → (Fin d → ℝ)) (P : Measure Ω := by volume_tac) : Prop where
  /-- Strict positivity of `H`. -/
  hurst_pos : 0 < H
  /-- Upper bound `H ≤ 1`. -/
  hurst_le_one : H ≤ 1
  /-- `B` is a jointly Gaussian process on `ℝ≥0`. -/
  isGaussianProcess : IsGaussianProcess B P
  /-- Every coordinate has zero expectation. -/
  integral_eval : ∀ (t : ℝ≥0) (i : Fin d), ∫ ω, B t ω i ∂P = 0
  /-- Cross-covariance between coordinates `i` and `j`. -/
  covariance_eval : ∀ (s t : ℝ≥0) (i j : Fin d),
    cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j; P] = if i = j then fbmCov H s t else 0
  /-- Sample paths are `P`-almost surely continuous on `ℝ≥0`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)

namespace IsMultiDimTwoSidedFBM

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}

theorem isProbabilityMeasure (hB : IsMultiDimTwoSidedFBM d H B P) : IsProbabilityMeasure P :=
  hB.isGaussianProcess.isProbabilityMeasure

theorem coord (hB : IsMultiDimTwoSidedFBM d H B P) (i : Fin d) :
    IsTwoSidedFBM H (fun t ω ↦ B t ω i) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hgp : IsGaussianProcess (fun t ω ↦ B t ω i) P :=
    hB.isGaussianProcess.comp_left (fun _ ↦ ContinuousLinearMap.proj i)
  have hcont : ∀ ω : Ω, Continuous (fun t ↦ B t ω i) := fun ω ↦
    (continuous_apply i).comp (hB.continuous_paths ω)
  have hcov (s t : ℝ) : cov[fun ω ↦ B s ω i, fun ω ↦ B t ω i; P] = twoSidedFBMCov H s t := by
    have hm (a : ℝ) : MemLp (fun ω ↦ B a ω i) 2 P := (hgp.hasGaussianLaw_eval a).memLp_two
    rw [covariance_eq_sub (hm s) (hm t), hB.integral_eval s i, hB.integral_eval t i,
      mul_zero, sub_zero]
    simpa using hB.cov_eval s t i i
  exact
    { toIsTwoSidedFBM :=
        { isGaussianProcess := hgp
          integral_eval := fun t ↦ hB.integral_eval t i
          covariance_eval := hcov
          ae_continuous := .of_forall hcont }
      hurst_pos := hB.hurst_pos
      hurst_le_one := hB.hurst_le_one
      measurable_eval := fun t ↦ (measurable_pi_apply i).comp (hB.measurable_eval t)
      continuous_paths := hcont
      eval_zero := fun ω ↦ by simp [hB.eval_zero ω] }

/-- Coordinate projection of `IsMultiDimTwoSidedFBM` onto canonical
`ProbabilityTheory.IsTwoSidedFBM`. -/
theorem toProbabilityTheoryIsTwoSidedFBM (hB : IsMultiDimTwoSidedFBM d H B P) (i : Fin d) :
    ProbabilityTheory.IsTwoSidedFBM H (fun t ω ↦ B t ω i) P :=
  (hB.coord i).toIsTwoSidedFBM

theorem toIsMultiDimFBM (hB : IsMultiDimTwoSidedFBM d H B P) :
    IsMultiDimFBM d H (fun t : ℝ≥0 ↦ B t) P where
  hurst_pos := hB.hurst_pos
  hurst_le_one := hB.hurst_le_one
  isGaussianProcess := hB.isGaussianProcess.comp_right (fun t : ℝ≥0 ↦ (t : ℝ))
  integral_eval t i := hB.integral_eval t i
  covariance_eval s t i j := by
    have : IsProbabilityMeasure P := hB.isProbabilityMeasure
    rw [covariance_eq_sub ((hB.coord i).memLp_two s) ((hB.coord j).memLp_two t),
      hB.integral_eval s i, hB.integral_eval t j, mul_zero, sub_zero]
    exact (hB.cov_eval s t i j).trans (by split_ifs <;> simp [twoSidedFBMCov_coe_nnreal])
  ae_continuous := .of_forall fun ω ↦ (hB.continuous_paths ω).comp NNReal.continuous_coe

/-- **Stationary increment process**: for any shift `u : ℝ`, `t ↦ B (u + t) - B u` is again a
`d`-dimensional two-sided fractional Brownian motion with Hurst parameter `H`. -/
theorem shift (hB : IsMultiDimTwoSidedFBM d H B P) (u : ℝ) :
    IsMultiDimTwoSidedFBM d H (fun t ω ↦ B (u + t) ω - B u ω) P where
  hurst_pos := hB.hurst_pos
  hurst_le_one := hB.hurst_le_one
  isGaussianProcess := by
    classical
    refine hB.isGaussianProcess.of_isGaussianProcess fun t ↦
      ⟨{u + t, u},
        LinearMap.toContinuousLinearMap
          { toFun := fun f ↦ f ⟨u + t, by simp⟩ - f ⟨u, by simp⟩
            map_add' := fun _ _ ↦ by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
            map_smul' := fun _ _ ↦ by
              ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun _ ↦ rfl⟩
  measurable_eval t := (hB.measurable_eval (u + t)).sub (hB.measurable_eval u)
  continuous_paths ω := ((hB.continuous_paths ω).comp (continuous_const.add continuous_id)).sub
    continuous_const
  eval_zero ω := by simp
  integral_eval t i := ((hB.coord i).shift u).integral_eval t
  cov_eval s t i j := by
    by_cases hij : i = j
    · subst hij; simpa using ((hB.coord i).shift u).cov_eval s t
    · simp only [Pi.sub_apply, hij, ↓reduceIte]
      have hm (a b : ℝ) : Integrable (fun ω ↦ B a ω i * B b ω j) P :=
        ((hB.coord i).memLp_two a).integrable_mul ((hB.coord j).memLp_two b)
      have h12 : Integrable (fun ω ↦ B (u + s) ω i * B (u + t) ω j - B (u + s) ω i * B u ω j) P :=
        (hm _ _).sub (hm _ _)
      have h123 : Integrable (fun ω ↦ (B (u + s) ω i * B (u + t) ω j - B (u + s) ω i * B u ω j) -
          B u ω i * B (u + t) ω j) P := h12.sub (hm _ _)
      have hexp : (fun ω ↦ (B (u + s) ω i - B u ω i) * (B (u + t) ω j - B u ω j)) =
          fun ω ↦ ((B (u + s) ω i * B (u + t) ω j - B (u + s) ω i * B u ω j) -
            B u ω i * B (u + t) ω j) + B u ω i * B u ω j := by ext ω; ring
      rw [hexp, integral_add h123 (hm _ _), integral_sub h12 (hm _ _),
        integral_sub (hm _ _) (hm _ _), hB.cov_eval _ _ i j, hB.cov_eval _ _ i j,
        hB.cov_eval _ _ i j, hB.cov_eval _ _ i j]
      simp [hij]

/-- Mutual independence of the `d` coordinate processes. -/
theorem iIndepFun_coords (hB : IsMultiDimTwoSidedFBM d H B P) :
    iIndepFun (fun (i : Fin d) ω (t : ℝ) ↦ B t ω i) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hjoint : IsGaussianProcess (fun (p : (_ : Fin d) × ℝ) ω ↦ B p.2 ω p.1) P := by
    classical
    refine hB.isGaussianProcess.of_isGaussianProcess fun p ↦
      ⟨{p.2},
        { toFun := fun f ↦ f ⟨p.2, by simp⟩ p.1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl },
        fun _ ↦ rfl⟩
  refine hjoint.iIndepFun_of_covariance_eq_zero
    (fun i t ↦ ((hB.coord i).measurable_eval t).aemeasurable) fun i j hij s t ↦ ?_
  rw [covariance_eq_sub ((hB.coord i).memLp_two s) ((hB.coord j).memLp_two t),
    hB.integral_eval s i, hB.integral_eval t j, mul_zero, sub_zero]
  change ∫ ω, B s ω i * B t ω j ∂P = 0
  simp [hB.cov_eval s t i j, hij]

/-- **Orthogonal invariance**: multiplying `B` by an orthogonal matrix `U` preserves
`IsMultiDimTwoSidedFBM`. -/
theorem mulVec_orthogonal (hB : IsMultiDimTwoSidedFBM d H B P)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) :
    IsMultiDimTwoSidedFBM d H (fun t ω ↦ U.mulVec (B t ω)) P where
  hurst_pos := hB.hurst_pos
  hurst_le_one := hB.hurst_le_one
  isGaussianProcess :=
    hB.isGaussianProcess.comp_left fun _ ↦ (Matrix.mulVecLin U).toContinuousLinearMap
  measurable_eval t :=
    (Matrix.mulVecLin U).toContinuousLinearMap.continuous.measurable.comp (hB.measurable_eval t)
  continuous_paths ω :=
    (Matrix.mulVecLin U).toContinuousLinearMap.continuous.comp (hB.continuous_paths ω)
  eval_zero ω := by simp [hB.eval_zero ω]
  integral_eval t i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun k _ ↦ ((hB.coord k).integrable_eval t).const_mul (U i k)]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hB.integral_eval t k, mul_zero]
  cov_eval s t i j := by
    have hterm (k l : Fin d) : Integrable (fun ω ↦ (U i k * U j l) * (B s ω k * B t ω l)) P :=
      (((hB.coord k).memLp_two s).integrable_mul ((hB.coord l).memLp_two t)).const_mul _
    have hexp : (fun ω ↦ U.mulVec (B s ω) i * U.mulVec (B t ω) j) =
        fun ω ↦ ∑ k : Fin d, ∑ l : Fin d, (U i k * U j l) * (B s ω k * B t ω l) := by
      ext ω; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm k l]
    simp_rw [integral_finsetSum _ fun l _ ↦ hterm _ l, integral_const_mul, hB.cov_eval s t]
    have hdiag : (∑ k : Fin d, ∑ l : Fin d,
        U i k * U j l * (if k = l then twoSidedFBMCov H s t else 0)) =
        (∑ k : Fin d, U i k * U j k) * twoSidedFBMCov H s t := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_ite, mul_zero]
    rw [hdiag, show ∑ k : Fin d, U i k * U j k = (1 : Matrix (Fin d) (Fin d) ℝ) i j by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hU i) j,
      Matrix.one_apply]
    split_ifs <;> ring

end IsMultiDimTwoSidedFBM

theorem IsMultiDimFBM.coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ≥0 → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimFBM d H B P) (i : Fin d) :
    IsFractionalBrownianMotion H (fun t ω ↦ B t ω i) P where
  isGaussianProcess := hB.isGaussianProcess.comp_left (fun _ ↦ ContinuousLinearMap.proj i)
  integral_eval t := hB.integral_eval t i
  covariance_eval s t := by simpa using hB.covariance_eval s t i i
  ae_continuous := by
    filter_upwards [hB.ae_continuous] with ω hω
    exact (continuous_apply i).comp hω

/-! ### 3. Kolmogorov–Chentsov Existence of Two-Sided and Multi-Dimensional fBM -/

/-- **Existence of two-sided fractional Brownian motion on `ℝ`**: for every `0 < H ≤ 1`, there
exist a measurable space `Ω`, a probability measure `P` on `Ω`, and an everywhere continuous
two-sided fBM `B : ℝ → Ω → ℝ`. -/
theorem exists_isTwoSidedFBM {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ → Ω → ℝ), IsTwoSidedFBM H B P := by
  classical
  obtain ⟨B₀, hB₀, hB₀_cont⟩ := ProbabilityTheory.exists_continuous_isTwoSidedFBM hH0 hH1
  set hK := ProbabilityTheory.isCovarianceKernel_twoSidedFbmCov hH0 hH1
  set P₀ : Measure (ℝ → ℝ) := gaussianProcessLaw 0 (ProbabilityTheory.twoSidedFbmCov H) hK
  have : IsProbabilityMeasure P₀ := hB₀.isProbabilityMeasure
  have hae0 : ∀ᵐ ω ∂P₀, B₀ 0 ω = 0 := hB₀.eval_zero_ae_eq_zero hH0
  let mC : MeasurableSpace C(ℝ, ℝ) :=
    MeasurableSpace.comap (fun (f : C(ℝ, ℝ)) (q : ℚ) ↦ f q) inferInstance
  let _ : MeasurableSpace C(ℝ, ℝ) := mC
  let Φ : (ℝ → ℝ) → C(ℝ, ℝ) := fun ω ↦ ⟨fun t ↦ B₀ t ω, hB₀_cont ω⟩
  let g (q : ℚ) : (ℝ → ℝ) → ℝ := (hB₀.aemeasurable (q : ℝ)).mk (B₀ (q : ℝ))
  have hg_meas (q : ℚ) : Measurable (g q) := (hB₀.aemeasurable (q : ℝ)).measurable_mk
  have hq_ae : ∀ᵐ ω ∂P₀, ∀ q : ℚ, B₀ (q : ℝ) ω = g q ω :=
    ae_all_iff.mpr fun q ↦ (hB₀.aemeasurable (q : ℝ)).ae_eq_mk
  have hΦ_aem : AEMeasurable Φ P₀ := by
    let E : Set (ℝ → ℝ) := toMeasurable P₀ {ω | ¬ ∀ q : ℚ, B₀ (q : ℝ) ω = g q ω}
    have hEm : MeasurableSet E := measurableSet_toMeasurable P₀ _
    have hE0 : P₀ E = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hq_ae
    refine ⟨fun ω ↦ if ω ∈ E then 0 else Φ ω, ?_, ?_⟩
    · rw [measurable_iff_comap_le]; rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hm_q : Measurable (fun ω : ℝ → ℝ ↦ fun q : ℚ ↦ g q ω) :=
        measurable_pi_iff.mpr fun q ↦ hg_meas q
      have hset : (fun ω ↦ if ω ∈ E then (0 : C(ℝ, ℝ)) else Φ ω) ⁻¹'
          ((fun (f : C(ℝ, ℝ)) (q : ℚ) ↦ f q) ⁻¹' u) =
          (if (0 : ℚ → ℝ) ∈ u then E else ∅) ∪ (Eᶜ ∩ (fun ω (q : ℚ) ↦ g q ω) ⁻¹' u) := by
        ext ω; by_cases hω : ω ∈ E
        · simp only [Set.mem_preimage, hω, ↓reduceIte, ContinuousMap.zero_apply, Set.mem_union,
            mem_inter_iff, mem_compl_iff]
          split_ifs with h0
          · simp only [not_true_eq_false, false_and, or_false]; exact iff_of_true h0 hω
          · simp only [mem_empty_iff_false, not_true_eq_false, false_and, or_self, iff_false]
            exact h0
        · have hYq : (fun q : ℚ ↦ B₀ (q : ℝ) ω) = fun q : ℚ ↦ g q ω :=
            funext (not_not.mp fun h ↦ hω (subset_toMeasurable P₀ _ h))
          simp only [Set.mem_preimage, hω, ↓reduceIte, Set.mem_union, mem_inter_iff, mem_compl_iff,
            not_false_eq_true, true_and]
          constructor
          · intro h; right; exact hYq ▸ h
          · rintro (h | h)
            · split_ifs at h
              · exact absurd h hω
              · exact False.elim h
            · exact hYq.symm ▸ h
      rw [hset]
      have hif : MeasurableSet (if (0 : ℚ → ℝ) ∈ u then E else ∅) := by
        split_ifs; exacts [hEm, MeasurableSet.empty]
      exact hif.union (hEm.compl.inter (hm_q hu))
    · have haeE : ∀ᵐ ω ∂P₀, ω ∉ E := by
        rw [ae_iff]; convert hE0 using 2; ext ω; simp
      filter_upwards [haeE] with ω hω; simp [hω]
  let P : Measure C(ℝ, ℝ) := Measure.map Φ P₀
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [Measure.map_apply_of_aemeasurable hΦ_aem MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmeas_eval (t : ℝ) : Measurable (fun f : C(ℝ, ℝ) ↦ f t) := by
    let qSeq (n : ℕ) : ℚ := ⌊((n : ℝ) + 1) * t⌋ / ((n : ℚ) + 1)
    have hqSeq : Tendsto (fun n ↦ (qSeq n : ℝ)) atTop (𝓝 t) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, show (qSeq n : ℝ) = (⌊((n : ℝ) + 1) * t⌋ : ℝ) / ((n : ℝ) + 1) by
        simp [qSeq], div_sub' hn.ne', abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr
        ⟨by linarith [Int.floor_le (((n : ℝ) + 1) * t)],
          by linarith [(Int.lt_floor_add_one (((n : ℝ) + 1) * t)).le]⟩) hn.le
    exact measurable_of_tendsto_metrizable
      (fun n ↦ (measurable_pi_apply (qSeq n)).comp
        (comap_measurable (fun (f : C(ℝ, ℝ)) (q : ℚ) ↦ f q)))
      (tendsto_pi_nhds.mpr fun f ↦ (f.continuous.tendsto t).comp hqSeq)
  let B : ℝ → C(ℝ, ℝ) → ℝ := fun t f ↦ f t - f 0
  have hB_eq (t : ℝ) : (fun ω ↦ B t (Φ ω)) =ᵐ[P₀] B₀ t := by
    filter_upwards [hae0] with ω hz
    simp only [B, Φ, ContinuousMap.coe_mk, hz, sub_zero]
  have hB_meas (t : ℝ) : Measurable (B t) := (hmeas_eval t).sub (hmeas_eval 0)
  have hB_int (t : ℝ) : ∫ f, B t f ∂P = 0 := by
    rw [integral_map hΦ_aem (hB_meas t).aestronglyMeasurable, integral_congr_ae (hB_eq t),
      hB₀.integral_eval t]
  have hgp : IsGaussianProcess B P := ⟨fun I ↦ by
    have hI_m : Measurable (fun f : C(ℝ, ℝ) ↦ I.restrict (B · f)) :=
      measurable_pi_iff.mpr fun t ↦ hB_meas t.1
    refine ⟨hI_m.aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hI_m.aemeasurable hΦ_aem]
    have hae : ((fun f : C(ℝ, ℝ) ↦ I.restrict (B · f)) ∘ Φ) =ᵐ[P₀]
        fun ω : ℝ → ℝ ↦ I.restrict (B₀ · ω) := by
      filter_upwards [ae_all_iff.mpr fun t : I ↦ hB_eq t.1] with ω hω
      exact funext fun t ↦ hω t
    rw [Measure.map_congr hae]
    exact (hB₀.isGaussianProcess.hasGaussianLaw I).isGaussian_map⟩
  refine ⟨C(ℝ, ℝ), mC, P, hP_prob, B,
    { toIsTwoSidedFBM :=
        { isGaussianProcess := hgp
          integral_eval := hB_int
          covariance_eval := fun s t ↦ by
            rw [covariance_eq_sub (hgp.hasGaussianLaw_eval s).memLp_two
              (hgp.hasGaussianLaw_eval t).memLp_two, hB_int s, hB_int t, mul_zero, sub_zero]
            change ∫ f, B s f * B t f ∂P = _
            rw [integral_map (f := fun f ↦ B s f * B t f) hΦ_aem
                ((hB_meas s).mul (hB_meas t)).aestronglyMeasurable,
              integral_congr_ae (g := fun ω ↦ B₀ s ω * B₀ t ω)
                (by filter_upwards [hB_eq s, hB_eq t] with ω hs ht; rw [hs, ht])]
            have hcov := hB₀.covariance_eval s t
            rw [covariance_eq_sub (hB₀.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
              (hB₀.isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
              hB₀.integral_eval s, hB₀.integral_eval t, mul_zero, sub_zero] at hcov
            exact hcov
          ae_continuous := .of_forall fun f ↦ f.continuous.sub continuous_const }
      hurst_pos := hH0
      hurst_le_one := hH1
      measurable_eval := hB_meas
      continuous_paths := fun f ↦ f.continuous.sub continuous_const
      eval_zero := fun f ↦ sub_self _ }⟩

/-- **Existence of `d`-dimensional two-sided fractional Brownian motion**. -/
theorem exists_isMultiDimTwoSidedFBM (d : ℕ) {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ → Ω → (Fin d → ℝ)), IsMultiDimTwoSidedFBM d H B P := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁, hB₁⟩ := exists_isTwoSidedFBM hH0 hH1
  let P : Measure (Fin d → Ω₁) := Measure.pi (fun _ : Fin d ↦ P₁)
  let B : ℝ → (Fin d → Ω₁) → (Fin d → ℝ) := fun t ω i ↦ B₁ t (ω i)
  have hmp (i : Fin d) : MeasurePreserving (fun ω : Fin d → Ω₁ ↦ ω i) P P₁ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ P₁) i
  have hint_eval {f : Ω₁ → ℝ} (hf : Measurable f) (i : Fin d) :
      ∫ ω, f (ω i) ∂P = ∫ u, f u ∂P₁ := by
    rw [← (hmp i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  refine ⟨Fin d → Ω₁, inferInstance, P, inferInstance, B,
    { hurst_pos := hH0, hurst_le_one := hH1
      isGaussianProcess := ⟨fun I ↦ by
        let g : Ω₁ → (I → ℝ) := fun ω₁ s ↦ B₁ s.1 ω₁
        have hg_m : Measurable g := measurable_pi_iff.mpr fun s ↦ hB₁.measurable_eval s.1
        have hcg (i : Fin d) : HasGaussianLaw (fun ω : Fin d → Ω₁ ↦ g (ω i)) P := by
          have hl : HasLaw (fun ω : Fin d → Ω₁ ↦ g (ω i)) (P₁.map g) P :=
            ⟨(hg_m.comp (measurable_pi_apply i)).aemeasurable, by
              change P.map (g ∘ fun ω : Fin d → Ω₁ ↦ ω i) = P₁.map g
              rw [← Measure.map_map hg_m (measurable_pi_apply i), (hmp i).map_eq]⟩
          have : IsGaussian (P₁.map g) := (hB₁.isGaussianProcess.hasGaussianLaw I).isGaussian_map
          exact hl.hasGaussianLaw
        exact (ProbabilityTheory.iIndepFun.hasGaussianLaw hcg
          (iIndepFun_pi fun _ ↦ hg_m.aemeasurable)).map
          ({ toFun := fun f s i ↦ f i s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
            (Fin d → I → ℝ) →L[ℝ] (I → Fin d → ℝ))⟩
      measurable_eval := fun t ↦ measurable_pi_iff.mpr fun i ↦
        (hB₁.measurable_eval t).comp (measurable_pi_apply i)
      continuous_paths := fun ω ↦ continuous_pi fun i ↦ hB₁.continuous_paths (ω i)
      eval_zero := fun ω ↦ funext fun i ↦ hB₁.eval_zero (ω i)
      integral_eval := fun t i ↦ (hint_eval (hB₁.measurable_eval t) i).trans (hB₁.integral_eval t)
      cov_eval := fun s t i j ↦ by
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          exact (hint_eval ((hB₁.measurable_eval s).mul (hB₁.measurable_eval t)) i).trans
            (hB₁.cov_eval s t)
        · simp only [hij, ↓reduceIte]
          have hind := (iIndepFun_pi (μ := fun _ : Fin d ↦ P₁)
            (X := fun k ↦ if k = i then B₁ s else B₁ t)
            (fun k ↦ by split_ifs <;> exact (hB₁.measurable_eval _).aemeasurable)).indepFun hij
          simp only [↓reduceIte, Ne.symm hij] at hind
          change ∫ ω, B₁ s (ω i) * B₁ t (ω j) ∂P = 0
          rw [hind.integral_fun_mul_eq_mul_integral
            ((hB₁.measurable_eval s).comp (measurable_pi_apply i)).aestronglyMeasurable
            ((hB₁.measurable_eval t).comp (measurable_pi_apply j)).aestronglyMeasurable,
            hint_eval (hB₁.measurable_eval s) i, hB₁.integral_eval s, zero_mul] }⟩

end Papers.arxiv_1803_11039
