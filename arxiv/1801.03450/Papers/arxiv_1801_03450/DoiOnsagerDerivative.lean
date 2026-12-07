module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Probability.Density
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import Papers.arxiv_1801_03450.DoiOnsagerOperator
public import Papers.arxiv_1801_03450.GrussAndSphere

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_1801_03450

/-- Abbreviation for the Banach algebra $C([0, 2\pi], \mathbb{R})$ of continuous real-valued
functions on $[0, 2\pi]$. -/
abbrev DoiC := C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ)

/-- Canonical projection $\mathbb{R} \to [0, 2\pi]$ used to evaluate continuous representatives on
$[0, 2\pi]$. -/
@[expose]
noncomputable def proj2pi (θ : ℝ) : Set.Icc (0 : ℝ) (2 * Real.pi) :=
  projIcc (0 : ℝ) (2 * Real.pi) Real.two_pi_pos.le θ

private lemma proj2pi_of_mem {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    (proj2pi θ : ℝ) = θ :=
  congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le hθ)

private lemma two_pi_sub_proj2pi (θ : ℝ) :
    2 * Real.pi - (proj2pi θ : ℝ) = (proj2pi (2 * Real.pi - θ) : ℝ) := by
  by_cases h0 : θ ≤ 0
  · rw [proj2pi, projIcc_of_le_left Real.two_pi_pos.le h0, sub_zero,
      proj2pi, projIcc_of_right_le Real.two_pi_pos.le (by linarith)]
  · push Not at h0
    by_cases h2 : 2 * Real.pi ≤ θ
    · rw [proj2pi, projIcc_of_right_le Real.two_pi_pos.le h2, sub_self,
        proj2pi, projIcc_of_le_left Real.two_pi_pos.le (by linarith)]
    · push Not at h2
      rw [proj2pi_of_mem ⟨h0.le, h2.le⟩, proj2pi_of_mem ⟨by linarith, by linarith⟩]

private lemma doiRep_injective {u v : DoiY} (h : doiRep u = doiRep v) : u = v := by
  apply doiEmbed_injective; apply Subtype.ext
  rw [coe_doiEmbed_apply, coe_doiEmbed_apply]
  apply Lp.ext
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.two_pi_pos u.1,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.two_pi_pos v.1] with θ hu hv
  rw [hu, hv]
  exact congrFun (congrArg DFunLike.coe h) (proj2pi θ)

private lemma integrableOn_Ioo_of_continuous {h : ℝ → ℝ} (hh : Continuous h) :
    IntegrableOn h (Ioo (0 : ℝ) (2 * Real.pi)) volume :=
  ((hh.intervalIntegrable 0 (2 * Real.pi)).1).congr_set_ae Ioo_ae_eq_Ioc

private lemma intervalIntegral_tsum_two_pi {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ}
    (hf_cont : ∀ m : ℕ, Continuous (f m))
    (hf_bound : ∀ (m : ℕ) (θ : ℝ), ‖f m θ‖ ≤ c m)
    (hc_sum : Summable c) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, f m θ =
      ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f m θ := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_tsum (fun m ↦ (hf_cont m).aestronglyMeasurable) ?_
  have hbound_int : ∀ m : ℕ, ∫⁻ θ in Ioo 0 (2 * Real.pi), ‖f m θ‖ₑ ≤
      ENNReal.ofReal ((2 * Real.pi) * c m) := fun m ↦ by
    calc
      ∫⁻ θ in Ioo 0 (2 * Real.pi), ‖f m θ‖ₑ
          ≤ ∫⁻ _ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (c m) :=
            setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf_bound m θ)
      _ = ENNReal.ofReal ((2 * Real.pi) * c m) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
              ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound_int)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg Real.two_pi_pos.le ((norm_nonneg (f m 0)).trans (hf_bound m 0)))
    (hc_sum.mul_left (2 * Real.pi))]
  exact ENNReal.ofReal_ne_top

/-- The continuous linear embedding `doiRepCLM : DoiY →L[ℝ] C([0, 2π], ℝ)` mapping each
$u \in Y$ to its continuous representative on $[0, 2\pi]$. -/
noncomputable def doiRepCLM : DoiY →L[ℝ] DoiC :=
  LinearMap.mkContinuous
    { toFun := doiRep
      map_add' := fun u v ↦ by
        ext t
        have h := (TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos).map_add u.1 v.1
        exact congrFun (congrArg DFunLike.coe h) t
      map_smul' := fun c u ↦ by
        ext t
        have h := (TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos).map_smul c u.1
        exact congrFun (congrArg DFunLike.coe h) t }
    (Real.sqrt (2 * Real.pi))
    norm_doiRep_le_sqrt_two_pi_mul_norm

theorem doiRepCLM_apply (u : DoiY) : doiRepCLM u = doiRep u := by
  dsimp only [doiRepCLM]; rfl

/-- The Banach-algebra exponential $u \mapsto e^{-u}$ from $Y$ into $C([0, 2\pi], \mathbb{R})$. -/
noncomputable def doiExp (u : DoiY) : DoiC :=
  NormedSpace.exp (-doiRepCLM u)

@[simp]
theorem doiExp_apply (u : DoiY) (t : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    doiExp u t = Real.exp (-doiRep u t) := by
  dsimp only [doiExp]
  have heval := NormedSpace.map_exp
    (ContinuousMap.evalAlgHom ℝ ℝ t) (continuous_eval_const t) (-doiRepCLM u)
  change (ContinuousMap.evalAlgHom ℝ ℝ t) (NormedSpace.exp (-doiRepCLM u)) = _
  rw [heval, ContinuousMap.evalAlgHom_apply, ContinuousMap.neg_apply, doiRepCLM_apply,
    Real.exp_eq_exp_ℝ]

private lemma integral_cos_two_succ_eq_zero (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((n : ℝ) + 1) * θ) = 0 := by
  let c : ℝ := 2 * ((n : ℝ) + 1)
  have hc : c ≠ 0 := by positivity
  let f : ℝ → ℝ := fun θ ↦ Real.cos (c * θ)
  have hf_per : ∀ x : ℝ, f (x + 2 * Real.pi) = f x := fun x ↦ by
    dsimp only [f]
    rw [show c * (x + 2 * Real.pi) = c * x + ((4 * (n + 1) : ℕ) : ℝ) * Real.pi by
      dsimp [c]; push_cast; ring, Real.cos_add_nat_mul_pi,
      Even.neg_one_pow ⟨2 * (n + 1), by ring⟩, one_mul]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + Real.pi / c) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
    rw [intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) f (Real.pi / c),
      zero_add]
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi / c) f (2 * Real.pi)
    rw [zero_add, add_comm (Real.pi / c) (2 * Real.pi)] at h1
    have h1' : ∫ x in (0 : ℝ)..(Real.pi / c), f x =
        ∫ x in (2 * Real.pi)..(2 * Real.pi + Real.pi / c), f x := by
      rw [← h1]; exact intervalIntegral.integral_congr fun x _ ↦ (hf_per x).symm
    have hcont : Continuous f := by dsimp [f]; fun_prop
    calc
      ∫ x in (Real.pi / c)..(2 * Real.pi + Real.pi / c), f x
          = ((∫ x in (0 : ℝ)..(Real.pi / c), f x) +
              ∫ x in (Real.pi / c)..(2 * Real.pi + Real.pi / c), f x) -
            ∫ x in (0 : ℝ)..(Real.pi / c), f x :=
              (add_sub_cancel_left _ _).symm
      _ = (∫ x in (0 : ℝ)..(2 * Real.pi + Real.pi / c), f x) -
            ∫ x in (0 : ℝ)..(Real.pi / c), f x := by
            rw [intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      _ = ((∫ x in (0 : ℝ)..(2 * Real.pi), f x) +
              ∫ x in (2 * Real.pi)..(2 * Real.pi + Real.pi / c), f x) -
            ∫ x in (0 : ℝ)..(Real.pi / c), f x := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
            rw [← h1']; exact add_sub_cancel_right _ _
  have hneg : ∀ θ : ℝ, f (θ + Real.pi / c) = -f θ := fun θ ↦ by
    dsimp only [f]
    rw [mul_add, mul_div_cancel₀ _ hc, Real.cos_add_pi]
  simp_rw [hneg, intervalIntegral.integral_neg] at hshift
  linarith

theorem contDiff_doiExp : ContDiff ℝ ⊤ doiExp := by
  have hexp_all : ContDiff ℝ ⊤ (NormedSpace.exp : DoiC → DoiC) :=
    contDiff_iff_contDiffAt.mpr fun f ↦ (NormedSpace.exp_analytic f).contDiffAt
  exact hexp_all.comp (-doiRepCLM).contDiff

theorem hasFDerivAt_doiExp (u : DoiY) :
    HasFDerivAt doiExp
      (-(doiExp u • (1 : DoiC →L[ℝ] DoiC)).comp doiRepCLM) u := by
  have hexp : HasFDerivAt (NormedSpace.exp : DoiC → DoiC)
      (doiExp u • (1 : DoiC →L[ℝ] DoiC)) (-doiRepCLM u) :=
    hasFDerivAt_exp
  have hneg : HasFDerivAt (fun w : DoiY ↦ -doiRepCLM w) (-doiRepCLM) u :=
    (-doiRepCLM).hasFDerivAt
  have hcomp := hexp.comp u hneg
  refine hcomp.congr_fderiv ?_
  ext v t
  simp [ContinuousLinearMap.comp_apply]

/-- The bounded linear integration functional $f \mapsto \int_0^{2\pi} f(\theta)\,d\theta$ on
$C([0, 2\pi], \mathbb{R})$. -/
noncomputable def doiIntCLM : DoiC →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f (proj2pi θ)
      map_add' := fun f g ↦ by
        simp only [ContinuousMap.add_apply]
        exact intervalIntegral.integral_add
          ((f.continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).intervalIntegrable
            0 (2 * Real.pi))
          ((g.continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).intervalIntegrable
            0 (2 * Real.pi))
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c _ }
    (2 * Real.pi)
    fun f ↦ by
      rw [Real.norm_eq_abs]
      have hnorm_int : IntervalIntegrable (fun θ : ℝ ↦ ‖f (proj2pi θ)‖) volume 0 (2 * Real.pi) :=
        (f.continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).norm.intervalIntegrable
          0 (2 * Real.pi)
      calc
        |∫ θ in (0 : ℝ)..(2 * Real.pi), f (proj2pi θ)|
            ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (proj2pi θ)‖ :=
              (Real.norm_eq_abs _).symm.trans_le
                (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
        _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), ‖f‖ :=
              intervalIntegral.integral_mono_on Real.two_pi_pos.le hnorm_int
                intervalIntegrable_const fun θ _ ↦ f.norm_coe_le_norm (proj2pi θ)
        _ = (2 * Real.pi) * ‖f‖ := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem doiIntCLM_apply (f : DoiC) :
    doiIntCLM f = ∫ θ in (0 : ℝ)..(2 * Real.pi), f (proj2pi θ) := by
  dsimp only [doiIntCLM]; rfl

theorem doiIntCLM_doiExp_eq_doiDenom (u : DoiY) :
    doiIntCLM (doiExp u) = doiDenom (doiEmbed u : L2TwoPi) := by
  rw [doiIntCLM_apply, doiDenom_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coe_doiEmbed_ae_doiRep u] with θ hθ
  rw [doiExp_apply, hθ]
  rfl

theorem doiIntCLM_doiExp_pos (u : DoiY) : 0 < doiIntCLM (doiExp u) := by
  rw [doiIntCLM_doiExp_eq_doiDenom]
  exact doiDenom_pos (integrable_exp_neg_of_doiY u)

/-- Symmetrized convolution evaluation
$$(\mathcal{C}_K f)(\theta) := \frac{1}{2}\int_0^{2\pi}
  \bigl(\hat{K}(\theta - \theta') + \hat{K}(\theta + \theta')\bigr) f(\theta')\,d\theta',$$
which automatically produces a $\pi$-periodic, even, zero-mean Lipschitz function for every
$f \in C([0, 2\pi], \mathbb{R})$ and agrees with
$\int_0^{2\pi} \hat{K}(\theta - \theta') f(\theta')\,d\theta'$ whenever $f$ is even around $\pi$. -/
noncomputable def doiConvRaw (K : DoiKernel) (f : DoiC) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
    (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ')

private lemma intervalIntegrable_symmKernel_mul (K : DoiKernel) (f : DoiC) (θ : ℝ) :
    IntervalIntegrable (fun θ' : ℝ ↦ (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ'))
      volume 0 (2 * Real.pi) :=
  (((K.continuous_eval.comp (continuous_const.sub continuous_id)).add
    (K.continuous_eval.comp (continuous_const.add continuous_id))).mul
      (f.continuous.comp
        (continuous_projIcc (h := Real.two_pi_pos.le)))).intervalIntegrable 0 (2 * Real.pi)

private lemma abs_doiConvRaw_le (K : DoiKernel) (f : DoiC) (θ : ℝ) :
    |doiConvRaw K f θ| ≤ (2 * Real.pi * K.supNorm) * ‖f‖ := by
  dsimp only [doiConvRaw]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hK_nn : 0 ≤ 2 * K.supNorm := by have := K.supNorm_pos; positivity
  have hint_le :
      |∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ')| ≤
        (2 * Real.pi) * ((2 * K.supNorm) * ‖f‖) := by
    calc
      |∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ')|
          ≤ ∫ θ' in (0 : ℝ)..(2 * Real.pi),
              ‖(K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ')‖ :=
            (Real.norm_eq_abs _).symm.trans_le
              (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * K.supNorm) * ‖f‖ := by
            refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
              (intervalIntegrable_symmKernel_mul K f θ).norm intervalIntegrable_const fun θ' _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul ?_ (f.norm_coe_le_norm (proj2pi θ')) (abs_nonneg _) hK_nn
            exact (abs_add_le _ _).trans
              (by linarith [K.abs_eval_le_supNorm (θ - θ'), K.abs_eval_le_supNorm (θ + θ')])
      _ = (2 * Real.pi) * ((2 * K.supNorm) * ‖f‖) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith

private lemma lipschitzWith_doiConvRaw (K : DoiKernel) (f : DoiC) :
    LipschitzWith (Real.toNNReal (2 * Real.pi * K.derivBound * ‖f‖)) (doiConvRaw K f) := by
  have hC_nonneg : 0 ≤ 2 * Real.pi * K.derivBound * ‖f‖ := by
    have := K.derivBound_nonneg; positivity
  rw [lipschitzWith_iff_dist_le_mul]; intro θ₁ θ₂
  rw [Real.coe_toNNReal _ hC_nonneg, Real.dist_eq, Real.dist_eq]
  dsimp only [doiConvRaw]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    ← intervalIntegral.integral_sub (intervalIntegrable_symmKernel_mul K f θ₁)
      (intervalIntegrable_symmKernel_mul K f θ₂)]
  have hL_nn : 0 ≤ 2 * K.derivBound * |θ₁ - θ₂| :=
    mul_nonneg (by have := K.derivBound_nonneg; positivity) (abs_nonneg _)
  have hint_le :
      |∫ θ' in (0 : ℝ)..(2 * Real.pi),
          ((K.eval (θ₁ - θ') + K.eval (θ₁ + θ')) * f (proj2pi θ') -
            (K.eval (θ₂ - θ') + K.eval (θ₂ + θ')) * f (proj2pi θ'))| ≤
        (2 * Real.pi) * ((2 * K.derivBound * |θ₁ - θ₂|) * ‖f‖) := by
    calc
      |∫ θ' in (0 : ℝ)..(2 * Real.pi),
          ((K.eval (θ₁ - θ') + K.eval (θ₁ + θ')) * f (proj2pi θ') -
            (K.eval (θ₂ - θ') + K.eval (θ₂ + θ')) * f (proj2pi θ'))|
          ≤ ∫ θ' in (0 : ℝ)..(2 * Real.pi),
              ‖(K.eval (θ₁ - θ') + K.eval (θ₁ + θ')) * f (proj2pi θ') -
                (K.eval (θ₂ - θ') + K.eval (θ₂ + θ')) * f (proj2pi θ')‖ :=
            (Real.norm_eq_abs _).symm.trans_le
              (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * K.derivBound * |θ₁ - θ₂|) * ‖f‖ := by
            refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
              ((intervalIntegrable_symmKernel_mul K f θ₁).sub
                (intervalIntegrable_symmKernel_mul K f θ₂)).norm
              intervalIntegrable_const fun θ' _ ↦ ?_
            rw [← sub_mul, Real.norm_eq_abs, abs_mul]
            refine mul_le_mul ?_ (f.norm_coe_le_norm (proj2pi θ')) (abs_nonneg _) hL_nn
            have h1 : |K.eval (θ₁ - θ') - K.eval (θ₂ - θ')| ≤ K.derivBound * |θ₁ - θ₂| := by
              have hlip := K.lipschitz_eval.dist_le_mul (θ₁ - θ') (θ₂ - θ')
              rw [Real.coe_toNNReal K.derivBound K.derivBound_nonneg, Real.dist_eq, Real.dist_eq,
                show θ₁ - θ' - (θ₂ - θ') = θ₁ - θ₂ by ring] at hlip
              exact hlip
            have h2 : |K.eval (θ₁ + θ') - K.eval (θ₂ + θ')| ≤ K.derivBound * |θ₁ - θ₂| := by
              have hlip := K.lipschitz_eval.dist_le_mul (θ₁ + θ') (θ₂ + θ')
              rw [Real.coe_toNNReal K.derivBound K.derivBound_nonneg, Real.dist_eq, Real.dist_eq,
                show θ₁ + θ' - (θ₂ + θ') = θ₁ - θ₂ by ring] at hlip
              exact hlip
            calc
              |(K.eval (θ₁ - θ') + K.eval (θ₁ + θ')) -
                  (K.eval (θ₂ - θ') + K.eval (θ₂ + θ'))|
                  = |(K.eval (θ₁ - θ') - K.eval (θ₂ - θ')) +
                      (K.eval (θ₁ + θ') - K.eval (θ₂ + θ'))| := by ring_nf
              _ ≤ |K.eval (θ₁ - θ') - K.eval (θ₂ - θ')| +
                    |K.eval (θ₁ + θ') - K.eval (θ₂ + θ')| := abs_add_le _ _
              _ ≤ 2 * K.derivBound * |θ₁ - θ₂| := by linarith
      _ = (2 * Real.pi) * ((2 * K.derivBound * |θ₁ - θ₂|) * ‖f‖) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith

private lemma doiConvRaw_add_pi (K : DoiKernel) (f : DoiC) (θ : ℝ) :
    doiConvRaw K f (θ + Real.pi) = doiConvRaw K f θ := by
  dsimp only [doiConvRaw]; congr 1
  exact intervalIntegral.integral_congr fun θ' _ ↦ by
    rw [show θ + Real.pi - θ' = (θ - θ') + Real.pi by ring,
      show θ + Real.pi + θ' = (θ + θ') + Real.pi by ring,
      K.eval_add_pi, K.eval_add_pi]

private lemma doiConvRaw_two_pi_sub (K : DoiKernel) (f : DoiC) (θ : ℝ) :
    doiConvRaw K f (2 * Real.pi - θ) = doiConvRaw K f θ := by
  dsimp only [doiConvRaw]; congr 1
  exact intervalIntegral.integral_congr fun θ' _ ↦ by
    have h1 : K.eval (2 * Real.pi - θ - θ') = K.eval (θ + θ') := by
      rw [show 2 * Real.pi - θ - θ' = (-(θ + θ')) + Real.pi + Real.pi by ring,
        K.eval_add_pi, K.eval_add_pi, K.eval_neg]
    have h2 : K.eval (2 * Real.pi - θ + θ') = K.eval (θ - θ') := by
      rw [show 2 * Real.pi - θ + θ' = (-(θ - θ')) + Real.pi + Real.pi by ring,
        K.eval_add_pi, K.eval_add_pi, K.eval_neg]
    rw [h1, h2, add_comm]

private lemma integral_doiConvRaw_eq_zero (K : DoiKernel) (f : DoiC) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), doiConvRaw K f θ = 0 := by
  dsimp only [doiConvRaw]
  rw [intervalIntegral.integral_const_mul, mul_eq_zero]; right
  let μ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))
  have hint_prod : Integrable
      (Function.uncurry fun θ θ' : ℝ ↦
        (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ')) (μ.prod μ) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦
        (K.eval (p.1 - p.2) + K.eval (p.1 + p.2)) * f (proj2pi p.2) :=
      (((K.continuous_eval.comp (continuous_fst.sub continuous_snd)).add
        (K.continuous_eval.comp (continuous_fst.add continuous_snd))).mul
          (f.continuous.comp ((continuous_projIcc (h := Real.two_pi_pos.le)).comp continuous_snd)))
    have hcomp_prod : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact (μ := volume.prod volume) hcomp_prod).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  change ∫ θ, ∫ θ', (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ') ∂μ ∂μ = 0
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hinner_zero : ∀ θ' : ℝ,
      ∫ θ, (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ') ∂μ = 0 := fun θ' ↦ by
    rw [MeasureTheory.integral_mul_const, mul_eq_zero]; left
    dsimp only [μ]
    have hsub_eq : ∀ θ : ℝ, K.eval (θ - θ') = K.eval (θ + (-θ')) := fun θ ↦ by
      rw [sub_eq_add_neg]
    have hshift : ∀ a : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), K.eval (θ + a) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), K.eval x := fun a ↦ by
      rw [intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) K.eval a, zero_add]
      have h1 :=
        intervalIntegral.integral_comp_add_right (a := 0) (b := a) K.eval (2 * Real.pi)
      rw [zero_add, add_comm a (2 * Real.pi)] at h1
      have h1' : ∫ x in (0 : ℝ)..a, K.eval x =
          ∫ x in (2 * Real.pi)..(2 * Real.pi + a), K.eval x := by
        rw [← h1]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hp : K.eval (x + 2 * Real.pi) = K.eval x := by
          rw [show x + 2 * Real.pi = x + Real.pi + Real.pi by ring,
            K.eval_add_pi, K.eval_add_pi]
        exact hp.symm
      calc
        ∫ x in a..(2 * Real.pi + a), K.eval x
            = ((∫ x in (0 : ℝ)..a, K.eval x) + ∫ x in a..(2 * Real.pi + a), K.eval x) -
                ∫ x in (0 : ℝ)..a, K.eval x :=
              (add_sub_cancel_left (∫ x in (0 : ℝ)..a, K.eval x)
                (∫ x in a..(2 * Real.pi + a), K.eval x)).symm
        _ = (∫ x in (0 : ℝ)..(2 * Real.pi + a), K.eval x) - ∫ x in (0 : ℝ)..a, K.eval x := by
              rw [sub_left_inj]
              exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                (K.continuous_eval.intervalIntegrable 0 a)
                (K.continuous_eval.intervalIntegrable a (2 * Real.pi + a))
        _ = ((∫ x in (0 : ℝ)..(2 * Real.pi), K.eval x) +
                ∫ x in (2 * Real.pi)..(2 * Real.pi + a), K.eval x) -
              ∫ x in (0 : ℝ)..a, K.eval x := by
              rw [sub_left_inj]
              exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                (K.continuous_eval.intervalIntegrable 0 (2 * Real.pi))
                (K.continuous_eval.intervalIntegrable (2 * Real.pi) (2 * Real.pi + a))).symm
        _ = ∫ x in (0 : ℝ)..(2 * Real.pi), K.eval x := by
              rw [← h1']; exact add_sub_cancel_right _ _
    have h0 : ∫ x in (0 : ℝ)..(2 * Real.pi), K.eval x = 0 := by
      have h_eq : (fun t : ℝ ↦ K.eval t) =
          fun t : ℝ ↦ ∑' n : ℕ, K.coeff n * Real.cos (2 * ((n : ℝ) + 1) * t) := by
        funext t; exact K.eval_eq t
      rw [h_eq, intervalIntegral_tsum_two_pi (fun n ↦ by fun_prop)
        (fun n t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_neg (K.coeff_neg n)]
          exact mul_le_of_le_one_right (neg_nonneg.mpr (K.coeff_neg n).le)
            (Real.abs_cos_le_one _))
        K.summable_coeff.neg]
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_two_succ_eq_zero, mul_zero]
      exact tsum_zero
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_add (f := fun x ↦ K.eval (x - θ')) (g := fun x ↦ K.eval (x + θ'))
        ((K.continuous_eval.comp (continuous_id.sub continuous_const)).intervalIntegrable
          0 (2 * Real.pi))
        ((K.continuous_eval.comp (continuous_id.add continuous_const)).intervalIntegrable
          0 (2 * Real.pi))]
    simp_rw [hsub_eq]
    rw [hshift (-θ'), hshift θ', h0, add_zero]
  have houter :
      (fun θ' : ℝ ↦ ∫ θ, (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ') ∂μ) =
      fun _ : ℝ ↦ 0 := funext hinner_zero
  rw [houter]; exact integral_zero _ _

/-- Existence and regularity of the unique element of $Y$ representing `doiConvRaw K f`. -/
theorem exists_doiConvY (K : DoiKernel) (f : DoiC) :
    ∃ v : DoiY,
      (∀ t : Set.Icc (0 : ℝ) (2 * Real.pi), doiRep v t = doiConvRaw K f t.1) ∧
      (TauCeti.W1p.value v.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
        doiConvRaw K f ∧
      ‖TauCeti.W1p.gradient v.1‖ ≤
        (2 * Real.pi * K.derivBound * ‖f‖) * Real.sqrt (2 * Real.pi) :=
  exists_doiY_of_lipschitz (by have := K.derivBound_nonneg; positivity)
    (lipschitzWith_doiConvRaw K f)
    (doiConvRaw_add_pi K f)
    (doiConvRaw_two_pi_sub K f)
    (integral_doiConvRaw_eq_zero K f)

/-- The bounded linear kernel-convolution operator `doiConvY K : C([0, 2π], ℝ) →L[ℝ] DoiY`
sending $f$ to the unique element of $Y$ with continuous representative `doiConvRaw K f`. -/
noncomputable def doiConvY (K : DoiKernel) : DoiC →L[ℝ] DoiY :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (exists_doiConvY K f).choose
      map_add' := fun f g ↦ by
        refine doiRep_injective (ContinuousMap.ext fun t ↦ ?_)
        have hadd := doiRepCLM.map_add (exists_doiConvY K f).choose (exists_doiConvY K g).choose
        have hadd_t := congrFun (congrArg DFunLike.coe hadd) t
        rw [doiRepCLM_apply, doiRepCLM_apply, doiRepCLM_apply, ContinuousMap.add_apply] at hadd_t
        rw [hadd_t, (exists_doiConvY K (f + g)).choose_spec.1 t,
          (exists_doiConvY K f).choose_spec.1 t, (exists_doiConvY K g).choose_spec.1 t]
        dsimp only [doiConvRaw]
        simp only [ContinuousMap.add_apply, mul_add]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_symmKernel_mul K f t.1)
          (intervalIntegrable_symmKernel_mul K g t.1), mul_add]
      map_smul' := fun c f ↦ by
        refine doiRep_injective (ContinuousMap.ext fun t ↦ ?_)
        have hsmul := doiRepCLM.map_smul c (exists_doiConvY K f).choose
        have hsmul_t := congrFun (congrArg DFunLike.coe hsmul) t
        rw [doiRepCLM_apply, doiRepCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] at hsmul_t
        rw [RingHom.id_apply, hsmul_t, (exists_doiConvY K (c • f)).choose_spec.1 t,
          (exists_doiConvY K f).choose_spec.1 t]
        dsimp only [doiConvRaw]
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        have hmul : (fun θ' : ℝ ↦ (K.eval (t.1 - θ') + K.eval (t.1 + θ')) * (c * f (proj2pi θ'))) =
            fun θ' : ℝ ↦ c * ((K.eval (t.1 - θ') + K.eval (t.1 + θ')) * f (proj2pi θ')) := by
          ext θ'; ring
        rw [hmul, intervalIntegral.integral_const_mul]
        ring }
    ((2 * Real.pi) * (K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi))
    fun f ↦ by
      have hval := norm_value_le_of_ae_bound
        (by have := K.supNorm_pos; positivity : 0 ≤ (2 * Real.pi * K.supNorm) * ‖f‖)
        ((lipschitzWith_doiConvRaw K f).continuous.aestronglyMeasurable)
        (exists_doiConvY K f).choose_spec.2.1
        (abs_doiConvRaw_le K f)
      have hgrad := (exists_doiConvY K f).choose_spec.2.2
      exact (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans
        ((add_le_add hval hgrad).trans_eq (by ring))

theorem doiRep_doiConvY (K : DoiKernel) (f : DoiC) (t : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    doiRep (doiConvY K f) t = doiConvRaw K f t.1 :=
  (exists_doiConvY K f).choose_spec.1 t

/-- When $f \in C([0, 2\pi], \mathbb{R})$ is symmetric under $\theta' \mapsto 2\pi - \theta'$,
`doiConvY K f` evaluates to the un-symmetrized convolution
$\int_0^{2\pi} \hat{K}(\theta - \theta') f(\theta')\,d\theta'$. -/
theorem doiRep_doiConvY_of_even (K : DoiKernel) {f : DoiC}
    (heven : ∀ θ' : ℝ, f (proj2pi (2 * Real.pi - θ')) = f (proj2pi θ'))
    (t : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    doiRep (doiConvY K f) t =
      ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (t.1 - θ') * f (proj2pi θ') := by
  rw [doiRep_doiConvY]; dsimp only [doiConvRaw]
  have h1 : IntervalIntegrable (fun θ' : ℝ ↦ K.eval (t.1 - θ') * f (proj2pi θ'))
      volume 0 (2 * Real.pi) :=
    ((K.continuous_eval.comp (continuous_const.sub continuous_id)).mul
      (f.continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le)))).intervalIntegrable
      0 (2 * Real.pi)
  have h2 : IntervalIntegrable (fun θ' : ℝ ↦ K.eval (t.1 + θ') * f (proj2pi θ'))
      volume 0 (2 * Real.pi) :=
    ((K.continuous_eval.comp (continuous_const.add continuous_id)).mul
      (f.continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le)))).intervalIntegrable
      0 (2 * Real.pi)
  have hsplit : (fun θ' : ℝ ↦ (K.eval (t.1 - θ') + K.eval (t.1 + θ')) * f (proj2pi θ')) =
      fun θ' : ℝ ↦ K.eval (t.1 - θ') * f (proj2pi θ') + K.eval (t.1 + θ') * f (proj2pi θ') := by
    ext θ'; ring
  rw [hsplit, intervalIntegral.integral_add h1 h2]
  have hswap : ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (t.1 + θ') * f (proj2pi θ') =
      ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (t.1 - θ') * f (proj2pi θ') := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
      (fun θ' : ℝ ↦ K.eval (t.1 + θ') * f (proj2pi θ')) (2 * Real.pi)
    rw [sub_zero, sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ' _ ↦ ?_
    rw [heven θ', show t.1 + (2 * Real.pi - θ') = (t.1 - θ') + Real.pi + Real.pi by ring,
      K.eval_add_pi, K.eval_add_pi]
  rw [hswap]; ring

private lemma doiRep_even_on_Icc (u : DoiY) (θ' : ℝ) :
    doiRep u (proj2pi (2 * Real.pi - θ')) = doiRep u (proj2pi θ') := by
  have hproj_cont : Continuous proj2pi := continuous_projIcc (h := Real.two_pi_pos.le)
  let diff : ℝ → ℝ := fun x ↦ doiRep u (proj2pi (2 * Real.pi - x)) - doiRep u (proj2pi x)
  have hdiff_cont : Continuous diff :=
    ((doiRep u).continuous.comp (hproj_cont.comp (continuous_const.sub continuous_id))).sub
      ((doiRep u).continuous.comp hproj_cont)
  have hint0 : ∫ x in (0 : ℝ)..(2 * Real.pi), diff x ^ 2 = 0 := by
    have h_ae_val : (fun x : ℝ ↦ doiRep u (proj2pi x)) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
        (doiEmbed u : L2TwoPi) := by
      filter_upwards [coe_doiEmbed_ae_doiRep u] with x hx
      exact hx.symm
    have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi),
        (doiRep u (proj2pi (2 * Real.pi - x)) -
          (doiEmbed u : L2TwoPi) (2 * Real.pi - x)) ^ 2 = 0 := by
      have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
        (fun x : ℝ ↦ (doiRep u (proj2pi x) - (doiEmbed u : L2TwoPi) x) ^ 2) (2 * Real.pi)
      rw [sub_zero, sub_self] at hcomp
      have h0_rhs : ∫ x in (0 : ℝ)..(2 * Real.pi),
          (doiRep u (proj2pi x) - (doiEmbed u : L2TwoPi) x) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h_ae_val] with x hx
        simp [hx]
      exact hcomp.trans h0_rhs
    have h2 : ∫ x in (0 : ℝ)..(2 * Real.pi), diff x ^ 2 =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (doiRep u (proj2pi (2 * Real.pi - x)) -
            (doiEmbed u : L2TwoPi) (2 * Real.pi - x)) ^ 2 := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [h_ae_val, DoiX.ae_two_pi_sub (doiEmbed u)] with x hx1 hx2
      dsimp only [diff]
      rw [hx1, hx2]
    rw [h2, h1]
  have hae_sq0_union :
      (fun x : ℝ ↦ diff x ^ 2) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi) ∪ Ioc (2 * Real.pi) 0)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((hdiff_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))).mp hint0
  have hae_sq0 : (fun x : ℝ ↦ diff x ^ 2) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 := by
    rwa [Set.Ioc_eq_empty_of_le Real.two_pi_pos.le, Set.union_empty] at hae_sq0_union
  have hae_Ioo : (fun x : ℝ ↦ diff x ^ 2) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] 0 :=
    hae_sq0.filter_mono
      (le_of_eq (congrArg MeasureTheory.ae (Measure.restrict_congr_set Ioo_ae_eq_Ioc)))
  have h_eqOn_Ioo : Set.EqOn (fun x : ℝ ↦ diff x ^ 2) (fun _ : ℝ ↦ (0 : ℝ))
      (Ioo 0 (2 * Real.pi)) := by
    intro x hx
    by_contra hne
    have hopen : IsOpen (Ioo (0 : ℝ) (2 * Real.pi) ∩ {y : ℝ | diff y ^ 2 ≠ 0}) :=
      isOpen_Ioo.inter ((hdiff_cont.pow 2).isOpen_preimage _ isOpen_ne)
    have hpos : 0 < volume (Ioo (0 : ℝ) (2 * Real.pi) ∩ {y : ℝ | diff y ^ 2 ≠ 0}) :=
      hopen.measure_pos volume ⟨x, hx, hne⟩
    have hzero : volume (Ioo (0 : ℝ) (2 * Real.pi) ∩ {y : ℝ | diff y ^ 2 ≠ 0}) = 0 := by
      have hae := (ae_restrict_iff' measurableSet_Ioo).mp hae_Ioo
      rw [ae_iff] at hae
      have h0le : (0 : ENNReal) ≤ volume (Ioo (0 : ℝ) (2 * Real.pi) ∩ {y : ℝ | diff y ^ 2 ≠ 0}) :=
        bot_le
      refine le_antisymm ?_ h0le
      calc
        volume (Ioo (0 : ℝ) (2 * Real.pi) ∩ {y : ℝ | diff y ^ 2 ≠ 0})
            ≤ volume {y : ℝ | ¬(y ∈ Ioo (0 : ℝ) (2 * Real.pi) → diff y ^ 2 = 0)} :=
              measure_mono fun y ⟨hy1, hy2⟩ himp ↦ hy2 (himp hy1)
        _ = 0 := hae
    exact hpos.ne' hzero
  have h_eqOn_Icc : Set.EqOn (fun x : ℝ ↦ diff x ^ 2) (fun _ : ℝ ↦ (0 : ℝ))
      (Icc 0 (2 * Real.pi)) := by
    rw [← closure_Ioo Real.two_pi_pos.ne]
    exact h_eqOn_Ioo.closure (hdiff_cont.pow 2) continuous_const
  have hmem : (proj2pi θ' : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := (proj2pi θ').2
  have hsq0 : diff (proj2pi θ' : ℝ) ^ 2 = 0 := h_eqOn_Icc hmem
  have hdiff0 : diff (proj2pi θ' : ℝ) = 0 := sq_eq_zero_iff.mp hsq0
  have hproj_id : proj2pi (proj2pi θ' : ℝ) = proj2pi θ' := Subtype.ext (proj2pi_of_mem hmem)
  have hproj_ref : proj2pi (2 * Real.pi - (proj2pi θ' : ℝ)) = proj2pi (2 * Real.pi - θ') := by
    apply Subtype.ext
    rw [two_pi_sub_proj2pi, proj2pi_of_mem (proj2pi (2 * Real.pi - θ')).2]
  dsimp only [diff] at hdiff0
  rw [hproj_id, hproj_ref] at hdiff0
  exact sub_eq_zero.mp hdiff0

/-- Factorization of `doiGammaY K u` through the Banach algebra $C([0, 2\pi], \mathbb{R})$:
$$\Gamma[u] = \left(\int_0^{2\pi} e^{-u(\theta)}\,d\theta\right)^{-1}
  \mathcal{C}_K\bigl(e^{-u}\bigr).$$ -/
theorem doiGammaY_eq_inv_smul_doiConvY (K : DoiKernel) (u : DoiY) :
    doiGammaY K u = (doiIntCLM (doiExp u))⁻¹ • doiConvY K (doiExp u) := by
  refine doiRep_injective (ContinuousMap.ext fun t ↦ ?_)
  have hsmul := doiRepCLM.map_smul (doiIntCLM (doiExp u))⁻¹ (doiConvY K (doiExp u))
  have hsmul_t := congrFun (congrArg DFunLike.coe hsmul) t
  rw [doiRepCLM_apply, doiRepCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] at hsmul_t
  rw [hsmul_t, doiRep_doiGammaY,
    doiRep_doiConvY_of_even K fun θ' ↦ by
      rw [doiExp_apply, doiExp_apply, doiRep_even_on_Icc],
    doiIntCLM_doiExp_eq_doiDenom]
  rw [doiRawEval_apply]; congr 1
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coe_doiEmbed_ae_doiRep u] with θ' hθ'
  rw [doiExp_apply, hθ']
  rfl

/-- `doiGammaY K : DoiY → DoiY` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_doiGammaY (K : DoiKernel) : ContDiff ℝ ⊤ (doiGammaY K) := by
  have h_eq : doiGammaY K = fun u ↦ (doiIntCLM (doiExp u))⁻¹ • doiConvY K (doiExp u) :=
    funext (doiGammaY_eq_inv_smul_doiConvY K)
  rw [h_eq]
  have hden_cinf : ContDiff ℝ ⊤ (fun u : DoiY ↦ doiIntCLM (doiExp u)) :=
    doiIntCLM.contDiff.comp contDiff_doiExp
  have hinv_cinf : ContDiff ℝ ⊤ (fun u : DoiY ↦ (doiIntCLM (doiExp u))⁻¹) :=
    hden_cinf.inv fun u ↦ (doiIntCLM_doiExp_pos u).ne'
  have hnum_cinf : ContDiff ℝ ⊤ (fun u : DoiY ↦ doiConvY K (doiExp u)) :=
    (doiConvY K).contDiff.comp contDiff_doiExp
  exact hinv_cinf.smul hnum_cinf

private lemma hasFDerivAt_inv_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : E → ℝ} {N : E → F}
    {dZ : E →L[ℝ] ℝ} {dN : E →L[ℝ] F} {u : E}
    (hZ : HasFDerivAt Z dZ u) (hN : HasFDerivAt N dN u) (hZu : Z u ≠ 0) :
    HasFDerivAt (fun w : E ↦ (Z w)⁻¹ • N w)
      ((Z u)⁻¹ • (dN - dZ.smulRight ((Z u)⁻¹ • N u))) u := by
  have hdInv : HasFDerivAt (fun w : E ↦ (Z w)⁻¹) (-((Z u) ^ 2)⁻¹ • dZ) u :=
    (hasDerivAt_inv hZu).comp_hasFDerivAt u hZ
  refine (hdInv.smul hN).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sub_apply]
  rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, add_comm]
  simp only [smul_eq_mul]
  have hsc : -((Z u) ^ 2)⁻¹ * dZ v = -((Z u)⁻¹ * (dZ v * (Z u)⁻¹)) := by field_simp [hZu]
  rw [hsc, neg_smul, add_comm, mul_assoc]

/-- The Fréchet derivative $D\Gamma[u] : Y \to_L[\mathbb{R}] Y$ of the Doi–Onsager operator at $u$:
$$D\Gamma[u](v) = \left(\int_0^{2\pi} e^{-u}\right)^{-1}
  \left(\left(\int_0^{2\pi} v\,e^{-u}\right) \Gamma[u]
    - \mathcal{C}_K\bigl(e^{-u} v\bigr)\right).$$ -/
@[expose]
noncomputable def doiGammaFDeriv (K : DoiKernel) (u : DoiY) : DoiY →L[ℝ] DoiY :=
  (doiIntCLM (doiExp u))⁻¹ •
    ((doiIntCLM.comp ((ContinuousLinearMap.mul ℝ DoiC) (doiExp u) ∘L doiRepCLM)).smulRight
        (doiGammaY K u) -
      (doiConvY K).comp ((ContinuousLinearMap.mul ℝ DoiC) (doiExp u) ∘L doiRepCLM))

theorem doiGammaFDeriv_apply (K : DoiKernel) (u v : DoiY) :
    doiGammaFDeriv K u v =
      (doiIntCLM (doiExp u))⁻¹ •
        ((doiIntCLM (doiExp u * doiRepCLM v)) • doiGammaY K u -
          doiConvY K (doiExp u * doiRepCLM v)) := rfl

/-- `doiGammaY K` has Fréchet derivative `doiGammaFDeriv K u` at every $u \in Y$. -/
theorem hasFDerivAt_doiGammaY (K : DoiKernel) (u : DoiY) :
    HasFDerivAt (doiGammaY K) (doiGammaFDeriv K u) u := by
  let Z : DoiY → ℝ := fun w ↦ doiIntCLM (doiExp w)
  let N : DoiY → DoiY := fun w ↦ doiConvY K (doiExp w)
  let dExp : DoiY →L[ℝ] DoiC := -(doiExp u • (1 : DoiC →L[ℝ] DoiC)).comp doiRepCLM
  have hdExp_apply : ∀ v : DoiY, dExp v = -(doiExp u * doiRepCLM v) := fun v ↦ by
    ext t; simp [dExp]
  have hdZ : HasFDerivAt Z (doiIntCLM.comp dExp) u :=
    doiIntCLM.hasFDerivAt.comp u (hasFDerivAt_doiExp u)
  have hdN : HasFDerivAt N ((doiConvY K).comp dExp) u :=
    (doiConvY K).hasFDerivAt.comp u (hasFDerivAt_doiExp u)
  have h_eq : doiGammaY K = fun w ↦ (Z w)⁻¹ • N w :=
    funext (doiGammaY_eq_inv_smul_doiConvY K)
  rw [h_eq]
  refine (hasFDerivAt_inv_smul hdZ hdN (doiIntCLM_doiExp_pos u).ne').congr_fderiv ?_
  ext v
  have hGamma_eq : (Z u)⁻¹ • N u = doiGammaY K u := (doiGammaY_eq_inv_smul_doiConvY K u).symm
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, doiGammaFDeriv_apply, hdExp_apply,
    map_neg, neg_smul, sub_neg_eq_add]
  rw [hGamma_eq, sub_eq_add_neg, add_comm]

theorem fderiv_doiGammaY (K : DoiKernel) (u : DoiY) :
    fderiv ℝ (doiGammaY K) u = doiGammaFDeriv K u :=
  (hasFDerivAt_doiGammaY K u).fderiv

/-- Pointwise evaluation formula (Eq. (4.9), `main.tex:510–514`) for
$D\Gamma[u](v)$ on $[0, 2\pi]$:
$$D\Gamma[u](v)(\theta) = \left(\int_0^{2\pi} v(\theta')\,d\mu_u(\theta')\right)
    \left(\int_0^{2\pi} \hat{K}(\theta - \theta')\,d\mu_u(\theta')\right)
    - \int_0^{2\pi} \hat{K}(\theta - \theta') v(\theta')\,d\mu_u(\theta'),$$
where $d\mu_u(\theta') = Z_u^{-1} e^{-u(\theta')}\,d\theta'$. -/
theorem doiRep_doiGammaFDeriv_eq (K : DoiKernel) (u v : DoiY)
    (t : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    doiRep (doiGammaFDeriv K u v) t =
      ((doiIntCLM (doiExp u))⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        doiRep v (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ'))) *
      ((doiIntCLM (doiExp u))⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        K.eval (t.1 - θ') * Real.exp (-doiRep u (proj2pi θ'))) -
      (doiIntCLM (doiExp u))⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        K.eval (t.1 - θ') * (doiRep v (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ'))) := by
  have heven_prod : ∀ θ' : ℝ,
      (doiExp u * doiRepCLM v) (proj2pi (2 * Real.pi - θ')) =
        (doiExp u * doiRepCLM v) (proj2pi θ') := fun θ' ↦ by
    simp only [ContinuousMap.mul_apply, doiExp_apply, doiRepCLM_apply, doiRep_even_on_Icc]
  have hrep_smul : ∀ (c : ℝ) (w : DoiY), doiRep (c • w) t = c * doiRep w t := fun c w ↦
    congrFun (congrArg DFunLike.coe (doiRepCLM.map_smul c w)) t
  have hrep_sub : ∀ (w₁ w₂ : DoiY), doiRep (w₁ - w₂) t = doiRep w₁ t - doiRep w₂ t :=
    fun w₁ w₂ ↦ congrFun (congrArg DFunLike.coe (doiRepCLM.map_sub w₁ w₂)) t
  rw [doiGammaFDeriv_apply, hrep_smul, hrep_sub, hrep_smul,
    doiRep_doiConvY_of_even K heven_prod t,
    doiGammaY_eq_inv_smul_doiConvY, hrep_smul,
    doiRep_doiConvY_of_even K (fun θ' ↦ by simp [doiRep_even_on_Icc]) t]
  have hint1 : doiIntCLM (doiExp u * doiRepCLM v) =
      ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        doiRep v (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ')) := by
    rw [doiIntCLM_apply]
    refine intervalIntegral.integral_congr fun θ' _ ↦ ?_
    rw [ContinuousMap.mul_apply, doiExp_apply, doiRepCLM_apply, mul_comm]
  have hint2 : ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (t.1 - θ') * doiExp u (proj2pi θ') =
      ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        K.eval (t.1 - θ') * Real.exp (-doiRep u (proj2pi θ')) :=
    intervalIntegral.integral_congr fun θ' _ ↦ by rw [doiExp_apply]
  have hint3 : ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      K.eval (t.1 - θ') * (doiExp u * doiRepCLM v) (proj2pi θ') =
      ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        K.eval (t.1 - θ') * (doiRep v (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ'))) := by
    refine intervalIntegral.integral_congr fun θ' _ ↦ ?_
    rw [ContinuousMap.mul_apply, doiExp_apply, doiRepCLM_apply, mul_comm (Real.exp _)]
  rw [hint1, hint2, hint3]
  have halg : ∀ a b c d : ℝ, a * (b * (a * c) - d) = (a * b) * (a * c) - a * d :=
    fun _ _ _ _ ↦ by ring
  exact halg _ _ _ _

private lemma integral_abs_doiEmbed_le (v : DoiY) :
    ∫ θ' in Ioo 0 (2 * Real.pi), |(doiEmbed v : L2TwoPi) θ'| ≤
      Real.sqrt (2 * Real.pi) * ‖doiEmbed v‖ := by
  have habs_memLp : MemLp (fun θ' : ℝ ↦ |(doiEmbed v : L2TwoPi) θ'|) 2
      (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    (Lp.memLp (doiEmbed v : L2TwoPi)).norm
  let oneL2 : L2TwoPi := Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ)
  let absV : L2TwoPi := habs_memLp.toLp (fun θ' : ℝ ↦ |(doiEmbed v : L2TwoPi) θ'|)
  have hone_norm : ‖oneL2‖ = Real.sqrt (2 * Real.pi) := by
    have hsq : ‖oneL2‖ ^ 2 = 2 * Real.pi := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun θ' : ℝ ↦ inner ℝ (oneL2 θ') (oneL2 θ')) =ᵐ[
          volume.restrict (Ioo 0 (2 * Real.pi))] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [Lp.coeFn_const 2
          (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ)] with θ' hθ'
        rw [hθ']; simp [Function.const_apply]
      rw [integral_congr_ae hae, MeasureTheory.integral_const,
        Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, mul_one]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have habs_norm : ‖absV‖ = ‖doiEmbed v‖ := by
    dsimp only [absV]
    rw [Lp.norm_toLp]
    have hae_eLp : eLpNorm (fun θ' : ℝ ↦ |(doiEmbed v : L2TwoPi) θ'|) 2
        (volume.restrict (Ioo 0 (2 * Real.pi))) =
        eLpNorm (doiEmbed v : L2TwoPi) 2 (volume.restrict (Ioo 0 (2 * Real.pi))) :=
      eLpNorm_norm (fun θ' : ℝ ↦ (doiEmbed v : L2TwoPi) θ')
        (Lp.aestronglyMeasurable (doiEmbed v : L2TwoPi))
    rw [hae_eLp, ← Lp.norm_def]
    rfl
  have hinner : ∫ θ' in Ioo 0 (2 * Real.pi), |(doiEmbed v : L2TwoPi) θ'| =
      inner ℝ oneL2 absV := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ),
      habs_memLp.coeFn_toLp] with θ' h1 h2
    change |(doiEmbed v : L2TwoPi) θ'| = (absV : ℝ → ℝ) θ' * (oneL2 : ℝ → ℝ) θ'
    rw [h1, h2]
    simp [Function.const_apply]
  rw [hinner]
  exact (le_abs_self _).trans
    ((abs_real_inner_le_norm oneL2 absV).trans_eq (by rw [hone_norm, habs_norm]))

private lemma norm_doiConvY_doiExp_mul_le (K : DoiKernel) (u v : DoiY) :
    ‖doiConvY K (doiExp u * doiRepCLM v)‖ ≤
      ((K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi) *
        (Real.exp ‖doiRep u‖ * Real.sqrt (2 * Real.pi))) * ‖doiEmbed v‖ := by
  let f : DoiC := doiExp u * doiRepCLM v
  have hint_L1 : ∫ θ' in (0 : ℝ)..(2 * Real.pi), |f (proj2pi θ')| ≤
      Real.exp ‖doiRep u‖ * Real.sqrt (2 * Real.pi) * ‖doiEmbed v‖ := by
    have h_eq : ∫ θ' in (0 : ℝ)..(2 * Real.pi), |f (proj2pi θ')| =
        ∫ θ' in Ioo 0 (2 * Real.pi),
          Real.exp (-doiRep u (proj2pi θ')) * |(doiEmbed v : L2TwoPi) θ'| := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [coe_doiEmbed_ae_doiRep v] with θ' hθ'
      simp only [f, ContinuousMap.mul_apply, doiExp_apply, doiRepCLM_apply, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      rw [hθ']; rfl
    have habs_memLp : MemLp (fun θ' : ℝ ↦ |(doiEmbed v : L2TwoPi) θ'|) 2
        (volume.restrict (Ioo 0 (2 * Real.pi))) :=
      (Lp.memLp (doiEmbed v : L2TwoPi)).norm
    have habs_int : Integrable (fun θ' : ℝ ↦ |(doiEmbed v : L2TwoPi) θ'|)
        (volume.restrict (Ioo 0 (2 * Real.pi))) :=
      habs_memLp.integrable one_le_two
    have hexp_cont : Continuous (fun θ' : ℝ ↦ Real.exp (-doiRep u (proj2pi θ'))) :=
      Real.continuous_exp.comp
        ((doiRep u).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).neg
    have hexp_le : ∀ θ' : ℝ, Real.exp (-doiRep u (proj2pi θ')) ≤ Real.exp ‖doiRep u‖ :=
      fun θ' ↦ by
        rw [Real.exp_le_exp]
        have hle := ContinuousMap.norm_coe_le_norm (doiRep u) (proj2pi θ')
        rw [Real.norm_eq_abs] at hle; linarith [(abs_le.mp hle).1]
    rw [h_eq]
    calc
      ∫ θ' in Ioo 0 (2 * Real.pi),
          Real.exp (-doiRep u (proj2pi θ')) * |(doiEmbed v : L2TwoPi) θ'|
          ≤ ∫ θ' in Ioo 0 (2 * Real.pi),
              Real.exp ‖doiRep u‖ * |(doiEmbed v : L2TwoPi) θ'| := by
            refine integral_mono_ae
              ((habs_int.const_mul (Real.exp ‖doiRep u‖)).mono'
                (hexp_cont.aestronglyMeasurable.mul habs_memLp.aestronglyMeasurable)
                (ae_of_all _ fun θ' ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
                  exact mul_le_mul_of_nonneg_right (hexp_le θ') (abs_nonneg _)))
              (habs_int.const_mul _)
              (ae_of_all _ fun θ' ↦
                mul_le_mul_of_nonneg_right (hexp_le θ') (abs_nonneg _))
      _ = Real.exp ‖doiRep u‖ * ∫ θ' in Ioo 0 (2 * Real.pi), |(doiEmbed v : L2TwoPi) θ'| :=
            MeasureTheory.integral_const_mul _ _
      _ ≤ Real.exp ‖doiRep u‖ * (Real.sqrt (2 * Real.pi) * ‖doiEmbed v‖) :=
            mul_le_mul_of_nonneg_left (integral_abs_doiEmbed_le v) (Real.exp_pos _).le
      _ = Real.exp ‖doiRep u‖ * Real.sqrt (2 * Real.pi) * ‖doiEmbed v‖ := by ring
  have hsup_f : ∀ θ : ℝ, |doiConvRaw K f θ| ≤
      K.supNorm * (Real.exp ‖doiRep u‖ * Real.sqrt (2 * Real.pi) * ‖doiEmbed v‖) := fun θ ↦ by
    dsimp only [doiConvRaw]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hint_le : |∫ θ' in (0 : ℝ)..(2 * Real.pi),
        (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ')| ≤
        (2 * K.supNorm) * ∫ θ' in (0 : ℝ)..(2 * Real.pi), |f (proj2pi θ')| := by
      calc
        |∫ θ' in (0 : ℝ)..(2 * Real.pi),
            (K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ')|
            ≤ ∫ θ' in (0 : ℝ)..(2 * Real.pi),
                ‖(K.eval (θ - θ') + K.eval (θ + θ')) * f (proj2pi θ')‖ :=
              (Real.norm_eq_abs _).symm.trans_le
                (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
        _ ≤ ∫ θ' in (0 : ℝ)..(2 * Real.pi), (2 * K.supNorm) * |f (proj2pi θ')| := by
              refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
                (intervalIntegrable_symmKernel_mul K f θ).norm
                ((f.continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).abs.const_mul
                  _ |>.intervalIntegrable _ _)
                fun θ' _ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact (abs_add_le _ _).trans
                (by linarith [K.abs_eval_le_supNorm (θ - θ'), K.abs_eval_le_supNorm (θ + θ')])
        _ = (2 * K.supNorm) * ∫ θ' in (0 : ℝ)..(2 * Real.pi), |f (proj2pi θ')| :=
              intervalIntegral.integral_const_mul _ _
    have := mul_le_mul_of_nonneg_left hint_L1
      (by have := K.supNorm_pos; positivity : 0 ≤ 2 * K.supNorm)
    linarith
  have hval_norm := norm_value_le_of_ae_bound
    (mul_nonneg K.supNorm_pos.le (by have := norm_nonneg (doiEmbed v); positivity))
    ((lipschitzWith_doiConvRaw K f).continuous.aestronglyMeasurable)
    (exists_doiConvY K f).choose_spec.2.1 hsup_f
  have hgrad_norm : ‖TauCeti.W1p.gradient (doiConvY K f).1‖ ≤
      (K.derivBound * (Real.exp ‖doiRep u‖ * Real.sqrt (2 * Real.pi) * ‖doiEmbed v‖)) *
        Real.sqrt (2 * Real.pi) := by
    have hlip_L1 : LipschitzWith
        (Real.toNNReal (K.derivBound * ∫ θ' in (0 : ℝ)..(2 * Real.pi), |f (proj2pi θ')|))
        (doiConvRaw K f) := by
      have hnn : 0 ≤ K.derivBound * ∫ θ' in (0 : ℝ)..(2 * Real.pi), |f (proj2pi θ')| :=
        mul_nonneg K.derivBound_nonneg
          (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ abs_nonneg _)
      rw [lipschitzWith_iff_dist_le_mul]; intro θ₁ θ₂
      rw [Real.coe_toNNReal _ hnn, Real.dist_eq, Real.dist_eq]
      dsimp only [doiConvRaw]
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
        ← intervalIntegral.integral_sub (intervalIntegrable_symmKernel_mul K f θ₁)
          (intervalIntegrable_symmKernel_mul K f θ₂)]
      have hint_le : |∫ θ' in (0 : ℝ)..(2 * Real.pi),
          ((K.eval (θ₁ - θ') + K.eval (θ₁ + θ')) * f (proj2pi θ') -
            (K.eval (θ₂ - θ') + K.eval (θ₂ + θ')) * f (proj2pi θ'))| ≤
          (2 * K.derivBound * |θ₁ - θ₂|) *
            ∫ θ' in (0 : ℝ)..(2 * Real.pi), |f (proj2pi θ')| := by
        calc
          |∫ θ' in (0 : ℝ)..(2 * Real.pi),
              ((K.eval (θ₁ - θ') + K.eval (θ₁ + θ')) * f (proj2pi θ') -
                (K.eval (θ₂ - θ') + K.eval (θ₂ + θ')) * f (proj2pi θ'))|
              ≤ ∫ θ' in (0 : ℝ)..(2 * Real.pi),
                  ‖(K.eval (θ₁ - θ') + K.eval (θ₁ + θ')) * f (proj2pi θ') -
                    (K.eval (θ₂ - θ') + K.eval (θ₂ + θ')) * f (proj2pi θ')‖ :=
                (Real.norm_eq_abs _).symm.trans_le
                  (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
          _ ≤ ∫ θ' in (0 : ℝ)..(2 * Real.pi),
                (2 * K.derivBound * |θ₁ - θ₂|) * |f (proj2pi θ')| := by
                refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
                  ((intervalIntegrable_symmKernel_mul K f θ₁).sub
                    (intervalIntegrable_symmKernel_mul K f θ₂)).norm
                  ((f.continuous.comp
                    (continuous_projIcc (h := Real.two_pi_pos.le))).abs.const_mul
                      _ |>.intervalIntegrable _ _)
                  fun θ' _ ↦ ?_
                rw [← sub_mul, Real.norm_eq_abs, abs_mul]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                have h1 : |K.eval (θ₁ - θ') - K.eval (θ₂ - θ')| ≤
                    K.derivBound * |θ₁ - θ₂| := by
                  have hlip := K.lipschitz_eval.dist_le_mul (θ₁ - θ') (θ₂ - θ')
                  rw [Real.coe_toNNReal K.derivBound K.derivBound_nonneg, Real.dist_eq,
                    Real.dist_eq, show θ₁ - θ' - (θ₂ - θ') = θ₁ - θ₂ by ring] at hlip
                  exact hlip
                have h2 : |K.eval (θ₁ + θ') - K.eval (θ₂ + θ')| ≤
                    K.derivBound * |θ₁ - θ₂| := by
                  have hlip := K.lipschitz_eval.dist_le_mul (θ₁ + θ') (θ₂ + θ')
                  rw [Real.coe_toNNReal K.derivBound K.derivBound_nonneg, Real.dist_eq,
                    Real.dist_eq, show θ₁ + θ' - (θ₂ + θ') = θ₁ - θ₂ by ring] at hlip
                  exact hlip
                calc
                  |(K.eval (θ₁ - θ') + K.eval (θ₁ + θ')) -
                      (K.eval (θ₂ - θ') + K.eval (θ₂ + θ'))|
                      = |(K.eval (θ₁ - θ') - K.eval (θ₂ - θ')) +
                          (K.eval (θ₁ + θ') - K.eval (θ₂ + θ'))| := by ring_nf
                  _ ≤ |K.eval (θ₁ - θ') - K.eval (θ₂ - θ')| +
                        |K.eval (θ₁ + θ') - K.eval (θ₂ + θ')| := abs_add_le _ _
                  _ ≤ 2 * K.derivBound * |θ₁ - θ₂| := by linarith
          _ = (2 * K.derivBound * |θ₁ - θ₂|) *
                ∫ θ' in (0 : ℝ)..(2 * Real.pi), |f (proj2pi θ')| :=
                intervalIntegral.integral_const_mul _ _
      linarith
    let hex := exists_doiY_of_lipschitz
      (mul_nonneg K.derivBound_nonneg
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ abs_nonneg _))
      hlip_L1 (doiConvRaw_add_pi K f) (doiConvRaw_two_pi_sub K f)
      (integral_doiConvRaw_eq_zero K f)
    have hgrad_le := hex.choose_spec.2.2
    have hsame : hex.choose = doiConvY K f :=
      doiRep_injective (ContinuousMap.ext fun t ↦ by
        rw [hex.choose_spec.1 t, doiRep_doiConvY])
    rw [hsame] at hgrad_le
    exact hgrad_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hint_L1 K.derivBound_nonneg) (Real.sqrt_nonneg _))
  exact (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans
    ((add_le_add hval_norm hgrad_norm).trans_eq (by ring))

private lemma isCompactOperator_of_bound_doiEmbed (T : DoiY →L[ℝ] DoiY) {C : ℝ}
    (hC_nonneg : 0 ≤ C) (hC_le : ∀ v : DoiY, ‖T v‖ ≤ C * ‖doiEmbed v‖) :
    IsCompactOperator (T : DoiY → DoiY) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr ?_
  have htb_emb : TotallyBounded (doiEmbed '' Metric.closedBall (0 : DoiY) 1) :=
    (isCompactOperator_doiEmbed.isCompact_closure_image_closedBall 1).totallyBounded.subset
      subset_closure
  have htb_img : TotallyBounded (T '' Metric.closedBall (0 : DoiY) 1) := by
    rw [Metric.totallyBounded_iff]; intro ε hε
    obtain ⟨t, ht_fin, ht_sub⟩ := Metric.totallyBounded_iff.mp htb_emb
      (ε / (2 * C + 2)) (by positivity)
    classical
    let lift : DoiX → DoiY := fun x ↦
      if hx : ∃ v ∈ Metric.closedBall (0 : DoiY) 1,
          dist (doiEmbed v) x < ε / (2 * C + 2) then
        T hx.choose
      else 0
    refine ⟨t.image lift, ht_fin.image lift, fun y hy ↦ ?_⟩
    obtain ⟨v, hv_ball, rfl⟩ := hy
    obtain ⟨x₀, hx₀t, hdist_x⟩ :=
      Set.mem_iUnion₂.mp (ht_sub (Set.mem_image_of_mem doiEmbed hv_ball))
    rw [Metric.mem_ball] at hdist_x
    have hx₀ : ∃ w ∈ Metric.closedBall (0 : DoiY) 1,
        dist (doiEmbed w) x₀ < ε / (2 * C + 2) := ⟨v, hv_ball, hdist_x⟩
    have hdist_vw : ‖doiEmbed (v - hx₀.choose)‖ < 2 * (ε / (2 * C + 2)) := by
      rw [map_sub, ← dist_eq_norm]
      calc
        dist (doiEmbed v) (doiEmbed hx₀.choose)
            ≤ dist (doiEmbed v) x₀ + dist x₀ (doiEmbed hx₀.choose) := dist_triangle _ _ _
        _ = dist (doiEmbed v) x₀ + dist (doiEmbed hx₀.choose) x₀ := by rw [dist_comm x₀]
        _ < ε / (2 * C + 2) + ε / (2 * C + 2) := add_lt_add hdist_x hx₀.choose_spec.2
        _ = 2 * (ε / (2 * C + 2)) := by ring
    have hlt_ε : C * ‖doiEmbed (v - hx₀.choose)‖ < ε := by
      have h1 : (2 * C + 2) * (ε / (2 * C + 2)) = ε := mul_div_cancel₀ ε (by positivity)
      have hmul : (C + 1) * ‖doiEmbed (v - hx₀.choose)‖ < ε := by nlinarith
      nlinarith [norm_nonneg (doiEmbed (v - hx₀.choose))]
    refine Set.mem_iUnion₂.mpr ⟨lift x₀, Set.mem_image_of_mem lift hx₀t, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [lift]
    rw [dite_eq_left hx₀, ← map_sub]
    exact (hC_le (v - hx₀.choose)).trans_lt hlt_ε
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_img.closure, isClosed_closure.isComplete⟩

/-- Compactness of the Fréchet derivative $D\Gamma[u] : Y \to_L[\mathbb{R}] Y$. -/
theorem isCompactOperator_doiGammaFDeriv (K : DoiKernel) (u : DoiY) :
    IsCompactOperator (doiGammaFDeriv K u : DoiY → DoiY) := by
  let L₁ : DoiY →L[ℝ] DoiY :=
    ((doiIntCLM (doiExp u))⁻¹ •
      (doiIntCLM.comp ((ContinuousLinearMap.mul ℝ DoiC) (doiExp u) ∘L doiRepCLM))).smulRight
        (doiGammaY K u)
  let T₂ : DoiY →L[ℝ] DoiY :=
    ((doiIntCLM (doiExp u))⁻¹ • (doiConvY K)).comp
      ((ContinuousLinearMap.mul ℝ DoiC) (doiExp u) ∘L doiRepCLM)
  have hdecomp : (doiGammaFDeriv K u : DoiY → DoiY) = (L₁ : DoiY → DoiY) - (T₂ : DoiY → DoiY) := by
    funext v
    change doiGammaFDeriv K u v = L₁ v - T₂ v
    simp only [L₁, T₂, doiGammaFDeriv_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      smul_sub]
    rfl
  rw [hdecomp]
  have hL₁_comp : IsCompactOperator (L₁ : DoiY → DoiY) := by
    let φ : DoiY →L[ℝ] ℝ := (doiIntCLM (doiExp u))⁻¹ •
      (doiIntCLM.comp ((ContinuousLinearMap.mul ℝ DoiC) (doiExp u) ∘L doiRepCLM))
    let f_smul : ℝ →L[ℝ] DoiY := (ContinuousLinearMap.id ℝ ℝ).smulRight (doiGammaY K u)
    have hf_comp : IsCompactOperator (f_smul : ℝ → DoiY) := by
      refine (isCompactOperator_iff_isCompact_closure_image_ball f_smul.toLinearMap one_pos).mpr ?_
      have hcomp := (isCompact_closedBall (0 : ℝ) 1).image f_smul.continuous
      exact hcomp.of_isClosed_subset isClosed_closure
        (closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hcomp.isClosed)
    have hL₁_eq : (L₁ : DoiY → DoiY) = (f_smul.comp φ : DoiY → DoiY) := by
      funext v
      simp [L₁, φ, f_smul, smul_eq_mul, mul_smul]
    rw [hL₁_eq]
    exact hf_comp.comp_clm φ
  let C₀ : ℝ := (doiIntCLM (doiExp u))⁻¹ *
    ((K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi) *
      (Real.exp ‖doiRep u‖ * Real.sqrt (2 * Real.pi)))
  have hC₀ : 0 ≤ C₀ := by
    have := K.supNorm_pos
    have := K.derivBound_nonneg
    have := doiIntCLM_doiExp_pos u
    dsimp only [C₀]; positivity
  have hT₂_le : ∀ v : DoiY, ‖T₂ v‖ ≤ C₀ * ‖doiEmbed v‖ := fun v ↦ by
    have hT₂_eq : T₂ v = (doiIntCLM (doiExp u))⁻¹ • doiConvY K (doiExp u * doiRepCLM v) := rfl
    rw [hT₂_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (doiIntCLM_doiExp_pos u))]
    exact (mul_le_mul_of_nonneg_left (norm_doiConvY_doiExp_mul_le K u v)
      (inv_nonneg.mpr (doiIntCLM_doiExp_pos u).le)).trans_eq (by dsimp [C₀]; ring)
  exact hL₁_comp.sub (isCompactOperator_of_bound_doiEmbed T₂ hC₀ hT₂_le)

/-- The Gibbs probability measure
$$d\mu_u(\theta) = \left(\int_0^{2\pi} e^{-u(\theta')}\,d\theta'\right)^{-1}
  e^{-u(\theta)}\,\mathbf{1}_{(0, 2\pi)}(\theta)\,d\theta$$
associated with $u \in Y$. -/
noncomputable def doiGibbsMeasure (u : DoiY) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).withDensity
    (fun θ ↦ ENNReal.ofReal ((doiIntCLM (doiExp u))⁻¹ * Real.exp (-doiRep u (proj2pi θ))))

theorem isProbabilityMeasure_doiGibbsMeasure (u : DoiY) :
    IsProbabilityMeasure (doiGibbsMeasure u) where
  measure_univ := by
    have hZ_pos : 0 < doiIntCLM (doiExp u) := doiIntCLM_doiExp_pos u
    have hcont : Continuous (fun θ : ℝ ↦
        (doiIntCLM (doiExp u))⁻¹ * Real.exp (-doiRep u (proj2pi θ))) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((doiRep u).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).neg)
    have hint : IntegrableOn (fun θ : ℝ ↦
        (doiIntCLM (doiExp u))⁻¹ * Real.exp (-doiRep u (proj2pi θ)))
        (Ioo (0 : ℝ) (2 * Real.pi)) volume :=
      integrableOn_Ioo_of_continuous hcont
    dsimp only [doiGibbsMeasure]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_nonneg _)),
      MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hZ_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-doiRep u (proj2pi θ))) =
        doiIntCLM (doiExp u) := by
      rw [doiIntCLM_apply]
      exact intervalIntegral.integral_congr fun θ _ ↦ by simp
    rw [hZ_eq, inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]

theorem integral_doiGibbsMeasure_of_continuous (u : DoiY) {h : ℝ → ℝ} :
    ∫ θ, h θ ∂(doiGibbsMeasure u) =
      (doiIntCLM (doiExp u))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * Real.exp (-doiRep u (proj2pi θ)) := by
  have hZ_pos : 0 < doiIntCLM (doiExp u) := doiIntCLM_doiExp_pos u
  let w : ℝ → ℝ := fun θ ↦ (doiIntCLM (doiExp u))⁻¹ * Real.exp (-doiRep u (proj2pi θ))
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp
      ((doiRep u).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).neg)
  have hw_nn : ∀ θ : ℝ, 0 ≤ w θ := fun _ ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_nonneg _)
  have hw_int : IntegrableOn w (Ioo (0 : ℝ) (2 * Real.pi)) volume :=
    integrableOn_Ioo_of_continuous hw_cont
  dsimp only [doiGibbsMeasure]
  rw [TauCeti.Probability.integral_withDensity_ofReal hw_int.aemeasurable (ae_of_all _ hw_nn),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [w, smul_eq_mul]; ring

/-- Uniform $L^\infty$ operator bound on $D\Gamma[u]$ via Grüss's covariance inequality
(Lemma 4.5, `main.tex:494–499`):
$$\|D\Gamma[u](v)\|_\infty \le \|\hat{K}\|_\infty \|v\|_\infty.$$ -/
theorem norm_doiRep_doiGammaFDeriv_le (K : DoiKernel) (u v : DoiY) :
    ‖doiRep (doiGammaFDeriv K u v)‖ ≤ K.supNorm * ‖doiRep v‖ := by
  have : IsProbabilityMeasure (doiGibbsMeasure u) := isProbabilityMeasure_doiGibbsMeasure u
  apply (ContinuousMap.norm_le _ (mul_nonneg K.supNorm_pos.le (norm_nonneg _))).2
  intro t
  rw [Real.norm_eq_abs, doiRep_doiGammaFDeriv_eq]
  let f : ℝ → ℝ := fun θ' ↦ doiRep v (proj2pi θ')
  let g : ℝ → ℝ := fun θ' ↦ K.eval (t.1 - θ')
  have hf_cont : Continuous f :=
    (doiRep v).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))
  have hg_cont : Continuous g := K.continuous_eval.comp (continuous_const.sub continuous_id)
  have h_eq :
      ((doiIntCLM (doiExp u))⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          doiRep v (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ'))) *
        ((doiIntCLM (doiExp u))⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          K.eval (t.1 - θ') * Real.exp (-doiRep u (proj2pi θ'))) -
        (doiIntCLM (doiExp u))⁻¹ * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          K.eval (t.1 - θ') * (doiRep v (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ'))) =
      (∫ θ', f θ' ∂(doiGibbsMeasure u)) * (∫ θ', g θ' ∂(doiGibbsMeasure u)) -
        ∫ θ', f θ' * g θ' ∂(doiGibbsMeasure u) := by
    rw [integral_doiGibbsMeasure_of_continuous u (h := f),
      integral_doiGibbsMeasure_of_continuous u (h := g),
      integral_doiGibbsMeasure_of_continuous u (h := fun θ' ↦ f θ' * g θ')]
    congr 2
    exact intervalIntegral.integral_congr fun θ' _ ↦ by dsimp [f, g]; ring
  rw [h_eq]
  exact (abs_integral_mul_sub_integral_le (μ := doiGibbsMeasure u)
    hf_cont.measurable hg_cont.measurable
    (M := ‖doiRep v‖) (N := K.supNorm) (norm_nonneg _) K.supNorm_pos.le
    (ae_of_all _ fun θ' ↦ by
      rw [← Real.norm_eq_abs]; exact (doiRep v).norm_coe_le_norm (proj2pi θ'))
    (ae_of_all _ fun θ' ↦ K.abs_eval_le_supNorm _)).trans_eq (mul_comm _ _)

private lemma integrable_of_continuous_doiGibbsMeasure (u : DoiY) {h : ℝ → ℝ}
    (hh : Continuous h) :
    Integrable h (doiGibbsMeasure u) := by
  let w : ℝ → ℝ := fun θ ↦ (doiIntCLM (doiExp u))⁻¹ * Real.exp (-doiRep u (proj2pi θ))
  have hw_nn : ∀ θ : ℝ, 0 ≤ w θ := fun θ ↦
    mul_nonneg (inv_nonneg.mpr (doiIntCLM_doiExp_pos u).le) (Real.exp_nonneg _)
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp
      ((doiRep u).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).neg)
  have h1 : Integrable (fun θ ↦ h θ * w θ) (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    ((hh.mul hw_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  change Integrable h ((volume.restrict (Ioo 0 (2 * Real.pi))).withDensity (ENNReal.ofReal ∘ w))
  rw [integrable_withDensity_iff_integrable_smul₀'
    (ENNReal.continuous_ofReal.comp hw_cont).aestronglyMeasurable.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine h1.congr (ae_of_all _ fun θ ↦ ?_)
  simp [smul_eq_mul, ENNReal.toReal_ofReal (hw_nn θ), mul_comm]

/-- For every nonpositive parameter `lam ≤ 0`, the linearized operator
`1 - lam • doiGammaFDeriv K u` has trivial kernel because `-lam • doiGammaFDeriv K u`
is positive semidefinite in the Gibbs `L²(dμ_u)` pairing. -/
theorem ker_sub_smul_doiGammaFDeriv_eq_bot_nonpos (K : DoiKernel) (u : DoiY) {lam : ℝ}
    (hlam0 : lam ≤ 0) :
    LinearMap.ker (1 - lam • doiGammaFDeriv K u : DoiY →L[ℝ] DoiY).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    one_apply_eq_self, smul_apply, sub_eq_zero] at hv
  let μ : Measure ℝ := doiGibbsMeasure u
  have : IsProbabilityMeasure μ := isProbabilityMeasure_doiGibbsMeasure u
  let f : ℝ → ℝ := fun θ ↦ doiRep v (proj2pi θ)
  have hf_cont : Continuous f :=
    (doiRep v).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))
  let mv : ℝ := ∫ θ, f θ ∂μ
  let vtilde : ℝ → ℝ := fun θ ↦ f θ - mv
  have hvtilde_cont : Continuous vtilde := hf_cont.sub continuous_const
  have hf_int : Integrable f μ := integrable_of_continuous_doiGibbsMeasure u hf_cont
  have hvtilde_int : Integrable vtilde μ := hf_int.sub (integrable_const mv)
  have hvtilde_mean : ∫ θ, vtilde θ ∂μ = 0 := by
    rw [integral_sub hf_int (integrable_const mv), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hderiv_eq : ∀ t : Set.Icc (0 : ℝ) (2 * Real.pi),
      doiRep (doiGammaFDeriv K u v) t = -∫ θ', K.eval (t.1 - θ') * vtilde θ' ∂μ := by
    intro t
    rw [doiRep_doiGammaFDeriv_eq K u v t]
    have hK_cont : Continuous (fun θ' ↦ K.eval (t.1 - θ')) :=
      K.continuous_eval.comp (continuous_const.sub continuous_id)
    have hK_int : Integrable (fun θ' ↦ K.eval (t.1 - θ')) μ :=
      integrable_of_continuous_doiGibbsMeasure u hK_cont
    have hKf_int : Integrable (fun θ' ↦ K.eval (t.1 - θ') * f θ') μ :=
      integrable_of_continuous_doiGibbsMeasure u (hK_cont.mul hf_cont)
    have h_int_eq :
        (∫ θ' in (0 : ℝ)..(2 * Real.pi),
          K.eval (t.1 - θ') * (doiRep v (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ')))) =
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (K.eval (t.1 - θ') * f θ') * Real.exp (-doiRep u (proj2pi θ')) :=
      intervalIntegral.integral_congr fun θ' _ ↦ by dsimp only [f]; ring
    rw [h_int_eq, ← integral_doiGibbsMeasure_of_continuous u (h := f),
      ← integral_doiGibbsMeasure_of_continuous u (h := fun θ' ↦ K.eval (t.1 - θ')),
      ← integral_doiGibbsMeasure_of_continuous u (h := fun θ' ↦ K.eval (t.1 - θ') * f θ')]
    have hmv_eq :
        (∫ θ, f θ ∂doiGibbsMeasure u) * (∫ θ', K.eval (t.1 - θ') ∂doiGibbsMeasure u) =
        ∫ θ', mv * K.eval (t.1 - θ') ∂μ :=
      (integral_const_mul mv _).symm
    rw [hmv_eq, ← integral_sub (hK_int.const_mul mv) hKf_int, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun θ' ↦ ?_)
    dsimp only [vtilde]; ring
  have hfv_eq : ∀ θ : ℝ,
      f θ = (-lam) * ∫ θ', K.eval ((proj2pi θ : ℝ) - θ') * vtilde θ' ∂μ := by
    intro θ
    have h1 := congrFun (congrArg DFunLike.coe (congrArg doiRep hv)) (proj2pi θ)
    have hsmul := congrFun (congrArg DFunLike.coe
      (doiRepCLM.map_smul lam (doiGammaFDeriv K u v))) (proj2pi θ)
    rw [doiRepCLM_apply, doiRepCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] at hsmul
    dsimp only [f]
    rw [h1, hsmul, hderiv_eq (proj2pi θ)]
    ring
  have hlhs_sq : ∫ θ, f θ * vtilde θ ∂μ = ∫ θ, vtilde θ ^ 2 ∂μ := by
    have hsplit : (fun θ ↦ f θ * vtilde θ) = fun θ ↦ vtilde θ ^ 2 + mv * vtilde θ := by
      ext θ; dsimp only [vtilde]; ring
    have hint1 : Integrable (fun θ ↦ vtilde θ ^ 2) μ :=
      integrable_of_continuous_doiGibbsMeasure u (hvtilde_cont.pow 2)
    have hint2 : Integrable (fun θ ↦ mv * vtilde θ) μ := hvtilde_int.const_mul mv
    rw [hsplit, integral_add hint1 hint2, integral_const_mul, hvtilde_mean, mul_zero, add_zero]
  have hrhs_eq : ∫ θ, f θ * vtilde θ ∂μ =
      (-lam) * ∫ θ, (∫ θ', K.eval (θ - θ') * vtilde θ' ∂μ) * vtilde θ ∂μ := by
    have h1 : ∫ θ, f θ * vtilde θ ∂μ =
        (-lam) * ∫ θ, (∫ θ', K.eval ((proj2pi θ : ℝ) - θ') * vtilde θ' ∂μ) * vtilde θ ∂μ := by
      simp_rw [hfv_eq, mul_assoc, integral_const_mul]
    rw [h1]
    congr 1
    rw [integral_doiGibbsMeasure_of_continuous u, integral_doiGibbsMeasure_of_continuous u]
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ
    rw [proj2pi_of_mem hθ]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hvtilde_cont.continuousOn
  let B0 : ℝ := max B 0
  have hB0_nn : 0 ≤ B0 := le_max_right _ _
  have hvtilde_bdd : ∀ θ : ℝ, |vtilde θ| ≤ B0 := fun θ ↦ by
    have h_eq : vtilde θ = vtilde (proj2pi θ : ℝ) := by
      dsimp only [vtilde, f]
      have : proj2pi (proj2pi θ : ℝ) = proj2pi θ :=
        Subtype.ext (proj2pi_of_mem (proj2pi θ).2)
      rw [this]
    rw [h_eq]
    exact (hB (proj2pi θ : ℝ) (proj2pi θ).2).trans (le_max_left _ _)
  have hquad_nonpos : ∫ θ, (∫ θ', K.eval (θ - θ') * vtilde θ' ∂μ) * vtilde θ ∂μ ≤ 0 := by
    have hprod_eq :
        ∫ θ, (∫ θ', K.eval (θ - θ') * vtilde θ' ∂μ) * vtilde θ ∂μ =
        ∫ p : ℝ × ℝ, K.eval (p.1 - p.2) * vtilde p.1 * vtilde p.2 ∂(μ.prod μ) := by
      have hint_prod : Integrable
          (fun p : ℝ × ℝ ↦ K.eval (p.1 - p.2) * vtilde p.1 * vtilde p.2) (μ.prod μ) := by
        refine Integrable.mono' (integrable_const (K.supNorm * B0 ^ 2)) ?_ (ae_of_all _ fun p ↦ ?_)
        · exact ((K.continuous_eval.comp (continuous_fst.sub continuous_snd)).mul
            (hvtilde_cont.comp continuous_fst)).mul (hvtilde_cont.comp continuous_snd)
            |>.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul]
          refine (mul_le_mul (mul_le_mul (K.abs_eval_le_supNorm _) (hvtilde_bdd p.1)
            (abs_nonneg _) K.supNorm_pos.le) (hvtilde_bdd p.2) (abs_nonneg _)
            (mul_nonneg K.supNorm_pos.le hB0_nn)).trans_eq (by ring)
      rw [integral_prod (fun p : ℝ × ℝ ↦ K.eval (p.1 - p.2) * vtilde p.1 * vtilde p.2) hint_prod]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun θ' ↦ by ring)
    rw [hprod_eq]
    let g : ℕ → ℝ × ℝ → ℝ := fun n p ↦
      K.coeff n * Real.cos (2 * ((n : ℝ) + 1) * (p.1 - p.2)) * vtilde p.1 * vtilde p.2
    have hfun_eq : (fun p : ℝ × ℝ ↦ K.eval (p.1 - p.2) * vtilde p.1 * vtilde p.2) =
        fun p : ℝ × ℝ ↦ ∑' n : ℕ, g n p := by
      ext p
      dsimp only [g]
      rw [K.eval_eq, ← tsum_mul_right, ← tsum_mul_right]
    rw [hfun_eq, integral_tsum (fun n ↦ by
        exact (((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul (continuous_fst.sub continuous_snd)))).mul
            (hvtilde_cont.comp continuous_fst)).mul
              (hvtilde_cont.comp continuous_snd)).aestronglyMeasurable)]
    swap
    · have hbound : ∀ n : ℕ, ∫⁻ p : ℝ × ℝ, ‖g n p‖ₑ ∂(μ.prod μ) ≤
          ENNReal.ofReal ((-K.coeff n) * B0 ^ 2) := fun n ↦ by
        calc ∫⁻ p : ℝ × ℝ, ‖g n p‖ₑ ∂(μ.prod μ)
            ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal ((-K.coeff n) * B0 ^ 2) ∂(μ.prod μ) :=
              lintegral_mono fun p ↦ by
                rw [← ofReal_norm]
                refine ENNReal.ofReal_le_ofReal ?_
                dsimp only [g]
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_neg (K.coeff_neg n)]
                have hcos : |Real.cos (2 * ((n : ℝ) + 1) * (p.1 - p.2))| ≤ 1 :=
                  Real.abs_cos_le_one _
                have h1 : (-K.coeff n) * |Real.cos (2 * ((n : ℝ) + 1) * (p.1 - p.2))| ≤
                    -K.coeff n :=
                  mul_le_of_le_one_right (neg_nonneg.mpr (K.coeff_neg n).le) hcos
                exact (mul_le_mul (mul_le_mul h1 (hvtilde_bdd p.1) (abs_nonneg _)
                  (neg_nonneg.mpr (K.coeff_neg n).le)) (hvtilde_bdd p.2) (abs_nonneg _)
                  (mul_nonneg (neg_nonneg.mpr (K.coeff_neg n).le) hB0_nn)).trans_eq (by ring)
          _ = ENNReal.ofReal ((-K.coeff n) * B0 ^ 2) := by
              rw [lintegral_const, measure_univ, mul_one]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (neg_nonneg.mpr (K.coeff_neg n).le)
          (sq_nonneg B0)) (K.summable_coeff.neg.mul_right (B0 ^ 2))]
      exact ENNReal.ofReal_ne_top
    refine tsum_nonpos fun n ↦ ?_
    have hsplit_g : (fun p : ℝ × ℝ ↦ g n p) = fun p : ℝ × ℝ ↦
        K.coeff n * ((Real.cos (2 * ((n : ℝ) + 1) * p.1) * vtilde p.1) *
          (Real.cos (2 * ((n : ℝ) + 1) * p.2) * vtilde p.2) +
          (Real.sin (2 * ((n : ℝ) + 1) * p.1) * vtilde p.1) *
            (Real.sin (2 * ((n : ℝ) + 1) * p.2) * vtilde p.2)) := by
      ext p
      dsimp only [g]
      rw [mul_sub (2 * ((n : ℝ) + 1)), Real.cos_sub]
      ring
    rw [hsplit_g, integral_const_mul]
    have hc_int : Integrable (fun θ ↦ Real.cos (2 * ((n : ℝ) + 1) * θ) * vtilde θ) μ :=
      integrable_of_continuous_doiGibbsMeasure u
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hvtilde_cont)
    have hs_int : Integrable (fun θ ↦ Real.sin (2 * ((n : ℝ) + 1) * θ) * vtilde θ) μ :=
      integrable_of_continuous_doiGibbsMeasure u
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hvtilde_cont)
    have hp1 : Integrable (fun p : ℝ × ℝ ↦
        (Real.cos (2 * ((n : ℝ) + 1) * p.1) * vtilde p.1) *
          (Real.cos (2 * ((n : ℝ) + 1) * p.2) * vtilde p.2)) (μ.prod μ) :=
      hc_int.mul_prod hc_int
    have hp2 : Integrable (fun p : ℝ × ℝ ↦
        (Real.sin (2 * ((n : ℝ) + 1) * p.1) * vtilde p.1) *
          (Real.sin (2 * ((n : ℝ) + 1) * p.2) * vtilde p.2)) (μ.prod μ) :=
      hs_int.mul_prod hs_int
    rw [integral_add hp1 hp2,
      integral_prod_mul (f := fun x ↦ Real.cos (2 * ((n : ℝ) + 1) * x) * vtilde x)
        (g := fun y ↦ Real.cos (2 * ((n : ℝ) + 1) * y) * vtilde y),
      integral_prod_mul (f := fun x ↦ Real.sin (2 * ((n : ℝ) + 1) * x) * vtilde x)
        (g := fun y ↦ Real.sin (2 * ((n : ℝ) + 1) * y) * vtilde y)]
    exact mul_nonpos_of_nonpos_of_nonneg (K.coeff_neg n).le
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hsq_nonpos : ∫ θ, vtilde θ ^ 2 ∂μ ≤ 0 := by
    rw [← hlhs_sq, hrhs_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hlam0) hquad_nonpos
  have hsq_nonneg : 0 ≤ ∫ θ, vtilde θ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_zero : ∫ θ, vtilde θ ^ 2 ∂μ = 0 := le_antisymm hsq_nonpos hsq_nonneg
  rw [integral_doiGibbsMeasure_of_continuous u (h := fun θ ↦ vtilde θ ^ 2)] at hsq_zero
  have hZ_inv_ne : (doiIntCLM (doiExp u))⁻¹ ≠ 0 := inv_ne_zero (doiIntCLM_doiExp_pos u).ne'
  have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      vtilde θ ^ 2 * Real.exp (-doiRep u (proj2pi θ)) = 0 :=
    (mul_eq_zero.mp hsq_zero).resolve_left hZ_inv_ne
  have hcont_int : Continuous fun θ ↦ vtilde θ ^ 2 * Real.exp (-doiRep u (proj2pi θ)) :=
    (hvtilde_cont.pow 2).mul (Real.continuous_exp.comp
      ((doiRep u).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).neg)
  have h_ae : (fun θ ↦ vtilde θ ^ 2 * Real.exp (-doiRep u (proj2pi θ))) =ᵐ[
      volume.restrict (Ioc 0 (2 * Real.pi) ∪ Ioc (2 * Real.pi) 0)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun θ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (hcont_int.intervalIntegrable _ _)).mp hint_zero
  have hae_Ioo : (fun θ ↦ vtilde θ ^ 2 * Real.exp (-doiRep u (proj2pi θ))) =ᵐ[
      volume.restrict (Ioo 0 (2 * Real.pi))] 0 := by
    rw [Set.Ioc_eq_empty_of_le Real.two_pi_pos.le, Set.union_empty] at h_ae
    exact h_ae.filter_mono
      (le_of_eq (congrArg MeasureTheory.ae (Measure.restrict_congr_set Ioo_ae_eq_Ioc)))
  have h_eqOn_Ioo : Set.EqOn (fun θ ↦ vtilde θ ^ 2 * Real.exp (-doiRep u (proj2pi θ))) 0
      (Ioo 0 (2 * Real.pi)) := by
    intro θ hθ; by_contra hne
    have hopen : IsOpen (Ioo (0 : ℝ) (2 * Real.pi) ∩
        {y : ℝ | vtilde y ^ 2 * Real.exp (-doiRep u (proj2pi y)) ≠ 0}) :=
      isOpen_Ioo.inter (hcont_int.isOpen_preimage _ isOpen_ne)
    have hpos := hopen.measure_pos volume ⟨θ, hθ, hne⟩
    have hzero : volume (Ioo (0 : ℝ) (2 * Real.pi) ∩
        {y : ℝ | vtilde y ^ 2 * Real.exp (-doiRep u (proj2pi y)) ≠ 0}) = 0 := by
      have hae' := (ae_restrict_iff' measurableSet_Ioo).mp hae_Ioo
      rw [ae_iff] at hae'
      refine le_antisymm ?_ bot_le
      calc volume (Ioo (0 : ℝ) (2 * Real.pi) ∩
              {y : ℝ | vtilde y ^ 2 * Real.exp (-doiRep u (proj2pi y)) ≠ 0})
          ≤ volume {y : ℝ | ¬(y ∈ Ioo (0 : ℝ) (2 * Real.pi) →
              vtilde y ^ 2 * Real.exp (-doiRep u (proj2pi y)) = 0)} :=
            measure_mono fun y ⟨hy1, hy2⟩ himp ↦ hy2 (himp hy1)
        _ = 0 := hae'
    exact hpos.ne' hzero
  have h_eqOn_Icc : Set.EqOn (fun θ ↦ vtilde θ ^ 2 * Real.exp (-doiRep u (proj2pi θ))) 0
      (Icc 0 (2 * Real.pi)) :=
    (h_eqOn_Ioo.closure hcont_int continuous_const).mono (by rw [closure_Ioo Real.two_pi_pos.ne])
  have hv_const : ∀ t : Set.Icc (0 : ℝ) (2 * Real.pi), doiRep v t = mv := fun t ↦ by
    have h0 := h_eqOn_Icc t.2
    simp only [Pi.zero_apply, mul_eq_zero, sq_eq_zero_iff, (Real.exp_pos _).ne', or_false] at h0
    have hproj : proj2pi t.1 = t := Subtype.ext (proj2pi_of_mem t.2)
    dsimp only [vtilde, f] at h0
    rw [hproj] at h0
    exact sub_eq_zero.mp h0
  have hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), doiRep v (proj2pi θ) = 2 * Real.pi * mv := by
    rw [intervalIntegral.integral_congr fun θ _ ↦ hv_const (proj2pi θ),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hmean0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), doiRep v (proj2pi θ) = 0 := by
    have hae : (doiEmbed v : L2TwoPi) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
        fun θ : ℝ ↦ doiRep v (proj2pi θ) := coe_doiEmbed_ae_doiRep v
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact DoiX.integral_eq_zero (doiEmbed v)
  have hmv0 : mv = 0 := (mul_eq_zero.mp (hmean.symm.trans hmean0)).resolve_left Real.two_pi_pos.ne'
  refine doiRep_injective (ContinuousMap.ext fun t ↦ ?_)
  have hzero : doiRep 0 = 0 := map_zero doiRepCLM
  rw [hv_const t, hmv0, hzero, ContinuousMap.zero_apply]

/-- When $\lambda \|\hat{K}\|_\infty < 1$, the linearized operator
$\mathrm{Id} - \lambda D\Gamma[u]$ has trivial kernel:
$\ker(\mathrm{Id} - \lambda D\Gamma[u]) = \{0\}$. -/
theorem ker_sub_smul_doiGammaFDeriv_eq_bot (K : DoiKernel) (u : DoiY) {lam : ℝ}
    (hlam : lam * K.supNorm < 1) :
    LinearMap.ker (1 - lam • doiGammaFDeriv K u : DoiY →L[ℝ] DoiY).toLinearMap = ⊥ := by
  by_cases h0 : 0 ≤ lam
  · rw [Submodule.eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      one_apply_eq_self, smul_apply, sub_eq_zero] at hv
    have hnorm_le : ‖doiRep v‖ ≤ (lam * K.supNorm) * ‖doiRep v‖ := by
      have hsmul := doiRepCLM.map_smul lam (doiGammaFDeriv K u v)
      calc
        ‖doiRep v‖ = ‖doiRep (lam • doiGammaFDeriv K u v)‖ := by rw [← hv]
        _ = ‖lam • doiRepCLM (doiGammaFDeriv K u v)‖ := by rw [← hsmul]; rfl
        _ = lam * ‖doiRep (doiGammaFDeriv K u v)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, doiRepCLM_apply]
        _ ≤ lam * (K.supNorm * ‖doiRep v‖) :=
            mul_le_mul_of_nonneg_left (norm_doiRep_doiGammaFDeriv_le K u v) h0
        _ = (lam * K.supNorm) * ‖doiRep v‖ := by ring
    have hrep0 : doiRep v = 0 :=
      norm_le_zero_iff.mp (by nlinarith [norm_nonneg (doiRep v)])
    exact doiRep_injective (hrep0.trans (map_zero doiRepCLM).symm)
  · push Not at h0
    exact ker_sub_smul_doiGammaFDeriv_eq_bot_nonpos K u h0.le

/-- **Lemma 4.6** (`main.tex:501–525`): If $\lambda < \|\hat{K}\|_\infty^{-1}$,
then every solution $u \in Y$ to the equation $A[u] = u - \lambda \Gamma[u] = 0$ is isolated
in $Y$. -/
theorem isolated_zeros_doiOpY (K : DoiKernel) {lam : ℝ} (hlam : lam < K.supNorm⁻¹)
    {u : DoiY} (hu : doiOpY K lam u = 0) :
    ∃ U ∈ 𝓝 u, ∀ w ∈ U, doiOpY K lam w = 0 → w = u := by
  have hlam_div : lam < 1 / K.supNorm := by rwa [one_div]
  have hlam_mul : lam * K.supNorm < 1 := (lt_div_iff₀ K.supNorm_pos).mp hlam_div
  let dA : DoiY →L[ℝ] DoiY := 1 - lam • doiGammaFDeriv K u
  have hdA_fderiv : HasFDerivAt (doiOpY K lam) dA u := by
    have h_eq : doiOpY K lam = fun w : DoiY ↦ w - lam • doiGammaY K w := by
      funext w; exact doiOpY_apply K lam w
    rw [h_eq]
    exact (hasFDerivAt_id u).sub ((hasFDerivAt_doiGammaY K u).const_smul lam)
  have hc1 : ContDiff ℝ 1 (doiOpY K lam) :=
    contDiff_id.sub (((contDiff_doiGammaY K).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)).const_smul lam)
  have hdA_strict : HasStrictFDerivAt (doiOpY K lam) dA u :=
    hc1.contDiffAt.hasStrictFDerivAt hdA_fderiv one_ne_zero
  have hcomp : IsCompactOperator (lam • doiGammaFDeriv K u : DoiY → DoiY) :=
    (isCompactOperator_doiGammaFDeriv K u).smul lam
  have hinj : Function.Injective dA :=
    LinearMap.ker_eq_bot.mp (ker_sub_smul_doiGammaFDeriv_eq_bot K u hlam_mul)
  have : FiniteDimensional ℝ (DoiY ⧸ LinearMap.range dA.toLinearMap) :=
    IsCompactOperator.finiteDimensional_quotient_range_one_sub hcomp
  have hbij : Function.Bijective dA :=
    ContinuousLinearMap.bijective_of_injective_of_index_eq_zero dA hinj
      (ContinuousLinearMap.index_one_sub_eq_zero hcomp)
  let e : DoiY ≃L[ℝ] DoiY := ContinuousLinearEquiv.ofBijective dA
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have he_strict : HasStrictFDerivAt (doiOpY K lam) (e : DoiY →L[ℝ] DoiY) u := hdA_strict
  let φ := he_strict.toOpenPartialHomeomorph (doiOpY K lam)
  refine ⟨φ.source, φ.open_source.mem_nhds (he_strict.mem_toOpenPartialHomeomorph_source),
    fun w hw hAw ↦ ?_⟩
  apply φ.injOn hw (he_strict.mem_toOpenPartialHomeomorph_source)
  change doiOpY K lam w = doiOpY K lam u
  rw [hAw, hu]

end Papers.arxiv_1801_03450
