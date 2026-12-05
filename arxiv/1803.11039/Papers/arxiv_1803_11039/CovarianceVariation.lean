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

public import PaperLib.Probability.RoughPath.CovarianceVariation
public import Papers.arxiv_1803_11039.FOUProcess
public import Papers.arxiv_1803_11039.StationaryKernelAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Stationary fOU Covariance Correlation Regimes and Two-Dimensional Variation

This module proves the stochastic covariance identity for `fouStationary1D`, the locally negative
and long-range positive increment correlation regimes (Theorem 3.2), the $2H$-Hölder increment
second-moment and rectangular covariance bounds (Eq. (3.3) and $H = 1/2$ companions), local
two-dimensional $1/(2H)$-variation on $[s_0, s_0 + T_0]^2$ (Proposition 3.3), and global
two-dimensional $1/(2H)$-variation on $[0, T]^2$ with a $T$-independent linear constant (Corollary
3.4) from Section 3.1.1 of Zhongmin Qian and Xingcheng Xu, *"Lévy Area Analysis and Parameter
Estimation for fOU Processes via Non-Geometric Rough Path Theory"* (`arXiv:1803.11039v3`), proved
under standard Lean axioms.

## Source correspondence

* `arXiv:1803.11039v3`, Section 3.1.1 (`fOU_ActaMS.tex:419–426`): `cov_fouStationary1D_eq`,
  `covariance_fouStationary1D_eq`, `cov_fouStationary1D_shift`.
* `arXiv:1803.11039v3`, Section 3.1.1, Theorem 3.2:
  `integral_fouStationary1D_sub_mul_sub_nonpos_of_convexOn`,
  `integral_fouStationary1D_sub_mul_sub_nonpos`,
  `integral_fouStationary1D_sub_mul_sub_nonneg`.
* `arXiv:1803.11039v3`, Section 3.1.1, Eq. (3.3) (`fOU_ActaMS.tex:545–549`):
  `integral_sub_sq_fouStationary1D_eq`, `integral_sub_sq_fouStationary1D_le`,
  `integral_sub_sq_fouStationary1D_half_le`, `abs_rectIncrement_fouStationaryCov_le`,
  `abs_rectIncrement_fouStationaryCov_half_le`.
* `arXiv:1803.11039v3`, Section 3.1.1, Proposition 3.3 (`fOU_ActaMS.tex:572–585`):
  `hasFiniteTwoDimPVar_fouStationary1D_local`, `twoDimPVar_fouStationary1D_local_le`.
* `arXiv:1803.11039v3`, Section 3.1.1, Corollary 3.4 (`fOU_ActaMS.tex:625–633`):
  `hasFiniteTwoDimPVar_fouStationary1D`, `twoDimPVar_fouStationary1D_rpow_le`,
  `hasFiniteTwoDimPVar_fouStationary1D_half`, `twoDimPVar_fouStationary1D_half_le`.

-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Real Topology

/-! ### 1. Time-Domain Covariance Identity for `fouStationary1D` -/

section StochasticCovariance
private lemma integral_exp_sub_Iic_mul_lam {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    lam * ∫ s in Iic t, Real.exp (-lam * (t - s)) = 1 := by
  have hsh : (∫ s in Iic t, Real.exp (-lam * (t - s))) =
      Real.exp (-lam * t) * ∫ s in Iic t, Real.exp (lam * s) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
      rw [← Real.exp_add]; congr 1; ring
  rw [hsh, integral_exp_mul_Iic hlam t, ← mul_div_assoc, ← Real.exp_add,
    show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_div, mul_inv_cancel₀ hlam.ne']
private lemma fouStationary1D_shift_ae {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (u t : ℝ) :
    (fun ω ↦ fouStationary1D σ lam B (u + t) ω) =ᵐ[P]
      fun ω ↦ fouStationary1D σ lam (fun r ω' ↦ B (u + r) ω' - B u ω') t ω := by
  have himg : (fun r : ℝ ↦ u + id r) '' Iic t = Iic (u + t) := by
    ext x
    exact ⟨fun ⟨_, hr, hx⟩ ↦ hx ▸ add_le_add_right hr u,
      fun hx ↦ ⟨x - u, sub_le_iff_le_add'.mpr hx, by simp⟩⟩
  filter_upwards [hB.ae_integrableOn_exp_mul_Iic hlam] with ω hω
  have hint_shift : IntegrableOn (fun r ↦ Real.exp (-lam * (t - r)) * B (u + r) ω) (Iic t) :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Iic t)
      measurableSet_Iic (fun r _ ↦ ((hasDerivAt_id r).const_add u).hasDerivWithinAt)
      (fun x _ y _ (he : u + x = u + y) ↦ by linarith)
      (fun x ↦ Real.exp (-lam * ((u + t) - x)) * B x ω)).mp (himg ▸ hω (u + t))).congr_fun
      (fun r _ ↦ by simp only [id_eq, abs_one, one_smul, show (u + t) - (u + r) = t - r by ring])
      measurableSet_Iic
  have hint_const : IntegrableOn (fun r ↦ Real.exp (-lam * (t - r)) * B u ω) (Iic t) :=
    (((integrableOn_exp_mul_Iic hlam t).const_mul (Real.exp (-lam * t))).congr
      (.of_forall fun r ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)).mul_const (B u ω)
  have hsub_int : (∫ r in Iic t, Real.exp (-lam * (t - r)) * (B (u + r) ω - B u ω)) =
      (∫ r in Iic t, Real.exp (-lam * (t - r)) * B (u + r) ω) -
        (∫ r in Iic t, Real.exp (-lam * (t - r))) * B u ω := by
    rw [setIntegral_congr_fun measurableSet_Iic fun r _ ↦ mul_sub _ _ _,
      integral_sub hint_shift hint_const, integral_mul_const]
  have hshift_eq : (∫ r in Iic t, Real.exp (-lam * (t - r)) * B (u + r) ω) =
      ∫ s in Iic (u + t), Real.exp (-lam * ((u + t) - s)) * B s ω := by
    have hch := integral_image_eq_integral_abs_deriv_smul (s := Iic t) measurableSet_Iic
      (fun r _ ↦ ((hasDerivAt_id r).const_add u).hasDerivWithinAt)
      (fun x _ y _ (he : u + x = u + y) ↦ by linarith)
      (fun x ↦ Real.exp (-lam * ((u + t) - x)) * B x ω)
    rw [himg] at hch; rw [hch]
    exact setIntegral_congr_fun measurableSet_Iic fun r _ ↦ by
      simp only [id_eq, abs_one, one_smul, show (u + t) - (u + r) = t - r by ring]
  rw [fouStationary1D_apply, fouStationary1D_apply, hsub_int, hshift_eq, mul_sub, mul_sub,
    show σ * lam * ((∫ r in Iic t, Real.exp (-lam * (t - r))) * B u ω) =
      σ * B u ω * (lam * ∫ r in Iic t, Real.exp (-lam * (t - r))) by ring,
    integral_exp_sub_Iic_mul_lam hlam t, mul_one]; ring
private lemma lintegral_enorm_exp_mul_twoSidedFBM_le {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) {c : ℝ} (hc : 0 ≤ c) (u v : ℝ) :
    ∫⁻ ω, ‖c * (B u ω * B v ω)‖ₑ ∂P ≤
      ENNReal.ofReal (c * ((|u| ^ (2 * H) + |v| ^ (2 * H)) / 2)) := by
  have hdom : Integrable (fun ω ↦ c * ((B u ω ^ 2 + B v ω ^ 2) / 2)) P :=
    ((((hB.memLp_two u).integrable_sq.add (hB.memLp_two v).integrable_sq).div_const 2).const_mul _)
  calc ∫⁻ ω, ‖c * (B u ω * B v ω)‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (c * ((B u ω ^ 2 + B v ω ^ 2) / 2)) ∂P := lintegral_mono fun ω ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, abs_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (|B u ω| - |B v ω|), sq_abs (B u ω), sq_abs (B v ω)]) hc)
    _ = ENNReal.ofReal (c * ((|u| ^ (2 * H) + |v| ^ (2 * H)) / 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity),
          integral_const_mul, integral_div,
          integral_add (hB.memLp_two u).integrable_sq (hB.memLp_two v).integrable_sq,
          hB.integral_sq u, hB.integral_sq v]
private lemma integrable_exp_mul_twoSidedFBM_prod {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) {lam : ℝ} (hlam : 0 < lam)
    (τ : ℝ) :
    let f₀ : ℝ → Ω → ℝ := fun a ω ↦ Real.exp (-lam * (0 - a)) * B a ω
    let fτ : ℝ → Ω → ℝ := fun b ω ↦ Real.exp (-lam * (τ - b)) * B b ω
    let μ := (volume.restrict (Iic (0 : ℝ))).prod (volume.restrict (Iic τ))
    Integrable (fun abω : (ℝ × ℝ) × Ω ↦ f₀ abω.1.1 abω.2 * fτ abω.1.2 abω.2) (μ.prod P) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro f₀ fτ μ
  let G : (ℝ × ℝ) × Ω → ℝ := fun ⟨⟨a, b⟩, ω⟩ ↦ f₀ a ω * fτ b ω
  have hm : Measurable G :=
    ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub (measurable_fst.comp measurable_fst)))).mul
        (hB.measurable_uncurry.comp (measurable_fst.fst.prodMk measurable_snd))).mul
    ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub (measurable_snd.comp measurable_fst)))).mul
        (hB.measurable_uncurry.comp (measurable_fst.snd.prodMk measurable_snd)))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
  have hstep (ab : ℝ × ℝ) : ∫⁻ ω, ‖G (ab, ω)‖ₑ ∂P ≤
      ENNReal.ofReal (Real.exp (-lam * (0 - ab.1)) * Real.exp (-lam * (τ - ab.2)) *
        ((|ab.1| ^ (2 * H) + |ab.2| ^ (2 * H)) / 2)) := by
    have hGe : (fun ω ↦ ‖G (ab, ω)‖ₑ) = fun ω ↦ ‖(Real.exp (-lam * (0 - ab.1)) *
        Real.exp (-lam * (τ - ab.2))) * (B ab.1 ω * B ab.2 ω)‖ₑ :=
      funext fun ω ↦ by dsimp only [G, f₀, fτ]; rw [mul_mul_mul_comm]
    rw [hGe]; exact lintegral_enorm_exp_mul_twoSidedFBM_le hB (by positivity) ab.1 ab.2
  have h0 : IntegrableOn (fun a ↦ Real.exp (-lam * (0 - a))) (Iic 0) :=
    (integrableOn_exp_mul_Iic hlam 0).congr (.of_forall fun a ↦ by dsimp only; congr 1; ring)
  have hτ0 : IntegrableOn (fun b ↦ Real.exp (-lam * (τ - b))) (Iic τ) :=
    ((integrableOn_exp_mul_Iic hlam τ).const_mul (Real.exp (-lam * τ))).congr
      (.of_forall fun b ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have houter : Integrable (fun ab : ℝ × ℝ ↦ Real.exp (-lam * (0 - ab.1)) *
      Real.exp (-lam * (τ - ab.2)) * ((|ab.1| ^ (2 * H) + |ab.2| ^ (2 * H)) / 2)) μ :=
    ((((integrableOn_exp_rpow_Iic hB.hurst_pos hB.hurst_le_one hlam 0).mul_prod hτ0).add
      (h0.mul_prod (integrableOn_exp_rpow_Iic hB.hurst_pos hB.hurst_le_one hlam τ))).div_const
      2).congr (.of_forall fun ⟨a, b⟩ ↦ by dsimp only [Pi.add_apply]; ring)
  exact (lintegral_mono hstep).trans_lt
    ((lintegral_congr fun ab ↦ (Real.eNorm_eq_ofReal (by positivity)).symm).trans_lt houter.2)

/-- **Time-domain covariance identity for `fouStationary1D`**: for any two-sided fBM `B` with
$0 < H \le 1$ and $\lambda > 0$, $\mathbb{E}[\bar X_s \bar X_t] = r(t - s)$ for all
$s, t \in \mathbb{R}$. -/
theorem cov_fouStationary1D_eq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (s t : ℝ) :
    ∫ ω, fouStationary1D σ lam B s ω * fouStationary1D σ lam B t ω ∂P =
      fouStationaryCov H σ lam (t - s) := by
  by_cases hσ0 : σ = 0
  · subst hσ0; simp [fouStationary1D_apply, fouStationaryCov_apply]
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let B' : ℝ → Ω → ℝ := fun r ω ↦ B (s + r) ω - B s ω
  have hB' : IsTwoSidedFBM H B' P := hB.shift s
  have hae : (fun ω ↦ fouStationary1D σ lam B s ω * fouStationary1D σ lam B t ω) =ᵐ[P]
      fun ω ↦ fouStationary1D σ lam B' 0 ω * fouStationary1D σ lam B' (t - s) ω := by
    have h0 := fouStationary1D_shift_ae hB σ hlam s 0
    have h1 := fouStationary1D_shift_ae hB σ hlam s (t - s)
    simp only [add_zero, add_sub_cancel] at h0 h1; exact h0.mul h1
  rw [integral_congr_ae hae]
  let τ : ℝ := t - s
  let f₀ : ℝ → Ω → ℝ := fun a ω ↦ Real.exp (-lam * (0 - a)) * B' a ω
  let fτ : ℝ → Ω → ℝ := fun b ω ↦ Real.exp (-lam * (τ - b)) * B' b ω
  have hFub_Bτ : (∫ ω, B' τ ω * (∫ a in Iic (0 : ℝ), f₀ a ω) ∂P) =
      ∫ a in Iic (0 : ℝ), ∫ ω, B' τ ω * f₀ a ω ∂P := by
    let F : ℝ → Ω → ℝ := fun a ω ↦ Real.exp (-lam * (0 - a)) * (B' τ ω * B' a ω)
    have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Iic 0)).prod P) := by
      have hm : Measurable (Function.uncurry F) :=
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.sub measurable_fst))).mul
          (((hB'.measurable_eval τ).comp measurable_snd).mul hB'.measurable_uncurry)
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
      have hhw : IntegrableOn (fun a ↦ Real.exp (-lam * (0 - a))) (Iic 0) :=
        (integrableOn_exp_mul_Iic hlam 0).congr (.of_forall fun a ↦ by dsimp only; congr 1; ring)
      have houter : IntegrableOn (fun a ↦ Real.exp (-lam * (0 - a)) *
          ((|τ| ^ (2 * H) + |a| ^ (2 * H)) / 2)) (Iic 0) :=
        (((hhw.const_mul (|τ| ^ (2 * H))).add
          (integrableOn_exp_rpow_Iic hB'.hurst_pos hB'.hurst_le_one hlam 0)).div_const 2).congr
          (.of_forall fun a ↦ by dsimp only [Pi.add_apply]; ring)
      exact (lintegral_mono fun a ↦
        lintegral_enorm_exp_mul_twoSidedFBM_le hB' (Real.exp_nonneg _) τ a).trans_lt
        houter.setLIntegral_lt_top
    have hs_eq : (fun ω ↦ B' τ ω * ∫ a in Iic 0, f₀ a ω) = fun ω ↦ ∫ a in Iic 0, F a ω :=
      funext fun ω ↦ by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Iic fun a _ ↦ by dsimp [F, f₀]; ring
    rw [hs_eq, ← integral_integral_swap hF_int]
    exact setIntegral_congr_fun measurableSet_Iic fun a _ ↦
      integral_congr_ae (.of_forall fun ω ↦ by dsimp [F, f₀]; ring)
  have hFub_prod : ∫ ω, (∫ a in Iic 0, f₀ a ω) * (∫ b in Iic τ, fτ b ω) ∂P =
      ∫ a in Iic 0, ∫ b in Iic τ, ∫ ω, f₀ a ω * fτ b ω ∂P := by
    let μ := (volume.restrict (Iic (0 : ℝ))).prod (volume.restrict (Iic τ))
    let G : (ℝ × ℝ) × Ω → ℝ := fun ⟨⟨a, b⟩, ω⟩ ↦ f₀ a ω * fτ b ω
    have hG_int : Integrable G (μ.prod P) := integrable_exp_mul_twoSidedFBM_prod hB' hlam τ
    have hprod_id : (∫ ω, (∫ a in Iic 0, f₀ a ω) * (∫ b in Iic τ, fτ b ω) ∂P) =
        ∫ ω, ∫ ab, G (ab, ω) ∂μ ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hB'.ae_integrableOn_exp_mul_Iic hlam] with ω hω
      have hω₀ : Integrable (fun a ↦ f₀ a ω) (volume.restrict (Iic 0)) := hω 0
      have hωτ : Integrable (fun b ↦ fτ b ω) (volume.restrict (Iic τ)) := hω τ
      rw [← integral_prod_mul (μ := volume.restrict (Iic (0 : ℝ)))
        (ν := volume.restrict (Iic τ)) (fun a ↦ f₀ a ω) (fun b ↦ fτ b ω)]
    rw [hprod_id, ← integral_integral_swap (f := fun ab ω ↦ G (ab, ω)) hG_int,
      integral_prod _ hG_int.integral_prod_left]
  have hmem (t' : ℝ) : MemLp (fun ω ↦ ∫ r in Iic t', Real.exp (-lam * (t' - r)) * B' r ω) 2 P := by
    have hmul : MemLp (fun ω ↦ σ * lam *
        ∫ r in Iic t', Real.exp (-lam * (t' - r)) * B' r ω) 2 P := by
      rw [show (fun ω ↦ σ * lam * ∫ r in Iic t', Real.exp (-lam * (t' - r)) * B' r ω) =
          fun ω ↦ σ * B' t' ω - fouStationary1D σ lam B' t' ω from funext fun ω ↦ by
        simp only [fouStationary1D_apply]; ring]
      exact ((hB'.memLp_two t').const_mul σ).sub (hB'.memLp_fouStationary1D σ hlam t')
    rw [show (fun ω ↦ ∫ r in Iic t', Real.exp (-lam * (t' - r)) * B' r ω) =
        fun ω ↦ (σ * lam)⁻¹ * (σ * lam * ∫ r in Iic t', Real.exp (-lam * (t' - r)) * B' r ω)
      from funext fun ω ↦ by rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hσ0 hlam.ne'), one_mul]]
    exact hmul.const_mul (σ * lam)⁻¹
  have hexp_prod : (fun ω ↦ fouStationary1D σ lam B' 0 ω * fouStationary1D σ lam B' τ ω) =
      fun ω ↦ -(σ ^ 2 * lam) * (B' τ ω * ∫ a in Iic 0, f₀ a ω) +
        (σ ^ 2 * lam ^ 2) * ((∫ a in Iic 0, f₀ a ω) * ∫ b in Iic τ, fτ b ω) :=
    funext fun ω ↦ by simp only [fouStationary1D_apply, hB'.eval_zero ω, f₀, fτ]; ring
  have hint1 : (∫ a in Iic 0, ∫ ω, B' τ ω * f₀ a ω ∂P) =
      ∫ a in Iic 0, Real.exp (lam * a) * twoSidedFBMCov H a τ :=
    setIntegral_congr_fun measurableSet_Iic fun a _ ↦ by
      rw [show (fun ω ↦ B' τ ω * f₀ a ω) = fun ω ↦ Real.exp (-lam * (0 - a)) *
          (B' τ ω * B' a ω) from funext fun ω ↦ by dsimp [f₀]; ring,
        integral_const_mul, hB'.cov_eval τ a, twoSidedFBMCov_symm,
        show -lam * (0 - a) = lam * a by ring]
  have hint2 : (∫ a in Iic 0, ∫ b in Iic τ, ∫ ω, f₀ a ω * fτ b ω ∂P) =
      ∫ a in Iic 0, ∫ b in Iic τ, Real.exp (lam * a - lam * (τ - b)) * twoSidedFBMCov H a b :=
    setIntegral_congr_fun measurableSet_Iic fun a _ ↦
      setIntegral_congr_fun measurableSet_Iic fun b _ ↦ by
        rw [show (fun ω ↦ f₀ a ω * fτ b ω) = fun ω ↦
            (Real.exp (-lam * (0 - a)) * Real.exp (-lam * (τ - b))) * (B' a ω * B' b ω)
            from funext fun ω ↦ by dsimp [f₀, fτ]; ring,
          integral_const_mul, hB'.cov_eval a b, ← Real.exp_add,
          show -lam * (0 - a) + -lam * (τ - b) = lam * a - lam * (τ - b) by ring]
  have hi1 : Integrable (fun ω ↦ -(σ ^ 2 * lam) * (B' τ ω * ∫ a in Iic 0, f₀ a ω)) P :=
    ((hB'.memLp_two τ).integrable_mul (hmem 0)).const_mul _
  have hi2 : Integrable
      (fun ω ↦ (σ ^ 2 * lam ^ 2) * ((∫ a in Iic 0, f₀ a ω) * ∫ b in Iic τ, fτ b ω)) P :=
    ((hmem 0).integrable_mul (hmem τ)).const_mul _
  rw [hexp_prod, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    hFub_Bτ, hFub_prod, hint1, hint2]
  have hker := fouStationaryCov_eq_double_integral hB'.hurst_pos σ hlam τ; dsimp only at hker
  have hk0 : ∀ u : ℝ, (1 / 2 : ℝ) * (|0| ^ (2 * H) + |u| ^ (2 * H) - |u - 0| ^ (2 * H)) = 0 :=
    fun u ↦ by
      rw [abs_zero, Real.zero_rpow (by linarith [hB'.hurst_pos] : 2 * H ≠ 0), sub_zero, zero_add,
        sub_self, mul_zero]
  have hker0 : (∫ u in Iic τ, Real.exp (-lam * (τ - u)) *
      ((1 / 2 : ℝ) * (|0| ^ (2 * H) + |u| ^ (2 * H) - |u - 0| ^ (2 * H)))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ by rw [hk0 u, mul_zero]
  rw [hk0 τ, hker0, mul_zero, sub_zero] at hker; simp_rw [twoSidedFBMCov_apply]; linarith

/-- **Shift-stationarity of the cross-moment** of `fouStationary1D`:
$\mathbb{E}[\bar X_s \bar X_{s+t}] = r(t)$ for all $s, t \in \mathbb{R}$. -/
theorem cov_fouStationary1D_shift {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (s t : ℝ) :
    ∫ ω, fouStationary1D σ lam B s ω * fouStationary1D σ lam B (s + t) ω ∂P =
      fouStationaryCov H σ lam t := by
  simpa only [add_sub_cancel_left] using cov_fouStationary1D_eq hB σ hlam s (s + t)

/-- **Second moment of `fouStationary1D`**: $\mathbb{E}[\bar X_t^2] = r(0)$ for all
$t \in \mathbb{R}$. -/
theorem integral_sq_fouStationary1D_eq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫ ω, fouStationary1D σ lam B t ω ^ 2 ∂P = fouStationaryCov H σ lam 0 := by
  simpa only [sq, sub_self] using cov_fouStationary1D_eq hB σ hlam t t

/-- **Covariance identity for `fouStationary1D`**:
$\mathrm{Cov}(\bar X_s, \bar X_t) = r(t - s)$ for all $s, t \in \mathbb{R}$. -/
theorem covariance_fouStationary1D_eq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (s t : ℝ) :
    cov[fouStationary1D σ lam B s, fouStationary1D σ lam B t; P] =
      fouStationaryCov H σ lam (t - s) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rw [covariance_eq_sub (hB.memLp_fouStationary1D σ hlam s) (hB.memLp_fouStationary1D σ hlam t),
    hB.integral_fouStationary1D σ hlam s, hB.integral_fouStationary1D σ hlam t, mul_zero, sub_zero]
  exact cov_fouStationary1D_eq hB σ hlam s t

end StochasticCovariance

/-! ### 2. Theorem 3.2: Locally Negative and Long-Range Positive Correlation Regimes -/

section CorrelationRegimes
private lemma convexOn_sub_add_le {S : Set ℝ} {r : ℝ → ℝ} (hconv : ConvexOn ℝ S r)
    {a b c d : ℝ} (ha : a ∈ S) (hd : d ∈ S) (hab : a ≤ b) (hac : a ≤ c) (hbd : b ≤ d)
    (hcd : c ≤ d) (heq : b + c = a + d) : r b + r c ≤ r a + r d := by
  have hL : 0 ≤ d - a := by linarith
  rcases hL.eq_or_lt with h0 | hpos
  · rw [show b = a by linarith, show c = a by linarith, show d = a by linarith]
  · let θ : ℝ := (d - b) / (d - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one hpos]; linarith
    have hA := hconv.2 ha hd hθ0 hθ1 (by ring)
    have hB := hconv.2 ha hd hθ1 hθ0 (by ring)
    simp only [smul_eq_mul] at hA hB
    have hda : d - a ≠ 0 := hpos.ne'
    have hp1 : θ * a + (1 - θ) * d = b := by dsimp [θ]; field_simp; ring
    have hp2 : (1 - θ) * a + θ * d = c := by linarith
    rw [hp1] at hA; rw [hp2] at hB; linarith
private lemma convexOn_rectIncrement_fouCov_nonpos {H σ lam T₀ : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 T₀) (fouStationaryCov H σ lam))
    {s₀ t₁ t₂ t₃ t₄ : ℝ} (hs : s₀ ≤ t₁) (ht12 : t₁ ≤ t₂) (ht23 : t₂ ≤ t₃) (ht34 : t₃ ≤ t₄)
    (ht4 : t₄ ≤ s₀ + T₀) :
    RoughPath.rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
      (t₁, t₂) (t₃, t₄) ≤ 0 := by
  rw [RoughPath.rectIncrement_apply]
  have h := convexOn_sub_add_le hconv ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (a := t₃ - t₂) (b := t₄ - t₂) (c := t₃ - t₁) (d := t₄ - t₁)
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  dsimp only; linarith
private lemma concaveOn_rectIncrement_fouCov_nonneg {H σ lam T₁ : ℝ}
    (hconc : ConcaveOn ℝ (Ici T₁) (fouStationaryCov H σ lam))
    {t₁ t₂ t₃ t₄ : ℝ} (ht12 : t₁ ≤ t₂) (ht34 : t₃ ≤ t₄) (hgap : T₁ ≤ t₃ - t₂) :
    0 ≤ RoughPath.rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
      (t₁, t₂) (t₃, t₄) := by
  rw [RoughPath.rectIncrement_apply]
  have h := convexOn_sub_add_le hconc.neg (Set.mem_Ici.mpr hgap) (Set.mem_Ici.mpr (by linarith))
    (a := t₃ - t₂) (b := t₄ - t₂) (c := t₃ - t₁) (d := t₄ - t₁)
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  dsimp only [Pi.neg_apply] at h ⊢; linarith
private lemma integral_sub_mul_sub_fouStationary1D_eq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (t₁ t₂ t₃ t₄ : ℝ) :
    ∫ ω, (fouStationary1D σ lam B t₂ ω - fouStationary1D σ lam B t₁ ω) *
        (fouStationary1D σ lam B t₄ ω - fouStationary1D σ lam B t₃ ω) ∂P =
      RoughPath.rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
        (t₁, t₂) (t₃, t₄) := by
  let p (u v : ℝ) (ω : Ω) : ℝ := fouStationary1D σ lam B u ω * fouStationary1D σ lam B v ω
  have hm (u v : ℝ) : Integrable (p u v) P :=
    (hB.memLp_fouStationary1D σ hlam u).integrable_mul (hB.memLp_fouStationary1D σ hlam v)
  calc _ = ∫ ω, ((p t₂ t₄ ω - p t₁ t₄ ω) - p t₂ t₃ ω) + p t₁ t₃ ω ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only [p]; ring)
    _ = (∫ ω, (p t₂ t₄ ω - p t₁ t₄ ω) - p t₂ t₃ ω ∂P) + ∫ ω, p t₁ t₃ ω ∂P :=
          integral_add (((hm t₂ t₄).sub (hm t₁ t₄)).sub (hm t₂ t₃)) (hm t₁ t₃)
    _ = ((∫ ω, p t₂ t₄ ω - p t₁ t₄ ω ∂P) - ∫ ω, p t₂ t₃ ω ∂P) + ∫ ω, p t₁ t₃ ω ∂P := by
          rw [integral_sub (f := fun ω ↦ p t₂ t₄ ω - p t₁ t₄ ω) (g := p t₂ t₃)
            ((hm t₂ t₄).sub (hm t₁ t₄)) (hm t₂ t₃)]
    _ = ((∫ ω, p t₂ t₄ ω ∂P - ∫ ω, p t₁ t₄ ω ∂P) - ∫ ω, p t₂ t₃ ω ∂P) + ∫ ω, p t₁ t₃ ω ∂P := by
          rw [integral_sub (hm t₂ t₄) (hm t₁ t₄)]
    _ = RoughPath.rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
          (t₁, t₂) (t₃, t₄) := by
          simp only [p, cov_fouStationary1D_eq hB σ hlam, RoughPath.rectIncrement_apply]

/-- **Theorem 3.2(i) (parametric convexity form)**: whenever `fouStationaryCov H σ lam` is
convex on `[0, T₀]`, disjoint increments of `fouStationary1D` inside any window `[s₀, s₀ + T₀]`
are nonpositively correlated (`σ` unrestricted). -/
theorem integral_fouStationary1D_sub_mul_sub_nonpos_of_convexOn {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam T₀ : ℝ}
    (hlam : 0 < lam) (hconv : ConvexOn ℝ (Icc 0 T₀) (fouStationaryCov H σ lam))
    {s₀ t₁ t₂ t₃ t₄ : ℝ} (hs : s₀ ≤ t₁) (ht12 : t₁ ≤ t₂) (ht23 : t₂ ≤ t₃) (ht34 : t₃ ≤ t₄)
    (ht4 : t₄ ≤ s₀ + T₀) :
    ∫ ω, (fouStationary1D σ lam B t₂ ω - fouStationary1D σ lam B t₁ ω) *
      (fouStationary1D σ lam B t₄ ω - fouStationary1D σ lam B t₃ ω) ∂P ≤ 0 := by
  rw [integral_sub_mul_sub_fouStationary1D_eq hB σ hlam t₁ t₂ t₃ t₄]
  exact convexOn_rectIncrement_fouCov_nonpos hconv hs ht12 ht23 ht34 ht4

/-- **Theorem 3.2(i) (locally negative correlation)**: for
$0 < H < 1/2$, $\lambda > 0$, $\sigma \ne 0$, there exists $T_0 > 0$ such that disjoint increments
on any window $[s_0, s_0 + T_0]$ are nonpositively correlated. -/
theorem integral_fouStationary1D_sub_mul_sub_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoSidedFBM H B P) {σ : ℝ} (hσ : σ ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ T₀ > 0, ∀ {s₀ t₁ t₂ t₃ t₄ : ℝ},
      s₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ t₄ → t₄ ≤ s₀ + T₀ →
      ∫ ω, (fouStationary1D σ lam B t₂ ω - fouStationary1D σ lam B t₁ ω) *
        (fouStationary1D σ lam B t₄ ω - fouStationary1D σ lam B t₃ ω) ∂P ≤ 0 := by
  obtain ⟨T₀, _, hT₀, _, _, _, _, hconv, _⟩ :=
    exists_convex_concave_fouStationaryCov hH0 hH1 hσ hlam
  exact ⟨T₀, hT₀, fun hs h12 h23 h34 ht4 ↦
    integral_fouStationary1D_sub_mul_sub_nonpos_of_convexOn hB σ hlam hconv hs h12 h23 h34 ht4⟩

/-- **Theorem 3.2(ii) (long-range positive correlation)**: for
$0 < H < 1/2$, $\lambda > 0$, $\sigma \ne 0$, there exists $T_1 > 0$ such that disjoint
increments separated by $t_3 - t_2 > T_1$ are nonnegatively correlated. -/
theorem integral_fouStationary1D_sub_mul_sub_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoSidedFBM H B P) {σ : ℝ} (hσ : σ ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ T₁ > 0, ∀ {t₁ t₂ t₃ t₄ : ℝ},
      0 ≤ t₁ → t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → T₁ < t₃ - t₂ →
      0 ≤ ∫ ω, (fouStationary1D σ lam B t₂ ω - fouStationary1D σ lam B t₁ ω) *
        (fouStationary1D σ lam B t₄ ω - fouStationary1D σ lam B t₃ ω) ∂P := by
  obtain ⟨T₀, T₁, hT₀, hT01, _, _, _, _, hconc, _⟩ :=
    exists_convex_concave_fouStationaryCov hH0 hH1 hσ hlam
  refine ⟨T₁, hT₀.trans hT01, fun _ h12 _ h34 hgap ↦ ?_⟩
  rw [integral_sub_mul_sub_fouStationary1D_eq hB σ hlam _ _ _ _]
  exact concaveOn_rectIncrement_fouCov_nonneg hconc h12.le h34.le hgap.le

end CorrelationRegimes

/-! ### 3. Proposition 3.3: Increment $L^2$ Modulus and Rectangular Covariance Bounds -/

section HolderAndRectIncrement

/-- Exact second moment identity for increments of `fouStationary1D`:
$\mathbb{E}[(\bar X_t - \bar X_s)^2] = 2(r(0) - r(|t - s|))$ for all $s, t \in \mathbb{R}$. -/
theorem integral_sub_sq_fouStationary1D_eq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (s t : ℝ) :
    ∫ ω, (fouStationary1D σ lam B t ω - fouStationary1D σ lam B s ω) ^ 2 ∂P =
      2 * (fouStationaryCov H σ lam 0 - fouStationaryCov H σ lam |t - s|) := by
  let p (u v : ℝ) (ω : Ω) : ℝ := fouStationary1D σ lam B u ω * fouStationary1D σ lam B v ω
  have hm (u v : ℝ) : Integrable (p u v) P :=
    (hB.memLp_fouStationary1D σ hlam u).integrable_mul (hB.memLp_fouStationary1D σ hlam v)
  calc _ = ∫ ω, (p t t ω + p s s ω) - 2 * p s t ω ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only [p]; ring)
    _ = (∫ ω, p t t ω + p s s ω ∂P) - ∫ ω, 2 * p s t ω ∂P :=
          integral_sub ((hm t t).add (hm s s)) ((hm s t).const_mul 2)
    _ = (∫ ω, p t t ω ∂P + ∫ ω, p s s ω ∂P) - 2 * ∫ ω, p s t ω ∂P := by
          rw [integral_add (hm t t) (hm s s), integral_const_mul]
    _ = 2 * (fouStationaryCov H σ lam 0 - fouStationaryCov H σ lam |t - s|) := by
          simp only [p, cov_fouStationary1D_eq hB σ hlam, sub_self, fouStationaryCov_abs]; ring

/-- **Eq. (3.3) (`fOU_ActaMS.tex:546–548`)**: for $0 < H < 1/2$ and $\lambda > 0$, there exists
$C_H \ge 0$ (depending only on $H, \sigma, \lambda$) such that
$\mathbb{E}[(\bar X_t - \bar X_s)^2] \le C_H |t - s|^{2H}$ for all $s, t \in \mathbb{R}$. -/
theorem integral_sub_sq_fouStationary1D_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C_H ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω},
      IsTwoSidedFBM H B P → ∀ s t : ℝ,
      ∫ ω, (fouStationary1D σ lam B t ω - fouStationary1D σ lam B s ω) ^ 2 ∂P ≤
        C_H * |t - s| ^ (2 * H) := by
  obtain ⟨C, hC0, hC⟩ := holder_fouStationaryCov_real hH0 hH1 σ hlam
  refine ⟨2 * C, by positivity, fun hB s t ↦ ?_⟩
  rw [integral_sub_sq_fouStationary1D_eq hB σ hlam s t]
  have h0 := hC |t - s| 0
  rw [zero_sub, abs_neg, abs_abs] at h0; linarith [(le_abs_self _).trans h0]

/-- Companion increment second-moment bound at the Brownian parameter $H = 1 / 2$:
$\mathbb{E}[(\bar X_t - \bar X_s)^2] \le \sigma^2 |t - s|$ for all $s, t \in \mathbb{R}$. -/
theorem integral_sub_sq_fouStationary1D_half_le {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM (1 / 2) B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) :
    ∫ ω, (fouStationary1D σ lam B t ω - fouStationary1D σ lam B s ω) ^ 2 ∂P ≤
      σ ^ 2 * |t - s| := by
  rw [integral_sub_sq_fouStationary1D_eq hB σ hlam s t, fouStationaryCov_one_half σ hlam 0,
    fouStationaryCov_one_half σ hlam |t - s|, abs_zero, mul_zero, Real.exp_zero, mul_one, abs_abs]
  have hexp : 1 - Real.exp (-lam * |t - s|) ≤ lam * |t - s| := by
    linarith [Real.add_one_le_exp (-lam * |t - s|)]
  calc 2 * (σ ^ 2 / (2 * lam) - σ ^ 2 / (2 * lam) * Real.exp (-lam * |t - s|))
      = (σ ^ 2 / lam) * (1 - Real.exp (-lam * |t - s|)) := by field_simp [hlam.ne']
    _ ≤ (σ ^ 2 / lam) * (lam * |t - s|) :=
        mul_le_mul_of_nonneg_left hexp (div_nonneg (sq_nonneg σ) hlam.le)
    _ = σ ^ 2 * |t - s| := by field_simp [hlam.ne']
private lemma abs_rectIncrement_fouStationaryCov_pure {H σ lam C : ℝ} (hH0 : 0 < H) (hC : 0 ≤ C)
    (hbd : ∀ s t : ℝ, |fouStationaryCov H σ lam t - fouStationaryCov H σ lam s| ≤
      C * |t - s| ^ (2 * H))
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    |RoughPath.rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
      (u₁, u₂) (v₁, v₂)| ≤ (2 * C) * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H) := by
  let g : ℝ → ℝ := fun τ ↦ 2 * (fouStationaryCov H σ lam 0 - fouStationaryCov H σ lam τ)
  have hReq : (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1)) =
      fun uv : ℝ × ℝ ↦ (1 / 2 : ℝ) * (fouStationaryCov H σ lam 0 +
        fouStationaryCov H σ lam 0 - g |uv.1 - uv.2|) := funext fun uv ↦ by
    rw [show uv.2 - uv.1 = -(uv.1 - uv.2) by ring, fouStationaryCov_neg, ← fouStationaryCov_abs]
    dsimp only [g]; ring
  have hlip : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → |g a - g b| ≤ (2 * C) * |a - b| ^ (2 * H) := by
    intro a b _ _
    have hCab := hbd a b; rw [abs_sub_comm b a] at hCab
    rw [show g a - g b = 2 * (fouStationaryCov H σ lam b - fouStationaryCov H σ lam a) by
      dsimp only [g]; ring, abs_mul, abs_of_nonneg zero_le_two]
    exact (mul_le_mul_of_nonneg_left hCab zero_le_two).trans_eq (by ring)
  rw [hReq]
  exact RoughPath.abs_rectIncrement_half_sub_le (v := fun _ ↦ fouStationaryCov H σ lam 0)
    (g := g) hH0 (mul_nonneg zero_le_two hC) hlip hu hv
private lemma rectCov_eq_fouCovRect {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ → Ω → ℝ}
    {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P) =
      fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1) :=
  funext fun uv ↦ cov_fouStationary1D_eq hB σ hlam uv.1 uv.2

/-- Rectangular increment bound for the stationary fOU covariance kernel in $0 < H < 1/2$:
$|\mathbb{E}[(\bar X_{u_2} - \bar X_{u_1})(\bar X_{v_2} - \bar X_{v_1})]| \le
C \min(u_2 - u_1, v_2 - v_1)^{2H}$. -/
theorem abs_rectIncrement_fouStationaryCov_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω},
      IsTwoSidedFBM H B P →
      ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |RoughPath.rectIncrement
        (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P)
        (u₁, u₂) (v₁, v₂)| ≤ C * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H) := by
  obtain ⟨C, hC0, hC⟩ := holder_fouStationaryCov_real hH0 hH1 σ hlam
  refine ⟨2 * C, by positivity, fun {Ω} _ {B P} hB {u₁ u₂ v₁ v₂} hu hv ↦ ?_⟩
  rw [rectCov_eq_fouCovRect hB σ hlam]
  exact abs_rectIncrement_fouStationaryCov_pure hH0 hC0 hC hu hv

/-- Rectangular increment bound for the stationary OU covariance kernel at $H = 1 / 2$:
$|\mathbb{E}[(\bar X_{u_2} - \bar X_{u_1})(\bar X_{v_2} - \bar X_{v_1})]| \le
\sigma^2 \min(u_2 - u_1, v_2 - v_1)$. -/
theorem abs_rectIncrement_fouStationaryCov_half_le {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM (1 / 2) B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    |RoughPath.rectIncrement
      (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P)
      (u₁, u₂) (v₁, v₂)| ≤ σ ^ 2 * min (u₂ - u₁) (v₂ - v₁) := by
  have hlip : ∀ s t : ℝ, |fouStationaryCov (1 / 2) σ lam t - fouStationaryCov (1 / 2) σ lam s| ≤
      (σ ^ 2 / 2) * |t - s| ^ (2 * (1 / 2 : ℝ)) := fun s t ↦ by
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      fouStationaryCov_one_half σ hlam t, fouStationaryCov_one_half σ hlam s,
      ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg σ) (by positivity))]
    have hexp : |Real.exp (-lam * |t|) - Real.exp (-lam * |s|)| ≤ lam * |(|t| - |s|)| := by
      have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
        (f' := Real.exp) (s := Iic 0) (x := -lam * |s|) (y := -lam * |t|)
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]; exact Real.exp_le_one_iff.mpr hx)
        (convex_Iic 0) (mem_Iic.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
          (abs_nonneg s)))
        (mem_Iic.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (abs_nonneg t)))
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        show -lam * |t| - -lam * |s| = -(lam * (|t| - |s|)) by ring,
        abs_neg, abs_mul, abs_of_pos hlam] at hl
    calc σ ^ 2 / (2 * lam) * |Real.exp (-lam * |t|) - Real.exp (-lam * |s|)|
        ≤ σ ^ 2 / (2 * lam) * (lam * |t - s|) := mul_le_mul_of_nonneg_left
            (hexp.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub t s) hlam.le))
            (by positivity)
      _ = σ ^ 2 / 2 * |t - s| := by field_simp [hlam.ne']
  rw [rectCov_eq_fouCovRect hB σ hlam]
  simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
    show 2 * (σ ^ 2 / 2) = σ ^ 2 by ring] using
    abs_rectIncrement_fouStationaryCov_pure (by norm_num : (0 : ℝ) < 1 / 2) (by positivity)
      hlip hu hv

end HolderAndRectIncrement

/-! ### 4. Proposition 3.3: Local Two-Dimensional $1 / (2H)$-Variation on $[s_0, s_0 + T_0]^2$ -/

section LocalTwoDimPVar
private lemma disj_rectIncrement_nonpos_of_convexOn {H σ lam T₀ s t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 T₀) (fouStationaryCov H σ lam)) {s₀ : ℝ}
    (hs : s₀ ≤ s) (ht : t ≤ s₀ + T₀) :
    ∀ u₁ ∈ Icc s t, ∀ u₂ ∈ Icc s t, u₁ ≤ u₂ →
      ∀ v₁ ∈ Icc s t, ∀ v₂ ∈ Icc s t, v₁ ≤ v₂ → (u₂ ≤ v₁ ∨ v₂ ≤ u₁) →
      RoughPath.rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
        (u₁, u₂) (v₁, v₂) ≤ 0 := by
  intro u₁ hu1 u₂ hu2 hu v₁ hv1 v₂ hv2 hv hdisj
  rcases hdisj with huv | hvu
  · exact convexOn_rectIncrement_fouCov_nonpos hconv (hs.trans hu1.1) hu huv hv (hv2.2.trans ht)
  · rw [RoughPath.rectIncrement_symm (fun x y ↦ by
      dsimp only; rw [show y - x = -(x - y) by ring, fouStationaryCov_neg])]
    exact convexOn_rectIncrement_fouCov_nonpos hconv (hs.trans hv1.1) hv hvu hu (hu2.2.trans ht)
private lemma rectCov_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ}
    {P : Measure Ω} (lam : ℝ) :
    (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D 0 lam B uv.1 ω * fouStationary1D 0 lam B uv.2 ω ∂P) =
      0 :=
  funext fun uv ↦ by simp [fouStationary1D_apply]

/-- **Proposition 3.3 (finiteness)**: for $0 < H < 1/2$ and $\lambda > 0$,
there exists $T_0 > 0$ (depending only on $H, \sigma, \lambda$) such that for every base point
$s_0 \in \mathbb{R}$ and every two-sided fBM $B$, the stationary fOU covariance kernel has finite
two-dimensional $1 / (2H)$-variation on $[s_0, s_0 + T_0]^2$. -/
theorem hasFiniteTwoDimPVar_fouStationary1D_local {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ T₀ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω},
      IsTwoSidedFBM H B P → ∀ s₀ : ℝ,
      RoughPath.HasFiniteTwoDimPVar (1 / (2 * H))
        (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P)
        s₀ (s₀ + T₀) s₀ (s₀ + T₀) := by
  by_cases hσ : σ = 0
  · refine ⟨1, zero_lt_one, fun {Ω} _ {B P} _ s₀ ↦ ?_⟩; subst hσ
    rw [rectCov_zero_eq_zero, RoughPath.hasFiniteTwoDimPVar_iff,
      RoughPath.twoDimEPVar_zero (by positivity)]
    exact ENNReal.zero_ne_top
  · obtain ⟨T₀, _, hT₀, _, _, _, _, hconv, _⟩ :=
      exists_convex_concave_fouStationaryCov hH0 hH1 hσ hlam
    obtain ⟨C₀, hC₀, hinc⟩ := abs_rectIncrement_fouStationaryCov_le hH0 hH1 σ hlam
    refine ⟨T₀, hT₀, fun {Ω} _ {B P} hB s₀ ↦ ?_⟩
    rw [rectCov_eq_fouCovRect hB σ hlam]
    exact RoughPath.hasFiniteTwoDimPVar_of_nonpos_disjoint hH0 hH1.le hC₀
      (disj_rectIncrement_nonpos_of_convexOn hconv le_rfl le_rfl)
      fun u₁ _ u₂ _ hu v₁ _ v₂ _ hv ↦ by
        simpa only [rectCov_eq_fouCovRect hB σ hlam] using hinc hB hu hv

/-- **Proposition 3.3 (quantitative local bound)**: for $0 < H < 1/2$ and
$\lambda > 0$, there exist constants $C > 0$ and $T_0 > 0$ (depending only on $H, \sigma, \lambda$)
such that for every $s_0 \in \mathbb{R}$, every two-sided fBM $B$, and all $s, t \in
[s_0, s_0 + T_0]$ with $s \le t$,
$V_{1/(2H)}(R_{\bar X}; [s, t]^2) \le C (t - s)^{2H}$. -/
theorem twoDimPVar_fouStationary1D_local_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∃ T₀ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω},
      IsTwoSidedFBM H B P → ∀ {s₀ s t : ℝ},
      s ∈ Icc s₀ (s₀ + T₀) → t ∈ Icc s₀ (s₀ + T₀) → s ≤ t →
      RoughPath.twoDimPVar (1 / (2 * H))
        (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P)
        s t s t ≤ C * (t - s) ^ (2 * H) := by
  by_cases hσ : σ = 0
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {Ω} _ {B P} _ {s₀ s t} _ _ hst ↦ ?_⟩; subst hσ
    rw [rectCov_zero_eq_zero, RoughPath.twoDimPVar_zero (by positivity), one_mul]
    exact Real.rpow_nonneg (sub_nonneg.mpr hst) (2 * H)
  · obtain ⟨T₀, _, hT₀, _, _, _, _, hconv, _⟩ :=
      exists_convex_concave_fouStationaryCov hH0 hH1 hσ hlam
    obtain ⟨C₀, hC₀, hinc⟩ := abs_rectIncrement_fouStationaryCov_le hH0 hH1 σ hlam
    let K : ℝ := (6 * C₀ ^ (1 / (2 * H))) ^ (2 * H)
    refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), T₀, hT₀,
      fun {Ω} _ {B P} hB {s₀ s t} hs ht hst ↦ ?_⟩
    rw [rectCov_eq_fouCovRect hB σ hlam]
    have hbd := RoughPath.twoDimPVar_rpow_le_of_nonpos_disjoint hH0 hH1.le hst hC₀
      (disj_rectIncrement_nonpos_of_convexOn hconv hs.1 ht.2)
      fun u₁ _ u₂ _ hu v₁ _ v₂ _ hv ↦ by
        simpa only [rectCov_eq_fouCovRect hB σ hlam] using hinc hB hu hv
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg
      (RoughPath.twoDimPVar_nonneg (1 / (2 * H)) _ _ _ _ _) _) hbd (by positivity : 0 ≤ 2 * H)
    rw [← Real.rpow_mul (RoughPath.twoDimPVar_nonneg _ _ _ _ _ _),
      one_div_mul_cancel (by positivity : 2 * H ≠ 0), Real.rpow_one,
      Real.mul_rpow (by positivity) (sub_nonneg.mpr hst)] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_left K 1)
      (Real.rpow_nonneg (sub_nonneg.mpr hst) _))

end LocalTwoDimPVar

/-! ### 5. Corollary 3.4: Global $[0, T]^2$ Two-Dimensional Variation and $H = 1 / 2$ Companions -/

section GlobalTwoDimPVar
private lemma convexOn_fouStationaryCov_half {σ lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ (Ici 0) (fouStationaryCov (1 / 2) σ lam) := by
  have h1 : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ Real.exp (-lam * t)) := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) (by fun_prop)
      (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop) fun t _ ↦ ?_
    have hd1 : deriv (fun x : ℝ ↦ Real.exp (-lam * x)) = fun x : ℝ ↦ -lam * Real.exp (-lam * x) :=
      funext fun x ↦ (((hasDerivAt_id x).const_mul (-lam)).exp.congr_deriv
        (by dsimp only [id_eq]; ring)).deriv
    have hd2 : deriv (fun x : ℝ ↦ -lam * Real.exp (-lam * x)) t =
        lam ^ 2 * Real.exp (-lam * t) :=
      (((((hasDerivAt_id t).const_mul (-lam)).exp).const_mul (-lam)).congr_deriv
        (by dsimp only [id_eq]; ring)).deriv
    change 0 ≤ deriv (deriv (fun x : ℝ ↦ Real.exp (-lam * x))) t; rw [hd1, hd2]; positivity
  exact (h1.smul (by positivity : 0 ≤ σ ^ 2 / (2 * lam))).congr fun t ht ↦ by
    change (σ ^ 2 / (2 * lam)) • Real.exp (-lam * t) = fouStationaryCov (1 / 2) σ lam t
    rw [fouStationaryCov_one_half σ hlam t, abs_of_nonneg ht, smul_eq_mul]

/-- Companion 2D $1$-variation finiteness at $H = 1 / 2$ on all intervals $[s, t]^2$. -/
theorem hasFiniteTwoDimPVar_fouStationary1D_half {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM (1 / 2) B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) :
    RoughPath.HasFiniteTwoDimPVar 1
      (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P)
      s t s t := by
  have hconv : ConvexOn ℝ (Icc 0 (max (t - s) 0)) (fouStationaryCov (1 / 2) σ lam) :=
    (convexOn_fouStationaryCov_half hlam).subset Icc_subset_Ici_self (convex_Icc 0 _)
  rw [rectCov_eq_fouCovRect hB σ hlam]
  simpa only [show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num] using
    RoughPath.hasFiniteTwoDimPVar_of_nonpos_disjoint (by norm_num : (0 : ℝ) < 1 / 2)
      le_rfl (sq_nonneg σ)
      (disj_rectIncrement_nonpos_of_convexOn hconv le_rfl (by linarith [le_max_left (t - s) 0]))
      fun u₁ _ u₂ _ hu v₁ _ v₂ _ hv ↦ by
        rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← rectCov_eq_fouCovRect hB σ hlam]
        exact abs_rectIncrement_fouStationaryCov_half_le hB σ hlam hu hv

/-- Companion quantitative 2D $1$-variation bound at $H = 1 / 2$: for all $s \le t$,
$V_1(R_{\bar X}; [s, t]^2) \le 6 \sigma^2 (t - s)$. -/
theorem twoDimPVar_fouStationary1D_half_le {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM (1 / 2) B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {s t : ℝ} (hst : s ≤ t) :
    RoughPath.twoDimPVar 1
      (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P)
      s t s t ≤ 6 * σ ^ 2 * (t - s) := by
  have hconv : ConvexOn ℝ (Icc 0 (t - s)) (fouStationaryCov (1 / 2) σ lam) :=
    (convexOn_fouStationaryCov_half hlam).subset Icc_subset_Ici_self (convex_Icc 0 _)
  rw [rectCov_eq_fouCovRect hB σ hlam]
  simpa only [show (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one] using
    RoughPath.twoDimPVar_rpow_le_of_nonpos_disjoint (by norm_num : (0 : ℝ) < 1 / 2)
      le_rfl hst (sq_nonneg σ)
      (disj_rectIncrement_nonpos_of_convexOn hconv le_rfl (by linarith))
      fun u₁ _ u₂ _ hu v₁ _ v₂ _ hv ↦ by
        rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← rectCov_eq_fouCovRect hB σ hlam]
        exact abs_rectIncrement_fouStationaryCov_half_le hB σ hlam hu hv
private lemma mono_step {n : ℕ} {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Iic n)) {i : ℕ}
    (hi : i < n) : u i ≤ u (i + 1) :=
  hu (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.le_succ i)
private lemma mono_le_Iic {n : ℕ} {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Iic n)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : u i ≤ u j :=
  hu (Set.mem_Iic.mpr (hij.trans hj)) (Set.mem_Iic.mpr hj) hij
private lemma sum_subset_diff_le_sub {n : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Set.Iic n))
    {S : Finset ℕ} (hne : S.Nonempty) (hSn : ∀ j ∈ S, j < n) :
    ∑ j ∈ S, (v (j + 1) - v j) ≤ v (S.max' hne + 1) - v (S.min' hne) := by
  let a := S.min' hne; let b := S.max' hne
  have hbn : b < n := hSn b (Finset.max'_mem S hne)
  have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hne)
  have hsub : S ⊆ Finset.Ico a (b + 1) := fun j hj ↦
    Finset.mem_Ico.mpr ⟨Finset.min'_le S j hj, Nat.lt_succ_of_le (Finset.le_max' S j hj)⟩
  have hle : ∑ j ∈ S, (v (j + 1) - v j) ≤ ∑ j ∈ Finset.Ico a (b + 1), (v (j + 1) - v j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
      sub_nonneg.mpr (mono_step hv ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2).trans_lt hbn))
  have h1 : b + 1 = a + (b + 1 - a) := by omega
  have htel : ∑ j ∈ Finset.Ico a (b + 1), (v (j + 1) - v j) = v (b + 1) - v a := by
    conv_lhs => rw [h1, Finset.sum_Ico_eq_sum_range]
    have hs := Finset.sum_range_sub (fun k ↦ v (a + k)) (b + 1 - a)
    simp only [Nat.add_zero] at hs; simpa only [add_assoc, ← h1] using hs
  exact hle.trans_eq htel
private lemma sum_rpow_le_rpow_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ} {ρ : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hρ : 1 ≤ ρ) : (∑ i ∈ s, f i ^ ρ) ≤ (∑ i ∈ s, f i) ^ ρ := by
  induction s using Finset.cons_induction with
  | empty => simp [Real.zero_rpow (by linarith : ρ ≠ 0)]
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have ht : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hcast : ((Real.toNNReal (f a) : ℝ) ^ ρ + (Real.toNNReal (∑ i ∈ t, f i) : ℝ) ^ ρ) ≤
        ((Real.toNNReal (f a) : ℝ) + (Real.toNNReal (∑ i ∈ t, f i) : ℝ)) ^ ρ := by
      exact_mod_cast NNReal.add_rpow_le_rpow_add (Real.toNNReal (f a))
        (Real.toNNReal (∑ i ∈ t, f i)) hρ
    rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ ht] at hcast
    exact (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) _).trans hcast
private lemma rectIncrement_fouCov_mvt_le {H σ lam M₂ : ℝ} (hH : 0 < H)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hlo : 0 < b₁ - a₂)
    (hbd : ∀ τ ∈ Icc (b₁ - a₂) (b₂ - a₁), |deriv (deriv (fouStationaryCov H σ lam)) τ| ≤ M₂) :
    |RoughPath.rectIncrement (fun uv : ℝ × ℝ ↦ fouStationaryCov H σ lam (uv.2 - uv.1))
      (a₁, a₂) (b₁, b₂)| ≤ M₂ * (a₂ - a₁) * (b₂ - b₁) := by
  let r := fouStationaryCov H σ lam; let r' := deriv r; let r'' := deriv r'
  have hr1_diff : ∀ x ∈ Icc a₁ a₂,
      HasDerivAt (fun t ↦ r (b₂ - t) - r (b₁ - t)) (-(r' (b₂ - x) - r' (b₁ - x))) x :=
    fun x hx ↦ by
      have hx2 : 0 < b₂ - x := by linarith [hx.2, hlo, hb]
      have hx1 : 0 < b₁ - x := by linarith [hx.2, hlo]
      refine (((hasDerivAt_fouStationaryCov hH σ lam hx2).comp x
          ((hasDerivAt_id x).const_sub b₂)).sub ((hasDerivAt_fouStationaryCov hH σ lam hx1).comp x
          ((hasDerivAt_id x).const_sub b₁))).congr_deriv ?_
      dsimp only [r', r]
      rw [deriv_fouStationaryCov hH σ lam hx2, deriv_fouStationaryCov hH σ lam hx1]; ring
  have hd_cont : ContinuousOn r' (Ioi 0) := fun τ (hτ : 0 < τ) ↦
    (hasDerivAt_deriv_fouStationaryCov hH σ lam hτ).continuousAt.continuousWithinAt
  have hint_x : IntervalIntegrable (fun x ↦ -(r' (b₂ - x) - r' (b₁ - x))) volume a₁ a₂ :=
    (((hd_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ b₂ - x).continuousOn
        fun _ hx ↦ mem_Ioi.mpr (by linarith [hx.2, hlo, hb])).sub
      (hd_cont.comp (by fun_prop : Continuous fun x : ℝ ↦ b₁ - x).continuousOn
        fun _ hx ↦ mem_Ioi.mpr (by linarith [hx.2, hlo]))).neg).intervalIntegrable_of_Icc ha
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
    (fun x hx ↦ (hr1_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hr1_diff x (Ioo_subset_Icc_self hx)) hint_x
  have hrect_eq : RoughPath.rectIncrement (fun uv : ℝ × ℝ ↦ r (uv.2 - uv.1)) (a₁, a₂) (b₁, b₂) =
      -(∫ x in a₁..a₂, (r' (b₂ - x) - r' (b₁ - x))) := by
    rw [RoughPath.rectIncrement_apply, ← intervalIntegral.integral_neg]
    dsimp only at hftc1 ⊢; rw [hftc1]; ring
  have hslice : ∀ x ∈ Icc a₁ a₂, |r' (b₂ - x) - r' (b₁ - x)| ≤ M₂ * (b₂ - b₁) := fun x hx ↦ by
    have hint_y : IntervalIntegrable (fun y ↦ r'' (y - x)) volume b₁ b₂ :=
      ((continuousOn_deriv2_fouStationaryCov hH σ lam).comp
        (by fun_prop : Continuous fun y : ℝ ↦ y - x).continuousOn
        fun y hy ↦ mem_Ioi.mpr (by linarith [hy.1, hx.2])).intervalIntegrable_of_Icc hb
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
      (hd_cont.comp (by fun_prop : Continuous fun y : ℝ ↦ y - x).continuousOn
        fun y hy ↦ mem_Ioi.mpr (by linarith [hy.1, hx.2]))
      (fun y hy ↦ by
        have hyx : 0 < y - x := by linarith [hy.1, hx.2]
        refine ((hasDerivAt_deriv_fouStationaryCov hH σ lam hyx).comp y
          ((hasDerivAt_id y).sub_const x)).congr_deriv ?_
        dsimp only [r'', r', r]; rw [deriv2_fouStationaryCov hH σ lam hyx, mul_one]) hint_y
    rw [show r' (b₂ - x) - r' (b₁ - x) = ∫ y in b₁..b₂, r'' (y - x) from hftc2.symm]
    calc _ ≤ ∫ y in b₁..b₂, ‖r'' (y - x)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (intervalIntegral.norm_integral_le_integral_norm hb)
      _ ≤ ∫ _y in b₁..b₂, M₂ :=
          intervalIntegral.integral_mono_on hb hint_y.norm intervalIntegrable_const fun y hy ↦ by
            rw [Real.norm_eq_abs]
            exact hbd (y - x) ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
      _ = M₂ * (b₂ - b₁) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hrect_eq, abs_neg]
  calc _ ≤ ∫ x in a₁..a₂, ‖r' (b₂ - x) - r' (b₁ - x)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (intervalIntegral.norm_integral_le_integral_norm ha)
    _ ≤ ∫ _x in a₁..a₂, M₂ * (b₂ - b₁) :=
        intervalIntegral.integral_mono_on ha (by simpa only [norm_neg] using hint_x.norm)
          intervalIntegrable_const fun x hx ↦ by rw [Real.norm_eq_abs]; exact hslice x hx
    _ = M₂ * (a₂ - a₁) * (b₂ - b₁) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma card_filter_contiguous_Ico {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hconv : ∀ ⦃j₁ j₂ j₃ : ℕ⦄, j₁ ≤ j₂ → j₂ ≤ j₃ → j₃ < n → P j₁ → P j₃ → P j₂) :
    ∃ a b : ℕ, b ≤ n ∧ a ≤ b ∧ (Finset.range n).filter P = Finset.Ico a b := by
  set J := (Finset.range n).filter P
  by_cases hJ : J.Nonempty
  · let a := J.min' hJ; let b := J.max' hJ + 1
    have ha_mem := Finset.min'_mem J hJ; have hb1_mem := Finset.max'_mem J hJ
    have hb_le : b ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb1_mem).1)
    refine ⟨a, b, hb_le, (Finset.min'_le J (J.max' hJ) hb1_mem).trans (Nat.le_succ _), ?_⟩
    ext j; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun ⟨hjn, hPj⟩ ↦ have hjJ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, hPj⟩;
        ⟨Finset.min'_le J j hjJ, Nat.lt_succ_of_le (Finset.le_max' J j hjJ)⟩,
      fun ⟨haj, hjb⟩ ↦ ⟨hjb.trans_le hb_le, hconv haj (Nat.lt_succ_iff.mp hjb)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb1_mem).1)
        (Finset.mem_filter.mp ha_mem).2 (Finset.mem_filter.mp hb1_mem).2⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    exact ⟨0, 0, Nat.zero_le n, le_rfl, by simp [J, hJ]⟩

private lemma sum_Ico_signed_rectIncrement_rpow_le {R : ℝ × ℝ → ℝ} {H C_r : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hC_r : 0 ≤ C_r)
    (hinc : ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |RoughPath.rectIncrement R (u₁, u₂) (v₁, v₂)| ≤ C_r * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) {n a b : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Set.Iic n))
    (ha_le : a ≤ b) (hb_le : b ≤ n)
    (hsgn : (∀ j ∈ Finset.Ico a b, 0 ≤ RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1))) ∨
      (∀ j ∈ Finset.Ico a b, RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1)) ≤ 0)) :
    ∑ j ∈ Finset.Ico a b, |RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1))| ^ (1 / (2 * H)) ≤
      C_r ^ (1 / (2 * H)) * (u₂ - u₁) := by
  let ρ : ℝ := 1 / (2 * H); have hρ0 : 0 < ρ := by positivity
  have hρ1 : 1 ≤ ρ := (one_le_div (by positivity)).mpr (by linarith)
  have hvab : v a ≤ v b := mono_le_Iic hv ha_le hb_le
  have hmin0 : 0 ≤ min (u₂ - u₁) (v b - v a) := le_min (sub_nonneg.mpr hu) (sub_nonneg.mpr hvab)
  have htel : ∑ j ∈ Finset.Ico a b, RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1)) =
      RoughPath.rectIncrement R (u₁, u₂) (v a, v b) := by
    have hd : b = a + (b - a) := by omega
    have hsh := RoughPath.sum_rectIncrement_right R (u₁, u₂) (b - a) (fun k ↦ v (a + k))
    simp only [Nat.add_zero] at hsh; conv_lhs => rw [hd, Finset.sum_Ico_eq_sum_range]
    simpa only [add_assoc, ← hd] using hsh
  have hsum_abs :
      ∑ j ∈ Finset.Ico a b, |RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1))| ^ ρ ≤
        |RoughPath.rectIncrement R (u₁, u₂) (v a, v b)| ^ ρ := by
    rcases hsgn with hnn | hnp
    · calc _ = ∑ j ∈ Finset.Ico a b, RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1)) ^ ρ :=
            Finset.sum_congr rfl fun j hj ↦ by rw [abs_of_nonneg (hnn j hj)]
        _ ≤ (∑ j ∈ Finset.Ico a b, RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1))) ^ ρ :=
            sum_rpow_le_rpow_sum_of_nonneg _ hnn hρ1
        _ = |RoughPath.rectIncrement R (u₁, u₂) (v a, v b)| ^ ρ := by
            rw [htel, abs_of_nonneg (htel ▸ Finset.sum_nonneg hnn)]
    · have htel_neg : ∑ j ∈ Finset.Ico a b,
          (-RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1))) =
          -RoughPath.rectIncrement R (u₁, u₂) (v a, v b) := by rw [Finset.sum_neg_distrib, htel]
      calc _ = ∑ j ∈ Finset.Ico a b, (-RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1))) ^ ρ :=
            Finset.sum_congr rfl fun j hj ↦ by rw [abs_of_nonpos (hnp j hj)]
        _ ≤ (∑ j ∈ Finset.Ico a b, (-RoughPath.rectIncrement R (u₁, u₂) (v j, v (j + 1)))) ^ ρ :=
            sum_rpow_le_rpow_sum_of_nonneg _ (fun j hj ↦ neg_nonneg.mpr (hnp j hj)) hρ1
        _ = |RoughPath.rectIncrement R (u₁, u₂) (v a, v b)| ^ ρ := by
            rw [htel_neg, abs_of_nonpos (by
              have := Finset.sum_nonneg (s := Finset.Ico a b) fun j hj ↦ neg_nonneg.mpr (hnp j hj)
              linarith)]
  calc _ ≤ |RoughPath.rectIncrement R (u₁, u₂) (v a, v b)| ^ ρ := hsum_abs
    _ ≤ (C_r * min (u₂ - u₁) (v b - v a) ^ (2 * H)) ^ ρ :=
        Real.rpow_le_rpow (abs_nonneg _) (hinc hu hvab) hρ0.le
    _ = C_r ^ ρ * min (u₂ - u₁) (v b - v a) := by
        rw [Real.mul_rpow hC_r (Real.rpow_nonneg hmin0 _), ← Real.rpow_mul hmin0,
          show (2 * H) * ρ = 1 by dsimp [ρ]; field_simp [hH0.ne'], Real.rpow_one]
    _ ≤ C_r ^ ρ * (u₂ - u₁) := mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hC_r _)

private lemma card_large_intervals_in_window {n : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Set.Iic n))
    {A B δ : ℝ} (hδ : 0 < δ) :
    (((Finset.range n).filter
        fun j ↦ A < v (j + 1) ∧ v j < B ∧ δ ≤ v (j + 1) - v j).card : ℝ) ≤
      max ((B - A) / δ + 3) 3 := by
  set J := (Finset.range n).filter fun j ↦ A < v (j + 1) ∧ v j < B ∧ δ ≤ v (j + 1) - v j
  rcases le_or_gt J.card 2 with hc2 | hc3
  · exact (Nat.cast_le.mpr hc2).trans (le_trans (by norm_num) (le_max_right _ _))
  · have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
    let jmin := J.min' hJ_ne; let jmax := J.max' hJ_ne; let Jmid := (J.erase jmax).erase jmin
    have hjmin_mem := Finset.min'_mem J hJ_ne; have hjmax_mem := Finset.max'_mem J hJ_ne
    have hj_ne : jmin ≠ jmax := by
      intro heq
      have hle1 : J.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
        have := Finset.min'_le J x hx; have := Finset.le_max' J x hx
        have := Finset.min'_le J y hy; have := Finset.le_max' J y hy
        change jmin ≤ x at *; change x ≤ jmax at *; change jmin ≤ y at *; change y ≤ jmax at *
        omega
      omega
    have hcard_mid : Jmid.card = J.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj_ne, hjmin_mem⟩),
        Finset.card_erase_of_mem hjmax_mem]; omega
    have hmid_sub : ∀ j ∈ Jmid, A ≤ v j ∧ v (j + 1) ≤ B ∧ δ ≤ v (j + 1) - v j := fun j hj ↦ by
      have hj_J := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hj_min : jmin < j :=
        lt_of_le_of_ne (Finset.min'_le J j hj_J) (Finset.ne_of_mem_erase hj).symm
      have hj_max : j < jmax := lt_of_le_of_ne (Finset.le_max' J j hj_J)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
      have hjmax_n := Finset.mem_range.mp (Finset.mem_filter.mp hjmax_mem).1
      have hj_n := Finset.mem_range.mp (Finset.mem_filter.mp hj_J).1
      exact ⟨((Finset.mem_filter.mp hjmin_mem).2.1.trans_le (mono_le_Iic hv hj_min hj_n.le)).le,
        ((mono_le_Iic hv (Nat.succ_le_of_lt hj_max) hjmax_n.le).trans_lt
          (Finset.mem_filter.mp hjmax_mem).2.2.1).le, (Finset.mem_filter.mp hj_J).2.2.2⟩
    have hsum_mid : (Jmid.card : ℝ) * δ ≤ B - A := by
      rcases Finset.eq_empty_or_nonempty Jmid with hmt | hne
      · exfalso; rw [hmt, Finset.card_empty] at hcard_mid; omega
      · have hsum1 : (Jmid.card : ℝ) * δ ≤ ∑ j ∈ Jmid, (v (j + 1) - v j) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun j hj ↦ (hmid_sub j hj).2.2
        have htel := sum_subset_diff_le_sub hv hne fun j hj ↦ Finset.mem_range.mp
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1
        exact hsum1.trans (htel.trans (sub_le_sub (hmid_sub _ (Finset.max'_mem Jmid hne)).2.1
          (hmid_sub _ (Finset.min'_mem Jmid hne)).1))
    have hle_div : (Jmid.card : ℝ) ≤ (B - A) / δ := (le_div_iff₀ hδ).mpr hsum_mid
    have hcard_cast : (J.card : ℝ) = (Jmid.card : ℝ) + 2 := by
      have : J.card = Jmid.card + 2 := by omega
      exact_mod_cast this
    linarith [le_max_left ((B - A) / δ + 3) 3]

private lemma card_overlapping_large_v_le_two {n : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Set.Iic n))
    (a b : ℝ) :
    ((Finset.range n).filter
        fun j ↦ a < v (j + 1) ∧ v j < b ∧ b - a ≤ v (j + 1) - v j).card ≤ 2 := by
  set Jo := (Finset.range n).filter fun j ↦ a < v (j + 1) ∧ v j < b ∧ b - a ≤ v (j + 1) - v j
  by_contra hgt
  have h1_ne : Jo.Nonempty := Finset.card_pos.mp (by omega)
  let j₁ := Jo.min' h1_ne; have hj₁_mem := Finset.min'_mem Jo h1_ne; let Jo₁ := Jo.erase j₁
  have h2_ne : Jo₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj₁_mem]; omega)
  let j₂ := Jo₁.min' h2_ne; have hj₂_mem₁ := Finset.min'_mem Jo₁ h2_ne
  have hj₂_mem := Finset.mem_of_mem_erase hj₂_mem₁; let Jo₂ := Jo₁.erase j₂
  have h3_ne : Jo₂.Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hj₂_mem₁, Finset.card_erase_of_mem hj₁_mem]; omega)
  let j₃ := Jo₂.min' h3_ne
  have hj₃_mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.min'_mem Jo₂ h3_ne))
  have hj₁₂ : j₁ < j₂ := lt_of_le_of_ne (Finset.min'_le Jo j₂ hj₂_mem)
    (Finset.ne_of_mem_erase hj₂_mem₁).symm
  have hj₂₃ : j₂ < j₃ := lt_of_le_of_ne (Finset.min'_le Jo₁ j₃
    (Finset.mem_of_mem_erase (Finset.min'_mem Jo₂ h3_ne)))
    (Finset.ne_of_mem_erase (Finset.min'_mem Jo₂ h3_ne)).symm
  rcases Finset.mem_filter.mp hj₁_mem with ⟨_, ha_lt, _, _⟩
  rcases Finset.mem_filter.mp hj₂_mem with ⟨hj₂r, _, _, hlen⟩
  rcases Finset.mem_filter.mp hj₃_mem with ⟨hj₃r, _, hlt_b, _⟩
  have h12 := mono_le_Iic hv (Nat.succ_le_of_lt hj₁₂) (Finset.mem_range.mp hj₂r).le
  have h23 := mono_le_Iic hv (Nat.succ_le_of_lt hj₂₃) (Finset.mem_range.mp hj₃r).le
  linarith

private noncomputable abbrev fouCovRect (H σ lam : ℝ) : ℝ × ℝ → ℝ :=
  fun uv ↦ fouStationaryCov H σ lam (uv.2 - uv.1)

private noncomputable abbrev fouCellNorm (H σ lam : ℝ) (u0 u1 v0 v1 : ℝ) : ℝ :=
  |RoughPath.rectIncrement (fouCovRect H σ lam) (u0, u1) (v0, v1)| ^ (1 / (2 * H))

private lemma fouCellNorm_symm {H σ lam u0 u1 v0 v1 : ℝ} :
    fouCellNorm H σ lam u0 u1 v0 v1 = fouCellNorm H σ lam v0 v1 u0 u1 := by
  simp only [fouCellNorm]
  rw [RoughPath.rectIncrement_symm (fun x y ↦ by
    change fouStationaryCov H σ lam (y - x) = fouStationaryCov H σ lam (x - y)
    rw [← neg_sub x y, fouStationaryCov_neg])]

private lemma row_far_right_le {H σ lam T₁ C_r : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hC_r : 0 ≤ C_r)
    (hconc : ConcaveOn ℝ (Ici T₁) (fouStationaryCov H σ lam))
    (hinc : ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |RoughPath.rectIncrement (fouCovRect H σ lam) (u₁, u₂) (v₁, v₂)| ≤
        C_r * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    {u0 u1 : ℝ} (hu : u0 ≤ u1) {n : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Set.Iic n)) :
    (∑ j ∈ (Finset.range n).filter (fun j ↦ u1 + T₁ ≤ v j),
        fouCellNorm H σ lam u0 u1 (v j) (v (j + 1))) ≤ C_r ^ (1 / (2 * H)) * (u1 - u0) := by
  obtain ⟨a, b, hb_le, ha_le, hJf_eq⟩ := card_filter_contiguous_Ico (n := n)
    (P := fun j ↦ u1 + T₁ ≤ v j) fun j₁ j₂ j₃ hj12 hj23 hj3 h1 _ ↦
      (h1 : u1 + T₁ ≤ v j₁).trans (mono_le_Iic hv hj12 (hj23.trans hj3.le))
  rw [hJf_eq]
  refine sum_Ico_signed_rectIncrement_rpow_le hH0 hH1 hC_r hinc hu hv ha_le hb_le
    (Or.inl fun j hj ↦ ?_)
  have hj_mem := Finset.mem_filter.mp (hJf_eq ▸ hj)
  exact concaveOn_rectIncrement_fouCov_nonneg hconc hu
    (mono_step hv (Finset.mem_range.mp hj_mem.1)) (by linarith [hj_mem.2])

private lemma global_grid_far_right_rpow_le {H σ lam T₁ C_r : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hC_r : 0 ≤ C_r)
    (hconc : ConcaveOn ℝ (Ici T₁) (fouStationaryCov H σ lam))
    (hinc : ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |RoughPath.rectIncrement (fouCovRect H σ lam) (u₁, u₂) (v₁, v₂)| ≤
        C_r * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    {s t : ℝ} {m n : ℕ} {u v : ℕ → ℝ}
    (hu : MonotoneOn u (Set.Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc s t) (hv : MonotoneOn v (Set.Iic n)) :
    (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter (fun j ↦ u (i + 1) + T₁ ≤ v j),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) ≤
      C_r ^ (1 / (2 * H)) * max (t - s) 0 := by
  calc _ ≤ ∑ i ∈ Finset.range m, C_r ^ (1 / (2 * H)) * (u (i + 1) - u i) :=
        Finset.sum_le_sum fun i hi ↦
          row_far_right_le hH0 hH1 hC_r hconc hinc (mono_step hu (Finset.mem_range.mp hi)) hv
    _ ≤ C_r ^ (1 / (2 * H)) * max (t - s) 0 := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
        rcases Nat.eq_zero_or_pos m with rfl | _
        · simp only [sub_self, mul_zero]; positivity
        · exact mul_le_mul_of_nonneg_left
            ((sub_le_sub (hus m le_rfl).2 (hus 0 (Nat.zero_le m)).1).trans (le_max_left _ _))
            (Real.rpow_nonneg hC_r _)

private lemma ite_eq_then {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private lemma ite_eq_else {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private lemma global_grid_half_split_cell {a : ℝ} (ha : 0 ≤ a) {u0 u1 v0 v1 T0 T1 d : ℝ}
    (hJ : u1 - u0 ≤ v1 - v0 ∧ u0 < v1 + T1) :
    a ≤ (if u1 + T1 ≤ v0 then a else 0) +
      (if u0 - T1 < v1 ∧ v0 < u1 + T1 ∧ max (u1 - u0) d ≤ v1 - v0 then a else 0) +
      (if u0 < v1 ∧ v0 < u1 ∧ u1 - u0 ≤ v1 - v0 then a else 0) +
      (if u1 ≤ v0 ∧ v1 ≤ u0 + T0 then a else 0) +
      (if v1 ≤ u0 ∧ u1 ≤ v0 + T0 then a else 0) +
      (if u1 - u0 ≤ v1 - v0 ∧ v1 - v0 < d ∧ u0 < v1 + T1 ∧ v0 < u1 + T1 ∧
        ((u1 ≤ v0 ∧ u0 + T0 < v1) ∨ (v1 ≤ u0 ∧ v0 + T0 < u1)) then a else 0) := by
  classical
  have step : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then a else 0) := fun P _ ↦ by
    split_ifs
    · exact ha
    · exact le_rfl
  have hthen : ∀ {P : Prop} [Decidable P], P → (if P then a else 0) = a :=
    fun {P} [_] h ↦ ite_eq_then h
  by_cases hfar : u1 + T1 ≤ v0
  · linarith [step (u0 - T1 < v1 ∧ v0 < u1 + T1 ∧ max (u1 - u0) d ≤ v1 - v0),
      step (u0 < v1 ∧ v0 < u1 ∧ u1 - u0 ≤ v1 - v0), step (u1 ≤ v0 ∧ v1 ≤ u0 + T0),
      step (v1 ≤ u0 ∧ u1 ≤ v0 + T0), step (u1 - u0 ≤ v1 - v0 ∧ v1 - v0 < d ∧ u0 < v1 + T1 ∧
        v0 < u1 + T1 ∧ ((u1 ≤ v0 ∧ u0 + T0 < v1) ∨ (v1 ≤ u0 ∧ v0 + T0 < u1))),
      hthen hfar]
  · by_cases hdv : d ≤ v1 - v0
    · have h2 : u0 - T1 < v1 ∧ v0 < u1 + T1 ∧ max (u1 - u0) d ≤ v1 - v0 :=
        ⟨by linarith [hJ.2], by linarith, @max_le ℝ _ _ _ _ hJ.1 hdv⟩
      linarith [step (u1 + T1 ≤ v0), step (u0 < v1 ∧ v0 < u1 ∧ u1 - u0 ≤ v1 - v0),
        step (u1 ≤ v0 ∧ v1 ≤ u0 + T0), step (v1 ≤ u0 ∧ u1 ≤ v0 + T0),
        step (u1 - u0 ≤ v1 - v0 ∧ v1 - v0 < d ∧ u0 < v1 + T1 ∧ v0 < u1 + T1 ∧
          ((u1 ≤ v0 ∧ u0 + T0 < v1) ∨ (v1 ≤ u0 ∧ v0 + T0 < u1))),
        hthen h2]
    · by_cases hov : u0 < v1 ∧ v0 < u1
      · have h3 : u0 < v1 ∧ v0 < u1 ∧ u1 - u0 ≤ v1 - v0 := ⟨hov.1, hov.2, hJ.1⟩
        linarith [step (u1 + T1 ≤ v0),
          step (u0 - T1 < v1 ∧ v0 < u1 + T1 ∧ max (u1 - u0) d ≤ v1 - v0),
          step (u1 ≤ v0 ∧ v1 ≤ u0 + T0), step (v1 ≤ u0 ∧ u1 ≤ v0 + T0),
          step (u1 - u0 ≤ v1 - v0 ∧ v1 - v0 < d ∧ u0 < v1 + T1 ∧ v0 < u1 + T1 ∧
            ((u1 ≤ v0 ∧ u0 + T0 < v1) ∨ (v1 ≤ u0 ∧ v0 + T0 < u1))),
          hthen h3]
      · by_cases hdisj : u1 ≤ v0
        · by_cases hloc : v1 ≤ u0 + T0
          · have h4 : u1 ≤ v0 ∧ v1 ≤ u0 + T0 := ⟨hdisj, hloc⟩
            linarith [step (u1 + T1 ≤ v0),
              step (u0 - T1 < v1 ∧ v0 < u1 + T1 ∧ max (u1 - u0) d ≤ v1 - v0),
              step (u0 < v1 ∧ v0 < u1 ∧ u1 - u0 ≤ v1 - v0), step (v1 ≤ u0 ∧ u1 ≤ v0 + T0),
              step (u1 - u0 ≤ v1 - v0 ∧ v1 - v0 < d ∧ u0 < v1 + T1 ∧ v0 < u1 + T1 ∧
                ((u1 ≤ v0 ∧ u0 + T0 < v1) ∨ (v1 ≤ u0 ∧ v0 + T0 < u1))),
              hthen h4]
          · have h6 : u1 - u0 ≤ v1 - v0 ∧ v1 - v0 < d ∧ u0 < v1 + T1 ∧ v0 < u1 + T1 ∧
                ((u1 ≤ v0 ∧ u0 + T0 < v1) ∨ (v1 ≤ u0 ∧ v0 + T0 < u1)) :=
              ⟨hJ.1, not_le.mp hdv, hJ.2, not_le.mp hfar, Or.inl ⟨hdisj, not_le.mp hloc⟩⟩
            linarith [step (u1 + T1 ≤ v0),
              step (u0 - T1 < v1 ∧ v0 < u1 + T1 ∧ max (u1 - u0) d ≤ v1 - v0),
              step (u0 < v1 ∧ v0 < u1 ∧ u1 - u0 ≤ v1 - v0), step (u1 ≤ v0 ∧ v1 ≤ u0 + T0),
              step (v1 ≤ u0 ∧ u1 ≤ v0 + T0), hthen h6]
        · have hv1u0 : v1 ≤ u0 := by rcases not_and_or.mp hov with h | h <;> linarith
          by_cases hloc : u1 ≤ v0 + T0
          · have h5 : v1 ≤ u0 ∧ u1 ≤ v0 + T0 := ⟨hv1u0, hloc⟩
            linarith [step (u1 + T1 ≤ v0),
              step (u0 - T1 < v1 ∧ v0 < u1 + T1 ∧ max (u1 - u0) d ≤ v1 - v0),
              step (u0 < v1 ∧ v0 < u1 ∧ u1 - u0 ≤ v1 - v0), step (u1 ≤ v0 ∧ v1 ≤ u0 + T0),
              step (u1 - u0 ≤ v1 - v0 ∧ v1 - v0 < d ∧ u0 < v1 + T1 ∧ v0 < u1 + T1 ∧
                ((u1 ≤ v0 ∧ u0 + T0 < v1) ∨ (v1 ≤ u0 ∧ v0 + T0 < u1))),
              hthen h5]
          · have h6 : u1 - u0 ≤ v1 - v0 ∧ v1 - v0 < d ∧ u0 < v1 + T1 ∧ v0 < u1 + T1 ∧
                ((u1 ≤ v0 ∧ u0 + T0 < v1) ∨ (v1 ≤ u0 ∧ v0 + T0 < u1)) :=
              ⟨hJ.1, not_le.mp hdv, hJ.2, not_le.mp hfar, Or.inr ⟨hv1u0, not_le.mp hloc⟩⟩
            linarith [step (u1 + T1 ≤ v0),
              step (u0 - T1 < v1 ∧ v0 < u1 + T1 ∧ max (u1 - u0) d ≤ v1 - v0),
              step (u0 < v1 ∧ v0 < u1 ∧ u1 - u0 ≤ v1 - v0), step (u1 ≤ v0 ∧ v1 ≤ u0 + T0),
              step (v1 ≤ u0 ∧ u1 ≤ v0 + T0), hthen h6]

private lemma row_large_and_ov_le {H σ lam C_r : ℝ} (hH0 : 0 < H) (hC_r : 0 ≤ C_r)
    (hinc : ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |RoughPath.rectIncrement (fouCovRect H σ lam) (u₁, u₂) (v₁, v₂)| ≤
        C_r * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    {u0 u1 T₁ δ : ℝ} (hu : u0 ≤ u1) (hδ : 0 < δ) {n : ℕ} {v : ℕ → ℝ}
    (hv : MonotoneOn v (Set.Iic n)) (hT₁ : 0 < T₁) :
    (∑ j ∈ (Finset.range n).filter (fun j ↦
        u0 - T₁ < v (j + 1) ∧ v j < u1 + T₁ ∧ max (u1 - u0) δ ≤ v (j + 1) - v j),
        fouCellNorm H σ lam u0 u1 (v j) (v (j + 1))) ≤
      max ((2 * T₁ + δ) / δ + 3) 3 * C_r ^ (1 / (2 * H)) * (u1 - u0) ∧
    (∑ j ∈ (Finset.range n).filter (fun j ↦
        u0 < v (j + 1) ∧ v j < u1 ∧ u1 - u0 ≤ v (j + 1) - v j),
        fouCellNorm H σ lam u0 u1 (v j) (v (j + 1))) ≤
      2 * C_r ^ (1 / (2 * H)) * (u1 - u0) := by
  let ρ : ℝ := 1 / (2 * H); let N₀ : ℝ := max ((2 * T₁ + δ) / δ + 3) 3
  have hu0 : 0 ≤ u1 - u0 := sub_nonneg.mpr hu
  have hcell : ∀ j < n, u1 - u0 ≤ v (j + 1) - v j →
      fouCellNorm H σ lam u0 u1 (v j) (v (j + 1)) ≤ C_r ^ ρ * (u1 - u0) := fun j hj hle ↦ by
    have hb := hinc hu (mono_step hv hj); rw [min_eq_left hle] at hb
    calc fouCellNorm H σ lam u0 u1 (v j) (v (j + 1))
        ≤ (C_r * (u1 - u0) ^ (2 * H)) ^ ρ := Real.rpow_le_rpow (abs_nonneg _) hb (by positivity)
      _ = C_r ^ ρ * (u1 - u0) := by
          rw [Real.mul_rpow hC_r (Real.rpow_nonneg hu0 _), ← Real.rpow_mul hu0,
            show (2 * H) * ρ = 1 by dsimp [ρ]; field_simp [hH0.ne'], Real.rpow_one]
  refine ⟨?_, ?_⟩
  · set Jl := (Finset.range n).filter fun j ↦
      u0 - T₁ < v (j + 1) ∧ v j < u1 + T₁ ∧ max (u1 - u0) δ ≤ v (j + 1) - v j
    have hcard_le : (Jl.card : ℝ) ≤ N₀ := by
      rcases lt_or_ge (u1 - u0) δ with hltδ | hgeδ
      · have hsub : Jl ⊆ (Finset.range n).filter fun j ↦
            u0 - T₁ < v (j + 1) ∧ v j < u1 + T₁ ∧ δ ≤ v (j + 1) - v j := fun j hj ↦ by
          rcases Finset.mem_filter.mp hj with ⟨hjn, h1, h2, h3⟩
          exact Finset.mem_filter.mpr ⟨hjn, h1, h2, (le_max_right _ _).trans h3⟩
        have hcard := card_large_intervals_in_window hv (A := u0 - T₁) (B := u1 + T₁) hδ
        have hdiv : ((u1 + T₁) - (u0 - T₁)) / δ ≤ (2 * T₁ + δ) / δ :=
          div_le_div_of_nonneg_right (by linarith) hδ.le
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcard.trans
          (max_le (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _)))
      · have hsub : Jl ⊆ (Finset.range n).filter fun j ↦
            u0 - T₁ < v (j + 1) ∧ v j < u1 + T₁ ∧ (u1 - u0) ≤ v (j + 1) - v j := fun j hj ↦ by
          rcases Finset.mem_filter.mp hj with ⟨hjn, h1, h2, h3⟩
          exact Finset.mem_filter.mpr ⟨hjn, h1, h2, (le_max_left _ _).trans h3⟩
        have hu_pos : 0 < u1 - u0 := hδ.trans_le hgeδ
        have hcard := card_large_intervals_in_window hv (A := u0 - T₁) (B := u1 + T₁) hu_pos
        have hdiv1 : ((u1 + T₁) - (u0 - T₁)) / (u1 - u0) = 1 + 2 * T₁ / (u1 - u0) := by
          rw [show (u1 + T₁) - (u0 - T₁) = (u1 - u0) + 2 * T₁ by ring, add_div, div_self hu_pos.ne']
        have hdiv2 : 2 * T₁ / (u1 - u0) ≤ 2 * T₁ / δ :=
          div_le_div_of_nonneg_left (by linarith [hT₁]) hδ hgeδ
        have h23 : (2 * T₁ + δ) / δ = 1 + 2 * T₁ / δ := by rw [add_div, div_self hδ.ne']; ring
        have hle_N₀ : ((u1 + T₁) - (u0 - T₁)) / (u1 - u0) + 3 ≤ N₀ :=
          le_trans (by linarith) (le_max_left _ _)
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (hcard.trans (max_le hle_N₀ (le_max_right _ _)))
    calc _ ≤ ∑ _j ∈ Jl, C_r ^ ρ * (u1 - u0) := Finset.sum_le_sum fun j hj ↦
          let m := Finset.mem_filter.mp hj
          hcell j (Finset.mem_range.mp m.1) ((le_max_left _ _).trans m.2.2.2)
      _ ≤ N₀ * C_r ^ ρ * (u1 - u0) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hC_r _)) hu0
  · set Jo := (Finset.range n).filter fun j ↦ u0 < v (j + 1) ∧ v j < u1 ∧ u1 - u0 ≤ v (j + 1) - v j
    have hcard : (Jo.card : ℝ) ≤ 2 := by exact_mod_cast card_overlapping_large_v_le_two hv u0 u1
    calc _ ≤ ∑ _j ∈ Jo, C_r ^ ρ * (u1 - u0) := Finset.sum_le_sum fun j hj ↦
          let m := Finset.mem_filter.mp hj; hcell j (Finset.mem_range.mp m.1) m.2.2.2
      _ ≤ 2 * C_r ^ ρ * (u1 - u0) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hC_r _)) hu0

private lemma row_local_le {H σ lam T₀ C_r : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hC_r : 0 ≤ C_r)
    (hconv : ConvexOn ℝ (Icc 0 T₀) (fouStationaryCov H σ lam))
    (hinc : ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |RoughPath.rectIncrement (fouCovRect H σ lam) (u₁, u₂) (v₁, v₂)| ≤
        C_r * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    {u0 u1 : ℝ} (hu : u0 ≤ u1) {n : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Set.Iic n)) :
    (∑ j ∈ (Finset.range n).filter (fun j ↦ u1 ≤ v j ∧ v (j + 1) ≤ u0 + T₀),
        fouCellNorm H σ lam u0 u1 (v j) (v (j + 1))) ≤ C_r ^ (1 / (2 * H)) * (u1 - u0) ∧
    (∑ j ∈ (Finset.range n).filter (fun j ↦ v (j + 1) ≤ u0 ∧ u1 ≤ v j + T₀),
        fouCellNorm H σ lam u0 u1 (v j) (v (j + 1))) ≤ C_r ^ (1 / (2 * H)) * (u1 - u0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, hb_le, ha_le, hJc⟩ := card_filter_contiguous_Ico (n := n)
      (P := fun j ↦ u1 ≤ v j ∧ v (j + 1) ≤ u0 + T₀) fun j₁ j₂ j₃ hj12 hj23 hj3 h1 h3 ↦
        ⟨h1.1.trans (mono_le_Iic hv hj12 (hj23.trans hj3.le)),
          (mono_le_Iic hv (Nat.add_le_add_right hj23 1) (Nat.succ_le_of_lt hj3)).trans h3.2⟩
    rw [hJc]
    refine sum_Ico_signed_rectIncrement_rpow_le hH0 hH1 hC_r hinc hu hv ha_le hb_le
      (Or.inr fun j hj ↦ ?_)
    have hj_m := Finset.mem_filter.mp (hJc ▸ hj)
    exact convexOn_rectIncrement_fouCov_nonpos hconv le_rfl hu hj_m.2.1
      (mono_step hv (Finset.mem_range.mp hj_m.1)) hj_m.2.2
  · obtain ⟨a, b, hb_le, ha_le, hJc⟩ := card_filter_contiguous_Ico (n := n)
      (P := fun j ↦ v (j + 1) ≤ u0 ∧ u1 ≤ v j + T₀) fun j₁ j₂ j₃ hj12 hj23 hj3 h1 h3 ↦
        ⟨(mono_le_Iic hv (Nat.add_le_add_right hj23 1) (Nat.succ_le_of_lt hj3)).trans h3.1,
          h1.2.trans (add_le_add_left (mono_le_Iic hv hj12 (hj23.trans hj3.le)) T₀)⟩
    rw [hJc]
    refine sum_Ico_signed_rectIncrement_rpow_le hH0 hH1 hC_r hinc hu hv ha_le hb_le
      (Or.inr fun j hj ↦ ?_)
    have hj_m := Finset.mem_filter.mp (hJc ▸ hj)
    rw [RoughPath.rectIncrement_symm (fun x y ↦ by
      change fouStationaryCov H σ lam (y - x) = fouStationaryCov H σ lam (x - y)
      rw [← neg_sub x y, fouStationaryCov_neg])]
    exact convexOn_rectIncrement_fouCov_nonpos hconv le_rfl
      (mono_step hv (Finset.mem_range.mp hj_m.1)) hj_m.2.1 hu hj_m.2.2

private lemma row_sm_le {H σ lam M₂ T₀ T₁ : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hT₀ : 0 < T₀) (hT01 : T₀ < T₁) (hM₂ : 0 ≤ M₂)
    (hmvt : ∀ τ ∈ Icc (T₀ / 3) (2 * T₁), |deriv (deriv (fouStationaryCov H σ lam)) τ| ≤ M₂)
    {u0 u1 : ℝ} (hu : u0 ≤ u1) {n : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Set.Iic n)) :
    (∑ j ∈ (Finset.range n).filter (fun j ↦
        u1 - u0 ≤ v (j + 1) - v j ∧ v (j + 1) - v j < T₀ / 3 ∧ u0 < v (j + 1) + T₁ ∧
          v j < u1 + T₁ ∧ ((u1 ≤ v j ∧ u0 + T₀ < v (j + 1)) ∨ (v (j + 1) ≤ u0 ∧ v j + T₀ < u1))),
        fouCellNorm H σ lam u0 u1 (v j) (v (j + 1))) ≤
      M₂ ^ (1 / (2 * H)) * (T₀ / 3) ^ (2 * (1 / (2 * H)) - 2) * (2 * T₁ + T₀) * (u1 - u0) := by
  let ρ : ℝ := 1 / (2 * H); let δ : ℝ := T₀ / 3
  have hρ1 : 1 ≤ ρ := (one_le_div (by positivity)).mpr (by linarith)
  have hρ0 : 0 < ρ := by positivity
  have hδ0 : 0 < δ := by positivity
  have hu0 : 0 ≤ u1 - u0 := sub_nonneg.mpr hu
  set J_sm := (Finset.range n).filter fun j ↦
    u1 - u0 ≤ v (j + 1) - v j ∧ v (j + 1) - v j < δ ∧ u0 < v (j + 1) + T₁ ∧
      v j < u1 + T₁ ∧ ((u1 ≤ v j ∧ u0 + T₀ < v (j + 1)) ∨ (v (j + 1) ≤ u0 ∧ v j + T₀ < u1))
  have hcell_sm : ∀ j ∈ J_sm, fouCellNorm H σ lam u0 u1 (v j) (v (j + 1)) ≤
      M₂ ^ ρ * δ ^ (2 * ρ - 2) * (u1 - u0) * (v (j + 1) - v j) := fun j hj ↦ by
    rcases Finset.mem_filter.mp hj with ⟨hjn, hlen, hdv, _, _, hside⟩
    have hvj := mono_step hv (Finset.mem_range.mp hjn)
    have hvj0 : 0 ≤ v (j + 1) - v j := sub_nonneg.mpr hvj
    have hdu_lt : u1 - u0 < δ := hlen.trans_lt hdv
    have hmvt_cell : |RoughPath.rectIncrement (fouCovRect H σ lam) (u0, u1) (v j, v (j + 1))| ≤
        M₂ * (u1 - u0) * (v (j + 1) - v j) := by
      rcases hside with ⟨_, hright⟩ | ⟨_, hleft⟩
      · have hlo : δ ≤ v j - u1 := by dsimp [δ] at hdu_lt hdv ⊢; linarith
        have hhi : v (j + 1) - u0 ≤ 2 * T₁ := by dsimp [δ] at hdu_lt hdv; linarith
        exact rectIncrement_fouCov_mvt_le hH0 hu hvj (hδ0.trans_le hlo)
          fun τ hτ ↦ hmvt τ ⟨hlo.trans hτ.1, hτ.2.trans hhi⟩
      · have hlo : δ ≤ u0 - v (j + 1) := by dsimp [δ] at hdu_lt hdv ⊢; linarith
        have hhi : u1 - v j ≤ 2 * T₁ := by dsimp [δ] at hdu_lt hdv; linarith
        rw [RoughPath.rectIncrement_symm (fun x y ↦ by
          change fouStationaryCov H σ lam (y - x) = fouStationaryCov H σ lam (x - y)
          rw [← neg_sub x y, fouStationaryCov_neg])]
        exact (rectIncrement_fouCov_mvt_le hH0 hvj hu (hδ0.trans_le hlo)
          fun τ hτ ↦ hmvt τ ⟨hlo.trans hτ.1, hτ.2.trans hhi⟩).trans_eq (by ring)
    have hprod0 : 0 ≤ (u1 - u0) * (v (j + 1) - v j) := mul_nonneg hu0 hvj0
    have hprod_le : ((u1 - u0) * (v (j + 1) - v j)) ^ (ρ - 1) ≤ δ ^ (2 * ρ - 2) := by
      have hle_d2 : (u1 - u0) * (v (j + 1) - v j) ≤ δ ^ 2 := by
        rw [sq]; exact mul_le_mul hdu_lt.le hdv.le hvj0 hδ0.le
      refine (Real.rpow_le_rpow hprod0 hle_d2 (sub_nonneg.mpr hρ1)).trans_eq ?_
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le]; congr 1; push_cast; ring
    calc fouCellNorm H σ lam u0 u1 (v j) (v (j + 1))
        ≤ (M₂ * ((u1 - u0) * (v (j + 1) - v j))) ^ ρ := by
          rw [← mul_assoc]; exact Real.rpow_le_rpow (abs_nonneg _) hmvt_cell hρ0.le
      _ = M₂ ^ ρ * (((u1 - u0) * (v (j + 1) - v j)) ^ (ρ - 1) *
            ((u1 - u0) * (v (j + 1) - v j))) := by
          rw [Real.mul_rpow hM₂ hprod0]; congr 1
          rcases eq_or_lt_of_le hprod0 with h0 | hpos
          · rw [← h0, Real.zero_rpow hρ0.ne', mul_zero]
          · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      _ ≤ M₂ ^ ρ * (δ ^ (2 * ρ - 2) * ((u1 - u0) * (v (j + 1) - v j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_le hprod0)
            (Real.rpow_nonneg hM₂ _)
      _ = M₂ ^ ρ * δ ^ (2 * ρ - 2) * (u1 - u0) * (v (j + 1) - v j) := by ring
  have hlen_sm : ∑ j ∈ J_sm, (v (j + 1) - v j) ≤ 2 * T₁ + T₀ := by
    rcases Finset.eq_empty_or_nonempty J_sm with hmt | hne
    · simp only [hmt, Finset.sum_empty]; linarith [hT₀.trans hT01]
    · have ha_mem := Finset.mem_filter.mp (Finset.min'_mem J_sm hne)
      have hb_mem := Finset.mem_filter.mp (Finset.max'_mem J_sm hne)
      have htel := sum_subset_diff_le_sub hv hne
        fun j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp [δ] at ha_mem hb_mem
      exact htel.trans (by linarith [ha_mem.2.2.1, ha_mem.2.2.2.1, hb_mem.2.2.1,
        hb_mem.2.2.2.2.1, ha_mem.2.1])
  calc _ ≤ ∑ j ∈ J_sm, M₂ ^ ρ * δ ^ (2 * ρ - 2) * (u1 - u0) * (v (j + 1) - v j) :=
        Finset.sum_le_sum hcell_sm
    _ = M₂ ^ ρ * δ ^ (2 * ρ - 2) * (u1 - u0) * ∑ j ∈ J_sm, (v (j + 1) - v j) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ M₂ ^ ρ * δ ^ (2 * ρ - 2) * (u1 - u0) * (2 * T₁ + T₀) :=
        mul_le_mul_of_nonneg_left hlen_sm
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₂ _) (Real.rpow_nonneg hδ0.le _)) hu0)
    _ = M₂ ^ ρ * δ ^ (2 * ρ - 2) * (2 * T₁ + T₀) * (u1 - u0) := by ring

private lemma global_grid_half_rpow_le {H σ lam M₂ T₀ T₁ C_r : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hT₀ : 0 < T₀) (hT01 : T₀ < T₁) (hC_r : 0 ≤ C_r)
    (hM₂ : 0 ≤ M₂) (hconv : ConvexOn ℝ (Icc 0 T₀) (fouStationaryCov H σ lam))
    (hconc : ConcaveOn ℝ (Ici T₁) (fouStationaryCov H σ lam))
    (hinc : ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |RoughPath.rectIncrement (fouCovRect H σ lam) (u₁, u₂) (v₁, v₂)| ≤
        C_r * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    (hmvt : ∀ τ ∈ Icc (T₀ / 3) (2 * T₁), |deriv (deriv (fouStationaryCov H σ lam)) τ| ≤ M₂)
    {s t : ℝ} {m n : ℕ} {u v : ℕ → ℝ}
    (hu : MonotoneOn u (Set.Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc s t) (hv : MonotoneOn v (Set.Iic n)) :
    (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter
        (fun j ↦ u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) ≤
      ((max ((2 * T₁ + T₀ / 3) / (T₀ / 3) + 3) 3 + 5) * C_r ^ (1 / (2 * H)) +
        M₂ ^ (1 / (2 * H)) * (T₀ / 3) ^ (2 * (1 / (2 * H)) - 2) * (2 * T₁ + T₀)) *
        max (t - s) 0 := by
  classical
  let ρ : ℝ := 1 / (2 * H); let δ : ℝ := T₀ / 3; let N₀ : ℝ := max ((2 * T₁ + δ) / δ + 3) 3
  let K_row : ℝ := (N₀ + 5) * C_r ^ ρ + M₂ ^ ρ * δ ^ (2 * ρ - 2) * (2 * T₁ + T₀)
  have hδ0 : 0 < δ := by positivity
  have hrow : ∀ i ∈ Finset.range m,
      (∑ j ∈ (Finset.range n).filter
          (fun j ↦ u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) ≤ K_row * (u (i + 1) - u i) := by
    intro i hi; have hui := mono_step hu (Finset.mem_range.mp hi)
    have hsplit : ∑ j ∈ (Finset.range n).filter
          (fun j ↦ u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁),
          fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1)) ≤
        (∑ j ∈ (Finset.range n).filter (fun j ↦ u (i + 1) + T₁ ≤ v j),
          fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) +
        (∑ j ∈ (Finset.range n).filter (fun j ↦ u i - T₁ < v (j + 1) ∧ v j < u (i + 1) + T₁ ∧
            max (u (i + 1) - u i) δ ≤ v (j + 1) - v j),
          fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) +
        (∑ j ∈ (Finset.range n).filter (fun j ↦
            u i < v (j + 1) ∧ v j < u (i + 1) ∧ u (i + 1) - u i ≤ v (j + 1) - v j),
          fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) +
        (∑ j ∈ (Finset.range n).filter (fun j ↦ u (i + 1) ≤ v j ∧ v (j + 1) ≤ u i + T₀),
          fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) +
        (∑ j ∈ (Finset.range n).filter (fun j ↦ v (j + 1) ≤ u i ∧ u (i + 1) ≤ v j + T₀),
          fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) +
        (∑ j ∈ (Finset.range n).filter (fun j ↦
            u (i + 1) - u i ≤ v (j + 1) - v j ∧ v (j + 1) - v j < δ ∧ u i < v (j + 1) + T₁ ∧
              v j < u (i + 1) + T₁ ∧ ((u (i + 1) ≤ v j ∧ u i + T₀ < v (j + 1)) ∨
                (v (j + 1) ≤ u i ∧ v j + T₀ < u (i + 1)))),
          fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) := by
      simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have ha : 0 ≤ fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1)) :=
        Real.rpow_nonneg (abs_nonneg _) _
      by_cases hJ : u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁
      · rw [ite_eq_then hJ]
        exact global_grid_half_split_cell (T0 := T₀) (T1 := T₁) (d := δ) ha hJ
      · rw [ite_eq_else hJ]; positivity
    obtain ⟨hlarge, hov⟩ := row_large_and_ov_le hH0 hC_r hinc hui hδ0 hv (hT₀.trans hT01)
    obtain ⟨hlr, hll⟩ := row_local_le hH0 hH1 hC_r hconv hinc hui hv
    calc _ ≤ C_r ^ ρ * (u (i + 1) - u i) + N₀ * C_r ^ ρ * (u (i + 1) - u i) +
            2 * C_r ^ ρ * (u (i + 1) - u i) + C_r ^ ρ * (u (i + 1) - u i) +
            C_r ^ ρ * (u (i + 1) - u i) +
            M₂ ^ ρ * δ ^ (2 * ρ - 2) * (2 * T₁ + T₀) * (u (i + 1) - u i) :=
          hsplit.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (row_far_right_le hH0 hH1 hC_r hconc hinc hui hv) hlarge) hov) hlr) hll)
            (row_sm_le hH0 hH1 hT₀ hT01 hM₂ hmvt hui hv))
      _ = K_row * (u (i + 1) - u i) := by dsimp [K_row]; ring
  calc _ ≤ ∑ i ∈ Finset.range m, K_row * (u (i + 1) - u i) := Finset.sum_le_sum hrow
    _ ≤ K_row * max (t - s) 0 := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]
        have hN0_nn : 0 ≤ N₀ := le_trans (by norm_num) (le_max_right _ _)
        have hK0 : 0 ≤ K_row := add_nonneg (mul_nonneg (add_nonneg hN0_nn (by norm_num))
          (Real.rpow_nonneg hC_r _)) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₂ _)
            (Real.rpow_nonneg hδ0.le _)) (by linarith))
        rcases Nat.eq_zero_or_pos m with rfl | _
        · simp only [sub_self, mul_zero]; positivity
        · exact mul_le_mul_of_nonneg_left
            ((sub_le_sub (hus m le_rfl).2 (hus 0 (Nat.zero_le m)).1).trans (le_max_left _ _)) hK0

private lemma global_grid_sum_rpow_le {H σ lam M₂ T₀ T₁ C_r : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) (hT₀ : 0 < T₀) (hT01 : T₀ < T₁) (hC_r : 0 ≤ C_r)
    (hM₂ : 0 ≤ M₂) (hconv : ConvexOn ℝ (Icc 0 T₀) (fouStationaryCov H σ lam))
    (hconc : ConcaveOn ℝ (Ici T₁) (fouStationaryCov H σ lam))
    (hinc : ∀ {u₁ u₂ v₁ v₂ : ℝ}, u₁ ≤ u₂ → v₁ ≤ v₂ →
      |RoughPath.rectIncrement (fouCovRect H σ lam) (u₁, u₂) (v₁, v₂)| ≤
        C_r * min (u₂ - u₁) (v₂ - v₁) ^ (2 * H))
    (hmvt : ∀ τ ∈ Icc (T₀ / 3) (2 * T₁), |deriv (deriv (fouStationaryCov H σ lam)) τ| ≤ M₂)
    {s t : ℝ} {m n : ℕ} {u v : ℕ → ℝ}
    (hu : MonotoneOn u (Set.Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc s t)
    (hv : MonotoneOn v (Set.Iic n)) (hvs : ∀ j ≤ n, v j ∈ Icc s t) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ‖RoughPath.rectIncrement (fouCovRect H σ lam) (u i, u (i + 1)) (v j, v (j + 1))‖ ^
          (1 / (2 * H))) ≤
      2 * ((max ((2 * T₁ + T₀ / 3) / (T₀ / 3) + 3) 3 + 6) * C_r ^ (1 / (2 * H)) +
        M₂ ^ (1 / (2 * H)) * (T₀ / 3) ^ (2 * (1 / (2 * H)) - 2) * (2 * T₁ + T₀)) *
        max (t - s) 0 := by
  classical
  let ρ : ℝ := 1 / (2 * H); let δ : ℝ := T₀ / 3; let N₀ : ℝ := max ((2 * T₁ + δ) / δ + 3) 3
  let K_row : ℝ := (N₀ + 5) * C_r ^ ρ + M₂ ^ ρ * δ ^ (2 * ρ - 2) * (2 * T₁ + T₀)
  have h1 := global_grid_half_rpow_le hH0 hH1 hT₀ hT01 hC_r hM₂ hconv hconc hinc hmvt hu hus hv
  have h2 := global_grid_half_rpow_le hH0 hH1 hT₀ hT01 hC_r hM₂ hconv hconc hinc hmvt hv hvs hu
  have h2s : (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter
        (fun j ↦ v (j + 1) - v j ≤ u (i + 1) - u i ∧ v j < u (i + 1) + T₁),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) ≤ K_row * max (t - s) 0 := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _]
    calc _ = ∑ j ∈ Finset.range n, ∑ i ∈ (Finset.range m).filter
            (fun i ↦ v (j + 1) - v j ≤ u (i + 1) - u i ∧ v j < u (i + 1) + T₁),
            fouCellNorm H σ lam (v j) (v (j + 1)) (u i) (u (i + 1)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ fouCellNorm_symm
      _ ≤ K_row * max (t - s) 0 := h2
  have hfarR := global_grid_far_right_rpow_le hH0 hH1 hC_r hconc hinc hu hus hv
  have hfarL_base := global_grid_far_right_rpow_le hH0 hH1 hC_r hconc hinc hv hvs hu
  have hfarL : (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter (fun j ↦ v (j + 1) + T₁ ≤ u i),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) ≤ C_r ^ ρ * max (t - s) 0 := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _, Finset.sum_comm]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) hfarL_base
    rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ fouCellNorm_symm
  have hcover : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      ‖RoughPath.rectIncrement (fouCovRect H σ lam) (u i, u (i + 1)) (v j, v (j + 1))‖ ^ ρ ≤
      (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter
        (fun j ↦ u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) +
      (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter
        (fun j ↦ v (j + 1) - v j ≤ u (i + 1) - u i ∧ v j < u (i + 1) + T₁),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) +
      (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter (fun j ↦ v (j + 1) + T₁ ≤ u i),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) +
      (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range n).filter (fun j ↦ u (i + 1) + T₁ ≤ v j),
        fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))) := by
    simp_rw [Real.norm_eq_abs, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    let a := fouCellNorm H σ lam (u i) (u (i + 1)) (v j) (v (j + 1))
    have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
    have step : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then a else 0) := fun P _ ↦ by
      split_ifs
      · exact ha
      · exact le_rfl
    have hthen : ∀ {P : Prop} [Decidable P], P → (if P then a else 0) = a :=
      fun {P} [_] h ↦ ite_eq_then h
    rcases le_total (u (i + 1) - u i) (v (j + 1) - v j) with hle | hge
    · by_cases hL : v (j + 1) + T₁ ≤ u i
      · linarith [step (u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁),
          step (v (j + 1) - v j ≤ u (i + 1) - u i ∧ v j < u (i + 1) + T₁),
          step (u (i + 1) + T₁ ≤ v j), hthen hL]
      · have h1c : u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁ := ⟨hle, not_le.mp hL⟩
        linarith [step (v (j + 1) - v j ≤ u (i + 1) - u i ∧ v j < u (i + 1) + T₁),
          step (v (j + 1) + T₁ ≤ u i), step (u (i + 1) + T₁ ≤ v j),
          hthen h1c]
    · by_cases hR : u (i + 1) + T₁ ≤ v j
      · linarith [step (u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁),
          step (v (j + 1) - v j ≤ u (i + 1) - u i ∧ v j < u (i + 1) + T₁),
          step (v (j + 1) + T₁ ≤ u i), hthen hR]
      · have h2c : v (j + 1) - v j ≤ u (i + 1) - u i ∧ v j < u (i + 1) + T₁ := ⟨hge, not_le.mp hR⟩
        linarith [step (u (i + 1) - u i ≤ v (j + 1) - v j ∧ u i < v (j + 1) + T₁),
          step (v (j + 1) + T₁ ≤ u i), step (u (i + 1) + T₁ ≤ v j),
          hthen h2c]
  calc _ ≤ K_row * max (t - s) 0 + K_row * max (t - s) 0 +
          C_r ^ ρ * max (t - s) 0 + C_r ^ ρ * max (t - s) 0 :=
        hcover.trans (add_le_add (add_le_add (add_le_add h1 h2s) hfarL) hfarR)
    _ = 2 * ((N₀ + 6) * C_r ^ ρ + M₂ ^ ρ * δ ^ (2 * ρ - 2) * (2 * T₁ + T₀)) *
          max (t - s) 0 := by dsimp [K_row]; ring

private lemma exists_global_grid_bound {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {σ : ℝ} (hσ : σ ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C ≥ 0, ∀ {s t : ℝ} {m n : ℕ} {u v : ℕ → ℝ},
      MonotoneOn u (Set.Iic m) → (∀ i ≤ m, u i ∈ Icc s t) →
      MonotoneOn v (Set.Iic n) → (∀ j ≤ n, v j ∈ Icc s t) →
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          ‖RoughPath.rectIncrement (fouCovRect H σ lam) (u i, u (i + 1)) (v j, v (j + 1))‖ ^
            (1 / (2 * H))) ≤
        C * max (t - s) 0 := by
  obtain ⟨T₀, T₁, hT₀, hT01, _, _, _, hconv, hconc, _⟩ :=
    exists_convex_concave_fouStationaryCov hH0 hH1 hσ hlam
  obtain ⟨C_r, hC_r, hC_r_bd⟩ := holder_fouStationaryCov_real hH0 hH1 σ hlam
  obtain ⟨M₂, hM₂, hmvt⟩ := bdd_deriv2_fouStationaryCov_Icc hH0 σ lam (by positivity : 0 < T₀ / 3)
    (by linarith : T₀ / 3 ≤ 2 * T₁)
  let C₀ : ℝ := 2 * C_r; let ρ : ℝ := 1 / (2 * H); let δ : ℝ := T₀ / 3
  let N₀ : ℝ := max ((2 * T₁ + δ) / δ + 3) 3
  let C : ℝ := 2 * ((N₀ + 6) * C₀ ^ ρ + M₂ ^ ρ * δ ^ (2 * ρ - 2) * (2 * T₁ + T₀))
  have hN0_nn : 0 ≤ N₀ := le_trans (by norm_num) (le_max_right _ _)
  have hC0 : 0 ≤ C := mul_nonneg zero_le_two (add_nonneg
    (mul_nonneg (by linarith) (Real.rpow_nonneg (mul_nonneg zero_le_two hC_r) _))
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₂ _) (Real.rpow_nonneg (by positivity) _))
      (by linarith [hT₀.trans hT01])))
  refine ⟨C, hC0, fun hu hus hv hvs ↦ global_grid_sum_rpow_le hH0 hH1 hT₀ hT01
    (mul_nonneg zero_le_two hC_r) hM₂ hconv hconc
    (fun hu' hv' ↦ abs_rectIncrement_fouStationaryCov_pure hH0 hC_r hC_r_bd hu' hv')
    hmvt hu hus hv hvs⟩

/-- **Corollary 3.4 (global finiteness)**: for $0 < H < 1/2$,
$\lambda > 0$, any two-sided fBM $B$, and all $s, t \in \mathbb{R}$, the stationary fOU
covariance kernel $R_{\bar X}$ has finite two-dimensional $1 / (2H)$-variation on $[s, t]^2$
(and in particular on $[0, T]^2$). -/
theorem hasFiniteTwoDimPVar_fouStationary1D {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) :
    RoughPath.HasFiniteTwoDimPVar (1 / (2 * H))
      (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P)
      s t s t := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [rectCov_zero_eq_zero, RoughPath.hasFiniteTwoDimPVar_iff,
      RoughPath.twoDimEPVar_zero (by positivity)]
    exact ENNReal.zero_ne_top
  · obtain ⟨C, _, hC⟩ := exists_global_grid_bound hH0 hH1 hσ hlam
    rw [rectCov_eq_fouCovRect hB σ hlam]
    exact RoughPath.hasFiniteTwoDimPVar_of_sum_norm_rpow_le (by positivity)
      fun _ _ _ _ hu hus hv hvs ↦ hC hu hus hv hvs

/-- **Corollary 3.4 (global `T`-independent bound)**: for
$0 < H < 1/2$ and $\lambda > 0$, there exists $C \ge 0$ depending ONLY on $(H, \sigma, \lambda)$
(completely independent of $T, s, t$) such that for every two-sided fBM $B$ and all $s \le t$
(in particular all $T \ge 0$ and $s, t \in [0, T]$ with $s \le t$),
$V_{1/(2H)}(R_{\bar X}; [s, t]^2)^{1/(2H)} \le C (t - s)$. -/
theorem twoDimPVar_fouStationary1D_rpow_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω},
      IsTwoSidedFBM H B P → ∀ {s t : ℝ}, s ≤ t →
      RoughPath.twoDimPVar (1 / (2 * H))
        (fun uv : ℝ × ℝ ↦ ∫ ω, fouStationary1D σ lam B uv.1 ω * fouStationary1D σ lam B uv.2 ω ∂P)
        s t s t ^ (1 / (2 * H)) ≤ C * (t - s) := by
  by_cases hσ : σ = 0
  · refine ⟨0, le_rfl, fun {Ω} _ {B P} _ {s t} _ ↦ ?_⟩; subst hσ
    rw [rectCov_zero_eq_zero, RoughPath.twoDimPVar_zero (by positivity),
      Real.zero_rpow (by positivity : (1 : ℝ) / (2 * H) ≠ 0), zero_mul]
  · obtain ⟨C, hC0, hC⟩ := exists_global_grid_bound hH0 hH1 hσ hlam
    refine ⟨C, hC0, fun {Ω} _ {B P} hB {s t} hst ↦ ?_⟩
    rw [rectCov_eq_fouCovRect hB σ hlam]
    let ρ : ℝ := 1 / (2 * H); have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    let Bnd : ℝ := (C * (t - s)) ^ (1 / ρ)
    have hBnd_p : Bnd ^ ρ = C * (t - s) := by
      dsimp only [Bnd]; rw [← Real.rpow_mul (mul_nonneg hC0 hts),
        one_div_mul_cancel (by positivity : ρ ≠ 0), Real.rpow_one]
    have hle : RoughPath.twoDimPVar ρ (fouCovRect H σ lam) s t s t ≤ Bnd :=
      RoughPath.twoDimPVar_le_of_sum_norm_rpow_le (by positivity)
        (Real.rpow_nonneg (mul_nonneg hC0 hts) _) fun _ _ _ _ hu hus hv hvs ↦ by
          rw [hBnd_p]; exact (hC hu hus hv hvs).trans_eq (by rw [max_eq_left hts])
    exact (Real.rpow_le_rpow (RoughPath.twoDimPVar_nonneg ρ _ s t s t) hle
      (by positivity : 0 ≤ ρ)).trans_eq hBnd_p

end GlobalTwoDimPVar

end Papers.arxiv_1803_11039
