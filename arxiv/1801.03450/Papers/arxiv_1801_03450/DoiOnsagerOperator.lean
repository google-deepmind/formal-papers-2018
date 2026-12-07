module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1801_03450.DegreeProperties
public import Papers.arxiv_1801_03450.DoiOnsagerKernel

/-!
# Continuity, Compactness, Regularity, and Degree Equivalence for the 2D Doi–Onsager Operator

This module formalizes Theorem 4.1 (`[Niksirat14]`), Proposition 4.2, and Lemma 4.3 from
Section 4 of Mohammad Niksirat, *"A new generalization of Browder's degree"* (`arXiv:1801.03450v4`):

* `continuous_doiGammaY` and `isCompact_closure_image_doiGammaY` (**Theorem 4.1**, `[Niksirat14]`):
  continuity and compactness of the 2D Doi–Onsager operator $\Gamma : Y \to Y$.
* `doiOpY`, `doiOpAsYDual`, `doiOpAsXDual`: the nonlinear operator $A[u] = u - \lambda \Gamma[u]$
  and its dualized representations in $Y^*$ and $X^*$.
* `mem_doiY_of_doiOp_eq_zero` (**Proposition 4.2**): any $X$-solution of $A[u] = 0$ with
  $e^{-u} \in L^1(0, 2\pi)$ lies in $Y$ and solves $A[u] = 0$ in $Y$.
* `isAdmissibleMap_doiOpAsYDual` and `sPlusDegree_doiOpAsYDual_eq_doiOpAsXDual` (**Lemma 4.3**):
  admissibility of $A : Y \to Y^*$ and coincidence of the stabilized Galerkin Brouwer degrees of
  $A : Y \to Y^*$ and $A : Y \to X^*$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1801_03450

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal NNReal InnerProductSpace Interval Topology

local instance instIsFiniteMeasureIoo2piOp :
    IsFiniteMeasure (volume.restrict (Ioo 0 (2 * Real.pi))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-! ### Part 1: Theorem 4.1 (`[Niksirat14]`) — Continuity and Compactness of `doiGammaY` -/

theorem norm_doiRep_le_sqrt_two_pi_mul_norm (u : DoiY) :
    ‖doiRep u‖ ≤ Real.sqrt (2 * Real.pi) * ‖u‖ :=
  (norm_doiRep_le_sqrt_two_pi_mul_gradient u).trans
    (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le u.1) (Real.sqrt_nonneg _))

private lemma abs_exp_sub_exp_le_of_le {M x y : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have hordered : ∀ a b : ℝ, a ≤ b → b ≤ M → Real.exp b - Real.exp a ≤ Real.exp M * (b - a) := by
    intro a b hab hbM
    have h1 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
    have hexp_eq : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hexp_eq]
    calc
      Real.exp b * (1 - Real.exp (a - b)) ≤ Real.exp b * (b - a) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg b)
      _ ≤ Real.exp M * (b - a) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbM) (sub_nonneg.mpr hab)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact hordered x y hxy hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered y x hyx hx

private lemma integral_abs_exp_neg_sub_le {M : ℝ} (u v : DoiY)
    (huM : ‖doiRep u‖ ≤ M) (hvM : ‖doiRep v‖ ≤ M) :
    ∫ θ' in Ioo 0 (2 * Real.pi),
        |Real.exp (-((doiEmbed u : L2TwoPi) θ')) - Real.exp (-((doiEmbed v : L2TwoPi) θ'))| ≤
      Real.exp M * Real.sqrt (2 * Real.pi) * ‖doiEmbed u - doiEmbed v‖ := by
  have hconst_int : ∀ c : ℝ, ∫ _ in Ioo (0 : ℝ) (2 * Real.pi), c = (2 * Real.pi) * c := fun c ↦ by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  have habs_ae : ∀ w : DoiY, ‖doiRep w‖ ≤ M →
      ∀ᵐ θ ∂volume.restrict (Ioo 0 (2 * Real.pi)), |(doiEmbed w : L2TwoPi) θ| ≤ M := fun w hwM ↦ by
    filter_upwards [coe_doiEmbed_ae_doiRep w] with θ hθ
    rw [hθ]
    have hle := ContinuousMap.norm_coe_le_norm (doiRep w)
      (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ)
    rw [Real.norm_eq_abs] at hle; exact hle.trans hwM
  have hexp_lip : ∀ᵐ θ' ∂volume.restrict (Ioo 0 (2 * Real.pi)),
      |Real.exp (-((doiEmbed u : L2TwoPi) θ')) - Real.exp (-((doiEmbed v : L2TwoPi) θ'))| ≤
        Real.exp M * |((doiEmbed u : L2TwoPi) - (doiEmbed v : L2TwoPi)) θ'| := by
    filter_upwards [habs_ae u huM, habs_ae v hvM,
      Lp.coeFn_sub (doiEmbed u : L2TwoPi) (doiEmbed v : L2TwoPi)] with θ' hu1 hv1 hsub
    rw [hsub, Pi.sub_apply]
    have h1 := abs_exp_sub_exp_le_of_le (neg_le.mp (abs_le.mp hu1).1) (neg_le.mp (abs_le.mp hv1).1)
    rwa [show -((doiEmbed u : L2TwoPi) θ') - -((doiEmbed v : L2TwoPi) θ') =
      -(((doiEmbed u : L2TwoPi) θ') - ((doiEmbed v : L2TwoPi) θ')) by ring, abs_neg] at h1
  have hcs : ∫ θ' in Ioo 0 (2 * Real.pi),
      |((doiEmbed u : L2TwoPi) - (doiEmbed v : L2TwoPi)) θ'| ≤
      Real.sqrt (2 * Real.pi) * ‖doiEmbed u - doiEmbed v‖ := by
    let diffL2 : L2TwoPi := (doiEmbed u : L2TwoPi) - (doiEmbed v : L2TwoPi)
    let oneL2 : L2TwoPi := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    let absL2 : L2TwoPi := (Lp.memLp diffL2).norm.toLp (fun θ ↦ ‖diffL2 θ‖)
    have hinner_eq : ∫ θ' in Ioo 0 (2 * Real.pi), |diffL2 θ'| = ⟪oneL2, absL2⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp,
        (Lp.memLp diffL2).norm.coeFn_toLp] with θ h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, mul_one]
    have hone_norm : ‖oneL2‖ = Real.sqrt (2 * Real.pi) := by
      have hsq : ‖oneL2‖ ^ 2 = 2 * Real.pi := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae : (fun θ : ℝ ↦ inner ℝ (oneL2 θ) (oneL2 θ)) =ᵐ[
            volume.restrict (Ioo 0 (2 * Real.pi))] fun _ ↦ (1 : ℝ) := by
          filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with θ h1
          rw [h1, RCLike.inner_apply, conj_trivial, mul_one]
        rw [integral_congr_ae hae, hconst_int, mul_one]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have habs_norm : ‖absL2‖ = ‖doiEmbed u - doiEmbed v‖ := by
      have h1 : ‖absL2‖ = ‖diffL2‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        exact (eLpNorm_congr_ae (Lp.memLp diffL2).norm.coeFn_toLp).trans
          (eLpNorm_norm (diffL2 : ℝ → ℝ) (Lp.aestronglyMeasurable diffL2))
      have hnorm_eq : ‖diffL2‖ = ‖doiEmbed u - doiEmbed v‖ := rfl
      exact h1.trans hnorm_eq
    rw [hinner_eq, ← hone_norm, ← habs_norm]
    exact real_inner_le_norm oneL2 absL2
  calc
    ∫ θ' in Ioo 0 (2 * Real.pi),
        |Real.exp (-((doiEmbed u : L2TwoPi) θ')) - Real.exp (-((doiEmbed v : L2TwoPi) θ'))|
        ≤ ∫ θ' in Ioo 0 (2 * Real.pi),
            Real.exp M * |((doiEmbed u : L2TwoPi) - (doiEmbed v : L2TwoPi)) θ'| :=
          integral_mono_ae ((integrable_exp_neg_of_doiY u).sub (integrable_exp_neg_of_doiY v)).norm
            (((Lp.memLp ((doiEmbed u : L2TwoPi) - (doiEmbed v : L2TwoPi))).integrable
              one_le_two).norm.const_mul _) hexp_lip
    _ = Real.exp M * ∫ θ' in Ioo 0 (2 * Real.pi),
          |((doiEmbed u : L2TwoPi) - (doiEmbed v : L2TwoPi)) θ'| :=
          MeasureTheory.integral_const_mul _ _
    _ ≤ Real.exp M * Real.sqrt (2 * Real.pi) * ‖doiEmbed u - doiEmbed v‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (Real.exp_nonneg M)

theorem norm_doiGammaY_sub_le_of_norm_doiRep_le (K : DoiKernel) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : DoiY,
      ‖doiRep u‖ ≤ M → ‖doiRep v‖ ≤ M →
      ‖doiGammaY K u - doiGammaY K v‖ ≤ C * ‖doiEmbed u - doiEmbed v‖ := by
  have _ := hM
  let denMin : ℝ := (2 * Real.pi) * Real.exp (-M)
  have hdenMin_pos : 0 < denMin := by positivity
  let C_dens : ℝ := (denMin⁻¹ + denMin⁻¹ ^ 2 * (2 * Real.pi * Real.exp M)) *
      Real.exp M * Real.sqrt (2 * Real.pi)
  have hC_dens_nonneg : 0 ≤ C_dens := by positivity
  let C : ℝ := (K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi) * C_dens
  refine ⟨C, mul_nonneg (mul_nonneg (by linarith [K.supNorm_pos, K.derivBound_nonneg])
    (Real.sqrt_nonneg _)) hC_dens_nonneg, fun u v huM hvM ↦ ?_⟩
  let uL2 : L2TwoPi := (doiEmbed u : L2TwoPi)
  let vL2 : L2TwoPi := (doiEmbed v : L2TwoPi)
  have habs_ae : ∀ w : DoiY, ‖doiRep w‖ ≤ M →
      ∀ᵐ θ ∂volume.restrict (Ioo 0 (2 * Real.pi)), |(doiEmbed w : L2TwoPi) θ| ≤ M := fun w hwM ↦ by
    filter_upwards [coe_doiEmbed_ae_doiRep w] with θ hθ
    rw [hθ]
    have hle := ContinuousMap.norm_coe_le_norm (doiRep w)
      (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ)
    rw [Real.norm_eq_abs] at hle; exact hle.trans hwM
  have hv_abs_ae := habs_ae v hvM
  have hint_u := integrable_exp_neg_of_doiY u; have hint_v := integrable_exp_neg_of_doiY v
  have hconst_int : ∀ c : ℝ, ∫ _ in Ioo (0 : ℝ) (2 * Real.pi), c = (2 * Real.pi) * c := fun c ↦ by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  have hvol_ne_top : volume (Ioo (0 : ℝ) (2 * Real.pi)) ≠ ∞ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hden_ge : ∀ w : DoiY, ‖doiRep w‖ ≤ M → denMin ≤ doiDenom (doiEmbed w : L2TwoPi) := by
    intro w hwM; rw [doiDenom_apply]; dsimp only [denMin]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ← hconst_int]
    refine integral_mono_ae (integrableOn_const hvol_ne_top) (integrable_exp_neg_of_doiY w) ?_
    filter_upwards [habs_ae w hwM] with θ hθ; rw [Real.exp_le_exp]; linarith [(abs_le.mp hθ).2]
  have hden_u_ge : denMin ≤ doiDenom uL2 := hden_ge u huM
  have hden_v_ge : denMin ≤ doiDenom vL2 := hden_ge v hvM
  have hden_v_le : doiDenom vL2 ≤ 2 * Real.pi * Real.exp M := by
    rw [doiDenom_apply]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ← hconst_int]
    refine integral_mono_ae hint_v (integrableOn_const hvol_ne_top) ?_
    filter_upwards [hv_abs_ae] with θ hθ; rw [Real.exp_le_exp]; linarith [(abs_le.mp hθ).1]
  have hL1_exp : ∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')| ≤
      Real.exp M * Real.sqrt (2 * Real.pi) * ‖doiEmbed u - doiEmbed v‖ :=
    integral_abs_exp_neg_sub_le u v huM hvM
  let ρ : ℝ → ℝ := fun θ' ↦
    (doiDenom uL2)⁻¹ * Real.exp (-uL2 θ') - (doiDenom vL2)⁻¹ * Real.exp (-vL2 θ')
  have hden_u_pos : 0 < doiDenom uL2 := lt_of_lt_of_le hdenMin_pos hden_u_ge
  have hden_v_pos : 0 < doiDenom vL2 := lt_of_lt_of_le hdenMin_pos hden_v_ge
  have hden_diff : |(doiDenom uL2)⁻¹ - (doiDenom vL2)⁻¹| ≤
      denMin⁻¹ ^ 2 * ∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')| := by
    have hden_sub : |doiDenom vL2 - doiDenom uL2| ≤
        ∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')| := by
      rw [doiDenom_apply, doiDenom_apply]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_sub hint_v hint_u]
      refine ((Real.norm_eq_abs _).symm.trans_le
        (MeasureTheory.norm_integral_le_integral_norm _)).trans_eq ?_
      refine integral_congr_ae (ae_of_all _ fun θ' ↦ ?_)
      dsimp only [uL2, vL2]
      rw [Real.norm_eq_abs, abs_sub_comm]
    rw [inv_sub_inv hden_u_pos.ne' hden_v_pos.ne', abs_div,
      abs_of_pos (mul_pos hden_u_pos hden_v_pos)]
    calc
      |doiDenom vL2 - doiDenom uL2| / (doiDenom uL2 * doiDenom vL2)
          ≤ (∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')|) /
              (denMin * denMin) := by gcongr
      _ = denMin⁻¹ ^ 2 *
            ∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')| := by ring
  have hL1_ρ : ∫ θ' in Ioo 0 (2 * Real.pi), |ρ θ'| ≤ C_dens * ‖doiEmbed u - doiEmbed v‖ := by
    have hpt_ρ : ∀ θ' : ℝ, |ρ θ'| ≤
        denMin⁻¹ * |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')| +
          |(doiDenom uL2)⁻¹ - (doiDenom vL2)⁻¹| * Real.exp (-vL2 θ') := fun θ' ↦ by
      rw [show ρ θ' = (doiDenom uL2)⁻¹ * (Real.exp (-uL2 θ') - Real.exp (-vL2 θ')) +
          ((doiDenom uL2)⁻¹ - (doiDenom vL2)⁻¹) * Real.exp (-vL2 θ') by dsimp [ρ]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hden_u_pos)]; gcongr
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hden_v_nonneg : 0 ≤ doiDenom vL2 := hden_v_pos.le
    have hden_v_eq : ∫ θ' in Ioo 0 (2 * Real.pi), Real.exp (-vL2 θ') = doiDenom vL2 := by
      rw [doiDenom_apply]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    calc
      ∫ θ' in Ioo 0 (2 * Real.pi), |ρ θ'|
          ≤ ∫ θ' in Ioo 0 (2 * Real.pi),
              (denMin⁻¹ * |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')| +
                |(doiDenom uL2)⁻¹ - (doiDenom vL2)⁻¹| * Real.exp (-vL2 θ')) :=
            integral_mono ((hint_u.const_mul _).sub (hint_v.const_mul _)).norm
              (((hint_u.sub hint_v).norm.const_mul _).add (hint_v.const_mul _)) hpt_ρ
      _ = denMin⁻¹ * (∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')|) +
            |(doiDenom uL2)⁻¹ - (doiDenom vL2)⁻¹| * doiDenom vL2 := by
            have hadd := integral_add ((hint_u.sub hint_v).norm.const_mul denMin⁻¹)
              (hint_v.const_mul |(doiDenom uL2)⁻¹ - (doiDenom vL2)⁻¹|)
            simp only [Real.norm_eq_abs, Pi.sub_apply] at hadd
            rw [hadd, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
              hden_v_eq]
      _ ≤ denMin⁻¹ * (∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')|) +
            (denMin⁻¹ ^ 2 *
              ∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')|) *
              (2 * Real.pi * Real.exp M) := by gcongr
      _ = (denMin⁻¹ + denMin⁻¹ ^ 2 * (2 * Real.pi * Real.exp M)) *
            ∫ θ' in Ioo 0 (2 * Real.pi), |Real.exp (-uL2 θ') - Real.exp (-vL2 θ')| := by ring
      _ ≤ (denMin⁻¹ + denMin⁻¹ ^ 2 * (2 * Real.pi * Real.exp M)) *
            (Real.exp M * Real.sqrt (2 * Real.pi) * ‖doiEmbed u - doiEmbed v‖) :=
            mul_le_mul_of_nonneg_left hL1_exp (by positivity)
      _ = C_dens * ‖doiEmbed u - doiEmbed v‖ := by dsimp only [C_dens]; ring
  let d : ℝ → ℝ := fun θ ↦ doiRawEval K uL2 θ - doiRawEval K vL2 θ
  have hρ_int : Integrable ρ (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    (hint_u.const_mul _).sub (hint_v.const_mul _)
  have hkρ_int : ∀ θ : ℝ,
      Integrable (fun θ' : ℝ ↦ K.eval (θ - θ') * ρ θ') (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    fun θ ↦ hρ_int.bdd_mul (c := K.supNorm)
      (K.continuous_eval.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun θ' ↦ K.abs_eval_le_supNorm _)
  have hd_eq : ∀ θ : ℝ, d θ = ∫ θ' in Ioo 0 (2 * Real.pi), K.eval (θ - θ') * ρ θ' := fun θ ↦ by
    dsimp only [d, ρ]; rw [doiRawEval_apply, doiRawEval_apply]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_sub
        (((intervalIntegrable_kernel_mul_exp K hint_u θ).1.congr_set_ae Ioo_ae_eq_Ioc).const_mul _)
        (((intervalIntegrable_kernel_mul_exp K hint_v θ).1.congr_set_ae Ioo_ae_eq_Ioc).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun θ' ↦ by ring)
  have hint_bound : ∀ (g : ℝ → ℝ) (B : ℝ),
      Integrable (fun θ' : ℝ ↦ g θ' * ρ θ') (volume.restrict (Ioo 0 (2 * Real.pi))) →
      (∀ θ' : ℝ, |g θ'| ≤ B) →
      |∫ θ' in Ioo 0 (2 * Real.pi), g θ' * ρ θ'| ≤
        B * ∫ θ' in Ioo 0 (2 * Real.pi), |ρ θ'| := fun g B hg_int hgB ↦ by
    refine ((Real.norm_eq_abs _).symm.trans_le
      (MeasureTheory.norm_integral_le_integral_norm _)).trans ?_
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono hg_int.norm (hρ_int.norm.const_mul _) fun θ' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hgB θ') (abs_nonneg _)
  have hd_sup : ∀ θ : ℝ, |d θ| ≤ K.supNorm * (C_dens * ‖doiEmbed u - doiEmbed v‖) := fun θ ↦ by
    rw [hd_eq θ]
    exact (hint_bound _ K.supNorm (hkρ_int θ) fun θ' ↦ K.abs_eval_le_supNorm _).trans
      (mul_le_mul_of_nonneg_left hL1_ρ K.supNorm_pos.le)
  have hlip_d_nonneg : 0 ≤ K.derivBound * (C_dens * ‖doiEmbed u - doiEmbed v‖) :=
    mul_nonneg K.derivBound_nonneg (mul_nonneg hC_dens_nonneg (norm_nonneg _))
  have hd_lip :
      LipschitzWith (Real.toNNReal (K.derivBound * (C_dens * ‖doiEmbed u - doiEmbed v‖))) d := by
    rw [lipschitzWith_iff_dist_le_mul]; intro θ₁ θ₂
    rw [Real.coe_toNNReal _ hlip_d_nonneg, Real.dist_eq, Real.dist_eq, hd_eq θ₁, hd_eq θ₂,
      ← integral_sub (hkρ_int θ₁) (hkρ_int θ₂)]
    have heq_sub : (fun θ' : ℝ ↦ K.eval (θ₁ - θ') * ρ θ' - K.eval (θ₂ - θ') * ρ θ') =
        fun θ' : ℝ ↦ (K.eval (θ₁ - θ') - K.eval (θ₂ - θ')) * ρ θ' :=
      funext fun θ' ↦ by ring
    have hint_kdiff : Integrable
        (fun θ' : ℝ ↦ (K.eval (θ₁ - θ') - K.eval (θ₂ - θ')) * ρ θ')
        (volume.restrict (Ioo 0 (2 * Real.pi))) :=
      ((hkρ_int θ₁).sub (hkρ_int θ₂)).congr (ae_of_all _ fun θ' ↦ by simp [sub_mul])
    rw [heq_sub]
    have h1 := hint_bound (fun θ' ↦ K.eval (θ₁ - θ') - K.eval (θ₂ - θ'))
      (K.derivBound * |θ₁ - θ₂|) hint_kdiff fun θ' ↦ by
        have hlip := K.lipschitz_eval.dist_le_mul (θ₁ - θ') (θ₂ - θ')
        rw [Real.coe_toNNReal K.derivBound K.derivBound_nonneg, Real.dist_eq, Real.dist_eq,
          show θ₁ - θ' - (θ₂ - θ') = θ₁ - θ₂ by ring] at hlip
        exact hlip
    have hnonneg_lip : 0 ≤ K.derivBound * |θ₁ - θ₂| :=
      mul_nonneg K.derivBound_nonneg (abs_nonneg _)
    exact h1.trans ((mul_le_mul_of_nonneg_left hL1_ρ hnonneg_lip).trans_eq (by ring))
  obtain ⟨w_diff, _, hw_val, hw_grad⟩ :=
    exists_doiY_of_lipschitz hlip_d_nonneg hd_lip
      (fun θ ↦ by dsimp [d]; rw [doiRawEval_add_pi, doiRawEval_add_pi])
      (fun θ ↦ by dsimp [d]; rw [doiRawEval_two_pi_sub K (doiEmbed u),
        doiRawEval_two_pi_sub K (doiEmbed v)])
      (by
        dsimp only [d]
        rw [intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (lipschitzWith_doiRawEval K hint_u).continuous _ _)
          (Continuous.intervalIntegrable (lipschitzWith_doiRawEval K hint_v).continuous _ _),
          integral_doiRawEval_eq_zero K hint_u, integral_doiRawEval_eq_zero K hint_v, sub_zero])
  have hw_eq : doiGammaY K u - doiGammaY K v = w_diff := by
    apply doiEmbed_injective; apply Subtype.ext
    rw [map_sub, Submodule.coe_sub, coe_doiEmbed_apply, coe_doiEmbed_apply, coe_doiEmbed_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (doiGammaY K u).1)
        (TauCeti.W1p.value (doiGammaY K v).1),
      value_doiGammaY_ae K u, value_doiGammaY_ae K v, hw_val] with θ hsub hu1 hv1 hw1
    rw [hsub, Pi.sub_apply, hu1, hv1, hw1]
  have hval_norm := norm_value_le_of_ae_bound
    (mul_nonneg K.supNorm_pos.le (mul_nonneg hC_dens_nonneg (norm_nonneg _)))
    hd_lip.continuous.aestronglyMeasurable hw_val hd_sup
  rw [hw_eq]
  exact (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans
    ((add_le_add hval_norm hw_grad).trans_eq (by dsimp [C]; ring))

/-- **Theorem 4.1 (`[Niksirat14]`, Continuity, `main.tex:412–414`)**: For every `K : DoiKernel`,
`doiGammaY K` is continuous on `DoiY`. -/
theorem continuous_doiGammaY (K : DoiKernel) : Continuous (doiGammaY K) := by
  rw [Metric.continuous_iff]; intro u₀ ε hε
  let M : ℝ := ‖doiRep u₀‖ + Real.sqrt (2 * Real.pi) + 1
  obtain ⟨C, hC_nonneg, hlip⟩ := norm_doiGammaY_sub_le_of_norm_doiRep_le K
    (add_nonneg (add_nonneg (norm_nonneg (doiRep u₀)) (Real.sqrt_nonneg _)) zero_le_one)
  refine ⟨min 1 (ε / (C * ‖doiEmbed‖ + 1)), by positivity, fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have huM : ‖doiRep u‖ ≤ M := by
    have htri : ‖doiRep u‖ ≤ ‖doiRep (u - u₀)‖ + ‖doiRep u₀‖ := by
      have heq : doiRep u = doiRep (u - u₀) + doiRep u₀ := by simp [doiRep_def]
      rw [heq]; exact norm_add_le _ _
    have hop : ‖doiRep (u - u₀)‖ ≤ Real.sqrt (2 * Real.pi) * ‖u - u₀‖ :=
      norm_doiRep_le_sqrt_two_pi_mul_norm (u - u₀)
    dsimp only [M]; nlinarith [Real.sqrt_nonneg (2 * Real.pi), norm_nonneg (doiRep u₀)]
  have hu₀M : ‖doiRep u₀‖ ≤ M := by dsimp [M]; linarith [Real.sqrt_nonneg (2 * Real.pi)]
  have hemb : ‖doiEmbed u - doiEmbed u₀‖ ≤ ‖doiEmbed‖ * ‖u - u₀‖ := by
    rw [← map_sub]; exact doiEmbed.le_opNorm _
  have hlt : ‖u - u₀‖ < ε / (C * ‖doiEmbed‖ + 1) := lt_of_lt_of_le hu (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hlt
  calc
    ‖doiGammaY K u - doiGammaY K u₀‖ ≤ C * ‖doiEmbed u - doiEmbed u₀‖ := hlip u u₀ huM hu₀M
    _ ≤ C * (‖doiEmbed‖ * ‖u - u₀‖) := by gcongr
    _ ≤ (C * ‖doiEmbed‖ + 1) * ‖u - u₀‖ := by nlinarith [norm_nonneg (u - u₀)]
    _ < ε := by linarith

/-- **Theorem 4.1 (`[Niksirat14]`, Compactness, `main.tex:412–414`)**: For every `K : DoiKernel`,
`doiGammaY K` maps every bounded subset `S ⊆ DoiY` into a relatively compact subset of `DoiY`. -/
theorem isCompact_closure_image_doiGammaY (K : DoiKernel) {S : Set DoiY}
    (hS : Bornology.IsBounded S) :
    IsCompact (closure (doiGammaY K '' S)) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : DoiY)
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by dsimp [R']; positivity
  obtain ⟨C, hC_nonneg, hlip⟩ := norm_doiGammaY_sub_le_of_norm_doiRep_le K
    (mul_nonneg (Real.sqrt_nonneg _) hR'_pos.le)
  have hS_ball : S ⊆ Metric.ball (0 : DoiY) R' := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
    dsimp only [R']; linarith [le_max_left R 0]
  have hS_rep : ∀ u ∈ S, ‖doiRep u‖ ≤ Real.sqrt (2 * Real.pi) * R' := fun u hu ↦
    (norm_doiRep_le_sqrt_two_pi_mul_norm u).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_ball, dist_zero_right] using hS_ball hu : ‖u‖ < R').le
      (Real.sqrt_nonneg _))
  have htb_emb : TotallyBounded (doiEmbed '' S) :=
    (isCompactOperator_doiEmbed.isCompact_closure_image_ball R').totallyBounded.subset
      (subset_closure.trans (closure_mono (Set.image_mono hS_ball)))
  have htb_img : TotallyBounded (doiGammaY K '' S) := by
    rw [Metric.totallyBounded_iff]; intro ε hε
    obtain ⟨t, ht_fin, ht_sub⟩ := Metric.totallyBounded_iff.mp htb_emb
      (ε / (2 * C + 2)) (by positivity)
    classical
    let lift : DoiX → DoiY := fun x ↦
      if hx : ∃ v ∈ S, dist (doiEmbed v) x < ε / (2 * C + 2) then doiGammaY K hx.choose else 0
    refine ⟨t.image lift, ht_fin.image lift, fun y hy ↦ ?_⟩
    obtain ⟨u, huS, rfl⟩ := hy
    obtain ⟨x₀, hx₀t, hdist_x⟩ := Set.mem_iUnion₂.mp (ht_sub (Set.mem_image_of_mem doiEmbed huS))
    rw [Metric.mem_ball] at hdist_x
    have hx₀ : ∃ v ∈ S, dist (doiEmbed v) x₀ < ε / (2 * C + 2) := ⟨u, huS, hdist_x⟩
    have hdist_uv : ‖doiEmbed u - doiEmbed hx₀.choose‖ < 2 * (ε / (2 * C + 2)) := by
      rw [← dist_eq_norm]
      calc
        dist (doiEmbed u) (doiEmbed hx₀.choose)
            ≤ dist (doiEmbed u) x₀ + dist x₀ (doiEmbed hx₀.choose) := dist_triangle _ _ _
        _ = dist (doiEmbed u) x₀ + dist (doiEmbed hx₀.choose) x₀ := by rw [dist_comm x₀]
        _ < ε / (2 * C + 2) + ε / (2 * C + 2) := add_lt_add hdist_x hx₀.choose_spec.2
        _ = 2 * (ε / (2 * C + 2)) := by ring
    have hlt_ε : C * ‖doiEmbed u - doiEmbed hx₀.choose‖ < ε := by
      have h1 : (2 * C + 2) * (ε / (2 * C + 2)) = ε := mul_div_cancel₀ ε (by positivity)
      have hmul : (C + 1) * ‖doiEmbed u - doiEmbed hx₀.choose‖ < ε := by nlinarith
      nlinarith [norm_nonneg (doiEmbed u - doiEmbed hx₀.choose)]
    refine Set.mem_iUnion₂.mpr ⟨lift x₀, Set.mem_image_of_mem lift hx₀t, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [lift]
    rw [dite_eq_left hx₀]
    exact (hlip u hx₀.choose (hS_rep u huS) (hS_rep hx₀.choose hx₀.choose_spec.1)).trans_lt hlt_ε
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_img.closure, isClosed_closure.isComplete⟩

/-! ### Part 2: Nonlinear Operator `A[u] = u - λ Γ[u]`, Proposition 4.2, and Lemma 4.3 -/

/-- The 2D Doi–Onsager nonlinear operator $A[u] = u - \lambda \Gamma[u]$ on `DoiY`. -/
@[expose]
noncomputable def doiOpY (K : DoiKernel) (lam : ℝ) (u : DoiY) : DoiY :=
  u - lam • doiGammaY K u

theorem doiOpY_apply (K : DoiKernel) (lam : ℝ) (u : DoiY) :
    doiOpY K lam u = u - lam • doiGammaY K u := rfl

/-- The dualized operator $A : Y \to Y^*$ given by
$\langle A(u), v \rangle = \langle u - \lambda \Gamma[u], v \rangle_Y$. -/
@[expose]
noncomputable def doiOpAsYDual (K : DoiKernel) (lam : ℝ) (u : DoiY) : StrongDual ℝ DoiY :=
  InnerProductSpace.toDual ℝ DoiY (doiOpY K lam u)

/-- The dualized operator $A : Y \to X^*$ given by
$\langle A(u), x \rangle = \langle i(u - \lambda \Gamma[u]), x \rangle_X$. -/
noncomputable def doiOpAsXDual (K : DoiKernel) (lam : ℝ) (u : DoiY) : StrongDual ℝ DoiX :=
  InnerProductSpace.toDual ℝ DoiX (doiEmbed (doiOpY K lam u))

theorem doiOpAsYDual_apply (K : DoiKernel) (lam : ℝ) (u v : DoiY) :
    doiOpAsYDual K lam u v = ⟪doiOpY K lam u, v⟫_ℝ := by
  change InnerProductSpace.toDual ℝ DoiY (doiOpY K lam u) v = ⟪doiOpY K lam u, v⟫_ℝ
  exact InnerProductSpace.toDual_apply_apply

@[simp]
theorem doiOpAsXDual_apply (K : DoiKernel) (lam : ℝ) (u : DoiY) (x : DoiX) :
    doiOpAsXDual K lam u x = ⟪doiEmbed (doiOpY K lam u), x⟫_ℝ := by
  change InnerProductSpace.toDual ℝ DoiX (doiEmbed (doiOpY K lam u)) x =
    ⟪doiEmbed (doiOpY K lam u), x⟫_ℝ
  exact InnerProductSpace.toDual_apply_apply

theorem doiOpAsYDual_doiBasisY (K : DoiKernel) (lam : ℝ) (u : DoiY) (n : ℕ) :
    doiOpAsYDual K lam u (doiBasisY n) =
      (1 + 4 * (((n : ℝ) + 1) ^ 2)) * doiOpAsXDual K lam u (doiEmbed (doiBasisY n)) := by
  rw [doiOpAsYDual_apply, doiOpAsXDual_apply, real_inner_comm (doiBasisY n) (doiOpY K lam u),
    real_inner_comm (doiEmbed (doiBasisY n)) (doiEmbed (doiOpY K lam u)), doiEmbed_doiBasisY,
    inner_doiBasisY_eq_mul_inner_doiBasisX]

/-- **Proposition 4.2** (`main.tex:418–420`): Any solution $u \in X$ of $u = \lambda \Gamma[u]$
with $e^{-u} \in L^1(0, 2\pi)$ lies in $Y$ and satisfies $A[u] = u - \lambda \Gamma[u] = 0$ in
$Y$. -/
theorem mem_doiY_of_doiOp_eq_zero (K : DoiKernel) (lam : ℝ) {u : DoiX}
    (hint : Integrable (fun θ : ℝ ↦ Real.exp (-u.1 θ)) (volume.restrict (Set.Ioo 0 (2 * Real.pi))))
    (heq : (u : L2TwoPi) =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))]
      fun θ : ℝ ↦ lam * doiRawEval K u.1 θ) :
    ∃ v : DoiY, doiEmbed v = u ∧ doiOpY K lam v = 0 := by
  let f : ℝ → ℝ := fun θ ↦ lam * doiRawEval K u.1 θ
  have hlip_const : 0 ≤ |lam| * K.derivBound := mul_nonneg (abs_nonneg _) K.derivBound_nonneg
  have hf_lip : LipschitzWith (Real.toNNReal (|lam| * K.derivBound)) f := by
    rw [lipschitzWith_iff_dist_le_mul]; intro θ₁ θ₂
    dsimp only [f]
    rw [Real.coe_toNNReal _ hlip_const, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    have h1 := (lipschitzWith_doiRawEval K hint).dist_le_mul θ₁ θ₂
    rw [Real.coe_toNNReal K.derivBound K.derivBound_nonneg, Real.dist_eq, Real.dist_eq] at h1
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
  obtain ⟨v, _, hv_val, _⟩ :=
    exists_doiY_of_lipschitz hlip_const hf_lip
      (fun θ ↦ by dsimp [f]; rw [doiRawEval_add_pi])
      (fun θ ↦ by dsimp [f]; rw [doiRawEval_two_pi_sub K u])
      (by
        dsimp only [f]
        rw [intervalIntegral.integral_const_mul, integral_doiRawEval_eq_zero K hint, mul_zero])
  have hv_emb : doiEmbed v = u := by
    apply Subtype.ext; rw [coe_doiEmbed_apply]; exact Lp.ext (hv_val.trans heq.symm)
  have hgamma_val :
      (TauCeti.W1p.value (lam • doiGammaY K v).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
        f := by
    have hsmul : (lam • doiGammaY K v).1 = lam • (doiGammaY K v).1 := rfl
    rw [hsmul]
    filter_upwards [TauCeti.W1p.value_smul_ae lam (doiGammaY K v).1,
      value_doiGammaY_ae K v] with θ h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, hv_emb]
  have hop_zero : doiOpY K lam v = 0 := by
    rw [doiOpY, sub_eq_zero]
    apply doiEmbed_injective; apply Subtype.ext
    rw [coe_doiEmbed_apply, coe_doiEmbed_apply]
    exact Lp.ext (hv_val.trans hgamma_val.symm)
  exact ⟨v, hv_emb, hop_zero⟩

theorem norm_doiOpY_le (K : DoiKernel) (lam : ℝ) (u : DoiY) :
    ‖doiOpY K lam u‖ ≤
      ‖u‖ + |lam| * ((K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi)) := by
  rw [doiOpY]
  calc
    ‖u - lam • doiGammaY K u‖ ≤ ‖u‖ + ‖lam • doiGammaY K u‖ := norm_sub_le _ _
    _ = ‖u‖ + |lam| * ‖doiGammaY K u‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖u‖ + |lam| * ((K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi)) := by
          gcongr; exact norm_doiGammaY_le K u

private lemma isBoundedOn_doiOpAsYDual (K : DoiKernel) (lam : ℝ) {Ω : Set DoiY}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsBoundedOn (doiOpAsYDual K lam) (closure Ω) := by
  obtain ⟨R, hR⟩ := hΩ_bdd.closure.subset_closedBall (0 : DoiY)
  refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ DoiY)).mpr
    ⟨max R 0 + |lam| * ((K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi)), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only [doiOpAsYDual]
  rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
  exact (norm_doiOpY_le K lam u).trans (add_le_add (huR.trans (le_max_left _ _)) le_rfl)

private lemma hilbert_norm_sq_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u z w : H) (lam : ℝ) (Gu : H) :
    ‖u - z‖ ^ 2 = ⟪u - lam • Gu, u - z⟫_ℝ + (-⟪z - lam • w, u - z⟫_ℝ) +
      (-⟪lam • (w - Gu), u - z⟫_ℝ) := by
  have hvec : u - z = (u - lam • Gu) - (z - lam • w) - lam • (w - Gu) := by
    rw [smul_sub]; abel
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => arg 2; rw [hvec]
  rw [inner_sub_left, inner_sub_left]
  ring

private lemma isSPlusOn_hilbert_compact_perturbation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (G : H → H) (lam : ℝ) {M_G : ℝ}
    (hM_G : 0 ≤ M_G) (hG_bdd : ∀ u : H, ‖G u‖ ≤ M_G)
    (hG_comp : ∀ {S : Set H}, Bornology.IsBounded S → IsCompact (closure (G '' S)))
    {Ω : Set H} (hΩ_bdd : Bornology.IsBounded Ω) :
    IsSPlusOn (ContinuousLinearMap.id ℝ H)
      (fun u ↦ InnerProductSpace.toDual ℝ H (u - lam • G u)) (closure Ω) := by
  intro u z hu_cl hweak hlimsup
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    hΩ_bdd.closure.subset (Set.range_subset_iff.mpr hu_cl)
  have hcomp : IsCompact (closure (G '' Set.range u)) := hG_comp hu_bdd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨w, _, ψ, hψ, hw_lim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (Set.mem_image_of_mem _ ⟨φ k, rfl⟩)
  refine ⟨ψ, ?_⟩
  let u' : ℕ → H := fun k ↦ u (φ (ψ k))
  have hinner_z : Tendsto (fun k ↦ ⟪z - lam • w, u' k - z⟫_ℝ) atTop (nhds 0) := by
    let fz : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (z - lam • w)
    have hlim_sub : Tendsto (fun k ↦ fz (u' k) - fz z) atTop (nhds 0) := by
      have h1 : Tendsto (fun k ↦ fz (u' k) - fz z) atTop (nhds (fz z - fz z)) :=
        ((hweak fz).comp (hφ.comp hψ.tendsto_atTop)).sub_const (fz z)
      rwa [sub_self] at h1
    refine hlim_sub.congr fun k ↦ ?_
    dsimp only [fz]
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ← inner_sub_right]
  have hgamma_term : Tendsto (fun k ↦ ⟪lam • (w - G (u' k)), u' k - z⟫_ℝ)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨B, hB⟩ := hu_bdd.subset_closedBall (0 : H)
    have hdiff_bdd : ∀ k : ℕ, ‖u' k - z‖ ≤ max B 0 + ‖z‖ := fun k ↦ by
      have hk : ‖u' k‖ ≤ B := by
        have hmem := hB ⟨φ (ψ k), rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem
      exact (norm_sub_le _ _).trans (add_le_add (hk.trans (le_max_left _ _)) le_rfl)
    have hnorm_w : Tendsto (fun k ↦ ‖w - G (u' k)‖) atTop (nhds 0) := by
      have hsub : Tendsto (fun k ↦ w - G (u' k)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k ↦ w - G (u' k)) atTop (nhds (w - w)) :=
          (tendsto_const_nhds (x := w)).sub hw_lim
        rwa [sub_self] at h1
      exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
    have hlim_rhs : Tendsto (fun k ↦ (|lam| * ‖w - G (u' k)‖) * (max B 0 + ‖z‖))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun k ↦ (|lam| * ‖w - G (u' k)‖) * (max B 0 + ‖z‖))
          atTop (nhds ((|lam| * 0) * (max B 0 + ‖z‖))) :=
        ((tendsto_const_nhds (x := |lam|)).mul hnorm_w).mul
          (tendsto_const_nhds (x := max B 0 + ‖z‖))
      rwa [mul_zero, zero_mul] at h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_rhs
    calc
      ‖⟪lam • (w - G (u' k)), u' k - z⟫_ℝ‖
          ≤ ‖lam • (w - G (u' k))‖ * ‖u' k - z‖ := abs_real_inner_le_norm _ _
      _ = (|lam| * ‖w - G (u' k)‖) * ‖u' k - z‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|lam| * ‖w - G (u' k)‖) * (max B 0 + ‖z‖) :=
          mul_le_mul_of_nonneg_left (hdiff_bdd k)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  let a : ℕ → ℝ := fun k ↦
    InnerProductSpace.toDual ℝ H (u (φ (ψ k)) - lam • G (u (φ (ψ k))))
      (ContinuousLinearMap.id ℝ H (u (φ (ψ k)) - z))
  let b : ℕ → ℝ := fun k ↦ -⟪z - lam • w, u' k - z⟫_ℝ
  let c : ℕ → ℝ := fun k ↦ -⟪lam • (w - G (u' k)), u' k - z⟫_ℝ
  have ha_eq : ∀ k : ℕ, a k = ⟪u' k - lam • G (u' k), u' k - z⟫_ℝ := fun k ↦
    InnerProductSpace.toDual_apply_apply
  have hdecomp : ∀ k : ℕ, ‖u' k - z‖ ^ 2 = a k + b k + c k := fun k ↦ by
    rw [ha_eq]
    exact hilbert_norm_sq_decomp (u' k) z w lam (G (u' k))
  have hbdd_above : IsBoundedUnder (fun x1 x2 ↦ x2 ≥ x1) atTop
      (fun n ↦ InnerProductSpace.toDual ℝ H (u n - lam • G (u n))
        (ContinuousLinearMap.id ℝ H (u n - z))) := by
    obtain ⟨B, hB⟩ := hu_bdd.subset_closedBall (0 : H)
    let C_op : ℝ := max B 0 + |lam| * M_G
    have hC_op_nonneg : 0 ≤ C_op :=
      add_nonneg (le_max_right B 0) (mul_nonneg (abs_nonneg _) hM_G)
    refine ⟨C_op * (max B 0 + ‖z‖), Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    have hn : ‖u n‖ ≤ B := by
      have hmem := hB ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem
    have hop : ‖InnerProductSpace.toDual ℝ H (u n - lam • G (u n))‖ ≤ C_op := by
      rw [LinearIsometryEquiv.norm_map]
      exact (norm_sub_le _ _).trans
        (by rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add (hn.trans (le_max_left _ _))
              (mul_le_mul_of_nonneg_left (hG_bdd (u n)) (abs_nonneg _)))
    have habs : |InnerProductSpace.toDual ℝ H (u n - lam • G (u n))
        (ContinuousLinearMap.id ℝ H (u n - z))| ≤ C_op * (max B 0 + ‖z‖) := by
      rw [ContinuousLinearMap.id_apply, ← Real.norm_eq_abs]
      exact ((InnerProductSpace.toDual ℝ H (u n - lam • G (u n))).le_opNorm (u n - z)).trans
        (mul_le_mul hop
          ((norm_sub_le _ _).trans (add_le_add (hn.trans (le_max_left _ _)) le_rfl))
          (norm_nonneg _) hC_op_nonneg)
    exact (abs_le.mp habs).2
  have hb0 : Tendsto b atTop (nhds 0) := by
    have h1 : Tendsto b atTop (nhds (-0)) := hinner_z.neg
    rwa [neg_zero] at h1
  have hc0 : Tendsto c atTop (nhds 0) := by
    have h1 : Tendsto c atTop (nhds (-0)) := hgamma_term.neg
    rwa [neg_zero] at h1
  have hsq_tendsto : Tendsto (fun k ↦ ‖u' k - z‖ ^ 2) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hε3 : (0 : ℝ) < ε / 3 := div_pos hε three_pos
    have ha_ev : ∀ᶠ k in atTop, a k < ε / 3 :=
      (hφ.comp hψ.tendsto_atTop).eventually
        (eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup hε3) hbdd_above)
    have hb_ev : ∀ᶠ k in atTop, b k < ε / 3 := by
      filter_upwards [Metric.tendsto_nhds.mp hb0 (ε / 3) hε3] with k hk
      rw [Real.dist_eq, sub_zero] at hk; exact (abs_lt.mp hk).2
    have hc_ev : ∀ᶠ k in atTop, c k < ε / 3 := by
      filter_upwards [Metric.tendsto_nhds.mp hc0 (ε / 3) hε3] with k hk
      rw [Real.dist_eq, sub_zero] at hk; exact (abs_lt.mp hk).2
    filter_upwards [ha_ev, hb_ev, hc_ev] with k ha hb hc
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), hdecomp k]
    exact (add_lt_add (add_lt_add ha hb) hc).trans_eq (by ring)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _)]

private lemma isSPlusOn_doiOpAsYDual (K : DoiKernel) (lam : ℝ) {Ω : Set DoiY}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsSPlusOn (ContinuousLinearMap.id ℝ DoiY) (doiOpAsYDual K lam) (closure Ω) :=
  isSPlusOn_hilbert_compact_perturbation (doiGammaY K) lam
    (mul_nonneg (add_nonneg K.supNorm_pos.le K.derivBound_nonneg) (Real.sqrt_nonneg _))
    (norm_doiGammaY_le K) (isCompact_closure_image_doiGammaY K) hΩ_bdd

/-- Admissibility of the dualized Doi–Onsager operator
`doiOpAsYDual K lam : DoiY → StrongDual ℝ DoiY` on every open bounded domain `Ω ⊆ DoiY`
whose frontier contains no zeros of `doiOpY K lam`. -/
theorem isAdmissibleMap_doiOpAsYDual (K : DoiKernel) (lam : ℝ) {Ω : Set DoiY}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfr : ∀ u ∈ frontier Ω, doiOpY K lam u ≠ 0) :
    IsAdmissibleMap (ContinuousLinearMap.id ℝ DoiY) (doiOpAsYDual K lam) Ω where
  isOpen_domain := hΩ_open
  isBounded_domain := hΩ_bdd
  isBoundedOn := isBoundedOn_doiOpAsYDual K lam hΩ_bdd
  isDemiContinuousOn y := by
    have hcont : Continuous (doiOpAsYDual K lam) :=
      (InnerProductSpace.toDual ℝ DoiY).continuous.comp
        (continuous_id.sub ((continuous_doiGammaY K).const_smul lam))
    exact ((ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.id ℝ DoiY y)).continuous.comp
      hcont).continuousOn.domRestrict
  isSPlusOn := isSPlusOn_doiOpAsYDual K lam hΩ_bdd
  satisfiesConditionHOn u _ hvan := by
    simp only [doiOpAsYDual_apply, ContinuousLinearMap.id_apply] at hvan
    have hzero : doiOpY K lam u = 0 := inner_self_eq_zero.mp (hvan (doiOpY K lam u))
    rw [doiOpAsYDual, hzero, map_zero]
  zero_notMem_frontier := by
    rintro ⟨u, hu_fr, hzero⟩
    apply hfr u hu_fr
    have hval := congrArg (fun f : StrongDual ℝ DoiY ↦ f (doiOpY K lam u)) hzero
    rw [doiOpAsYDual_apply, zero_apply, inner_self_eq_zero] at hval
    exact hval

theorem separableSpace_doiY : TopologicalSpace.SeparableSpace DoiY := by
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set DoiY) := by
    rw [← dense_iff_closure_eq.mp dense_span_doiBasisY]
    exact ((Set.countable_range doiBasisY).isSeparable.span (R := ℝ)).closure
  exact TopologicalSpace.isSeparable_univ_iff.mp hsep

private lemma surjective_inclusionInDoubleDual_of_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e := InnerProductSpace.toDual ℝ H
  let toDualCLM : H →L[ℝ] StrongDual ℝ H :=
    { toLinearMap :=
        { toFun := fun x ↦ e x
          map_add' := fun x y ↦ e.map_add x y
          map_smul' := fun r x ↦ by simp }
      cont := e.continuous }
  refine ⟨e.symm (Φ.comp toDualCLM), ?_⟩
  ext f
  change f (e.symm (Φ.comp toDualCLM)) = Φ f
  have h1 : f (e.symm (Φ.comp toDualCLM)) =
      ⟪e.symm f, e.symm (Φ.comp toDualCLM)⟫_ℝ := by
    have hf : e (e.symm f) = f := e.apply_symm_apply f
    conv_lhs => rw [← hf]
    exact InnerProductSpace.toDual_apply_apply
  rw [h1, real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := H),
    e.apply_symm_apply, ContinuousLinearMap.comp_apply]
  change Φ (e (e.symm f)) = Φ f
  rw [e.apply_symm_apply]

theorem surjective_inclusionInDoubleDual_doiY :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ DoiY) :=
  surjective_inclusionInDoubleDual_of_hilbert

/-- Counterexample showing that `doiOpAsXDual : DoiY → StrongDual ℝ DoiX` is **not** of class
`(S)_+` with respect to `doiEmbed : DoiY →L[ℝ] DoiX`: along the `Y`-unit sequence
`u_n = (1 + 4(n+1)²)^{-1/2} doiBasisY n`, we have `u_n ⇀ 0` weakly in `DoiY` and
`⟨A(u_n), doiEmbed u_n⟩_X = (1 + 4(n+1)²)^{-1} → 0`, yet `‖u_n‖_Y = 1 ↛ 0`. -/
theorem not_isAdmissibleMap_doiOpAsXDual_ball :
    ¬ IsAdmissibleMap doiEmbed (doiOpAsXDual onsagerKernel 0) (Metric.ball (0 : DoiY) 2) := by
  intro hadm
  let c : ℕ → ℝ := fun n ↦ 1 / Real.sqrt (1 + 4 * (((n : ℝ) + 1) ^ 2))
  let u : ℕ → DoiY := fun n ↦ c n • doiBasisY n
  have hbase_pos : ∀ n : ℕ, 0 < 1 + 4 * (((n : ℝ) + 1) ^ 2) := fun n ↦ by positivity
  have hbasis_norm : ∀ n : ℕ, ‖doiBasisY n‖ = Real.sqrt (1 + 4 * (((n : ℝ) + 1) ^ 2)) := by
    intro n
    have hsq : ‖doiBasisY n‖ ^ 2 = 1 + 4 * (((n : ℝ) + 1) ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, inner_doiBasisY_eq_mul_inner_doiBasisX,
        doiEmbed_doiBasisY, inner_doiBasisX_eq, ite_eq_left rfl, mul_one]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
    dsimp only [u, c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hbasis_norm n]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr (hbase_pos n)).ne'
  have hu_mem : ∀ n : ℕ, u n ∈ closure (Metric.ball (0 : DoiY) 2) := fun n ↦
    subset_closure (by rw [Metric.mem_ball, dist_zero_right, hu_norm n]; norm_num)
  have hu_weak : ∀ f : StrongDual ℝ DoiY, Tendsto (fun n ↦ f (u n)) atTop (nhds (f 0)) := by
    intro f
    obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ DoiY).surjective f
    simp only [InnerProductSpace.toDual_apply_apply, inner_zero_right]
    rw [Metric.tendsto_atTop]; intro ε hε
    have horth_span : ∀ v ∈ Submodule.span ℝ (Set.range doiBasisY),
        ∀ᶠ n in atTop, ⟪v, u n⟫_ℝ = 0 := by
      intro v hv_span
      induction hv_span using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨j, rfl⟩ := hmem
        filter_upwards [eventually_gt_atTop j] with n hjn
        dsimp only [u]
        rw [inner_smul_right, inner_doiBasisY_eq_mul_inner_doiBasisX,
          doiEmbed_doiBasisY, inner_doiBasisX_eq, ite_eq_right hjn.ne, mul_zero, mul_zero]
      | zero => exact Eventually.of_forall fun _ ↦ inner_zero_left _
      | add x y _ _ ihx ihy =>
        filter_upwards [ihx, ihy] with n hx hy; rw [inner_add_left, hx, hy, add_zero]
      | smul r x _ ihx =>
        filter_upwards [ihx] with n hx
        rw [inner_smul_left, starRingEnd_apply, star_trivial, hx, mul_zero]
    have hmem_cl : w ∈ (Submodule.span ℝ (Set.range doiBasisY)).topologicalClosure := by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
        dense_iff_closure_eq.mp dense_span_doiBasisY]
      trivial
    obtain ⟨v, hv_span, hv_dist⟩ := Metric.mem_closure_iff.mp hmem_cl ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (horth_span v hv_span)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero,
      show ⟪w, u n⟫_ℝ = ⟪w - v, u n⟫_ℝ + ⟪v, u n⟫_ℝ by rw [inner_sub_left, sub_add_cancel],
      hN n hn, add_zero]
    calc
      |⟪w - v, u n⟫_ℝ| ≤ ‖w - v‖ * ‖u n‖ := abs_real_inner_le_norm _ _
      _ = dist w v * 1 := by rw [dist_eq_norm, hu_norm n]
      _ < ε := by linarith
  have hlim_pair :
      Tendsto (fun n ↦ doiOpAsXDual onsagerKernel 0 (u n) (doiEmbed (u n - 0))) atTop (nhds 0) := by
    have heq : (fun n ↦ doiOpAsXDual onsagerKernel 0 (u n) (doiEmbed (u n - 0))) =
        fun n : ℕ ↦ (1 + 4 * (((n : ℝ) + 1) ^ 2))⁻¹ := by
      ext n
      rw [sub_zero, doiOpAsXDual_apply, doiOpY, zero_smul, sub_zero]
      dsimp only [u, c]
      rw [map_smul, doiEmbed_doiBasisY, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, inner_doiBasisX_eq, ite_eq_left rfl, mul_one,
        one_div_mul_one_div, Real.mul_self_sqrt (hbase_pos n).le, one_div]
    rw [heq]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hinv
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hle : (n : ℝ) + 1 ≤ 1 + 4 * (((n : ℝ) + 1) ^ 2) := by nlinarith
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hle
  have hu_tendsto : Tendsto u atTop (nhds 0) :=
    hadm.isSPlusOn u 0 hu_mem hu_weak hlim_pair.limsup_eq.le
  have hnorm_lim : Tendsto (fun n ↦ ‖u n‖) atTop (nhds 0) :=
    ((continuous_norm.tendsto (0 : DoiY)).comp hu_tendsto).trans_eq (by rw [norm_zero])
  simp_rw [hu_norm] at hnorm_lim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hnorm_lim)

/-- **Lemma 4.3** (`main.tex:437–447`): For every `K : DoiKernel`, `lam : ℝ`, and open bounded
domain `Ω ⊆ DoiY` with `0 ∉ A(∂Ω)`, the stabilized Galerkin Brouwer degrees of `A : Y → Y^*`
(`doiOpAsYDual K lam`) and `A : Y → X^*` (`doiOpAsXDual K lam`) along `doiGalerkinFiltration`
coincide:
$$\mathrm{ind}_{Y \to Y^*}(A, \Omega) = \mathrm{ind}_{Y \to X^*}(A, \Omega).$$ -/
theorem sPlusDegree_doiOpAsYDual_eq_doiOpAsXDual (K : DoiKernel) (lam : ℝ) {Ω : Set DoiY}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfr : ∀ u ∈ frontier Ω, doiOpY K lam u ≠ 0) :
    sPlusDegree (ContinuousLinearMap.id ℝ DoiY) doiGalerkinFiltration (doiOpAsYDual K lam) Ω =
      sPlusDegree doiEmbed doiGalerkinFiltration (doiOpAsXDual K lam) Ω := by
  have : TopologicalSpace.SeparableSpace DoiY := separableSpace_doiY
  let F := doiGalerkinFiltration
  let AY := doiOpAsYDual K lam
  let AX := doiOpAsXDual K lam
  let iY := ContinuousLinearMap.id ℝ DoiY
  have hadmY : IsAdmissibleMap iY AY Ω := isAdmissibleMap_doiOpAsYDual K lam hΩ_open hΩ_bdd hfr
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ DoiY) :=
    surjective_inclusionInDoubleDual_doiY
  obtain ⟨N₀, hN₀⟩ := hadmY.exists_sPlusDegree_eq_brouwerDegree hrefl F
  have hhom_no_zero : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ c ∈ frontier (galerkinDomain F Ω n),
        (1 - t) • galerkinMap iY F AY n c + t • galerkinMap doiEmbed F AX n c ≠ 0 := by
    by_contra hcon; push Not at hcon
    let step : ℕ → Σ' n : ℕ, {p : ℝ × EuclideanSpace ℝ (Fin n) //
        p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ frontier (galerkinDomain F Ω n) ∧
        (1 - p.1) • galerkinMap iY F AY n p.2 + p.1 • galerkinMap doiEmbed F AX n p.2 = 0} :=
      fun k ↦
        let n := (hcon k).choose
        let ht := (hcon k).choose_spec.2.choose
        let hc := (hcon k).choose_spec.2.choose_spec.2.choose
        ⟨n, ⟨(ht, hc), (hcon k).choose_spec.2.choose_spec.1,
          (hcon k).choose_spec.2.choose_spec.2.choose_spec.1,
          (hcon k).choose_spec.2.choose_spec.2.choose_spec.2⟩⟩
    let m : ℕ → ℕ := Nat.rec (step 0).1 fun _ acc ↦ (step (acc + 1)).1
    have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hcon (m k + 1)).choose_spec.1
    let t : ℕ → ℝ := Nat.rec (step 0).2.1.1 fun k _ ↦ (step (m k + 1)).2.1.1
    let c : ∀ k : ℕ, EuclideanSpace ℝ (Fin (m k)) :=
      Nat.rec (step 0).2.1.2 fun k _ ↦ (step (m k + 1)).2.1.2
    have ht_mem : ∀ k : ℕ, t k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
      cases k with | zero => exact (step 0).2.2.1 | succ k => exact (step (m k + 1)).2.2.1
    have hc_fr : ∀ k : ℕ, c k ∈ frontier (galerkinDomain F Ω (m k)) := fun k ↦ by
      cases k with | zero => exact (step 0).2.2.2.1 | succ k => exact (step (m k + 1)).2.2.2.1
    have hhom_eq : ∀ k : ℕ,
        (1 - t k) • galerkinMap iY F AY (m k) (c k) +
          t k • galerkinMap doiEmbed F AX (m k) (c k) = 0 := fun k ↦ by
      cases k with | zero => exact (step 0).2.2.2.2 | succ k => exact (step (m k + 1)).2.2.2.2
    let z : ℕ → DoiY := fun k ↦ F.coordCLM (m k) (c k)
    have hz_fr : ∀ k : ℕ, z k ∈ frontier Ω := fun k ↦
      (frontier_galerkinDomain_subset F Ω (m k) ⟨c k, hc_fr k, rfl⟩).1
    have hvan_Y : ∀ k : ℕ, VanishesOnSubspace iY AY (F.subspace (m k)) (z k) := fun k ↦ by
      rw [vanishesOnSubspace_subspace_iff]; ext j
      have hj := congrFun (congrArg WithLp.ofLp (hhom_eq k)) j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, galerkinMap_apply,
        finiteRankApprox_apply, PiLp.zero_apply] at hj
      change (1 - t k) * AY (z k) (doiBasisY j.1) +
        t k * AX (z k) (doiEmbed (doiBasisY j.1)) = 0 at hj
      rw [doiOpAsYDual_doiBasisY] at hj
      have hfactor : ((1 - t k) * (1 + 4 * (((j.1 : ℝ) + 1) ^ 2)) + t k) *
          AX (z k) (doiEmbed (doiBasisY j.1)) = 0 := by linarith
      have hpos_coeff : 0 < (1 - t k) * (1 + 4 * (((j.1 : ℝ) + 1) ^ 2)) + t k := by
        have ht0 : 0 ≤ t k := (ht_mem k).1
        have ht1 : 0 ≤ 1 - t k := sub_nonneg.mpr (ht_mem k).2
        have hsq : 0 ≤ ((j.1 : ℝ) + 1) ^ 2 := sq_nonneg _
        nlinarith
      have hAX0 : AX (z k) (doiEmbed (doiBasisY j.1)) = 0 :=
        (mul_eq_zero.mp hfactor).resolve_left hpos_coeff.ne'
      rw [finiteRankApprox_apply, PiLp.zero_apply]
      change AY (z k) (doiBasisY j.1) = 0
      rw [doiOpAsYDual_doiBasisY, hAX0, mul_zero]
    have hz_bdd : Bornology.IsBounded (Set.range z) :=
      hΩ_bdd.closure.subset (by rintro _ ⟨k, rfl⟩; exact frontier_subset_closure (hz_fr k))
    obtain ⟨z₀, ψ₁, hψ₁, hz_weak⟩ := exists_subseq_weakTendsto_of_isBounded hrefl hz_bdd
    obtain ⟨w₀, _, ψ₂, hψ₂, _⟩ :=
      (isCompact_closure_image_doiGammaY K hz_bdd).tendsto_subseq
        fun k ↦ subset_closure (Set.mem_image_of_mem _ ⟨ψ₁ k, rfl⟩)
    let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
    have hψ : StrictMono ψ := hψ₁.comp hψ₂
    let m' : ℕ → ℕ := m ∘ ψ
    let z' : ℕ → DoiY := z ∘ ψ
    have hm'_mono : StrictMono m' := hm_mono.comp hψ
    obtain ⟨ζ, hζ_mem, hζ_tendsto⟩ := F.exists_tendsto_mem_subspace z₀ hm'_mono 0
    have hζ_mem' : ∀ k : ℕ, ζ k ∈ F.subspace (m' k) := fun k ↦ by
      simpa only [Nat.sub_zero] using hζ_mem k
    have hpair_zero : ∀ k : ℕ, ⟪doiOpY K lam (z' k), z' k - ζ k⟫_ℝ = 0 := fun k ↦
      hvan_Y (ψ k) (z' k - ζ k)
        ((F.subspace (m' k)).sub_mem (F.coordCLM_mem_subspace (m' k) (c (ψ k))) (hζ_mem' k))
    have hlim_pair : Tendsto (fun k ↦ ⟪doiOpY K lam (z' k), z' k - z₀⟫_ℝ) atTop (nhds 0) := by
      have heq : ∀ k : ℕ, ⟪doiOpY K lam (z' k), z' k - z₀⟫_ℝ =
          ⟪doiOpY K lam (z' k), ζ k - z₀⟫_ℝ := fun k ↦ by
        rw [show z' k - z₀ = (z' k - ζ k) + (ζ k - z₀) by abel,
          inner_add_right, hpair_zero k, zero_add]
      simp_rw [heq]; rw [tendsto_zero_iff_norm_tendsto_zero]
      obtain ⟨B, hB⟩ := hz_bdd.subset_closedBall (0 : DoiY)
      let M_op : ℝ := max B 0 + |lam| * ((K.supNorm + K.derivBound) * Real.sqrt (2 * Real.pi))
      have hnorm_z : Tendsto (fun k ↦ ‖ζ k - z₀‖) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hζ_tendsto)
      have hlim_rhs : Tendsto (fun k ↦ M_op * ‖ζ k - z₀‖) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := M_op)).mul hnorm_z
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_rhs
      have hk : ‖z' k‖ ≤ B := by
        simpa [z', Metric.mem_closedBall, dist_zero_right] using hB ⟨ψ k, rfl⟩
      have hop_norm : ‖doiOpY K lam (z' k)‖ ≤ M_op :=
        (norm_doiOpY_le K lam (z' k)).trans (add_le_add (hk.trans (le_max_left _ _)) le_rfl)
      exact (abs_real_inner_le_norm _ _).trans (by gcongr)
    have hweak_z' : ∀ f : StrongDual ℝ DoiY, Tendsto (fun k ↦ f (z' k)) atTop (nhds (f z₀)) :=
      fun f ↦ (hz_weak f).comp hψ₂.tendsto_atTop
    have hz'_tendsto : Tendsto z' atTop (nhds z₀) := by
      refine hadmY.isSPlusOn z' z₀ (fun k ↦ frontier_subset_closure (hz_fr (ψ k))) hweak_z' ?_
      simpa only [AY, iY, doiOpAsYDual_apply, ContinuousLinearMap.id_apply]
        using hlim_pair.limsup_eq.le
    have hz₀_fr : z₀ ∈ frontier Ω :=
      isClosed_frontier.mem_of_tendsto hz'_tendsto (Eventually.of_forall fun k ↦ hz_fr (ψ k))
    have hAz₀ : doiOpY K lam z₀ = 0 := by
      refine eq_zero_of_forall_mem_orthogonal_span doiBasisY dense_span_doiBasisY fun j ↦ ?_
      have hlim1 : Tendsto (fun k ↦ ⟪doiOpY K lam (z' k), doiBasisY j⟫_ℝ) atTop
          (nhds ⟪doiOpY K lam z₀, doiBasisY j⟫_ℝ) := by
        have hcont_op : Continuous (doiOpY K lam) :=
          continuous_id.sub ((continuous_doiGammaY K).const_smul lam)
        exact ((hcont_op.inner continuous_const).tendsto z₀).comp hz'_tendsto
      have hlim2 : Tendsto (fun k ↦ ⟪doiOpY K lam (z' k), doiBasisY j⟫_ℝ) atTop (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (j + 1)] with k hk
        symm
        exact hvan_Y (ψ k) (doiBasisY j)
          (F.basisVec_mem_subspace (lt_of_lt_of_le hk (hm'_mono.id_le k)))
      rw [real_inner_comm]; exact tendsto_nhds_unique hlim1 hlim2
    exact hfr z₀ hz₀_fr hAz₀
  obtain ⟨N₁, hN₁⟩ := hhom_no_zero
  let d := sPlusDegree iY F AY Ω
  have hAX_eq : sPlusDegree doiEmbed F AX Ω = d := by
    refine sPlusDegree_eq_brouwerDegree_of_forall_eq (max N₀ N₁) d fun n hn ↦ ?_
    have hcontY : ContinuousOn (galerkinMap iY F AY n) (closure (galerkinDomain F Ω n)) :=
      continuousOn_galerkinMap_closure F hadmY.isDemiContinuousOn n
    have hcontX : ContinuousOn (galerkinMap doiEmbed F AX n) (closure (galerkinDomain F Ω n)) := by
      have hdX : IsDemiContinuousOn doiEmbed AX (closure Ω) := fun y ↦ by
        have hcont : Continuous AX :=
          (InnerProductSpace.toDual ℝ DoiX).continuous.comp
            (doiEmbed.continuous.comp
              (continuous_id.sub ((continuous_doiGammaY K).const_smul lam)))
        exact ((ContinuousLinearMap.apply ℝ ℝ (doiEmbed y)).continuous.comp
          hcont).continuousOn.domRestrict
      exact continuousOn_galerkinMap_closure F hdX n
    have hseg := Dynamics.brouwerDegree_eq_of_straightLine_notMem_frontier
      (isOpen_galerkinDomain F hΩ_open n)
      (isBounded_galerkinDomain F hΩ_bdd n)
      hcontY hcontX (hN₁ n (le_of_max_le_right hn))
    exact hseg.trans (hN₀ n (le_of_max_le_left hn))
  exact hAX_eq.symm

end Papers.arxiv_1801_03450
