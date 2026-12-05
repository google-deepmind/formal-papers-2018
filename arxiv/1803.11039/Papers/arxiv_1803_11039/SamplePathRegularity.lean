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

public import PaperLib.Probability.RoughPath.DyadicLift
public import Papers.arxiv_1803_11039.CovarianceVariation
public import Papers.arxiv_1803_11039.FOUProcess

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.GarsiaRodemichRumsey
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Sample Path Regularity and Growth of Fractional Ornstein–Uhlenbeck Processes

This module formalizes the sample-path regularity and pathwise growth bounds for one- and
multi-dimensional fractional Ornstein–Uhlenbeck (fOU) processes across all Hurst parameters
$0 < H \le 1 / 2$ and all horizons $T \ge 0$, from Section 3.1.2 of Zhongmin Qian and Xingcheng Xu,
*"Lévy Area Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path
Theory"* (`arXiv:1803.11039v3`, `fOU_ActaMS.tex:646–788`), proved under standard Lean axioms:

1. **Continuous measurable modifications**: `fouStationary1DCont` and `fouStationaryCont` (and
   diagonal decoupling `ae_fouStationaryCont_diagonal_apply`), modifying `fouStationary1D` and
   `fouStationary` on a null set where the backward exponential integral fails to exist so that all
   sample paths are continuous on `ℝ` and all time evaluations are measurable.
2. **Increment moment bounds (`0 < H ≤ 1 / 2`)**: unified second-moment and $p$-th absolute moment
   increment estimates via Gaussian hypercontractivity (`stdGaussianAbsMoment`).
3. **Unit-interval + lattice GRR Borel–Cantelli, Eq. (3.16), Proposition 3.6, and Remark 3.7**:
   unconditional proof of the sub-polynomial pathwise growth bound (Eq. (3.16)) and the
   $T$-dependent $\alpha$-Hölder modulus (   Proposition 3.6, handling all $T \ge 0$ and all $s,
   t \in [0, T]$ including $0 \le T \le 1$ and
   $|t - s| > 1$), together with transfers to arbitrary continuous modifications via
   $\mathbb{Q}$-density and to one-sided processes `fouOneSided1D` (Remark 3.7).
4. **Proposition 3.8 (Eq. (3.14))**: $\ell^1$ matrix norm `matL1Norm`,
   outer-product Lipschitz increment inequality, and pointwise and `sSup` Hölder estimates for
   $F(X_t) = X_t \otimes X_t$ with $R_T \to 0$ almost surely.

## Source correspondence

* `arXiv:1803.11039v3`, Section 3.1.2 (`fOU_ActaMS.tex:646–788`):
  * Modification and moment bounds: `fouStationary1DCont`, `fouStationaryCont`,
    `integral_sub_sq_fouStationary1D_le_of_le_half`,
    `integral_abs_sub_rpow_fouStationary1DCont_le`, `integral_abs_rpow_fouStationary1DCont_le`.
  * Eq. (3.16): `tendsto_rpow_neg_mul_sup_fouStationary1DCont`,
    `tendsto_rpow_neg_mul_abs_fouStationary1DCont`,
    `tendsto_rpow_neg_mul_sup_of_continuous_modification`,
    `tendsto_rpow_neg_mul_sup_fouOneSided1D`.
  * Proposition 3.6 and Remark 3.7:
    `exists_holder_fouStationary1DCont`, `exists_holder_of_continuous_modification`,
    `exists_holder_fouOneSided1D`.
  * Proposition 3.8 (Eq. (3.14)): `matL1Norm`, `fouSupRatio`,
    `exists_holder_outerProd_fouOneSided1D`, `exists_sSup_holder_outerProd_fouOneSided1D`.

-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius NNReal Real Topology

/-! ### 1. Continuous Measurable Modifications of Stationary and One-Sided fOU Processes -/

section ContinuousModification

/-- Continuous, everywhere-measurable modification of `fouStationary1D` obtaining all-time
continuity by zeroing out the `P`-null set where `s ↦ exp (lam * s) * B s ω` fails to be
integrable on `(-∞, 0]`. -/
noncomputable def fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (_ : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (_ : 0 < lam) (t : ℝ) (ω : Ω) : ℝ :=
  Set.indicator
    (toMeasurable P {ω | ¬ IntegrableOn (fun s ↦ Real.exp (lam * s) * B s ω) (Iic 0)})ᶜ
    (fun ω' ↦ fouStationary1D σ lam B t ω') ω

theorem fouStationary1DCont_def {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    fouStationary1DCont hB σ hlam = fun t ω ↦
      Set.indicator
        (toMeasurable P {ω | ¬ IntegrableOn (fun s ↦ Real.exp (lam * s) * B s ω) (Iic 0)})ᶜ
        (fun ω' ↦ fouStationary1D σ lam B t ω') ω := by rfl

@[simp, grind =]
theorem fouStationary1DCont_apply {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) (ω : Ω) :
    fouStationary1DCont hB σ hlam t ω =
      Set.indicator
        (toMeasurable P {ω | ¬ IntegrableOn (fun s ↦ Real.exp (lam * s) * B s ω) (Iic 0)})ᶜ
        (fun ω' ↦ fouStationary1D σ lam B t ω') ω := by rfl

private lemma measure_null_exp_mul_Iic {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) {lam : ℝ} (hlam : 0 < lam) :
    P (toMeasurable P
        {ω | ¬ IntegrableOn (fun s ↦ Real.exp (lam * s) * B s ω) (Iic 0)}) = 0 := by
  rw [measure_toMeasurable, ← ae_iff]
  filter_upwards [hB.ae_integrableOn_exp_mul_Iic hlam] with ω hω
  exact (hω 0).congr_fun (fun s _ ↦ by dsimp only; congr 2; ring) measurableSet_Iic

private lemma measurable_fouStationary1D {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ lam t : ℝ) :
    Measurable (fouStationary1D σ lam B t) := by
  have hg_m : Measurable (Function.uncurry fun s ω ↦ Real.exp (-lam * (t - s)) * B s ω) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_fst))).mul hB.measurable_uncurry
  rw [fouStationary1D_def]
  exact ((hB.measurable_eval t).const_mul σ).sub
    (hg_m.stronglyMeasurable.integral_prod_left.measurable.const_mul (σ * lam))

/-- Every time marginal `fouStationary1DCont hB σ hlam t` is `Measurable`. -/
theorem measurable_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) : Measurable (fouStationary1DCont hB σ hlam t) := by
  rw [fouStationary1DCont_def]
  exact (measurable_fouStationary1D hB σ lam t).indicator (measurableSet_toMeasurable P _).compl

private lemma integrableOn_Iic_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf_cont : Continuous f) (hf0 : IntegrableOn f (Iic 0)) (t : ℝ) :
    IntegrableOn f (Iic t) := by
  rcases le_or_gt t 0 with ht | ht
  · exact hf0.mono_set (Iic_subset_Iic.mpr ht)
  · rw [← Iic_union_Ioc_eq_Iic ht.le]
    exact hf0.union (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private lemma setIntegral_Iic_eq_add_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf_cont : Continuous f) (hf0 : IntegrableOn f (Iic 0))
    (t : ℝ) : ∫ s in Iic t, f s = (∫ s in Iic 0, f s) + ∫ s in (0 : ℝ)..t, f s := by
  rcases le_or_gt 0 t with ht | ht
  · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf0 (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
      intervalIntegral.integral_of_le ht]
  · have h0 : (∫ s in Iic 0, f s) = (∫ s in Iic t, f s) + ∫ s in Ioc t 0, f s := by
      rw [← Iic_union_Ioc_eq_Iic ht.le, setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc (hf0.mono_set (Iic_subset_Iic.mpr ht.le))
        (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    have hrev : (∫ s in (0 : ℝ)..t, f s) = -(∫ s in Ioc t 0, f s) := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht.le]
    rw [h0, hrev, add_assoc, add_neg_cancel, add_zero]

/-- Every sample path `t ↦ fouStationary1DCont hB σ hlam t ω` is continuous on `ℝ`. -/
theorem continuous_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (ω : Ω) : Continuous (fun t ↦ fouStationary1DCont hB σ hlam t ω) := by
  let E := toMeasurable P {ω | ¬ IntegrableOn (fun s ↦ Real.exp (lam * s) * B s ω) (Iic 0)}
  by_cases hω : ω ∈ E
  · have h0 : (fun t ↦ fouStationary1DCont hB σ hlam t ω) = fun _ ↦ 0 := funext fun t ↦ by
      rw [fouStationary1DCont_apply, Set.indicator_of_notMem (not_not.mpr hω)]
    exact h0 ▸ continuous_const
  · have hint0 : IntegrableOn (fun s ↦ Real.exp (lam * s) * B s ω) (Iic 0) :=
      not_not.mp fun h ↦ hω (subset_toMeasurable P _ h)
    let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * B s ω
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hB.continuous_paths ω)
    have hsplit (t : ℝ) : (∫ s in Iic t, Real.exp (-lam * (t - s)) * B s ω) =
        Real.exp (-lam * t) * ((∫ s in Iic 0, g s) + ∫ s in (0 : ℝ)..t, g s) := by
      rw [← setIntegral_Iic_eq_add_intervalIntegral hg_cont hint0 t, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
        dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [show (fun t ↦ fouStationary1DCont hB σ hlam t ω) = fun t ↦ σ * B t ω -
        σ * lam * (Real.exp (-lam * t) * ((∫ s in Iic 0, g s) + ∫ s in (0 : ℝ)..t, g s)) from
      funext fun t ↦ by
        rw [fouStationary1DCont_apply, Set.indicator_of_mem hω, fouStationary1D_apply, hsplit t]]
    exact (continuous_const.mul (hB.continuous_paths ω)).sub (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_const.add
        (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0))))

/-- `fouStationary1DCont` agrees `P`-almost surely, simultaneously for all `t : ℝ`, with
`fouStationary1D`. -/
theorem ae_fouStationary1DCont_eq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, fouStationary1DCont hB σ hlam t ω = fouStationary1D σ lam B t ω := by
  have hae : ∀ᵐ ω ∂P,
      ω ∉ toMeasurable P {ω | ¬ IntegrableOn (fun s ↦ Real.exp (lam * s) * B s ω) (Iic 0)} := by
    rw [ae_iff]; simp only [not_not, ofPred_mem_eq]; exact measure_null_exp_mul_Iic hB hlam
  filter_upwards [hae] with ω hω t
  rw [fouStationary1DCont_apply, Set.indicator_of_mem hω]

/-- Any continuous process `Xbar` agreeing with `fouStationary1D` at each time `t` a.s. agrees
`P`-almost surely everywhere on `ℝ` with `fouStationary1DCont`, via `ℚ`-density. -/
theorem ae_eq_fouStationary1DCont_of_continuous_modification {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {Xbar : ℝ → Ω → ℝ} (hcont : ∀ ω, Continuous (fun t ↦ Xbar t ω))
    (hmod : ∀ t : ℝ, Xbar t =ᵐ[P] fouStationary1D σ lam B t) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, Xbar t ω = fouStationary1DCont hB σ hlam t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, Xbar (q : ℝ) ω = fouStationary1DCont hB σ hlam (q : ℝ) ω :=
    ae_all_iff.mpr fun q ↦ by
      filter_upwards [hmod (q : ℝ), ae_fouStationary1DCont_eq hB σ hlam] with ω h1 h2
      exact h1.trans (h2 (q : ℝ)).symm
  filter_upwards [hrat] with ω hω
  exact congrFun (Continuous.ext_on Rat.denseRange_cast (hcont ω)
    (continuous_fouStationary1DCont hB σ hlam ω) fun _ ⟨q, hq⟩ ↦ hq ▸ hω q)

/-- Measurability of the 1D one-sided fOU process `fouOneSided1D`. -/
theorem measurable_fouOneSided1D {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ lam x₀ t : ℝ) :
    Measurable (fouOneSided1D σ lam x₀ B t) := by
  have hg_m : Measurable (Function.uncurry fun s ω ↦ Real.exp (-lam * (t - s)) * B s ω) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_fst))).mul hB.measurable_uncurry
  have hint_m : Measurable (fun ω ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B s ω) := by
    rcases le_or_gt 0 t with ht | ht
    · simp_rw [intervalIntegral.integral_of_le ht]
      exact hg_m.stronglyMeasurable.integral_prod_left.measurable
    · rw [show (fun ω ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B s ω) =
          fun ω ↦ -(∫ s in Ioc t 0, Real.exp (-lam * (t - s)) * B s ω) from funext fun ω ↦ by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht.le]]
      exact hg_m.stronglyMeasurable.integral_prod_left.measurable.neg
  rw [fouOneSided1D_def]
  exact (measurable_const.add ((hB.measurable_eval t).const_mul σ)).sub
    (hint_m.const_mul (σ * lam))

/-- Every sample path `t ↦ fouOneSided1D σ lam x₀ B t ω` is continuous on `ℝ`. -/
theorem continuous_fouOneSided1D {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ lam x₀ : ℝ) (ω : Ω) :
    Continuous (fun t ↦ fouOneSided1D σ lam x₀ B t ω) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * B s ω
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hB.continuous_paths ω)
  rw [show (fun t ↦ fouOneSided1D σ lam x₀ B t ω) = fun t ↦ Real.exp (-lam * t) * x₀ +
      σ * B t ω - σ * lam * (Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) from funext fun t ↦ by
    have heq : (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B s ω) =
        Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [fouOneSided1D_apply, heq]]
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    continuous_const).add (continuous_const.mul (hB.continuous_paths ω))).sub (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0)))

/-- Continuous, everywhere-measurable modification of the `d`-dimensional stationary fOU process
`fouStationary Γ (σ • 1) B` for positive-definite drift `Γ`. -/
noncomputable def fouStationaryCont {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (_ : IsMultiDimTwoSidedFBM d H B P)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (_ : Γ.PosDef) (σ : ℝ) (t : ℝ) (ω : Ω) : Fin d → ℝ :=
  Set.indicator
    (toMeasurable P {ω | ¬ IntegrableOn
      (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω)) (Iic 0)})ᶜ
    (fun ω' ↦ fouStationary Γ (σ • 1) B t ω') ω

theorem fouStationaryCont_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) (σ : ℝ) :
    fouStationaryCont hB Γ hΓ σ = fun t ω ↦
      Set.indicator
        (toMeasurable P {ω | ¬ IntegrableOn
          (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω)) (Iic 0)})ᶜ
        (fun ω' ↦ fouStationary Γ (σ • 1) B t ω') ω := by rfl

@[simp, grind =]
theorem fouStationaryCont_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) (σ : ℝ) (t : ℝ) (ω : Ω) :
    fouStationaryCont hB Γ hΓ σ t ω =
      Set.indicator
        (toMeasurable P {ω | ¬ IntegrableOn
          (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω)) (Iic 0)})ᶜ
        (fun ω' ↦ fouStationary Γ (σ • 1) B t ω') ω := by rfl

private lemma exp_smul_comm_self_mat {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    NormedSpace.exp (t • Γ) * Γ = Γ * NormedSpace.exp (t • Γ) :=
  (hasDerivAt_exp_smul_const Γ t).unique (hasDerivAt_exp_smul_const' Γ t)

private lemma exp_neg_sub_split_mat {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (u s : ℝ) :
    Γ * NormedSpace.exp (-(u - s) • Γ) * S =
      NormedSpace.exp (-u • Γ) * (Γ * NormedSpace.exp (s • Γ) * S) := by
  have heq : NormedSpace.exp (-(u - s) • Γ) =
      NormedSpace.exp (-u • Γ) * NormedSpace.exp (s • Γ) := by
    rw [show -(u - s) • Γ = -u • Γ + s • Γ by rw [← add_smul]; congr 1; ring]
    exact NormedSpace.exp_add_of_commute ((Commute.refl Γ).smul_left (-u) |>.smul_right s)
  rw [heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← exp_smul_comm_self_mat Γ (-u)]
  simp only [Matrix.mul_assoc]

private lemma measure_null_fouStationary_Iic {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (σ : ℝ) :
    P (toMeasurable P {ω | ¬ IntegrableOn
      (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω)) (Iic 0)}) = 0 := by
  rw [measure_toMeasurable, ← ae_iff]
  filter_upwards [hB.ae_integrableOn_fouStationary_Iic hΓ σ] with ω hω
  exact (hω 0).congr_fun (fun s _ ↦ by dsimp only; simp only [zero_sub, neg_neg])
    measurableSet_Iic

private lemma continuous_exp_smul_mat {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • Γ)) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- Every time marginal `fouStationaryCont hB Γ hΓ σ t` is `Measurable`. -/
theorem measurable_fouStationaryCont {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) (σ : ℝ) (t : ℝ) :
    Measurable (fouStationaryCont hB Γ hΓ σ t) := by
  have hB_unc : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hB.continuous_paths hB.measurable_eval
  have hg_m : Measurable (Function.uncurry fun s ω ↦
      (Γ * NormedSpace.exp (-(t - s) • Γ) * (σ • 1)).mulVec (B s ω)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Function.uncurry_def, Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ((measurable_pi_apply j).comp hB_unc)
    have hcont : Continuous fun s : ℝ ↦ (Γ * NormedSpace.exp (-(t - s) • Γ) * (σ • 1)) i j := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun k _ ↦ Continuous.mul (continuous_finsetSum _ fun l _ ↦
        continuous_const.mul ((continuous_apply k).comp ((continuous_apply l).comp
          ((continuous_exp_smul_mat Γ).comp (continuous_const.sub continuous_id).neg))))
        continuous_const
    exact hcont.measurable.comp measurable_fst
  rw [fouStationaryCont_def]
  refine Measurable.indicator ?_ (measurableSet_toMeasurable P _).compl
  rw [fouStationary_def]
  exact ((Matrix.mulVecLin (σ • (1 : Matrix (Fin d) (Fin d) ℝ))).toContinuousLinearMap.continuous
    |>.measurable.comp (hB.measurable_eval t)).sub
    hg_m.stronglyMeasurable.integral_prod_left.measurable

/-- Every sample path `t ↦ fouStationaryCont hB Γ hΓ σ t ω` is continuous on `ℝ`. -/
theorem continuous_fouStationaryCont {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) (σ : ℝ) (ω : Ω) :
    Continuous (fun t ↦ fouStationaryCont hB Γ hΓ σ t ω) := by
  let E := toMeasurable P {ω | ¬ IntegrableOn
    (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω)) (Iic 0)}
  by_cases hω : ω ∈ E
  · have h0 : (fun t ↦ fouStationaryCont hB Γ hΓ σ t ω) = fun _ ↦ 0 := funext fun t ↦ by
      rw [fouStationaryCont_apply, Set.indicator_of_notMem (not_not.mpr hω)]
    exact h0 ▸ continuous_const
  · have hint0 : IntegrableOn
        (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω)) (Iic 0) :=
      not_not.mp fun h ↦ hω (subset_toMeasurable P _ h)
    let f : ℝ → (Fin d → ℝ) := fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω)
    have hf_cont : Continuous f := by
      refine continuous_pi fun i ↦ ?_; simp only [f, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      exact continuous_finsetSum _ fun j _ ↦ Continuous.mul (continuous_finsetSum _ fun k _ ↦
        Continuous.mul (continuous_finsetSum _ fun l _ ↦ continuous_const.mul ((continuous_apply k)
          |>.comp ((continuous_apply l).comp (continuous_exp_smul_mat Γ)))) continuous_const)
        ((continuous_apply j).comp (hB.continuous_paths ω))
    have hsplit (t : ℝ) : (∫ s in Iic t,
        (Γ * NormedSpace.exp (-(t - s) • Γ) * (σ • 1)).mulVec (B s ω)) =
        (NormedSpace.exp (-t • Γ)).mulVec ((∫ s in Iic 0, f s) + ∫ s in (0 : ℝ)..t, f s) := by
      let L := (Matrix.mulVecLin (NormedSpace.exp (-t • Γ))).toContinuousLinearMap
      have hfactor : (∫ s in Iic t,
          (Γ * NormedSpace.exp (-(t - s) • Γ) * (σ • 1)).mulVec (B s ω)) =
          L (∫ s in Iic t, f s) := by
        rw [← L.integral_comp_comm (integrableOn_Iic_of_continuous hf_cont hint0 t)]
        refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
        change _ = (NormedSpace.exp (-t • Γ)).mulVec (f s)
        dsimp only [f]; rw [Matrix.mulVec_mulVec, exp_neg_sub_split_mat]
      rw [hfactor, setIntegral_Iic_eq_add_intervalIntegral hf_cont hint0 t]; rfl
    rw [show (fun t ↦ fouStationaryCont hB Γ hΓ σ t ω) = fun t ↦
        (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (B t ω) -
          (NormedSpace.exp (-t • Γ)).mulVec ((∫ s in Iic 0, f s) + ∫ s in (0 : ℝ)..t, f s) from
      funext fun t ↦ by
        rw [fouStationaryCont_apply, Set.indicator_of_mem hω, fouStationary_apply, hsplit t]]
    have hprim : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, f s) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
    refine ((Matrix.mulVecLin (σ • (1 : Matrix (Fin d) (Fin d) ℝ))).toContinuousLinearMap.continuous
      |>.comp (hB.continuous_paths ω)).sub (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ Continuous.mul ((continuous_apply j).comp
      ((continuous_apply i).comp ((continuous_exp_smul_mat Γ).comp continuous_neg)))
      ((continuous_apply j).comp (continuous_const.add hprim))

/-- `fouStationaryCont` agrees `P`-almost surely, simultaneously for all `t : ℝ`, with
`fouStationary`. -/
theorem ae_fouStationaryCont_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ,
      fouStationaryCont hB Γ hΓ σ t ω = fouStationary Γ (σ • 1) B t ω := by
  have hae : ∀ᵐ ω ∂P, ω ∉ toMeasurable P {ω | ¬ IntegrableOn
      (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω)) (Iic 0)} := by
    rw [ae_iff]; simp only [not_not, ofPred_mem_eq]; exact measure_null_fouStationary_Iic hB hΓ σ
  filter_upwards [hae] with ω hω t
  rw [fouStationaryCont_apply, Set.indicator_of_mem hω]

/-- Diagonal decoupling of `fouStationaryCont`: when `Γ = Matrix.diagonal lam` (`∀ i, 0 < lam i`),
each coordinate `i` agrees `P`-almost surely simultaneously for all `t : ℝ` with
`fouStationary1DCont (hB.coord i) σ (hlam i) t ω`. -/
theorem ae_fouStationaryCont_diagonal_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (i : Fin d),
      fouStationaryCont hB (Matrix.diagonal lam) hΓ σ t ω i =
        fouStationary1DCont (hB.coord i) σ (hlam i) t ω := by
  have hi_int : ∀ᵐ ω ∂P, ∀ j : Fin d, ∀ t : ℝ,
      IntegrableOn (fun s ↦ Real.exp (-lam j * (t - s)) * B s ω j) (Iic t) :=
    ae_all_iff.mpr fun j ↦ (hB.coord j).ae_integrableOn_exp_mul_Iic (hlam j)
  have hi_eq : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ t : ℝ,
      fouStationary1DCont (hB.coord i) σ (hlam i) t ω =
        fouStationary1D σ (lam i) (fun s ω' ↦ B s ω' i) t ω :=
    ae_all_iff.mpr fun i ↦ ae_fouStationary1DCont_eq (hB.coord i) σ (hlam i)
  filter_upwards [ae_fouStationaryCont_eq hB (Matrix.diagonal lam) hΓ σ, hi_int, hi_eq] with
    ω hcont hint heq t i
  rw [hcont t, fouStationary_diagonal_apply lam σ (fun j ↦ hint j t) i, heq i t]

end ContinuousModification

/-! ### 2. Second-Moment and `p`-th Moment Increment Bounds (`0 < H ≤ 1 / 2`) -/

section MomentBounds

private lemma ae_eq_eval_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    fouStationary1DCont hB σ hlam t =ᵐ[P] fouStationary1D σ lam B t :=
  (ae_fouStationary1DCont_eq hB σ hlam).mono fun _ hω ↦ hω t

/-- `fouStationary1DCont` is a Gaussian process on `ℝ`. -/
theorem isGaussianProcess_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : IsGaussianProcess (fouStationary1DCont hB σ hlam) P := by
  refine ⟨fun I ↦ ?_⟩
  have hae : (fun ω ↦ I.restrict (fouStationary1D σ lam B · ω)) =ᵐ[P]
      fun ω ↦ I.restrict (fouStationary1DCont hB σ hlam · ω) := by
    filter_upwards [ae_fouStationary1DCont_eq hB σ hlam] with ω hω
    ext t; exact (hω t.1).symm
  exact ((hB.isGaussianProcess_fouStationary1D σ hlam).hasGaussianLaw I).congr hae

/-- Zero expectation of `fouStationary1DCont`. -/
theorem integral_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    ∫ ω, fouStationary1DCont hB σ hlam t ω ∂P = 0 := by
  rw [integral_congr_ae (ae_eq_eval_fouStationary1DCont hB σ hlam t)]
  exact hB.integral_fouStationary1D σ hlam t

/-- Second moment of `fouStationary1DCont`. -/
theorem integral_sq_fouStationary1DCont_eq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    ∫ ω, fouStationary1DCont hB σ hlam t ω ^ 2 ∂P = fouStationaryCov H σ lam 0 := by
  have hae : (fun ω ↦ fouStationary1DCont hB σ hlam t ω ^ 2) =ᵐ[P]
      fun ω ↦ fouStationary1D σ lam B t ω ^ 2 :=
    (ae_eq_eval_fouStationary1DCont hB σ hlam t).mono fun _ hω ↦ by dsimp only; rw [hω]
  rw [integral_congr_ae hae]
  exact integral_sq_fouStationary1D_eq hB σ hlam t

/-- Unified second-moment increment bound for `fouStationary1D` across all `0 < H ≤ 1 / 2`. -/
theorem integral_sub_sq_fouStationary1D_le_of_le_half {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C_H ≥ 0, ∀ s t : ℝ,
      ∫ ω, (fouStationary1D σ lam B t ω - fouStationary1D σ lam B s ω) ^ 2 ∂P ≤
        C_H * |t - s| ^ (2 * H) := by
  rcases hH1.lt_or_eq with hHlt | rfl
  · obtain ⟨C, hC0, hC⟩ := integral_sub_sq_fouStationary1D_le hH0 hHlt σ hlam
    exact ⟨C, hC0, fun s t ↦ hC hB s t⟩
  · refine ⟨σ ^ 2, sq_nonneg σ, fun s t ↦ ?_⟩
    simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using
      integral_sub_sq_fouStationary1D_half_le hB σ hlam s t

private lemma integrable_abs_rpow_and_eq_of_hasGaussianLaw_centered {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZg : HasGaussianLaw Z P) (hZm : ∫ ω, Z ω ∂P = 0) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ |Z ω| ^ p) P ∧
      ∫ ω, |Z ω| ^ p ∂P = stdGaussianAbsMoment p * (∫ ω, Z ω ^ 2 ∂P) ^ (p / 2) := by
  set v : ℝ≥0 := Var[Z; P].toNNReal
  have hlaw : HasLaw Z (gaussianReal 0 v) P := ⟨hZg.aemeasurable, by
    rw [hZg.map_eq_gaussianReal, hZm]⟩
  have hvar_eq : Var[Z; P] = ∫ ω, Z ω ^ 2 ∂P := by
    rw [variance_eq_integral hZg.aemeasurable, hZm]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp)
  have hv_coe : (v : ℝ) = ∫ ω, Z ω ^ 2 ∂P := by
    rw [Real.coe_toNNReal _ (hvar_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _), hvar_eq]
  have hg := hlaw.map_eq ▸ integrable_abs_rpow_gaussianReal v hp.le
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg, ?_⟩
  rw [← integral_map (f := fun z : ℝ ↦ |z| ^ p) hlaw.aemeasurable (by fun_prop), hlaw.map_eq]
  by_cases hv : v = 0
  · have hvar0 : ∫ ω, Z ω ^ 2 ∂P = 0 := by rw [← hv_coe, hv, NNReal.coe_zero]
    rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne', hvar0,
      Real.zero_rpow (half_pos hp).ne', mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
        fun x : ℝ ↦ (∫ ω, Z ω ^ 2 ∂P) ^ (p / 2) * |x| ^ p := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
        (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v), hv_coe,
        show (1 / 2 : ℝ) * p = p / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]

/-- For every `0 < H ≤ 1 / 2` and `0 < p`, the `p`-th absolute moment of increments of
`fouStationary1DCont` is bounded by `C_p * |t - s| ^ (p * H)`. -/
theorem integral_abs_sub_rpow_fouStationary1DCont_le {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {p : ℝ} (hp : 0 < p) :
    ∃ C_p ≥ 0,
      (∀ s t : ℝ, Integrable (fun ω ↦
        |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| ^ p) P) ∧
      ∀ s t : ℝ,
        ∫ ω, |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| ^ p ∂P ≤
          C_p * |t - s| ^ (p * H) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨C_H, hCH0, hCH⟩ := integral_sub_sq_fouStationary1D_le_of_le_half hH0 hH1 hB σ hlam
  have hgp := isGaussianProcess_fouStationary1DCont hB σ hlam
  have hsub_aux (s t : ℝ) :
      Integrable (fun ω ↦
        |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| ^ p) P ∧
      ∫ ω, |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| ^ p ∂P =
        stdGaussianAbsMoment p * (∫ ω, (fouStationary1DCont hB σ hlam t ω -
          fouStationary1DCont hB σ hlam s ω) ^ 2 ∂P) ^ (p / 2) := by
    have hm : ∫ ω, (fouStationary1DCont hB σ hlam t ω -
        fouStationary1DCont hB σ hlam s ω) ∂P = 0 := by
      rw [integral_sub (hgp.hasGaussianLaw_eval t).integrable
        (hgp.hasGaussianLaw_eval s).integrable, integral_fouStationary1DCont hB σ hlam t,
        integral_fouStationary1DCont hB σ hlam s, sub_self]
    exact integrable_abs_rpow_and_eq_of_hasGaussianLaw_centered
      (hgp.hasGaussianLaw_sub (s := t) (t := s)) hm hp
  refine ⟨stdGaussianAbsMoment p * C_H ^ (p / 2),
    mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg hCH0 _),
    fun s t ↦ (hsub_aux s t).1, fun s t ↦ ?_⟩
  rw [(hsub_aux s t).2]
  have hae : (fun ω ↦ (fouStationary1DCont hB σ hlam t ω -
      fouStationary1DCont hB σ hlam s ω) ^ 2) =ᵐ[P]
      fun ω ↦ (fouStationary1D σ lam B t ω - fouStationary1D σ lam B s ω) ^ 2 :=
    (ae_fouStationary1DCont_eq hB σ hlam).mono fun ω hω ↦ by dsimp only; rw [hω t, hω s]
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _)
    ((integral_congr_ae hae).trans_le (hCH s t)) (half_pos hp).le
  rw [Real.mul_rpow hCH0 (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), show 2 * H * (p / 2) = p * H by ring] at hrpow
  exact (mul_le_mul_of_nonneg_left hrpow (stdGaussianAbsMoment_nonneg p)).trans_eq (by ring)

/-- Uniform-in-time `p`-th absolute moment bound for `fouStationary1DCont` (`0 < p`). -/
theorem integral_abs_rpow_fouStationary1DCont_le {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {p : ℝ} (hp : 0 < p) :
    ∃ C_p' ≥ 0,
      (∀ t : ℝ, Integrable (fun ω ↦ |fouStationary1DCont hB σ hlam t ω| ^ p) P) ∧
      ∀ t : ℝ, ∫ ω, |fouStationary1DCont hB σ hlam t ω| ^ p ∂P ≤ C_p' := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hgp := isGaussianProcess_fouStationary1DCont hB σ hlam
  have hcov_nn : 0 ≤ fouStationaryCov H σ lam 0 :=
    integral_sq_fouStationary1DCont_eq hB σ hlam 0 ▸ integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨stdGaussianAbsMoment p * (fouStationaryCov H σ lam 0) ^ (p / 2),
    mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg hcov_nn _),
    fun t ↦ (integrable_abs_rpow_and_eq_of_hasGaussianLaw_centered
      (hgp.hasGaussianLaw_eval t) (integral_fouStationary1DCont hB σ hlam t) hp).1,
    fun t ↦ ?_⟩
  rw [(integrable_abs_rpow_and_eq_of_hasGaussianLaw_centered
    (hgp.hasGaussianLaw_eval t) (integral_fouStationary1DCont hB σ hlam t) hp).2,
    integral_sq_fouStationary1DCont_eq hB σ hlam t]

end MomentBounds

/-! ### 3. Unit-Interval GRR Borel–Cantelli, Eq. (3.16), Proposition 3.6, and Remark 3.7 -/

section SampleRegularityAndPickands

/-- Measurability of the pathwise running supremum `ω ↦ sSup ((fun s ↦ |Y s ω|) '' Icc 0 T)`
for any measurable process `Y` with everywhere continuous paths, via `ℚ`-density in `[0, T]`. -/
theorem measurable_sup_abs_Icc {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ → Ω → ℝ}
    (hmeas : ∀ t : ℝ, Measurable (Y t)) (hcont : ∀ ω : Ω, Continuous (fun t ↦ Y t ω))
    (T : ℝ) :
    Measurable (fun ω ↦ sSup ((fun s ↦ |Y s ω|) '' Icc 0 T)) := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · simpa only [Icc_eq_empty (not_le.mpr hT), image_empty, Real.sSup_empty] using measurable_const
  · simp only [Set.Icc_self, Set.image_singleton, csSup_singleton]
    exact continuous_abs.measurable.comp (hmeas 0)
  · let Q := {q : ℚ // (q : ℝ) ∈ Icc 0 T}
    have hQ_ne : Nonempty Q := ⟨⟨0, by simp [hT.le]⟩⟩
    have hm_iSup : Measurable (fun ω ↦ ⨆ q : Q, |Y (q.1 : ℝ) ω|) :=
      Measurable.iSup fun q ↦ continuous_abs.measurable.comp (hmeas (q.1 : ℝ))
    have heq (ω : Ω) : sSup ((fun s ↦ |Y s ω|) '' Icc 0 T) = ⨆ q : Q, |Y (q.1 : ℝ) ω| := by
      let f : ℝ → ℝ := fun s ↦ |Y s ω|
      have hf : Continuous f := continuous_abs.comp (hcont ω)
      have hS_ne : (f '' Icc 0 T).Nonempty := ⟨f 0, 0, ⟨le_rfl, hT.le⟩, rfl⟩
      have hS_bdd : BddAbove (f '' Icc 0 T) :=
        (isCompact_Icc.image_of_continuousOn hf.continuousOn).bddAbove
      have hR_bdd : BddAbove (range fun q : Q ↦ f (q.1 : ℝ)) :=
        hS_bdd.mono (by rintro _ ⟨q, rfl⟩; exact ⟨(q.1 : ℝ), q.2, rfl⟩)
      refine le_antisymm (csSup_le hS_ne ?_)
        (ciSup_le fun q ↦ le_csSup hS_bdd ⟨(q.1 : ℝ), q.2, rfl⟩)
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_c⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := s)) ε hε
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (show max 0 (s - δ / 2) < min T (s + δ / 2) from
        max_lt (lt_min hT (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith)))
      have hq_dist : dist (q : ℝ) s < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (s - δ / 2)],
          by linarith [min_le_right T (s + δ / 2)]⟩
      have hd := hδ_c hq_dist; rw [Real.dist_eq, abs_sub_comm] at hd
      linarith [(le_abs_self _).trans_lt hd, le_ciSup hR_bdd
        ⟨q, ⟨(le_max_left _ _).trans hqa.le, hqb.le.trans (min_le_left _ _)⟩⟩]
    simpa only [← heq] using hm_iSup

/-- Measurability of the running supremum of `fouStationary1DCont`. -/
theorem measurable_sup_abs_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (T : ℝ) :
    Measurable (fun ω ↦ sSup ((fun s ↦ |fouStationary1DCont hB σ hlam s ω|) '' Icc 0 T)) :=
  measurable_sup_abs_Icc (measurable_fouStationary1DCont hB σ hlam)
    (continuous_fouStationary1DCont hB σ hlam) T

/-- Measurability of the running supremum of `fouOneSided1D`. -/
theorem measurable_sup_abs_fouOneSided1D {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ lam x₀ T : ℝ) :
    Measurable (fun ω ↦ sSup ((fun s ↦ |fouOneSided1D σ lam x₀ B s ω|) '' Icc 0 T)) :=
  measurable_sup_abs_Icc (measurable_fouOneSided1D hB σ lam x₀)
    (continuous_fouOneSided1D hB σ lam x₀) T

private lemma tsum_ennreal_inv_add_one_sq_le_two :
    ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) ≤ ENNReal.ofReal 2 := by
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  have hle (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
      2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [div_sub_div 1 1 h1.ne' h2.ne']; field_simp [h1.ne', h2.ne']; nlinarith
  have htel : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    have h := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) N
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at h
    convert h using 2; ring
  have hreal : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 :=
    (Finset.sum_le_sum fun k _ ↦ hle k).trans (by
      rw [← Finset.mul_sum, htel]
      exact mul_le_of_le_one_right zero_le_two (sub_le_self _ (by positivity)))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma measurable_rpow_div_rpow_ennreal {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX_unc : Measurable (Function.uncurry X)) {p γ : ℝ} (hp : 0 ≤ p) (hγ : 0 ≤ γ) :
    Measurable (fun z : (ℝ × ℝ) × Ω ↦
      ENNReal.ofReal (|X z.1.1 z.2 - X z.1.2 z.2| ^ p / |z.1.1 - z.1.2| ^ (p * γ))) :=
  (((Real.continuous_rpow_const hp).measurable.comp (continuous_abs.measurable.comp
    ((hX_unc.comp (measurable_fst.fst.prodMk measurable_snd)).sub
      (hX_unc.comp (measurable_fst.snd.prodMk measurable_snd))))).div
    ((Real.continuous_rpow_const (mul_nonneg hp hγ)).measurable.comp
      (continuous_abs.measurable.comp (measurable_fst.fst.sub measurable_fst.snd)))).ennreal_ofReal

private lemma lintegral_double_setLIntegral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_unc : Measurable (Function.uncurry X)) {H γ p C_p : ℝ} (hp : 0 < p) (hγ0 : 0 ≤ γ)
    (hγH : γ ≤ H) (hCp0 : 0 ≤ C_p) (hint : ∀ s t, Integrable (fun ω ↦ |X t ω - X s ω| ^ p) P)
    (hbd : ∀ s t, ∫ ω, |X t ω - X s ω| ^ p ∂P ≤ C_p * |t - s| ^ (p * H)) (k : ℕ) :
    ∫⁻ ω, (∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1),
      ENNReal.ofReal (|X t ω - X s ω| ^ p / |t - s| ^ (p * γ))) ∂P ≤ ENNReal.ofReal C_p := by
  let Φ : (ℝ × ℝ) × Ω → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (|X z.1.1 z.2 - X z.1.2 z.2| ^ p / |z.1.1 - z.1.2| ^ (p * γ))
  have hΦ_m : Measurable Φ := measurable_rpow_div_rpow_ennreal hX_unc hp.le hγ0
  have hinner_m : Measurable (fun tω : ℝ × Ω ↦
      ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((tω.1, s), tω.2)) :=
    (hΦ_m.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).lintegral_prod_right'
  have hswap1 : ∫⁻ ω, (∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1),
        ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P =
      ∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ ω,
        (∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P :=
    lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)))
      (f := fun ω t ↦ ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω))
      (hinner_m.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
  have hswap2 (t : ℝ) : ∫⁻ ω, (∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), Φ ((t, s), ω)) ∂P =
      ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), ∫⁻ ω, Φ ((t, s), ω) ∂P :=
    lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)))
      (f := fun ω s ↦ Φ ((t, s), ω))
      (hΦ_m.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  have hpt {t s : ℝ} (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1))
      (hs : s ∈ Icc (k : ℝ) ((k : ℝ) + 1)) : ∫⁻ ω, Φ ((t, s), ω) ∂P ≤ ENNReal.ofReal C_p := by
    by_cases hts : t = s
    · subst hts; simp [Φ, Real.zero_rpow hp.ne']
    · have hdist_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
      have hdist_le : |t - s| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
      have hden_pos : 0 < |t - s| ^ (p * γ) := Real.rpow_pos_of_pos hdist_pos _
      have hfact : (fun ω ↦ Φ ((t, s), ω)) = fun ω ↦
          ENNReal.ofReal (|t - s| ^ (p * γ))⁻¹ * ENNReal.ofReal (|X t ω - X s ω| ^ p) :=
        funext fun ω ↦ by
          dsimp only [Φ]; rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
      have hmx : Measurable (fun ω ↦ ENNReal.ofReal (|X t ω - X s ω| ^ p)) :=
        ((Real.continuous_rpow_const hp.le).measurable.comp
          (continuous_abs.measurable.comp ((hX_meas t).sub (hX_meas s)))).ennreal_ofReal
      rw [hfact, lintegral_const_mul _ hmx,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ |X t ω - X s ω| ^ p) (hint s t)
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_le : (|t - s| ^ (p * γ))⁻¹ * |t - s| ^ (p * H) ≤ 1 := by
        rw [← Real.rpow_neg hdist_pos.le, ← Real.rpow_add hdist_pos,
          show -(p * γ) + p * H = p * (H - γ) by ring]
        exact Real.rpow_le_one hdist_pos.le hdist_le (mul_nonneg hp.le (sub_nonneg.mpr hγH))
      have hm := mul_le_mul_of_nonneg_left (hbd s t) (inv_nonneg.mpr hden_pos.le)
      nlinarith [mul_le_mul_of_nonneg_left hpow_le hCp0]
  rw [hswap1, setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ hswap2 t]
  refine (setLIntegral_mono' measurableSet_Icc fun t ht ↦
    setLIntegral_mono' measurableSet_Icc fun s hs ↦ hpt ht hs).trans_eq ?_
  simp [Real.volume_Icc]

private lemma grr_unit_interval_borel_cantelli {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {γ p : ℝ} (hγ0 : 0 < γ) (hγH : γ < H)
    (hp2 : 2 < p) (hpγ : 2 / γ < p) :
    ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 0 ≤ A ω) ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ,
        |fouStationary1DCont hB σ hlam (k : ℝ) ω| ≤ A ω * ((k : ℝ) + 1) ^ (2 / p) ∧
        ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
          |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| ≤
            A ω * ((k : ℝ) + 1) ^ (2 / p) * |t - s| ^ (γ - 2 / p) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X := fouStationary1DCont hB σ hlam
  have hX_meas : ∀ t, Measurable (X t) := measurable_fouStationary1DCont hB σ hlam
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := continuous_fouStationary1DCont hB σ hlam
  have hX_unc : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hX_cont hX_meas
  have hp0 : 0 < p := lt_trans zero_lt_two hp2
  obtain ⟨C_p, hCp0, hint_sub, hbd_sub⟩ :=
    integral_abs_sub_rpow_fouStationary1DCont_le hH0 hH1 hB σ hlam hp0
  obtain ⟨C_p', _, hint_val, hbd_val⟩ := integral_abs_rpow_fouStationary1DCont_le hB σ hlam hp0
  let J (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∫⁻ t in Icc (k : ℝ) ((k : ℝ) + 1),
    ∫⁻ s in Icc (k : ℝ) ((k : ℝ) + 1), ENNReal.ofReal (|X t ω - X s ω| ^ p / |t - s| ^ (p * γ))
  let V (k : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (|X (k : ℝ) ω| ^ p)
  have hJ_m (k : ℕ) : Measurable (J k) :=
    ((((measurable_rpow_div_rpow_ennreal hX_unc hp0.le hγ0.le).comp
      ((measurable_fst.fst.prodMk measurable_snd).prodMk
        measurable_fst.snd)).lintegral_prod_right').comp
      (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  have hV_m (k : ℕ) : Measurable (V k) :=
    ((Real.continuous_rpow_const hp0.le).measurable.comp
      (continuous_abs.measurable.comp (hX_meas (k : ℝ)))).ennreal_ofReal
  have hJ_int (k : ℕ) : ∫⁻ ω, J k ω ∂P ≤ ENNReal.ofReal C_p :=
    lintegral_double_setLIntegral_rpow_le hX_meas hX_unc hp0 hγ0.le hγH.le hCp0 hint_sub hbd_sub k
  have hV_int (k : ℕ) : ∫⁻ ω, V k ω ∂P ≤ ENNReal.ofReal C_p' := by
    dsimp only [V]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_val (k : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (hbd_val (k : ℝ))
  let S (ω : Ω) : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * (J k ω + V k ω)
  have hS_m : Measurable S := Measurable.tsum fun k ↦ ((hJ_m k).add (hV_m k)).const_mul _
  have hS_int : ∫⁻ ω, S ω ∂P < ⊤ := by
    have hsum_eq : ∫⁻ ω, S ω ∂P =
        ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * (∫⁻ ω, J k ω ∂P + ∫⁻ ω, V k ω ∂P) := by
      dsimp only [S]
      rw [lintegral_tsum (f := fun (k : ℕ) ω ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) *
          (J k ω + V k ω)) fun k ↦ (((hJ_m k).add (hV_m k)).const_mul _).aemeasurable]
      exact tsum_congr fun k ↦ by
        rw [lintegral_const_mul (f := fun ω ↦ J k ω + V k ω) _ ((hJ_m k).add (hV_m k)),
          lintegral_add_left (hJ_m k)]
    have hle : ∫⁻ ω, S ω ∂P ≤ (∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2)) *
        (ENNReal.ofReal C_p + ENNReal.ofReal C_p') := by
      rw [hsum_eq, ← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun k ↦ by gcongr <;> [exact hJ_int k; exact hV_int k]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (lt_of_le_of_lt tsum_ennreal_inv_add_one_sq_le_two ENNReal.ofReal_lt_top)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))
  let M : Ω → ℝ := fun ω ↦ (S ω).toReal
  let K_grr : ℝ := (8 * γ / (γ - 2 / p)) * (4 : ℝ) ^ (1 / p)
  let A : Ω → ℝ := fun ω ↦ max 1 K_grr * M ω ^ (1 / p)
  refine ⟨A, ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).measurable.comp
      hS_m.ennreal_toReal).const_mul _,
    fun ω ↦ mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _), ?_⟩
  filter_upwards [ae_lt_top hS_m hS_int.ne] with ω hω k
  have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  have hinv_le : ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) * (J k ω + V k ω) ≤
      ENNReal.ofReal (M ω) := by
    rw [ENNReal.ofReal_toReal hω.ne]
    exact le_tsum (fun (j : ℕ) ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) * (J j ω + V j ω)) k
  have hJV_le : J k ω + V k ω ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ 2 * M ω) := by
    have hmul := mul_le_mul_right hinv_le (ENNReal.ofReal (((k : ℝ) + 1) ^ 2))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hk_pos.le, mul_one_div_cancel hk_pos.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hk_pos.le] at hmul
  have hM_nn : 0 ≤ M ω := ENNReal.toReal_nonneg
  have hVk_le : |X (k : ℝ) ω| ^ p ≤ ((k : ℝ) + 1) ^ 2 * M ω :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk_pos.le hM_nn)).mp (le_add_self.trans hJV_le)
  have hpow_k : (((k : ℝ) + 1) ^ 2 * M ω) ^ (1 / p) = ((k : ℝ) + 1) ^ (2 / p) * M ω ^ (1 / p) := by
    rw [Real.mul_rpow hk_pos.le hM_nn, ← Real.rpow_natCast ((k : ℝ) + 1) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    congr 2; push_cast; ring
  refine ⟨?_, fun s hs t ht ↦ ?_⟩
  · have hA1 : M ω ^ (1 / p) ≤ A ω := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 K_grr)
        (Real.rpow_nonneg hM_nn (1 / p))
    calc |X (k : ℝ) ω| = (|X (k : ℝ) ω| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ ((k : ℝ) + 1) ^ (2 / p) * M ω ^ (1 / p) :=
          (Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hVk_le
            (one_div_nonneg.mpr hp0.le)).trans_eq hpow_k
      _ ≤ A ω * ((k : ℝ) + 1) ^ (2 / p) :=
          (mul_le_mul_of_nonneg_left hA1 (Real.rpow_nonneg (by positivity) _)).trans_eq
            (mul_comm _ _)
  · have hgrr := garsia_rodemich_rumsey_rpow_of_lintegral hγ0 hpγ (mul_nonneg hk_pos.le hM_nn)
      (hX_cont ω).continuousOn (le_self_add.trans hJV_le) hs ht
    rw [Real.norm_eq_abs, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hk_pos.le hM_nn),
      hpow_k] at hgrr
    have hAK : K_grr * M ω ^ (1 / p) ≤ A ω :=
      mul_le_mul_of_nonneg_right (le_max_right 1 K_grr) (Real.rpow_nonneg hM_nn _)
    exact hgrr.trans (by
      rw [show (8 * γ / (γ - 2 / p)) * ((4 : ℝ) ^ (1 / p) * (((k : ℝ) + 1) ^ (2 / p) *
        M ω ^ (1 / p))) = (K_grr * M ω ^ (1 / p)) * ((k : ℝ) + 1) ^ (2 / p) by
          dsimp only [K_grr]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAK
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma unit_bc_pointwise_bound {X : ℝ → ℝ} {A r e T u : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (he : 0 ≤ e) (hT1 : 1 ≤ T) (hu : u ∈ Icc 0 T)
    (hbc : ∀ k : ℕ, |X (k : ℝ)| ≤ A * ((k : ℝ) + 1) ^ r ∧
      ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        |X t - X s| ≤ A * ((k : ℝ) + 1) ^ r * |t - s| ^ e) :
    |X u| ≤ 2 * (2 : ℝ) ^ r * A * T ^ r := by
  let k : ℕ := ⌊u⌋₊
  have hku : (k : ℝ) ≤ u := Nat.floor_le hu.1
  have huk : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
  have hk1_pow : ((k : ℝ) + 1) ^ r ≤ (2 : ℝ) ^ r * T ^ r :=
    (Real.rpow_le_rpow (by positivity) (by linarith [hu.2, hT1]) hr).trans_eq
      (Real.mul_rpow zero_le_two (by linarith))
  have hrpow_le : |u - (k : ℝ)| ^ e ≤ 1 := Real.rpow_le_one (abs_nonneg _)
    (by rw [abs_of_nonneg (sub_nonneg.mpr hku)]; linarith) he
  obtain ⟨hval, hinc⟩ := hbc k
  calc |X u| ≤ |X u - X (k : ℝ)| + |X (k : ℝ)| := by
        simpa only [sub_add_cancel] using abs_add_le (X u - X (k : ℝ)) (X (k : ℝ))
    _ ≤ A * ((k : ℝ) + 1) ^ r * |u - (k : ℝ)| ^ e + A * ((k : ℝ) + 1) ^ r :=
        add_le_add (hinc (k : ℝ) ⟨le_rfl, by linarith⟩ u ⟨hku, huk.le⟩) hval
    _ ≤ A * ((k : ℝ) + 1) ^ r * 1 + A * ((k : ℝ) + 1) ^ r := by gcongr
    _ ≤ (2 * (2 : ℝ) ^ r * A * T ^ r) := by
        have := mul_le_mul_of_nonneg_left hk1_pow (mul_nonneg zero_le_two hA); linarith

/-- **Eq. (3.16) for `fouStationary1DCont`**: for all `0 < H ≤ 1 / 2`
and `δ > 0`, `t ^ (-δ) * sup_{0 ≤ s ≤ t} |X̄_s| → 0` `P`-almost surely as `t → ∞`. -/
theorem tendsto_rpow_neg_mul_sup_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
      t ^ (-δ) * sSup ((fun s ↦ |fouStationary1DCont hB σ hlam s ω|) '' Icc 0 t)) atTop (𝓝 0) := by
  let γ : ℝ := H / 2
  let p : ℝ := max 3 (max (4 / H + 1) (4 / δ))
  have hp2 : 2 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hp0 : 0 < p := lt_trans zero_lt_two hp2
  have hpγ : 2 / γ < p := by
    rw [show 2 / γ = 4 / H by dsimp only [γ]; ring]
    exact lt_of_lt_of_le (lt_add_one (4 / H)) ((le_max_left _ _).trans (le_max_right _ _))
  have h2p_le : 2 / p ≤ δ / 2 := by
    have hp_bd : 4 / δ ≤ p := le_max_of_le_right (le_max_right _ _)
    rw [div_le_iff₀ hδ] at hp_bd; rw [div_le_div_iff₀ hp0 zero_lt_two]; linarith
  obtain ⟨A, _, hA0, hbc⟩ := grr_unit_interval_borel_cantelli hH0 hH1 hB σ hlam
    (half_pos hH0) (half_lt_self hH0) hp2 hpγ
  have he_pos : 0 < γ - 2 / p := by
    have hpg : 2 < γ * p := ((div_lt_iff₀ (half_pos hH0)).mp hpγ).trans_eq (mul_comm _ _)
    linarith [(div_lt_iff₀ hp0).mpr hpg]
  filter_upwards [hbc] with ω hω
  refine squeeze_zero' ?_ ?_ (by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < δ - 2 / p by linarith)).const_mul
        (2 * (2 : ℝ) ^ (2 / p) * A ω))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have hBdd := ((isCompact_Icc (a := 0) (b := t)).image_of_continuousOn
      (continuous_fouStationary1DCont hB σ hlam ω).abs.continuousOn).bddAbove
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have hsup_le : sSup ((fun s ↦ |fouStationary1DCont hB σ hlam s ω|) '' Icc 0 t) ≤
        2 * (2 : ℝ) ^ (2 / p) * A ω * t ^ (2 / p) := by
      refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (by positivity) (hA0 ω))
        (Real.rpow_nonneg (by linarith) (2 / p)))
      rintro _ ⟨s, hs, rfl⟩
      exact unit_bc_pointwise_bound (X := fun u ↦ fouStationary1DCont hB σ hlam u ω)
        (hA0 ω) (r := 2 / p) (by positivity) he_pos.le ht1 hs hω
    refine (mul_le_mul_of_nonneg_left hsup_le (Real.rpow_nonneg (by linarith) _)).trans_eq ?_
    rw [mul_comm (t ^ (-δ)), mul_assoc, ← Real.rpow_add (by linarith : 0 < t)]; congr 2; ring

/-- Pointwise Eq. (3.16) for `fouStationary1DCont`. -/
theorem tendsto_rpow_neg_mul_abs_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t ^ (-δ) * |fouStationary1DCont hB σ hlam t ω|)
      atTop (𝓝 0) := by
  filter_upwards [tendsto_rpow_neg_mul_sup_fouStationary1DCont hH0 hH1 hB σ hlam hδ] with ω hω
  refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht _) (abs_nonneg _))
    (eventually_ge_atTop 0 |>.mono fun t ht ↦ mul_le_mul_of_nonneg_left (le_csSup
      (isCompact_Icc.image_of_continuousOn
        (continuous_fouStationary1DCont hB σ hlam ω).abs.continuousOn).bddAbove
      ⟨t, ⟨ht, le_rfl⟩, rfl⟩) (Real.rpow_nonneg ht _)) hω

/-- Transfer of Eq. (3.16) to any continuous modification `Xbar` of
`fouStationary1D`. -/
theorem tendsto_rpow_neg_mul_sup_of_continuous_modification {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ)
    {Xbar : ℝ → Ω → ℝ} (hcont : ∀ ω, Continuous (fun t ↦ Xbar t ω))
    (hmod : ∀ t : ℝ, Xbar t =ᵐ[P] fouStationary1D σ lam B t) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t ^ (-δ) * sSup ((fun s ↦ |Xbar s ω|) '' Icc 0 t))
      atTop (𝓝 0) := by
  filter_upwards [ae_eq_fouStationary1DCont_of_continuous_modification hB σ hlam hcont hmod,
    tendsto_rpow_neg_mul_sup_fouStationary1DCont hH0 hH1 hB σ hlam hδ] with ω heq hlim
  exact hlim.congr fun t ↦ by congr 2; ext _; simp only [Set.mem_image, heq]

/-- Pointwise Eq. (3.16) transferred to any continuous modification `Xbar` of `fouStationary1D`. -/
theorem tendsto_rpow_neg_mul_abs_of_continuous_modification {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω}
    (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ)
    {Xbar : ℝ → Ω → ℝ} (hcont : ∀ ω, Continuous (fun t ↦ Xbar t ω))
    (hmod : ∀ t : ℝ, Xbar t =ᵐ[P] fouStationary1D σ lam B t) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t ^ (-δ) * |Xbar t ω|) atTop (𝓝 0) := by
  filter_upwards [ae_eq_fouStationary1DCont_of_continuous_modification hB σ hlam hcont hmod,
    tendsto_rpow_neg_mul_abs_fouStationary1DCont hH0 hH1 hB σ hlam hδ] with ω heq hlim
  exact hlim.congr fun t ↦ by rw [heq t]

private lemma ae_fouOneSided1D_eq_stationaryCont_add {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (x₀ : ℝ) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s →
      fouOneSided1D σ lam x₀ B s ω = fouStationary1DCont hB σ hlam s ω +
        Real.exp (-lam * s) * (x₀ - fouStationary1DCont hB σ hlam 0 ω) := by
  filter_upwards [hB.ae_fouOneSided1D_zero_eq_stationary_sub σ hlam,
    ae_fouStationary1DCont_eq hB σ hlam] with ω hbr heq s hs
  have hdiff0 : fouOneSided1D σ lam x₀ B s ω - fouOneSided1D σ lam 0 B s ω =
      Real.exp (-lam * s) * x₀ := by simp only [fouOneSided1D_apply]; ring
  rw [hbr s hs, ← heq s, ← heq 0] at hdiff0; linarith

/-- **Eq. (3.16) for `fouOneSided1D`**: for all `0 < H ≤ 1 / 2`, `lam > 0`,
arbitrary initial value `x₀ : ℝ`, and `δ > 0`, `t ^ (-δ) * sup_{0 ≤ s ≤ t} |X_s| → 0` a.s. -/
theorem tendsto_rpow_neg_mul_sup_fouOneSided1D {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
      t ^ (-δ) * sSup ((fun s ↦ |fouOneSided1D σ lam x₀ B s ω|) '' Icc 0 t)) atTop (𝓝 0) := by
  filter_upwards [ae_fouOneSided1D_eq_stationaryCont_add hB σ hlam x₀,
    tendsto_rpow_neg_mul_sup_fouStationary1DCont hH0 hH1 hB σ hlam hδ] with ω h1d hlim
  let c : ℝ := |x₀ - fouStationary1DCont hB σ hlam 0 ω|
  have hpt (s : ℝ) (hs : 0 ≤ s) :
      |fouOneSided1D σ lam x₀ B s ω| ≤ |fouStationary1DCont hB σ hlam s ω| + c := by
    rw [h1d s hs]
    have hexp_le : |Real.exp (-lam * s)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [hlam.le, hs]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]; exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hexp_le))
  refine squeeze_zero' ?_ ?_ (by
    simpa only [add_zero, mul_zero] using hlim.add ((tendsto_rpow_neg_atTop hδ).const_mul c))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hBdd := ((isCompact_Icc (a := 0) (b := t)).image_of_continuousOn
      (continuous_fouOneSided1D hB σ lam x₀ ω).abs.continuousOn).bddAbove
    exact mul_nonneg (Real.rpow_nonneg ht _)
      (le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, ht⟩, rfl⟩))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hBdd := ((isCompact_Icc (a := 0) (b := t)).image_of_continuousOn
      (continuous_fouStationary1DCont hB σ hlam ω).abs.continuousOn).bddAbove
    have hsup_nn : 0 ≤ sSup ((fun s ↦ |fouStationary1DCont hB σ hlam s ω|) '' Icc 0 t) :=
      le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, ht⟩, rfl⟩)
    have hsup_le : sSup ((fun s ↦ |fouOneSided1D σ lam x₀ B s ω|) '' Icc 0 t) ≤
        sSup ((fun s ↦ |fouStationary1DCont hB σ hlam s ω|) '' Icc 0 t) + c :=
      Real.sSup_le (fun _ ⟨s, hs, h⟩ ↦ h ▸ (hpt s hs.1).trans
        (add_le_add (le_csSup hBdd ⟨s, hs, rfl⟩) le_rfl)) (add_nonneg hsup_nn (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left hsup_le (Real.rpow_nonneg ht _)).trans_eq (by ring)

/-- Pointwise Eq. (3.16) for `fouOneSided1D`. -/
theorem tendsto_rpow_neg_mul_abs_fouOneSided1D {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t ^ (-δ) * |fouOneSided1D σ lam x₀ B t ω|) atTop (𝓝 0) := by
  filter_upwards [tendsto_rpow_neg_mul_sup_fouOneSided1D hH0 hH1 hB σ hlam x₀ hδ] with ω hω
  refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht _) (abs_nonneg _))
    (eventually_ge_atTop 0 |>.mono fun t ht ↦ mul_le_mul_of_nonneg_left (le_csSup
      (isCompact_Icc.image_of_continuousOn
        (continuous_fouOneSided1D hB σ lam x₀ ω).abs.continuousOn).bddAbove
      ⟨t, ⟨ht, le_rfl⟩, rfl⟩) (Real.rpow_nonneg ht _)) hω

private lemma holder_split_bound_of_grr_bc {X : ℝ → ℝ} {α β γ p A : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hp0 : 0 < p) (he : α + β ≤ γ - 2 / p) (hp_β : 2 / p ≤ β) (hA : 0 ≤ A)
    (hbc : ∀ k : ℕ, |X (k : ℝ)| ≤ A * ((k : ℝ) + 1) ^ (2 / p) ∧
      ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        |X t - X s| ≤ A * ((k : ℝ) + 1) ^ (2 / p) * |t - s| ^ (γ - 2 / p)) :
    ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |X t - X s| ≤ (4 * (3 : ℝ) ^ β * A) * T ^ β * |t - s| ^ α := by
  let e : ℝ := γ - 2 / p
  have h2p0 : 0 ≤ 2 / p := div_nonneg zero_le_two hp0.le
  have hordered : ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      |X t - X s| ≤ (4 * (3 : ℝ) ^ β * A) * T ^ β * |t - s| ^ α := by
    intro T hT s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst_lt
    · simp only [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
    have hts_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hst_lt.ne')
    have hT_pos : 0 < T := lt_of_le_of_lt hs.1 (hst_lt.trans_le ht.2)
    have hrpow_e {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : d ^ e ≤ d ^ α := by
      rcases hd0.eq_or_lt with rfl | hdp
      · rw [Real.zero_rpow (by linarith : e ≠ 0), Real.zero_rpow hα.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hdp hd1 (by linarith)
    have h23 : (2 : ℝ) ^ β ≤ (3 : ℝ) ^ β := Real.rpow_le_rpow zero_le_two (by norm_num) hβ.le
    have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
    rcases le_or_gt T 1 with hT1 | hT1
    · have hinc := (hbc 0).2 s (by simpa using ⟨hs.1, hs.2.trans hT1⟩)
        t (by simpa using ⟨ht.1, ht.2.trans hT1⟩)
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hinc
      have hts_le_T : |t - s| ≤ T := by
        rw [abs_of_nonneg (sub_nonneg.mpr hst)]; linarith [hs.1, ht.2]
      have h12 : |t - s| ^ (e - α) ≤ T ^ β :=
        (Real.rpow_le_rpow hts_pos.le hts_le_T (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_ge hT_pos hT1 (by linarith))
      have hsplit : |t - s| ^ e ≤ T ^ β * |t - s| ^ α := by
        rw [show e = (e - α) + α by ring, Real.rpow_add hts_pos]; gcongr
      have h13 : (1 : ℝ) ≤ 4 * (3 : ℝ) ^ β := by
        linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) hβ.le]
      exact hinc.trans ((mul_le_mul_of_nonneg_left hsplit hA).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hA h13) (by positivity)) (by positivity)))
    · rcases le_or_gt |t - s| 1 with hts1 | hts1
      · let k : ℕ := ⌊s⌋₊
        have hk_le : (k : ℝ) ≤ s := Nat.floor_le hs.1
        have hs_lt : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
        have hk1_pow : ((k : ℝ) + 1) ^ (2 / p) ≤ (2 : ℝ) ^ β * T ^ β :=
          ((Real.rpow_le_rpow (by positivity) (by linarith [hs.2, hT1]) h2p0).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_β)).trans_eq
            (Real.mul_rpow zero_le_two hT)
        rcases le_or_gt t ((k : ℝ) + 1) with htk | htk
        · calc |X t - X s| ≤ A * ((k : ℝ) + 1) ^ (2 / p) * |t - s| ^ e :=
                (hbc k).2 s ⟨hk_le, hs_lt.le⟩ t ⟨hk_le.trans hst, htk⟩
            _ ≤ A * ((2 : ℝ) ^ β * T ^ β) * |t - s| ^ α :=
                mul_le_mul (mul_le_mul_of_nonneg_left hk1_pow hA) (hrpow_e hts_pos.le hts1)
                  (by positivity) (by positivity)
            _ ≤ (4 * (3 : ℝ) ^ β * A) * T ^ β * |t - s| ^ α := by
                rw [show A * ((2 : ℝ) ^ β * T ^ β) = (2 : ℝ) ^ β * A * T ^ β by ring]
                gcongr; linarith
        · let m : ℝ := (k : ℝ) + 1
          have ht_le_k2 : t ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_one, abs_of_nonneg (sub_nonneg.mpr hst)] at *; linarith
          have hk2_pow : (((k + 1 : ℕ) : ℝ) + 1) ^ (2 / p) ≤ (3 : ℝ) ^ β * T ^ β :=
            ((Real.rpow_le_rpow (by positivity) (by push_cast; linarith [hs.2, hT1]) h2p0).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_β)).trans_eq
              (Real.mul_rpow (by norm_num) hT)
          have hinc1 := (hbc k).2 s ⟨hk_le, hs_lt.le⟩ m ⟨hk_le.trans hs_lt.le, le_rfl⟩
          have hinc2 := (hbc (k + 1)).2 m ⟨by push_cast; linarith, by push_cast; linarith⟩
            t ⟨by push_cast; exact htk.le, ht_le_k2⟩
          have hm_bd {x y : ℝ} (hxy : x ≤ y) (hx : s ≤ x) (hy : y ≤ t) :
              |y - x| ^ e ≤ |t - s| ^ α :=
            (Real.rpow_le_rpow (abs_nonneg _) (by
              rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hst)]
              linarith) (by linarith)).trans (hrpow_e hts_pos.le hts1)
          have h12_bd := add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hk2_pow hA)
              (hm_bd htk.le (by linarith) le_rfl) (by positivity) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hk1_pow hA)
              (hm_bd hs_lt.le le_rfl (by linarith)) (by positivity) (by positivity))
          calc |X t - X s| ≤ |X t - X m| + |X m - X s| := by
                simpa only [sub_add_sub_cancel] using abs_add_le (X t - X m) (X m - X s)
            _ ≤ A * (((k + 1 : ℕ) : ℝ) + 1) ^ (2 / p) * |t - m| ^ e +
                  A * ((k : ℝ) + 1) ^ (2 / p) * |m - s| ^ e := add_le_add hinc2 hinc1
            _ ≤ ((3 : ℝ) ^ β + (2 : ℝ) ^ β) * A * T ^ β * |t - s| ^ α :=
                h12_bd.trans_eq (by ring)
            _ ≤ (4 * (3 : ℝ) ^ β * A) * T ^ β * |t - s| ^ α := by gcongr; linarith
      · have hpt {u : ℝ} (hu : u ∈ Icc 0 T) : |X u| ≤ 2 * (2 : ℝ) ^ β * A * T ^ β := by
          have hb := unit_bc_pointwise_bound hA h2p0 (by linarith : 0 ≤ e) hT1.le hu hbc
          have hr2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp_β
          have hrT := Real.rpow_le_rpow_of_exponent_le hT1.le hp_β
          exact hb.trans (by gcongr)
        have h1_le : 1 ≤ |t - s| ^ α := Real.one_le_rpow hts1.le hα.le
        exact (abs_sub _ _).trans ((add_le_add (hpt ht) (hpt hs)).trans (by
          rw [show 2 * (2 : ℝ) ^ β * A * T ^ β + 2 * (2 : ℝ) ^ β * A * T ^ β =
            4 * (2 : ℝ) ^ β * A * T ^ β * 1 by ring]; gcongr))
  intro T hT s hs t ht
  rcases le_total s t with hst | hts
  · exact hordered T hT s hs t ht hst
  · rw [abs_sub_comm (X t) (X s), abs_sub_comm t s]; exact hordered T hT t ht s hs hts

private lemma holder_fouStationary1DCont_explicit {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα : 0 < α) (hαH : α < H) :
    ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| ≤
          C ω * T ^ ((H - α) / 2) * |t - s| ^ α := by
  let β : ℝ := (H - α) / 2
  let γ : ℝ := α + β + (H - α) / 4
  let p : ℝ := max 3 (max (2 / γ + 1) (8 / (H - α)))
  have hp2 : 2 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hp0 : 0 < p := lt_trans zero_lt_two hp2
  have h2p_le : 2 / p ≤ (H - α) / 4 := by
    have hp_bd : 8 / (H - α) ≤ p := le_max_of_le_right (le_max_right _ _)
    rw [div_le_iff₀ (sub_pos.mpr hαH)] at hp_bd; rw [div_le_div_iff₀ hp0 zero_lt_four]; linarith
  obtain ⟨A, hAm, hA0, hbc⟩ := grr_unit_interval_borel_cantelli hH0 hH1 hB σ hlam
    (by dsimp [γ, β]; linarith) (by dsimp [γ, β]; linarith) hp2
    (lt_of_lt_of_le (lt_add_one (2 / γ)) ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨fun ω ↦ 4 * (3 : ℝ) ^ β * A ω, hAm.const_mul _,
    fun ω ↦ mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) (hA0 ω), ?_⟩
  filter_upwards [hbc] with ω hω T hT s hs t ht
  exact holder_split_bound_of_grr_bc (X := fun t ↦ fouStationary1DCont hB σ hlam t ω) hα
    (by dsimp [β]; linarith) hp0 (by dsimp [γ]; linarith) (by dsimp [β]; linarith) (hA0 ω) hω T
    hT s hs t ht

/-- **Proposition 3.6 for `fouStationary1DCont`**: for all `0 < H ≤ 1 / 2`
and `0 < α < H`, there exist `0 < β < 1` and a `T`-independent measurable nonnegative random
variable `C : Ω → ℝ` such that `|X̄_t - X̄_s| ≤ C T^β |t - s|^α` holds `P`-almost surely
simultaneously for all `T ≥ 0` and all `s, t ∈ [0, T]`. -/
theorem exists_holder_fouStationary1DCont {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα : 0 < α) (hαH : α < H) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| ≤
          C ω * T ^ β * |t - s| ^ α :=
  ⟨(H - α) / 2, by linarith, by linarith,
    holder_fouStationary1DCont_explicit hH0 hH1 hB σ hlam hα hαH⟩

/-- **Proposition 3.6 transferred to any continuous modification `Xbar`**
of `fouStationary1D` via `ℚ`-density. -/
theorem exists_holder_of_continuous_modification {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα : 0 < α) (hαH : α < H)
    {Xbar : ℝ → Ω → ℝ} (hcont : ∀ ω, Continuous (fun t ↦ Xbar t ω))
    (hmod : ∀ t : ℝ, Xbar t =ᵐ[P] fouStationary1D σ lam B t) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |Xbar t ω - Xbar s ω| ≤ C ω * T ^ β * |t - s| ^ α := by
  obtain ⟨β, hβ0, hβ1, C, hCm, hC0, hbd⟩ :=
    exists_holder_fouStationary1DCont hH0 hH1 hB σ hlam hα hαH
  refine ⟨β, hβ0, hβ1, C, hCm, hC0, ?_⟩
  filter_upwards [ae_eq_fouStationary1DCont_of_continuous_modification hB σ hlam hcont hmod,
    hbd] with ω heq hω T hT s hs t ht
  rw [heq t, heq s]; exact hω T hT s hs t ht

private lemma abs_exp_neg_sub_exp_neg_le_max {lam α β T s t : ℝ} (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ_le : β ≤ 1 - α)
    (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ max lam 1 * T ^ β * |t - s| ^ α := by
  rcases eq_or_ne t s with rfl | hts_ne
  · simp [Real.zero_rpow hα0.ne']
  have hts_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts_ne)
  have hT_pos : 0 < T := lt_of_le_of_ne hT fun h ↦ hts_ne (by linarith [hs.1, hs.2, ht.1, ht.2, h])
  have hlip : |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ lam * |t - s| := by
    have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
      (C := 1) (s := Iic 0) (x := -lam * s) (y := -lam * t)
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx ↦ by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] using
        Real.exp_le_one_iff.mpr hx) (convex_Iic 0)
      (mem_Iic.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hs.1))
      (mem_Iic.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht.1))
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      show -lam * t - -lam * s = -(lam * (t - s)) by ring, abs_neg, abs_mul,
      abs_of_pos hlam] at hl
  have hts_le_T : |t - s| ≤ T :=
    abs_sub_le_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
  rcases le_or_gt T 1 with hT1 | hT1
  · have h12 : |t - s| ^ (1 - α) ≤ T ^ β :=
      (Real.rpow_le_rpow hts_pos.le hts_le_T (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_ge hT_pos hT1 hβ_le)
    calc |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ lam * |t - s| := hlip
      _ = lam * (|t - s| ^ (1 - α) * |t - s| ^ α) := by
          rw [← Real.rpow_add hts_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ max lam 1 * T ^ β * |t - s| ^ α := by rw [← mul_assoc]; gcongr; exact le_max_left lam 1
  · have hTb : 1 ≤ T ^ β := Real.one_le_rpow hT1.le hβ0.le
    rcases le_or_gt |t - s| 1 with hts1 | hts1
    · have hts_pow : |t - s| ≤ |t - s| ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hts_pos hts1 hα1
      calc |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ lam * |t - s| := hlip
        _ ≤ max lam 1 * T ^ β * |t - s| ^ α := by
            rw [mul_assoc]; exact mul_le_mul (le_max_left lam 1)
              (hts_pow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hts_pos.le _) hTb))
              hts_pos.le (by positivity)
    · have hbd1 : |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤ 1 := by
        have ht1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, ht.1])
        have hs1 : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, ht.1])
        exact abs_le.mpr ⟨by linarith [(Real.exp_pos (-lam * t)).le],
          by linarith [(Real.exp_pos (-lam * s)).le]⟩
      have hts_pow : 1 ≤ |t - s| ^ α := Real.one_le_rpow hts1.le hα0.le
      exact hbd1.trans (((one_le_mul_of_one_le_of_one_le hTb hts_pow).trans
        (le_mul_of_one_le_left (by positivity) (le_max_right lam 1))).trans_eq (by ring))

private lemma holder_fouOneSided1D_explicit {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {α : ℝ} (hα : 0 < α) (hαH : α < H) :
    ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |fouOneSided1D σ lam x₀ B t ω - fouOneSided1D σ lam x₀ B s ω| ≤
          C ω * T ^ ((H - α) / 2) * |t - s| ^ α := by
  obtain ⟨C₀, hCm, hC0, hbd⟩ := holder_fouStationary1DCont_explicit hH0 hH1 hB σ hlam hα hαH
  let C : Ω → ℝ := fun ω ↦ C₀ ω + max lam 1 * |x₀ - fouStationary1DCont hB σ hlam 0 ω|
  refine ⟨C, hCm.add ((continuous_abs.measurable.comp
    (measurable_const.sub (measurable_fouStationary1DCont hB σ hlam 0))).const_mul _),
    fun ω ↦ add_nonneg (hC0 ω) (mul_nonneg (le_trans zero_le_one (le_max_right lam 1))
      (abs_nonneg _)), ?_⟩
  filter_upwards [ae_fouOneSided1D_eq_stationaryCont_add hB σ hlam x₀, hbd] with ω h1d hω T hT s hs
    t ht
  have hdiff : fouOneSided1D σ lam x₀ B t ω - fouOneSided1D σ lam x₀ B s ω =
      (fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω) +
        (Real.exp (-lam * t) - Real.exp (-lam * s)) *
          (x₀ - fouStationary1DCont hB σ hlam 0 ω) := by rw [h1d t ht.1, h1d s hs.1]; ring
  have hexp := abs_exp_neg_sub_exp_neg_le_max (β := (H - α) / 2) hlam hα (by linarith : α ≤ 1)
    (by linarith) (by linarith) hT hs ht
  calc |fouOneSided1D σ lam x₀ B t ω - fouOneSided1D σ lam x₀ B s ω|
      ≤ |fouStationary1DCont hB σ hlam t ω - fouStationary1DCont hB σ hlam s ω| +
          |Real.exp (-lam * t) - Real.exp (-lam * s)| *
            |x₀ - fouStationary1DCont hB σ hlam 0 ω| := by
        rw [hdiff, ← abs_mul]; exact abs_add_le _ _
    _ ≤ C₀ ω * T ^ ((H - α) / 2) * |t - s| ^ α + (max lam 1 * T ^ ((H - α) / 2) * |t - s| ^ α) *
          |x₀ - fouStationary1DCont hB σ hlam 0 ω| :=
        add_le_add (hω T hT s hs t ht) (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
    _ = C ω * T ^ ((H - α) / 2) * |t - s| ^ α := by dsimp only [C]; ring

/-- **Remark 3.7 (one-sided fOU)**: for all `0 < H ≤ 1 / 2`, `lam > 0`,
arbitrary initial value `x₀ : ℝ`, and `0 < α < H`, there exist `0 < β < 1` and a `T`-independent
measurable nonnegative `C : Ω → ℝ` such that `|X_t - X_s| ≤ C T^β |t - s|^α` holds `P`-almost
surely simultaneously for all `T ≥ 0` and all `s, t ∈ [0, T]`. -/
theorem exists_holder_fouOneSided1D {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P)
    (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {α : ℝ} (hα : 0 < α) (hαH : α < H) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |fouOneSided1D σ lam x₀ B t ω - fouOneSided1D σ lam x₀ B s ω| ≤
          C ω * T ^ β * |t - s| ^ α :=
  ⟨(H - α) / 2, by linarith, by linarith,
    holder_fouOneSided1D_explicit hH0 hH1 hB σ hlam x₀ hα hαH⟩

end SampleRegularityAndPickands

/-! ### 4. Matrix $\ell^1$ Norm and Proposition 3.8 (Eq. (3.14)) -/

section OuterProductHolder

/-- Entrywise $\ell^1$ matrix norm $\|A\|_{\ell^1} = \sum_{i, j} |A_{i j}|$. -/
def matL1Norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |A i j|

theorem matL1Norm_def (d : ℕ) :
    (matL1Norm : Matrix (Fin d) (Fin d) ℝ → ℝ) =
      fun A ↦ ∑ i : Fin d, ∑ j : Fin d, |A i j| := by rfl

@[simp, grind =]
theorem matL1Norm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm A = ∑ i : Fin d, ∑ j : Fin d, |A i j| := by rfl

theorem matL1Norm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matL1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem matL1Norm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : matL1Norm (-A) = matL1Norm A := by
  simp only [matL1Norm_apply, Matrix.neg_apply, abs_neg]

theorem matL1Norm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm (A + B) ≤ matL1Norm A + matL1Norm B := by
  simp only [matL1Norm_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

theorem matL1Norm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm (A - B) ≤ matL1Norm A + matL1Norm B := by
  simpa only [sub_eq_add_neg, matL1Norm_neg] using matL1Norm_add_le A (-B)

/-- Bilinear $\ell^1$-norm increment bound for matrix outer products `u ⊗ u - v ⊗ v`. -/
theorem matL1Norm_outerProd_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    matL1Norm (RoughPath.matrixOuterProd (Fin d) u u - RoughPath.matrixOuterProd (Fin d) v v) ≤
      (∑ i : Fin d, |u i - v i|) * (∑ i : Fin d, |u i| + ∑ i : Fin d, |v i|) := by
  rw [matL1Norm_apply]
  have hterm (i j : Fin d) :
      |(RoughPath.matrixOuterProd (Fin d) u u - RoughPath.matrixOuterProd (Fin d) v v) i j| ≤
        |u i - v i| * |u j| + |v i| * |u j - v j| := by
    simp only [Matrix.sub_apply, RoughPath.matrixOuterProd_apply]
    rw [show u i * u j - v i * v j = (u i - v i) * u j + v i * (u j - v j) by ring,
      ← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Running normalized coordinate maximum `R_T(ω) = max_i sup_{0 ≤ u ≤ T} |X^i_u(ω)| / T^δ`
for `T > 0`, and `0` for `T ≤ 0`. -/
noncomputable def fouSupRatio {Ω : Type*} {d : ℕ} (σ : ℝ) (lam : Fin d → ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (δ T : ℝ) (ω : Ω) : ℝ :=
  if T ≤ 0 then 0 else
    Finset.univ.fold max 0 fun i : Fin d ↦
      sSup ((fun u ↦ |fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) u ω|) '' Icc 0 T) /
        T ^ δ

theorem fouSupRatio_def {Ω : Type*} {d : ℕ} (σ : ℝ) (lam : Fin d → ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (δ T : ℝ) :
    fouSupRatio σ lam B δ T = fun ω ↦ if T ≤ 0 then 0 else
      Finset.univ.fold max 0 fun i : Fin d ↦
        sSup ((fun u ↦ |fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) u ω|) '' Icc 0 T) /
          T ^ δ := by rfl

@[simp, grind =]
theorem fouSupRatio_apply {Ω : Type*} {d : ℕ} (σ : ℝ) (lam : Fin d → ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (δ T : ℝ) (ω : Ω) :
    fouSupRatio σ lam B δ T ω = if T ≤ 0 then 0 else
      Finset.univ.fold max 0 fun i : Fin d ↦
        sSup ((fun u ↦ |fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) u ω|) '' Icc 0 T) /
          T ^ δ := by rfl

private lemma le_fold_max_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f ∧ ∀ i ∈ s, f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ⟨le_max_of_le_right ih.1, fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih.2 i his)⟩

private lemma fold_max_le_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : s.fold max 0 f ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact max_le (le_add_of_nonneg_right hs0)
      ((ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).trans (le_add_of_nonneg_left ha0))

private lemma measurable_fold_max {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.fold max 0 fun i ↦ f i ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    simp_rw [Finset.fold_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).max (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem fouSupRatio_nonneg {Ω : Type*} {d : ℕ} (σ : ℝ) (lam : Fin d → ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (δ T : ℝ) (ω : Ω) : 0 ≤ fouSupRatio σ lam B δ T ω := by
  rw [fouSupRatio_apply]; split_ifs
  exacts [le_rfl, (le_fold_max_of_mem Finset.univ _).1]

theorem measurable_fouSupRatio {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (σ : ℝ) (lam : Fin d → ℝ) (δ T : ℝ) : Measurable (fouSupRatio σ lam B δ T) := by
  rw [fouSupRatio_def]; by_cases hT : T ≤ 0
  · simp [hT, measurable_const]
  · simp only [hT, ↓reduceIte]
    exact measurable_fold_max Finset.univ _ fun i _ ↦
      (measurable_sup_abs_fouOneSided1D (hB.coord i) σ (lam i) 0 T).div_const _

private lemma tendsto_fouSupRatio_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (σ : ℝ) {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun T ↦ fouSupRatio σ lam B δ T ω) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    tendsto_rpow_neg_mul_sup_fouOneSided1D hH0 hH1 (hB.coord i) σ (hlam i) 0 hδ] with ω hω
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun T _ ↦ fouSupRatio_nonneg σ lam B δ T ω⟩) ?_
    (by simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦ hω i)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [fouSupRatio_apply, hT.not_ge, ↓reduceIte]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ sSup ((fun s ↦
      |fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) s ω|) '' Icc 0 T) / T ^ δ := fun i _ ↦ by
    have hBdd := ((isCompact_Icc (a := 0) (b := T)).image_of_continuousOn
      (continuous_fouOneSided1D (hB.coord i) σ (lam i) 0 ω).abs.continuousOn).bddAbove
    exact div_nonneg (le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩))
      (Real.rpow_nonneg hT.le _)
  refine (fold_max_le_sum Finset.univ hnonneg).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [div_eq_mul_inv, ← Real.rpow_neg hT.le, mul_comm]

private lemma outerProd_fouOneSided1D_holder_core {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) (σ : ℝ)
    {α : ℝ} (hα : 0 < α) (hαH : α < H) :
    let X : ℝ → Ω → (Fin d → ℝ) :=
      fun t ω i ↦ fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) t ω
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∃ R : ℝ → Ω → ℝ, (∀ T, Measurable (R T)) ∧ (∀ T ω, 0 ≤ R T ω) ∧
        (∀ᵐ ω ∂P, Tendsto (fun T ↦ R T ω) atTop (𝓝 0)) ∧
        ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          matL1Norm (RoughPath.matrixOuterProd (Fin d) (X t ω) (X t ω) -
            RoughPath.matrixOuterProd (Fin d) (X s ω) (X s ω)) ≤
              C ω * R T ω * T ^ β * |t - s| ^ α := by
  intro X
  let β₀ : ℝ := (H - α) / 2
  let δ : ℝ := (1 - β₀) / 2
  let β : ℝ := β₀ + δ
  have hβ₀0 : 0 < β₀ := by dsimp [β₀]; linarith
  have hδ0 : 0 < δ := by dsimp [δ, β₀]; linarith
  choose Ci hCim hCi0 hCibd using
    fun i ↦ holder_fouOneSided1D_explicit hH0 hH1 (hB.coord i) σ (hlam i) 0 hα hαH
  let C : Ω → ℝ := fun ω ↦ (2 * (d : ℝ)) * ∑ i : Fin d, Ci i ω
  refine ⟨β, add_pos hβ₀0 hδ0, by dsimp [β, δ, β₀]; linarith, C,
    (Finset.measurable_sum Finset.univ fun i _ ↦ hCim i).const_mul _,
    fun ω ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hCi0 i ω),
    fouSupRatio σ lam B δ, measurable_fouSupRatio hB σ lam δ, fouSupRatio_nonneg σ lam B δ,
    tendsto_fouSupRatio_zero hH0 hH1 hB σ hlam hδ0, ?_⟩
  filter_upwards [ae_all_iff.mpr hCibd] with ω hω T hT s hs t ht
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, Real.zero_rpow hα.ne']
  · have hcoord_pt {u : ℝ} (hu : u ∈ Icc 0 T) (i : Fin d) :
        |X u ω i| ≤ T ^ δ * fouSupRatio σ lam B δ T ω := by
      have hBdd := ((isCompact_Icc (a := 0) (b := T)).image_of_continuousOn
        (continuous_fouOneSided1D (hB.coord i) σ (lam i) 0 ω).abs.continuousOn).bddAbove
      have hfold : sSup ((fun v ↦ |X v ω i|) '' Icc 0 T) / T ^ δ ≤
          fouSupRatio σ lam B δ T ω := by
        simp only [fouSupRatio_apply, hT_pos.not_ge, ↓reduceIte]
        exact (le_fold_max_of_mem Finset.univ (fun j : Fin d ↦ sSup ((fun u ↦
          |fouOneSided1D σ (lam j) 0 (fun r ω' ↦ B r ω' j) u ω|) '' Icc 0 T) / T ^ δ)).2 i
          (Finset.mem_univ i)
      have hTd_pos : 0 < T ^ δ := Real.rpow_pos_of_pos hT_pos δ
      exact (le_csSup hBdd ⟨u, hu, rfl⟩).trans (((div_le_iff₀ hTd_pos).mp hfold).trans_eq
        (mul_comm _ _))
    have hsum_abs_le : (∑ i : Fin d, |X t ω i| + ∑ i : Fin d, |X s ω i|) ≤
        2 * (d : ℝ) * T ^ δ * fouSupRatio σ lam B δ T ω := by
      have hsum_pt {u : ℝ} (hu : u ∈ Icc 0 T) :
          ∑ i : Fin d, |X u ω i| ≤ (d : ℝ) * (T ^ δ * fouSupRatio σ lam B δ T ω) :=
        (Finset.sum_le_sum fun i _ ↦ hcoord_pt hu i).trans_eq (by simp [nsmul_eq_mul])
      linarith [hsum_pt ht, hsum_pt hs]
    have hsum_diff_le : (∑ i : Fin d, |X t ω i - X s ω i|) ≤
        (∑ i : Fin d, Ci i ω) * T ^ β₀ * |t - s| ^ α :=
      (Finset.sum_le_sum fun i _ ↦ hω i T hT_pos.le s hs t ht).trans_eq
        (by simp_rw [← Finset.sum_mul]; rfl)
    have hprod := mul_le_mul hsum_diff_le hsum_abs_le (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hCi0 i ω)
        (Real.rpow_nonneg hT_pos.le _)) (Real.rpow_nonneg (abs_nonneg _) _))
    refine (matL1Norm_outerProd_sub_le (X t ω) (X s ω)).trans (hprod.trans_eq ?_)
    dsimp only [C]; rw [show β = β₀ + δ from rfl, Real.rpow_add hT_pos]; ring

/-- **Proposition 3.8 (pointwise form)**: for `0 < H ≤ 1 / 2`,
`d`-dimensional fBM `B`, `∀ i, 0 < lam i`, `σ : ℝ`, and `0 < α < H`, the matrix outer product
$F(X_t) = X_t \otimes X_t$ satisfies $\|F(X_t) - F(X_s)\|_{\ell^1} \le C R_T T^\beta |t - s|^\alpha$
almost surely for all $T \ge 0$ and $s, t \in [0, T]$, with $0 < \beta < 1$, measurable $C \ge 0$,
and measurable $R_T \to 0$ almost surely as $T \to \infty$. -/
theorem exists_holder_outerProd_fouOneSided1D {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) (σ : ℝ)
    {α : ℝ} (hα : 0 < α) (hαH : α < H) :
    let X : ℝ → Ω → (Fin d → ℝ) :=
      fun t ω i ↦ fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) t ω
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∃ R : ℝ → Ω → ℝ, (∀ T, Measurable (R T)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun T ↦ R T ω) atTop (𝓝 0)) ∧
        ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          matL1Norm (RoughPath.matrixOuterProd (Fin d) (X t ω) (X t ω) -
            RoughPath.matrixOuterProd (Fin d) (X s ω) (X s ω)) ≤
              C ω * R T ω * T ^ β * |t - s| ^ α := by
  obtain ⟨β, hβ0, hβ1, C, hCm, hC0, R, hRm, _, hRlim, hbd⟩ :=
    outerProd_fouOneSided1D_holder_core hH0 hH1 hB lam hlam σ hα hαH
  exact ⟨β, hβ0, hβ1, C, hCm, hC0, R, hRm, hRlim, hbd⟩

/-- **Proposition 3.8 (Eq. (3.14))**: supremum Hölder bound
$\sup_{s \ne t \in [0, T]} \|F(X_t) - F(X_s)\|_{\ell^1} / |t - s|^\alpha \le C R_T T^\beta$
almost surely for all $T \ge 0$. -/
theorem exists_sSup_holder_outerProd_fouOneSided1D {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) (σ : ℝ)
    {α : ℝ} (hα : 0 < α) (hαH : α < H) :
    let X : ℝ → Ω → (Fin d → ℝ) :=
      fun t ω i ↦ fouOneSided1D σ (lam i) 0 (fun r ω' ↦ B r ω' i) t ω
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
      ∃ R : ℝ → Ω → ℝ, (∀ T, Measurable (R T)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun T ↦ R T ω) atTop (𝓝 0)) ∧
        ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
          sSup {r : ℝ | ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T, s ≠ t ∧
            r = matL1Norm (RoughPath.matrixOuterProd (Fin d) (X t ω) (X t ω) -
              RoughPath.matrixOuterProd (Fin d) (X s ω) (X s ω)) / |t - s| ^ α} ≤
            C ω * R T ω * T ^ β := by
  intro X
  obtain ⟨β, hβ0, hβ1, C, hCm, hC0, R, hRm, hRnn, hRlim, hbd⟩ :=
    outerProd_fouOneSided1D_holder_core hH0 hH1 hB lam hlam σ hα hαH
  refine ⟨β, hβ0, hβ1, C, hCm, hC0, R, hRm, hRlim, ?_⟩
  filter_upwards [hbd] with ω hω T hT
  refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (hC0 ω) (hRnn T ω)) (Real.rpow_nonneg hT _))
  rintro r ⟨s, hs, t, ht, hne, rfl⟩
  have hts_pos : 0 < |t - s| ^ α :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) α
  exact (div_le_iff₀ hts_pos).mpr (hω T hT s hs t ht)

end OuterProductHolder

end Papers.arxiv_1803_11039
