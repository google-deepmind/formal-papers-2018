module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Klobusicky, "Renewal-scaled solutions
   of the Kolmogorov forward equation for residual times", arXiv:1807.01819,
   https://arxiv.org/abs/1807.01819. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1807_01819.StrongSolutions
public import Papers.arxiv_1807_01819.MeasureBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spatial/Temporal Laplace Transform Derivation and Renewal Rescaling (`arXiv:1807.01819v3`)

This module formalizes the Laplace transform derivation `(2.6)`–`(2.10)` (`solutions.tex:82-116`)
and Section 3 (`solutions.tex:123-157`) of Joe Klobusicky (published as Joseph Klobusicky in
`v3`), *"Renewal-scaled solutions of the Kolmogorov forward equation for residual times"*
(`arXiv:1807.01819v3`): rescaling strong solutions by expected renewals `t = A(τ)` to obtain the
renewal-scaled Laplace formula `(3.6)`.
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Section 2.2: Spatial and Temporal Laplace Transform Derivation `(2.6)`–`(2.10)` -/

private theorem integral_Icc_add_integral_Ici {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ici a) volume) :
    (∫ x in Icc a b, f x) + (∫ x in Ici b, f x) = ∫ x in Ici a, f x := by
  have hDisj : Disjoint (Ico a b) (Ici b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_ge hx2
  rw [integral_Icc_eq_integral_Ico, ← setIntegral_union hDisj measurableSet_Ici
    (hf.mono_set Ico_subset_Ici_self) (hf.mono_set (Ici_subset_Ici.mpr hab)),
    Ico_union_Ici_eq_Ici hab]

/-- **Laplace transform integral formula `(2.8)`** (`solutions.tex:91`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, `τ ≥ 0`, and `q > 0`,
`ū(q, τ) = e^{qτ} ū₀(q) + (p̄(q) - 1) ∫₀^τ e^{q(τ - s)} α(s) ds`. -/
theorem laplaceTransform_strongSolution_eq {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {τ q : ℝ} (hτ : 0 ≤ τ) (hq : 0 < q) :
    laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x τ)) q =
      Real.exp (q * τ) * laplaceTransform (densityMeasure u₀) q +
        (laplaceTransform (densityMeasure p) q - 1) *
          ∫ s in (0 : ℝ)..τ, Real.exp (q * (τ - s)) * renewalDensity p u₀ s := by
  have ⟨hp_cont, hp_int, hp_nn, _⟩ := mem_ContinuousDensitySpace_iff.mp hp
  have ⟨hu₀_cd, hu₀_int, hu₀_pos, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  have hu_mem := strongSolution_mem_classicalDensitySpace hp hu₀ hτ
  let α := renewalDensity p u₀
  have hα_cont : ContinuousOn α (Ici 0) := continuousOn_renewalDensity hp hu₀_cd.continuousOn
  have hα_nn : ∀ s, 0 ≤ α s := renewalDensity_nonneg (fun y hy ↦ (hu₀_pos y hy).le)
  let pExt : ℝ → ℝ := fun y ↦ p (max y 0)
  have hpExt_cont : Continuous pExt :=
    hp_cont.comp_continuous (continuous_id.max continuous_const) (fun y ↦ le_max_right y 0)
  have hexp_bound : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ici 0) volume →
      IntegrableOn (fun x ↦ Real.exp (-q * x) * g x) (Ici 0) volume := by
    intro g hg
    refine hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hu₀_exp_int : IntegrableOn (fun y ↦ Real.exp (-q * y) * u₀ y) (Ici 0) volume :=
    hexp_bound hu₀_int
  have hp_exp_int : IntegrableOn (fun y ↦ Real.exp (-q * y) * p y) (Ici 0) volume :=
    hexp_bound hp_int
  rw [laplaceTransform_densityMeasure (ClassicalDensitySpace.continuousDensitySpace hu_mem) q,
    laplaceTransform_densityMeasure (ClassicalDensitySpace.continuousDensitySpace hu₀) q,
    laplaceTransform_densityMeasure hp q]
  -- Split ∫_{Ici 0} e^{-qx} u(x, τ) dx into two integrable nonnegative pieces
  have hterm1 : ∫ x in Ici (0 : ℝ), Real.exp (-q * x) * u₀ (x + τ) =
      Real.exp (q * τ) * ((∫ y in Ici (0 : ℝ), Real.exp (-q * y) * u₀ y) -
        ∫ y in (0 : ℝ)..τ, Real.exp (-q * y) * u₀ y) := by
    have hshift : ∫ x in Ici (0 : ℝ), Real.exp (-q * x) * u₀ (x + τ) =
        ∫ y in Ici τ, Real.exp (q * τ) * (Real.exp (-q * y) * u₀ y) := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
        ← integral_add_right_eq_self
          (fun y : ℝ ↦ (Ici τ).indicator
            (fun y ↦ Real.exp (q * τ) * (Real.exp (-q * y) * u₀ y)) y) τ]
      congr 1; ext x
      by_cases hx : 0 ≤ x
      · have hτx : τ ≤ x + τ := by linarith
        simp only [mem_Ici, hx, hτx, indicator_of_mem]
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      · simp [hx, show ¬ τ ≤ x + τ by linarith]
    rw [hshift, integral_const_mul]
    congr 1
    have hsplit := integral_Icc_add_integral_Ici hτ hu₀_exp_int
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ] at hsplit
    linarith
  have h1_int : IntegrableOn (fun x ↦ Real.exp (-q * x) * u₀ (x + τ)) (Ici 0) volume := by
    have hcont1 : ContinuousOn (fun x ↦ Real.exp (-q * x) * u₀ (x + τ)) (Ici 0) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (hu₀_cd.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          fun x hx ↦ add_nonneg hx hτ)
    refine ⟨hcont1.aestronglyMeasurable measurableSet_Ici, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (hu₀_pos _ (add_nonneg hx hτ)).le)]
    have hshift : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q * x) * u₀ (x + τ)) =
        ∫⁻ y in Ici τ, ENNReal.ofReal (Real.exp (q * τ) * (Real.exp (-q * y) * u₀ y)) := by
      rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
        ← lintegral_add_right_eq_self (μ := volume)
          (fun y : ℝ ↦ (Ici τ).indicator
            (fun y ↦ ENNReal.ofReal (Real.exp (q * τ) * (Real.exp (-q * y) * u₀ y))) y) τ]
      congr 1; ext x
      by_cases hx : 0 ≤ x
      · have hτx : τ ≤ x + τ := by linarith
        simp only [mem_Ici, hx, hτx, indicator_of_mem]
        congr 1; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      · simp [hx, show ¬ τ ≤ x + τ by linarith]
    rw [hshift]
    have hi : IntegrableOn (fun y ↦ Real.exp (q * τ) * (Real.exp (-q * y) * u₀ y))
        (Ici τ) volume := (hu₀_exp_int.mono_set (Ici_subset_Ici.mpr hτ)).const_mul _
    rw [← hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ici fun y hy ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
        (hu₀_pos y (hτ.trans hy)).le))]
    exact hi.hasFiniteIntegral
  have hterm2_int : IntegrableOn (fun x ↦ Real.exp (-q * x) *
      ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s) (Ici 0) volume := by
    have h1 : IntegrableOn (fun x ↦ Real.exp (-q * x) * strongSolution p u₀ x τ) (Ici 0) volume :=
      hexp_bound (mem_ClassicalDensitySpace_iff.mp hu_mem).2.1
    refine (h1.sub h1_int).congr_fun (fun x _ ↦ ?_) measurableSet_Ici
    simp only [Pi.sub_apply, strongSolution_def]; ring
  have hterm2 : (∫ x in Ici (0 : ℝ), Real.exp (-q * x) * ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s) =
      (∫ y in Ici (0 : ℝ), Real.exp (-q * y) * p y) *
        (∫ s in (0 : ℝ)..τ, Real.exp (q * (τ - s)) * α s) -
      (∫ s in (0 : ℝ)..τ, Real.exp (q * (τ - s)) * α s *
        ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y) := by
    have hnn_lhs : 0 ≤ ∫ x in Ici (0 : ℝ), Real.exp (-q * x) *
        ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s :=
      setIntegral_nonneg measurableSet_Ici fun x hx ↦ by
        have hx0 : 0 ≤ x := hx
        exact mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hτ fun s hs ↦
          mul_nonneg (hp_nn _ (by linarith [hx0, hs.2])) (hα_nn s))
    have hlint : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q * x) *
          ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s) =
        ∫⁻ s in Icc (0 : ℝ) τ, ENNReal.ofReal (Real.exp (q * (τ - s)) * α s *
          ((∫ y in Ici (0 : ℝ), Real.exp (-q * y) * p y) -
            ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y)) := by
      have h1 : ∀ x ∈ Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-q * x) * ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s) =
            ∫⁻ s in Icc (0 : ℝ) τ, ENNReal.ofReal (Real.exp (-q * x) * p (x + τ - s) * α s) := by
        intro x hx
        have hx0 : 0 ≤ x := hx
        have hint_s : IntegrableOn (fun s ↦ Real.exp (-q * x) * (p (x + τ - s) * α s))
            (Icc 0 τ) volume :=
          (continuousOn_const.mul ((hp_cont.comp (continuous_const.sub continuous_id).continuousOn
            fun s hs ↦ by change 0 ≤ x + τ - s; linarith [hx0, hs.2]).mul
            (hα_cont.mono fun s (hs : s ∈ Icc 0 τ) ↦ hs.1))).integrableOn_Icc
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hτ,
          ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hint_s
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
              mul_nonneg (Real.exp_pos _).le
                (mul_nonneg (hp_nn _ (by linarith [hx0, hs.2])) (hα_nn s)))]
        refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ by ring_nf
      rw [setLIntegral_congr_fun measurableSet_Ici h1]
      have hrew_ext : (∫⁻ x in Ici (0 : ℝ), ∫⁻ s in Icc (0 : ℝ) τ,
            ENNReal.ofReal (Real.exp (-q * x) * p (x + τ - s) * α s)) =
          ∫⁻ x in Ici (0 : ℝ), ∫⁻ s in Icc (0 : ℝ) τ,
            ENNReal.ofReal (Real.exp (-q * x) * pExt (x + τ - s) * α s) :=
        setLIntegral_congr_fun measurableSet_Ici fun x hx ↦
          setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
            have hx0 : 0 ≤ x := hx
            simp [pExt, max_eq_left (by linarith [hx0, hs.2] : 0 ≤ x + τ - s)]
      rw [hrew_ext, lintegral_lintegral_swap]
      · refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        have hshift : (∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q * x) *
              pExt (x + τ - s) * α s)) =
            ∫⁻ y in Ici (τ - s), ENNReal.ofReal (Real.exp (q * (τ - s)) * α s *
              (Real.exp (-q * y) * p y)) := by
          rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
            ← lintegral_add_right_eq_self (μ := volume)
              (fun y : ℝ ↦ (Ici (τ - s)).indicator
                (fun y ↦ ENNReal.ofReal (Real.exp (q * (τ - s)) * α s *
                  (Real.exp (-q * y) * p y))) y) (τ - s)]
          congr 1; ext x
          by_cases hx : 0 ≤ x
          · have hτs : τ - s ≤ x + (τ - s) := by linarith
            simp only [mem_Ici, hx, hτs, indicator_of_mem]
            have harg : x + (τ - s) = x + τ - s := by ring
            have hnn : 0 ≤ x + τ - s := by linarith [hs.2]
            rw [harg, show pExt (x + τ - s) = p (x + τ - s) from by simp [pExt, max_eq_left hnn]]
            congr 1
            have hexp : Real.exp (q * (τ - s)) * Real.exp (-q * (x + τ - s)) =
                Real.exp (-q * x) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-q * x) * p (x + τ - s) * α s
                = Real.exp (q * (τ - s)) * Real.exp (-q * (x + τ - s)) *
                    p (x + τ - s) * α s := by rw [hexp]
              _ = Real.exp (q * (τ - s)) * α s *
                    (Real.exp (-q * (x + τ - s)) * p (x + τ - s)) := by ring
          · simp [hx, show ¬ τ - s ≤ x + (τ - s) by linarith]
        rw [hshift, ← ofReal_integral_eq_lintegral_ofReal
          ((hp_exp_int.mono_set (Ici_subset_Ici.mpr (sub_nonneg.mpr hs.2))).const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ici fun y hy ↦
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (hα_nn s))
              (mul_nonneg (Real.exp_pos _).le (hp_nn y ((sub_nonneg.mpr hs.2).trans hy)))),
          integral_const_mul]
        congr 2
        have hsplit := integral_Icc_add_integral_Ici (sub_nonneg.mpr hs.2) hp_exp_int
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)] at hsplit
        linarith
      · have hα_meas : Measurable α := by
          have heq : α = fun s ↦ if 0 ≤ s then
              renewalConv (fun r : ℝ≥0 ↦ u₀ r) (densityMeasure p).renewalMeasure s.toNNReal
            else 0 := funext fun s ↦ renewalDensity_def p u₀ s
          rw [heq]
          exact Measurable.ite measurableSet_Ici
            ((continuous_renewalConv_renewalMeasure hp
              (continuous_coe_comp hu₀_cd.continuousOn)).measurable.comp measurable_real_toNNReal)
            measurable_const
        exact (ENNReal.measurable_ofReal.comp
          (((Real.continuous_exp.measurable.comp (measurable_fst.const_mul (-q))).mul
            (hpExt_cont.measurable.comp ((measurable_fst.add_const τ).sub measurable_snd))).mul
            (hα_meas.comp measurable_snd))).aemeasurable
    have hcont_sub : ContinuousOn (fun s ↦ Real.exp (q * (τ - s)) * α s *
        ((∫ y in Ici (0 : ℝ), Real.exp (-q * y) * p y) -
          ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y)) (Icc 0 τ) := by
      refine ((Continuous.continuousOn (by fun_prop)).mul
        (hα_cont.mono fun s (hs : s ∈ Icc 0 τ) ↦ hs.1)).mul (continuousOn_const.sub ?_)
      have hcont_pe :
          Continuous (fun s : ℝ ↦ ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * pExt y) :=
        (continuous_param_intervalIntegral (F := fun _ y ↦ Real.exp (-q * y) * pExt y)
          (((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-q * y)).mul hpExt_cont).comp
            continuous_snd)).comp (continuous_const.sub continuous_id)
      refine hcont_pe.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (sub_nonneg.mpr hs.2)] at hy
      simp [pExt, max_eq_left hy.1]
    have hnn_rhs : ∀ s ∈ Icc (0 : ℝ) τ, 0 ≤ Real.exp (q * (τ - s)) * α s *
        ((∫ y in Ici (0 : ℝ), Real.exp (-q * y) * p y) -
          ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y) := by
      intro s hs
      have hsplit := integral_Icc_add_integral_Ici (sub_nonneg.mpr hs.2) hp_exp_int
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)] at hsplit
      have htail_nn : 0 ≤ ∫ y in Ici (τ - s), Real.exp (-q * y) * p y :=
        setIntegral_nonneg measurableSet_Ici fun y hy ↦
          mul_nonneg (Real.exp_pos _).le (hp_nn y ((sub_nonneg.mpr hs.2).trans hy))
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hα_nn s)) (by linarith)
    have hof := ofReal_integral_eq_lintegral_ofReal hterm2_int
      (ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ by
        have hx0 : 0 ≤ x := hx
        exact mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hτ fun s hs ↦
          mul_nonneg (hp_nn _ (by linarith [hx0, hs.2])) (hα_nn s)))
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hcont_sub.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc hnn_rhs)] at hof
    have heq_int := (ENNReal.ofReal_eq_ofReal_iff hnn_lhs
      (setIntegral_nonneg measurableSet_Icc hnn_rhs)).mp hof
    rw [heq_int, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]
    have hrew_sub : (fun s ↦ Real.exp (q * (τ - s)) * α s *
        ((∫ y in Ici (0 : ℝ), Real.exp (-q * y) * p y) -
          ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y)) =
        fun s ↦ (∫ y in Ici (0 : ℝ), Real.exp (-q * y) * p y) * (Real.exp (q * (τ - s)) * α s) -
          Real.exp (q * (τ - s)) * α s * ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y := by
      ext s; ring
    have hint1 : IntervalIntegrable (fun s ↦ (∫ y in Ici (0 : ℝ), Real.exp (-q * y) * p y) *
        (Real.exp (q * (τ - s)) * α s)) volume 0 τ :=
      (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
        (hα_cont.mono fun s hs ↦ by rw [uIcc_of_le hτ] at hs; exact hs.1))).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ Real.exp (q * (τ - s)) * α s *
        ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y) volume 0 τ := by
      have hcont2 : ContinuousOn (fun s ↦ Real.exp (q * (τ - s)) * α s *
          ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y) (Icc 0 τ) := by
        refine ((Continuous.continuousOn (by fun_prop)).mul
          (hα_cont.mono fun s (hs : s ∈ Icc 0 τ) ↦ hs.1)).mul ?_
        have hcont_pe :
            Continuous (fun s : ℝ ↦ ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * pExt y) :=
          (continuous_param_intervalIntegral (F := fun _ y ↦ Real.exp (-q * y) * pExt y)
            (((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-q * y)).mul hpExt_cont).comp
              continuous_snd)).comp (continuous_const.sub continuous_id)
        refine hcont_pe.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le (sub_nonneg.mpr hs.2)] at hy
        simp [pExt, max_eq_left hy.1]
      exact (uIcc_of_le hτ ▸ hcont2).intervalIntegrable
    rw [hrew_sub, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  have htri_q : (∫ s in (0 : ℝ)..τ, Real.exp (q * (τ - s)) * α s *
        ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y) =
      (∫ r in (0 : ℝ)..τ, Real.exp (q * (τ - r)) * α r) -
        Real.exp (q * τ) * ∫ r in (0 : ℝ)..τ, Real.exp (-q * r) * u₀ r := by
    have h1 : (∫ s in (0 : ℝ)..τ, Real.exp (q * (τ - s)) * α s *
          ∫ y in (0 : ℝ)..(τ - s), Real.exp (-q * y) * p y) =
        ∫ s in (0 : ℝ)..τ, ∫ r in s..τ, Real.exp (q * (τ - r)) * p (r - s) * α s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ] at hs
      rw [← intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun y ↦ Real.exp (q * (τ - s)) * α s * (Real.exp (-q * y) * p y)) s (a := s) (b := τ)
      rw [sub_self] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hexp : Real.exp (q * (τ - s)) * Real.exp (-q * (r - s)) = Real.exp (q * (τ - r)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (q * (τ - s)) * α s * (Real.exp (-q * (r - s)) * p (r - s))
          = (Real.exp (q * (τ - s)) * Real.exp (-q * (r - s))) * p (r - s) * α s := by ring
        _ = Real.exp (q * (τ - r)) * p (r - s) * α s := by rw [hexp]
    have hF_cont : ContinuousOn (Function.uncurry fun r s ↦
        Real.exp (q * (τ - r)) * pExt (r - s) * α s) (Icc 0 τ ×ˢ Icc 0 τ) :=
      (((Continuous.continuousOn (by fun_prop)).mul
        (hpExt_cont.comp (continuous_fst.sub continuous_snd)).continuousOn).mul
        (hα_cont.comp continuous_snd.continuousOn fun p h ↦ h.2.1))
    have h2 : (∫ s in (0 : ℝ)..τ, ∫ r in s..τ, Real.exp (q * (τ - r)) * p (r - s) * α s) =
        ∫ r in (0 : ℝ)..τ, Real.exp (q * (τ - r)) * (α r - u₀ r) := by
      have hc1 : (∫ s in (0 : ℝ)..τ, ∫ r in s..τ, Real.exp (q * (τ - r)) * p (r - s) * α s) =
          ∫ s in (0 : ℝ)..τ, ∫ r in s..τ, Real.exp (q * (τ - r)) * pExt (r - s) * α s :=
        intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hτ] at hs; rw [uIcc_of_le hs.2] at hr
          simp [pExt, max_eq_left (sub_nonneg.mpr hr.1)]
      rw [hc1, ← triangle_integral_swap hτ hF_cont]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hτ] at hr
      have hc2 : (∫ s in (0 : ℝ)..r, Real.exp (q * (τ - r)) * pExt (r - s) * α s) =
          Real.exp (q * (τ - r)) * ∫ s in (0 : ℝ)..r, p (r - s) * α s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs
        simp [pExt, max_eq_left (sub_nonneg.mpr hs.2), mul_assoc]
      rw [hc2]
      have hren := renewalDensity_eq_add_integral hp hu₀_cd.continuousOn hr.1
      congr 1; linarith
    rw [h1, h2]
    have hrew : (fun r ↦ Real.exp (q * (τ - r)) * (α r - u₀ r)) =
        fun r ↦ Real.exp (q * (τ - r)) * α r -
          Real.exp (q * τ) * (Real.exp (-q * r) * u₀ r) := by
      ext r
      have hexp : Real.exp (q * τ) * Real.exp (-q * r) = Real.exp (q * (τ - r)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (q * (τ - r)) * (α r - u₀ r)
          = Real.exp (q * (τ - r)) * α r - Real.exp (q * (τ - r)) * u₀ r := by ring
        _ = Real.exp (q * (τ - r)) * α r -
              Real.exp (q * τ) * (Real.exp (-q * r) * u₀ r) := by rw [← hexp]; ring
    have hint_a : IntervalIntegrable (fun r ↦ Real.exp (q * (τ - r)) * α r) volume 0 τ :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (hα_cont.mono fun r hr ↦ by rw [uIcc_of_le hτ] at hr; exact hr.1)).intervalIntegrable
    have hint_b :
        IntervalIntegrable (fun r ↦ Real.exp (q * τ) * (Real.exp (-q * r) * u₀ r)) volume 0 τ :=
      (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
        (hu₀_cd.continuousOn.mono fun r hr ↦ by
          rw [uIcc_of_le hτ] at hr; exact hr.1))).intervalIntegrable
    rw [hrew, intervalIntegral.integral_sub hint_a hint_b, intervalIntegral.integral_const_mul]
  have hsum_split : (∫ x in Ici (0 : ℝ), Real.exp (-q * x) * strongSolution p u₀ x τ) =
      (∫ x in Ici (0 : ℝ), Real.exp (-q * x) * u₀ (x + τ)) +
        ∫ x in Ici (0 : ℝ), Real.exp (-q * x) * ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s := by
    rw [← integral_add h1_int hterm2_int]
    refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
    simp only [strongSolution_def]; ring
  rw [hsum_split, hterm1, hterm2, htri_q]
  ring

/-- **Laplace transform ODE `(2.7)`** (`solutions.tex:87`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, `q > 0`, and `τ ≥ 0`,
`d/dτ ū(q, τ) = q ū(q, τ) + (p̄(q) - 1) u(0, τ)`. -/
theorem hasDerivWithinAt_laplaceTransform_strongSolution {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {q τ : ℝ} (hq : 0 < q) (hτ : 0 ≤ τ) :
    HasDerivWithinAt
      (fun s ↦ laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x s)) q)
      (q * laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x τ)) q +
        (laplaceTransform (densityMeasure p) q - 1) * strongSolution p u₀ 0 τ)
      (Ici 0) τ := by
  have ⟨hu₀_cd, _, _, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  let α := renewalDensity p u₀
  have hα_cont : ContinuousOn α (Ici 0) := continuousOn_renewalDensity hp hu₀_cd.continuousOn
  let g : ℝ → ℝ := fun r ↦ Real.exp (-q * r) * α (max r 0)
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-q * r)).mul
      (hα_cont.comp_continuous (continuous_id.max continuous_const) (fun r ↦ le_max_right r 0))
  let F : ℝ → ℝ := fun s ↦ laplaceTransform (densityMeasure u₀) q +
    (laplaceTransform (densityMeasure p) q - 1) * ∫ r in (0 : ℝ)..s, g r
  have hF_d : HasDerivAt F ((laplaceTransform (densityMeasure p) q - 1) * g τ) τ := by
    have hi := (hg_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
    exact (hi.const_mul (laplaceTransform (densityMeasure p) q - 1)).const_add
      (laplaceTransform (densityMeasure u₀) q)
  have hprod_d : HasDerivAt (fun s ↦ Real.exp (q * s) * F s)
      (q * (Real.exp (q * τ) * F τ) +
        (laplaceTransform (densityMeasure p) q - 1) * α τ) τ := by
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (q * s)) (q * Real.exp (q * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul q).exp
    have hmul := hexp_d.mul hF_d
    have hval : q * Real.exp (q * τ) * F τ +
        Real.exp (q * τ) * ((laplaceTransform (densityMeasure p) q - 1) * g τ) =
        q * (Real.exp (q * τ) * F τ) + (laplaceTransform (densityMeasure p) q - 1) * α τ := by
      have hexp_cancel : Real.exp (q * τ) * Real.exp (-q * τ) = 1 := by
        rw [← Real.exp_add]; simp
      dsimp only [g]
      rw [max_eq_left hτ]
      calc q * Real.exp (q * τ) * F τ +
            Real.exp (q * τ) * ((laplaceTransform (densityMeasure p) q - 1) *
              (Real.exp (-q * τ) * α τ))
          = q * (Real.exp (q * τ) * F τ) +
            (laplaceTransform (densityMeasure p) q - 1) *
              ((Real.exp (q * τ) * Real.exp (-q * τ)) * α τ) := by ring
        _ = q * (Real.exp (q * τ) * F τ) +
            (laplaceTransform (densityMeasure p) q - 1) * α τ := by rw [hexp_cancel, one_mul]
    rw [hval] at hmul
    exact hmul
  have heq_on : ∀ s ∈ Ici (0 : ℝ),
      laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x s)) q =
        Real.exp (q * s) * F s := by
    intro s hs
    rw [laplaceTransform_strongSolution_eq hp hu₀ hs hq]
    dsimp only [F]
    have hint_eq : (∫ r in (0 : ℝ)..s, Real.exp (q * (s - r)) * α r) =
        Real.exp (q * s) * ∫ r in (0 : ℝ)..s, g r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs] at hr
      dsimp only [g]
      rw [max_eq_left hr.1, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hint_eq]; ring
  have hu0_eq : strongSolution p u₀ 0 τ = α τ := by
    rw [strongSolution_def, zero_add]
    exact (renewalDensity_eq_add_integral hp hu₀_cd.continuousOn hτ).symm
  rw [hu0_eq, heq_on τ hτ]
  exact hprod_d.hasDerivWithinAt.congr heq_on (heq_on τ hτ)

/-- **Exponential decay of scaled spatial Laplace transform** (`solutions.tex:96`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `q > 0`,
`ū(q, τ) e^{-qτ} → 0` as `τ → ∞`. -/
theorem tendsto_laplaceTransform_strongSolution_mul_exp_neg {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun τ ↦ laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x τ)) q *
        Real.exp (-q * τ)) atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun τ ↦ Real.exp (-q * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hq) tendsto_id)
  refine squeeze_zero' ?_ ?_ hexp_lim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ _
    exact mul_nonneg (laplaceTransform_nonneg _ _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have hle1 : laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x τ)) q ≤ 1 :=
      (laplaceTransform_densityMeasure_lt_one
        (ClassicalDensitySpace.continuousDensitySpace
          (strongSolution_mem_classicalDensitySpace hp hu₀ hτ)) hq).le
    simpa using mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (-q * τ)).le

/-- **Temporal Laplace transform of the renewal density `(2.9)`** (`solutions.tex:100`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `q > 0`,
`s ↦ e^{-qs} α(s)` is integrable on `[0, ∞)` and
`∫_{ℝ⁺} e^{-qs} α(s) ds = (1 - p̄(q))⁻¹ ū₀(q)`. -/
theorem laplaceTransform_renewalDensity_eq {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun s ↦ Real.exp (-q * s) * renewalDensity p u₀ s) (Ici 0) volume ∧
      (1 - laplaceTransform (densityMeasure p) q)⁻¹ * laplaceTransform (densityMeasure u₀) q =
        ∫ s in Ici (0 : ℝ), Real.exp (-q * s) * renewalDensity p u₀ s := by
  have ⟨hu₀_cd, _, hu₀_pos, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  let α := renewalDensity p u₀
  have hα_cont : ContinuousOn α (Ici 0) := continuousOn_renewalDensity hp hu₀_cd.continuousOn
  have hα_nn : ∀ s, 0 ≤ α s := renewalDensity_nonneg (fun y hy ↦ (hu₀_pos y hy).le)
  have h1mp_pos : 0 < 1 - laplaceTransform (densityMeasure p) q :=
    sub_pos.mpr (laplaceTransform_densityMeasure_lt_one hp hq)
  have hint_eq : ∀ τ ≥ 0, (∫ s in (0 : ℝ)..τ, Real.exp (-q * s) * α s) =
      (1 - laplaceTransform (densityMeasure p) q)⁻¹ *
        (laplaceTransform (densityMeasure u₀) q -
          laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x τ)) q *
            Real.exp (-q * τ)) := by
    intro τ hτ
    have h27 := laplaceTransform_strongSolution_eq hp hu₀ hτ hq
    have hmul := congrArg (· * Real.exp (-q * τ)) h27
    have hexp1 : Real.exp (q * τ) * Real.exp (-q * τ) = 1 := by rw [← Real.exp_add]; simp
    have hconv : (∫ s in (0 : ℝ)..τ, Real.exp (q * (τ - s)) * α s) * Real.exp (-q * τ) =
        ∫ s in (0 : ℝ)..τ, Real.exp (-q * s) * α s := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hexp2 : Real.exp (q * (τ - s)) * Real.exp (-q * τ) = Real.exp (-q * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (q * (τ - s)) * α s * Real.exp (-q * τ)
          = (Real.exp (q * (τ - s)) * Real.exp (-q * τ)) * α s := by ring
        _ = Real.exp (-q * s) * α s := by rw [hexp2]
    have hlin : laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x τ)) q *
          Real.exp (-q * τ) =
        laplaceTransform (densityMeasure u₀) q -
          (1 - laplaceTransform (densityMeasure p) q) *
            ∫ s in (0 : ℝ)..τ, Real.exp (-q * s) * α s := by
      calc laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x τ)) q *
              Real.exp (-q * τ)
          = (Real.exp (q * τ) * Real.exp (-q * τ)) * laplaceTransform (densityMeasure u₀) q +
              (laplaceTransform (densityMeasure p) q - 1) *
                ((∫ s in (0 : ℝ)..τ, Real.exp (q * (τ - s)) * α s) * Real.exp (-q * τ)) := by
              rw [hmul]; ring
        _ = laplaceTransform (densityMeasure u₀) q -
              (1 - laplaceTransform (densityMeasure p) q) *
                ∫ s in (0 : ℝ)..τ, Real.exp (-q * s) * α s := by
              rw [hexp1, one_mul, hconv]; ring
    have hne : 1 - laplaceTransform (densityMeasure p) q ≠ 0 := h1mp_pos.ne'
    have hlin' : (1 - laplaceTransform (densityMeasure p) q) *
          (∫ s in (0 : ℝ)..τ, Real.exp (-q * s) * α s) =
        laplaceTransform (densityMeasure u₀) q -
          laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x τ)) q *
            Real.exp (-q * τ) := by linarith
    rw [← hlin', inv_mul_cancel_left₀ hne]
  have hlim : Tendsto (fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (-q * s) * α s) atTop
      (𝓝 ((1 - laplaceTransform (densityMeasure p) q)⁻¹ *
        laplaceTransform (densityMeasure u₀) q)) := by
    have hdecay := tendsto_laplaceTransform_strongSolution_mul_exp_neg hp hu₀ hq
    have h1 := ((tendsto_const_nhds
      (x := laplaceTransform (densityMeasure u₀) q)).sub hdecay).const_mul
      (1 - laplaceTransform (densityMeasure p) q)⁻¹
    simp only [sub_zero] at h1
    exact h1.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ; exact (hint_eq τ hτ).symm)
  have hint_Ioi : IntegrableOn (fun s ↦ Real.exp (-q * s) * α s) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (I := (1 - laplaceTransform (densityMeasure p) q)⁻¹ * laplaceTransform (densityMeasure u₀) q)
      (0 : ℝ) (b := fun n : ℕ ↦ (n : ℝ)) ?_ tendsto_natCast_atTop_atTop ?_
    · intro n
      have hcont_n : ContinuousOn (fun s ↦ Real.exp (-q * s) * α s) (Icc 0 (n : ℝ)) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (hα_cont.mono fun s (hs : s ∈ Icc 0 (n : ℝ)) ↦ hs.1)
      exact hcont_n.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards with n
      have hτ : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnorm : (∫ s in (0 : ℝ)..(n : ℝ), ‖Real.exp (-q * s) * α s‖) =
          ∫ s in (0 : ℝ)..(n : ℝ), Real.exp (-q * s) * α s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hα_nn s))]
      rw [hnorm, hint_eq (n : ℝ) hτ]
      have hnn : 0 ≤ laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x (n : ℝ))) q *
          Real.exp (-q * (n : ℝ)) := mul_nonneg (laplaceTransform_nonneg _ _) (Real.exp_pos _).le
      have hinv_nn : 0 ≤ (1 - laplaceTransform (densityMeasure p) q)⁻¹ := inv_nonneg.mpr h1mp_pos.le
      nlinarith
  have hint_Ici : IntegrableOn (fun s ↦ Real.exp (-q * s) * α s) (Ici 0) volume := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hlim_Ici : Tendsto (fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (-q * s) * α s) atTop
      (𝓝 (∫ s in Ici (0 : ℝ), Real.exp (-q * s) * α s)) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
    rwa [setIntegral_congr_set Ioi_ae_eq_Ici] at h1
  exact ⟨hint_Ici, tendsto_nhds_unique hlim hlim_Ici⟩

/-- **Geometric series expansion `(2.10)`** (`solutions.tex:111`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `q > 0`,
`∑_{i=0}^∞ (p̄(q))^i ū₀(q) = ∫_{ℝ⁺} e^{-qs} α(s) ds`. -/
theorem laplaceTransform_renewalDensity_eq_tsum {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) {q : ℝ} (hq : 0 < q) :
    (∑' i : ℕ, (laplaceTransform (densityMeasure p) q) ^ i *
        laplaceTransform (densityMeasure u₀) q) =
      ∫ s in Ici (0 : ℝ), Real.exp (-q * s) * renewalDensity p u₀ s := by
  rw [tsum_mul_right,
    tsum_geometric_of_lt_one (laplaceTransform_nonneg _ _)
      (laplaceTransform_densityMeasure_lt_one hp hq),
    (laplaceTransform_renewalDensity_eq hp hu₀ hq).2]

/-! ## Section 3: Rescaling Strong Solutions by Expected Renewals `(3.1)`–`(3.6)` -/

/-- **Differentiability of expected renewals `A(τ)`** (`solutions.tex:136`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `τ ≥ 0`,
`dA/dτ(τ) = α(τ)`. -/
theorem hasDerivWithinAt_expectedRenewals {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (expectedRenewals p u₀) (renewalDensity p u₀ τ) (Ici 0) τ := by
  have ⟨hu₀_cd, _, _, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  have hα_cont : ContinuousOn (renewalDensity p u₀) (Ici 0) :=
    continuousOn_renewalDensity hp hu₀_cd.continuousOn
  let αExt : ℝ → ℝ := fun s ↦ renewalDensity p u₀ (max s 0)
  have hαExt_cont : Continuous αExt :=
    hα_cont.comp_continuous (continuous_id.max continuous_const) (fun s ↦ le_max_right s 0)
  have hd : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, αExt r) (αExt τ) τ :=
    (hαExt_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have heq : ∀ s ∈ Ici (0 : ℝ), expectedRenewals p u₀ s = ∫ r in (0 : ℝ)..s, αExt r := by
    intro s hs
    rw [expectedRenewals_def]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs] at hr
    dsimp only [αExt]
    rw [max_eq_left hr.1]
  have hval : αExt τ = renewalDensity p u₀ τ := by dsimp only [αExt]; rw [max_eq_left hτ]
  rw [← hval]
  exact hd.hasDerivWithinAt.congr heq (heq τ hτ)

/-- **Strict monotonicity of expected renewals `A(τ)`** (`solutions.tex:136`):
for `p ∈ ContinuousDensitySpace` and `u₀ ∈ ClassicalDensitySpace`,
`expectedRenewals p u₀` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_expectedRenewals {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) :
    StrictMonoOn (expectedRenewals p u₀) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) ?_ ?_
  · exact fun τ hτ ↦ (hasDerivWithinAt_expectedRenewals hp hu₀ hτ).continuousWithinAt
  · intro τ hτ
    rw [interior_Ici] at hτ
    have hd : HasDerivAt (expectedRenewals p u₀) (renewalDensity p u₀ τ) τ :=
      (hasDerivWithinAt_expectedRenewals hp hu₀ hτ.le).hasDerivAt
        (mem_of_superset (Ioi_mem_nhds hτ) Ioi_subset_Ici_self)
    rw [hd.deriv]
    exact renewalDensity_pos hp hu₀ hτ.le

/-- **Divergence of expected renewals `A(τ) → ∞`** (`solutions.tex:148`):
for `p ∈ ContinuousDensitySpace` and `u₀ ∈ ClassicalDensitySpace`,
`expectedRenewals p u₀ τ → ∞` as `τ → ∞`. -/
theorem tendsto_expectedRenewals_atTop {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) :
    Tendsto (expectedRenewals p u₀) atTop atTop := by
  have hprob_p : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  have hprob_u₀ : IsProbabilityMeasure (densityMeasure u₀) :=
    isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace hu₀)
  have htop := tendsto_delayedRenewalCDF_atTop (F₀ := densityMeasure u₀)
    (densityMeasure_singleton_zero_lt_one p)
  refine htop.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (expectedRenewals_eq_delayedRenewalCDF (ContinuousDensitySpace.l1DensitySpace hp)
    (ContinuousDensitySpace.l1DensitySpace
      (ClassicalDensitySpace.continuousDensitySpace hu₀)) hτ).symm

private theorem delayedRenewalCDF_generalizedInverse_strong {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) :
    (∀ t ≥ 0, delayedRenewalCDF (densityMeasure p) (densityMeasure u₀)
      (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t) = t) ∧
    (∀ τ ≥ 0, renewalTimeScale (densityMeasure p) (densityMeasure u₀)
      (delayedRenewalCDF (densityMeasure p) (densityMeasure u₀) τ) = τ) := by
  have hprob_p : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  have hprob_u₀ : IsProbabilityMeasure (densityMeasure u₀) :=
    isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace hu₀)
  have hp_c : p ∈ L1DensitySpace := ContinuousDensitySpace.l1DensitySpace hp
  have hu₀_c : u₀ ∈ L1DensitySpace :=
    ContinuousDensitySpace.l1DensitySpace (ClassicalDensitySpace.continuousDensitySpace hu₀)
  have hstrict :
      StrictMonoOn (delayedRenewalCDF (densityMeasure p) (densityMeasure u₀)) (Ici 0) := by
    intro a ha b hb hab
    rw [← expectedRenewals_eq_delayedRenewalCDF hp_c hu₀_c ha,
      ← expectedRenewals_eq_delayedRenewalCDF hp_c hu₀_c hb]
    exact strictMonoOn_expectedRenewals hp hu₀ ha hb hab
  have hA_cont : ContinuousOn (expectedRenewals p u₀) (Ici 0) :=
    fun τ hτ ↦ (hasDerivWithinAt_expectedRenewals hp hu₀ hτ).continuousWithinAt
  have hcont : ContinuousOn (delayedRenewalCDF (densityMeasure p) (densityMeasure u₀)) (Ici 0) :=
    hA_cont.congr fun τ hτ ↦ (expectedRenewals_eq_delayedRenewalCDF hp_c hu₀_c hτ).symm
  have htop : Tendsto (delayedRenewalCDF (densityMeasure p) (densityMeasure u₀)) atTop atTop :=
    tendsto_delayedRenewalCDF_atTop (densityMeasure_singleton_zero_lt_one p)
  have h0 : delayedRenewalCDF (densityMeasure p) (densityMeasure u₀) 0 = 0 := by
    rw [← expectedRenewals_eq_delayedRenewalCDF hp_c hu₀_c le_rfl,
      expectedRenewals_zero]
  simpa [renewalTimeScale_def] using
    generalizedInverse_eq_of_strictMonoOn hstrict hcont htop h0

/-- **Right-inverse identity `A(τ(t)) = t`** (`solutions.tex:136, 178`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `t ≥ 0`,
`expectedRenewals p u₀ (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t) = t`. -/
theorem expectedRenewals_renewalTimeScale {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {t : ℝ} (ht : 0 ≤ t) :
    expectedRenewals p u₀ (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t) = t := by
  have hτ0 : 0 ≤ renewalTimeScale (densityMeasure p) (densityMeasure u₀) t := by
    rw [renewalTimeScale_def]
    exact generalizedInverse_nonneg _ t
  rw [expectedRenewals_eq_delayedRenewalCDF (ContinuousDensitySpace.l1DensitySpace hp)
    (ContinuousDensitySpace.l1DensitySpace
      (ClassicalDensitySpace.continuousDensitySpace hu₀)) hτ0]
  exact (delayedRenewalCDF_generalizedInverse_strong hp hu₀).1 t ht

/-- **Left-inverse identity `τ(A(τ)) = τ`** (`solutions.tex:136, 178`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `τ ≥ 0`,
`renewalTimeScale (densityMeasure p) (densityMeasure u₀) (expectedRenewals p u₀ τ) = τ`. -/
theorem renewalTimeScale_expectedRenewals {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    renewalTimeScale (densityMeasure p) (densityMeasure u₀) (expectedRenewals p u₀ τ) = τ := by
  rw [expectedRenewals_eq_delayedRenewalCDF (ContinuousDensitySpace.l1DensitySpace hp)
    (ContinuousDensitySpace.l1DensitySpace
      (ClassicalDensitySpace.continuousDensitySpace hu₀)) hτ]
  exact (delayedRenewalCDF_generalizedInverse_strong hp hu₀).2 τ hτ

/-- **Strict monotonicity of the intrinsic time scale `τ(t)` for strong solutions**
(`solutions.tex:136, 178`): for `p ∈ ContinuousDensitySpace` and `u₀ ∈ ClassicalDensitySpace`,
`t ↦ renewalTimeScale (densityMeasure p) (densityMeasure u₀) t` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_renewalTimeScale_strong {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) :
    StrictMonoOn (renewalTimeScale (densityMeasure p) (densityMeasure u₀)) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hτ₁ : 0 ≤ renewalTimeScale (densityMeasure p) (densityMeasure u₀) t₁ := by
    rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t₁
  have hτ₂ : 0 ≤ renewalTimeScale (densityMeasure p) (densityMeasure u₀) t₂ := by
    rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t₂
  by_contra hle
  push Not at hle
  have hA := (strictMonoOn_expectedRenewals hp hu₀).monotoneOn hτ₂ hτ₁ hle
  rw [expectedRenewals_renewalTimeScale hp hu₀ ht₁,
    expectedRenewals_renewalTimeScale hp hu₀ ht₂] at hA
  linarith

/-- **Continuity of the intrinsic time scale `τ(t)` for strong solutions** (`solutions.tex:136`):
for `p ∈ ContinuousDensitySpace` and `u₀ ∈ ClassicalDensitySpace`,
`t ↦ renewalTimeScale (densityMeasure p) (densityMeasure u₀) t` is continuous on `[0, ∞)`. -/
theorem continuousOn_renewalTimeScale_strong {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) :
    ContinuousOn (renewalTimeScale (densityMeasure p) (densityMeasure u₀)) (Ici 0) := by
  let A := expectedRenewals p u₀
  let τ := renewalTimeScale (densityMeasure p) (densityMeasure u₀)
  have hA_strict : StrictMonoOn A (Ici 0) := strictMonoOn_expectedRenewals hp hu₀
  have hAτ : ∀ u ≥ 0, A (τ u) = u := fun u hu ↦ expectedRenewals_renewalTimeScale hp hu₀ hu
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hs₀_nn : 0 ≤ τ t := by
    dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t
  have hAt : A (τ t) = t := hAτ t ht
  have hδ₁_pos : 0 < A (τ t + ε) - t := by
    have hlt := hA_strict hs₀_nn (show 0 ≤ τ t + ε by linarith) (by linarith)
    linarith
  by_cases hs₀_zero : τ t = 0
  · refine ⟨A (τ t + ε) - t, hδ₁_pos, fun t' ht' hdist ↦ ?_⟩
    have hτ'_nn : 0 ≤ τ t' := by
      dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t'
    have ht'_lt : t' < A (τ t + ε) := by
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2]
    have hτ'_lt : τ t' < τ t + ε := by
      by_contra hge
      push Not at hge
      have hle := hA_strict.monotoneOn (by linarith : (0 : ℝ) ≤ τ t + ε) hτ'_nn hge
      rw [hAτ t' ht'] at hle
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hs₀_pos : 0 < τ t := lt_of_le_of_ne hs₀_nn (Ne.symm hs₀_zero)
    let s₁ : ℝ := max 0 (τ t - ε)
    have hs₁_nn : 0 ≤ s₁ := le_max_left 0 _
    have hs₁_lt : s₁ < τ t := max_lt hs₀_pos (by linarith)
    have hδ₂_pos : 0 < t - A s₁ := by
      have hlt := hA_strict hs₁_nn hs₀_nn hs₁_lt
      linarith
    refine ⟨min (A (τ t + ε) - t) (t - A s₁), lt_min hδ₁_pos hδ₂_pos, fun t' ht' hdist ↦ ?_⟩
    have hτ'_nn : 0 ≤ τ t' := by
      dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t'
    rw [Real.dist_eq] at hdist
    have h1 : |t' - t| < A (τ t + ε) - t := lt_of_lt_of_le hdist (min_le_left _ _)
    have h2 : |t' - t| < t - A s₁ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hτ'_lt : τ t' < τ t + ε := by
      by_contra hge
      push Not at hge
      have hle := hA_strict.monotoneOn (by linarith : (0 : ℝ) ≤ τ t + ε) hτ'_nn hge
      rw [hAτ t' ht'] at hle
      linarith [(abs_lt.mp h1).2]
    have hτ'_gt : s₁ < τ t' := by
      by_contra hle
      push Not at hle
      have hge := hA_strict.monotoneOn hτ'_nn hs₁_nn hle
      rw [hAτ t' ht'] at hge
      linarith [(abs_lt.mp h2).1]
    have hle_s₁ : τ t - ε ≤ s₁ := le_max_right 0 _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- **Differentiability of the intrinsic time scale `τ(t)` for strong solutions**
(`solutions.tex:136-143`): for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`,
and `t ≥ 0`, `dτ/dt(t) = (α(τ(t)))⁻¹`. -/
theorem hasDerivWithinAt_renewalTimeScale_strong {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (renewalTimeScale (densityMeasure p) (densityMeasure u₀))
      (renewalDensity p u₀ (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t))⁻¹
      (Ici 0) t := by
  let A := expectedRenewals p u₀
  let τ := renewalTimeScale (densityMeasure p) (densityMeasure u₀)
  have hAτ : ∀ u ≥ 0, A (τ u) = u := fun u hu ↦ expectedRenewals_renewalTimeScale hp hu₀ hu
  have hτt_nn : 0 ≤ τ t := by
    dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t
  have hα_pos : 0 < renewalDensity p u₀ (τ t) := renewalDensity_pos hp hu₀ hτt_nn
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hA_slope : Tendsto (slope A (τ t)) (𝓝[Ici 0 \ {τ t}] (τ t))
      (𝓝 (renewalDensity p u₀ (τ t))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_expectedRenewals hp hu₀ hτt_nn)
  have hτ_tend : Tendsto τ (𝓝[Ici 0 \ {t}] t) (𝓝[Ici 0 \ {τ t}] (τ t)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuousOn_renewalTimeScale_strong hp hu₀).continuousWithinAt ht).mono
        sdiff_subset
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 ≤ s := hs.1
      have hne : s ≠ t := hs.2
      refine ⟨by dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ s, ?_⟩
      intro heq
      have hA_eq := congrArg A heq
      rw [hAτ s hs0, hAτ t ht] at hA_eq
      exact hne hA_eq
  have hinv := (hA_slope.comp hτ_tend).inv₀ hα_pos.ne'
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 ≤ s := hs.1
  have hne : s ≠ t := hs.2
  have hτ_ne : τ s ≠ τ t := by
    intro heq
    have hA_eq := congrArg A heq
    rw [hAτ s hs0, hAτ t ht] at hA_eq
    exact hne hA_eq
  simp only [Function.comp_apply, slope_def_field, hAτ s hs0, hAτ t ht]
  field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hτ_ne]
  rfl

/-- **Transformed Laplace ODE `(3.3)` in the expected-renewal time scale** (`solutions.tex:142`,
with the sign `p̄(q) - 1` matching `(2.7)`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, `q > 0`, and `t ≥ 0`,
`d/dt (e^{-q τ(t)} F̄_t(q)) = (p̄(q) - 1) e^{-q τ(t)}`. -/
theorem hasDerivWithinAt_exp_neg_mul_laplaceTransform_rescaled {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) s) *
        laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x
          (renewalTimeScale (densityMeasure p) (densityMeasure u₀) s))) q)
      ((laplaceTransform (densityMeasure p) q - 1) *
        Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) t))
      (Ici 0) t := by
  have ⟨hu₀_cd, _, _, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  let τ := renewalTimeScale (densityMeasure p) (densityMeasure u₀)
  have hτt_nn : 0 ≤ τ t := by
    dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t
  have hexp_d : HasDerivWithinAt (fun r ↦ Real.exp (-q * r))
      ((-q) * Real.exp (-q * τ t)) (Ici 0) (τ t) := by
    have h1 : HasDerivAt (fun r ↦ Real.exp (-q * r)) ((-q) * Real.exp (-q * τ t)) (τ t) := by
      simpa [mul_comm] using ((hasDerivAt_id (τ t)).const_mul (-q)).exp
    exact h1.hasDerivWithinAt
  have hu_d := hasDerivWithinAt_laplaceTransform_strongSolution hp hu₀ hq hτt_nn
  have hprod := hexp_d.mul hu_d
  have hu0_eq : strongSolution p u₀ 0 (τ t) = renewalDensity p u₀ (τ t) := by
    rw [strongSolution_def, zero_add]
    exact (renewalDensity_eq_add_integral hp hu₀_cd.continuousOn hτt_nn).symm
  have hderiv_val :
      (-q) * Real.exp (-q * τ t) *
          laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x (τ t))) q +
        Real.exp (-q * τ t) *
          (q * laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x (τ t))) q +
            (laplaceTransform (densityMeasure p) q - 1) * strongSolution p u₀ 0 (τ t)) =
      (laplaceTransform (densityMeasure p) q - 1) * Real.exp (-q * τ t) *
        renewalDensity p u₀ (τ t) := by
    rw [hu0_eq]; ring
  rw [hderiv_val] at hprod
  have hτ_d := hasDerivWithinAt_renewalTimeScale_strong hp hu₀ ht
  have hcomp := hprod.comp t hτ_d (fun s _ ↦ by
    dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ s)
  have hα_ne : renewalDensity p u₀ (τ t) ≠ 0 := (renewalDensity_pos hp hu₀ hτt_nn).ne'
  have hcancel :
      (laplaceTransform (densityMeasure p) q - 1) * Real.exp (-q * τ t) *
        renewalDensity p u₀ (τ t) * (renewalDensity p u₀ (τ t))⁻¹ =
      (laplaceTransform (densityMeasure p) q - 1) * Real.exp (-q * τ t) := by
    rw [mul_assoc, mul_inv_cancel₀ hα_ne, mul_one]
  rw [hcancel] at hcomp
  exact hcomp

/-- **Integral solution formula `(3.4)`** (`solutions.tex:146`, with sign
`p̄(q) - 1` matching `(2.7)`): for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`,
`t ≥ 0`, and `q > 0`,
`F̄_t(q) e^{-q τ(t)} - F̄₀(q) = (p̄(q) - 1) ∫₀^t e^{-q τ(s)} ds`. -/
theorem laplaceTransform_rescaled_integral_form {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x
        (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t))) q *
      Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) t) -
      laplaceTransform (densityMeasure u₀) q =
      (laplaceTransform (densityMeasure p) q - 1) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) s) := by
  let τ := renewalTimeScale (densityMeasure p) (densityMeasure u₀)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-q * τ s) *
    laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x (τ s))) q
  have hg_cont0 : ContinuousOn g (Ici 0) :=
    fun s hs ↦ (hasDerivWithinAt_exp_neg_mul_laplaceTransform_rescaled hp hu₀ hq
      hs).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 t) := hg_cont0.mono Icc_subset_Ici_self
  have hg_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt g ((laplaceTransform (densityMeasure p) q - 1) * Real.exp (-q * τ s))
        (Ioi s) s := by
    intro s hs
    exact (hasDerivWithinAt_exp_neg_mul_laplaceTransform_rescaled hp hu₀ hq hs.1.le).mono
      fun z hz ↦ hs.1.le.trans hz.le
  have hint : IntervalIntegrable
      (fun s ↦ (laplaceTransform (densityMeasure p) q - 1) * Real.exp (-q * τ s)) volume 0 t := by
    refine (continuousOn_const.mul ?_).intervalIntegrable
    rw [uIcc_of_le ht]
    have hexp_cont : Continuous (fun r : ℝ ↦ Real.exp (-q * r)) := by fun_prop
    exact hexp_cont.continuousOn.comp
      ((continuousOn_renewalTimeScale_strong hp hu₀).mono Icc_subset_Ici_self)
      (mapsTo_univ _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont hg_deriv hint
  have hτ0 : τ 0 = 0 := by
    simpa [τ, expectedRenewals_zero] using renewalTimeScale_expectedRenewals hp hu₀ le_rfl
  have hg0 : g 0 = laplaceTransform (densityMeasure u₀) q := by
    have hfun : (fun x ↦ strongSolution p u₀ x 0) = u₀ := funext (strongSolution_zero_right p u₀)
    simp only [g, hτ0, mul_zero, Real.exp_zero, one_mul, hfun]
  rw [intervalIntegral.integral_const_mul, hg0] at hftc
  dsimp only [g] at hftc
  linarith

/-- **Disproof of the literal sign in `(3.4)`** (`solutions.tex:146`,
see `README.md ## Formalization Notes`): the literal right-hand side
`(1 - P̄(q)) ∫₀^t e^{-q τ(s)} ds` with positive sign fails for every
`p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, `t > 0`, and `q > 0`
(the left-hand side is strictly negative whereas the literal right-hand side is strictly positive;
the sharp repaired sign `P̄(q) - 1 = -(1 - P̄(q))` is proved in
`laplaceTransform_rescaled_integral_form`). -/
theorem not_literal_rescaled_integral_form {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x
        (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t))) q *
      Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) t) -
      laplaceTransform (densityMeasure u₀) q ≠
      (1 - laplaceTransform (densityMeasure p) q) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) s) := by
  rw [laplaceTransform_rescaled_integral_form hp hu₀ ht.le hq]
  have h1P_pos : 0 < 1 - laplaceTransform (densityMeasure p) q :=
    sub_pos.mpr (laplaceTransform_densityMeasure_lt_one hp hq)
  have hcont : ContinuousOn
      (fun s ↦ Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) s))
      (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.comp
      ((continuousOn_renewalTimeScale_strong hp hu₀).mono Icc_subset_Ici_self)
      (mapsTo_univ _ _)
  have hint_pos : 0 < ∫ s in (0 : ℝ)..t,
      Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) s) :=
    intervalIntegral.integral_pos ht hcont
      (fun s _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, ht.le⟩, Real.exp_pos _⟩
  intro heq
  nlinarith

/-- **Initial measure identity `(3.5)`** (`solutions.tex:151`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `q > 0`,
`F̄₀(q) = (1 - p̄(q)) ∫₀^∞ e^{-q τ(s)} ds`. -/
theorem laplaceTransform_initial_eq_integral_rescaled {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {q : ℝ} (hq : 0 < q) :
    laplaceTransform (densityMeasure u₀) q =
      (1 - laplaceTransform (densityMeasure p) q) *
        ∫ s in Ici (0 : ℝ),
          Real.exp (-q * renewalTimeScale (densityMeasure p) (densityMeasure u₀) s) := by
  have hprob_p : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  have hprob_u₀ : IsProbabilityMeasure (densityMeasure u₀) :=
    isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace hu₀)
  exact (integral_exp_neg_mul_renewalTimeScale (F₀ := densityMeasure u₀)
    (densityMeasure_singleton_zero_lt_one p) hq).symm

/-- **Renewal-scaled Laplace formula `(3.6)` for strong solutions** (`solutions.tex:155`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, `t ≥ 0`,
and `q > 0`, the spatial Laplace transform of the time-rescaled strong solution `u(·, τ(t))`
equals `renewalScaledLaplace (densityMeasure p) (densityMeasure u₀) t q`. -/
theorem laplaceTransform_strongSolution_rescaled {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x
        (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t))) q =
      renewalScaledLaplace (densityMeasure p) (densityMeasure u₀) t q := by
  have hprob_p : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  have hprob_u₀ : IsProbabilityMeasure (densityMeasure u₀) :=
    isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace hu₀)
  let P := densityMeasure p
  let F₀ := densityMeasure u₀
  let τ := renewalTimeScale P F₀
  have h35 := laplaceTransform_rescaled_integral_form hp hu₀ ht hq
  obtain ⟨hint, hid⟩ := integrableOn_exp_neg_mul_renewalTimeScale (F₀ := F₀)
    (densityMeasure_singleton_zero_lt_one p) hq
  have hsplit := integral_Icc_add_integral_Ici ht hint
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht] at hsplit
  have htail : laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x (τ t))) q *
        Real.exp (-q * τ t) =
      (1 - laplaceTransform P q) * ∫ s in Ici t, Real.exp (-q * τ s) := by
    have hdiff : ∫ s in Ici t, Real.exp (-q * τ s) =
        (∫ s in Ici (0 : ℝ), Real.exp (-q * τ s)) - ∫ s in (0 : ℝ)..t, Real.exp (-q * τ s) := by
      linarith
    rw [hdiff, mul_sub, hid]
    change laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x (τ t))) q *
        Real.exp (-q * τ t) =
      laplaceTransform F₀ q -
        (1 - laplaceTransform P q) * ∫ s in (0 : ℝ)..t, Real.exp (-q * τ s)
    linarith
  have hmul := congrArg (· * Real.exp (q * τ t)) htail
  have hexp_cancel : Real.exp (-q * τ t) * Real.exp (q * τ t) = 1 := by
    rw [← Real.exp_add]; simp
  have hlhs : laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x (τ t))) q *
        Real.exp (-q * τ t) * Real.exp (q * τ t) =
      laplaceTransform (densityMeasure (fun x ↦ strongSolution p u₀ x (τ t))) q := by
    rw [mul_assoc, hexp_cancel, mul_one]
  have hrhs : (1 - laplaceTransform P q) * (∫ s in Ici t, Real.exp (-q * τ s)) *
        Real.exp (q * τ t) =
      (1 - laplaceTransform P q) * ∫ s in Ici t, Real.exp (q * (τ t - τ s)) := by
    have hpull : Real.exp (q * τ t) * ∫ s in Ici t, Real.exp (-q * τ s) =
        ∫ s in Ici t, Real.exp (q * (τ t - τ s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    calc (1 - laplaceTransform P q) * (∫ s in Ici t, Real.exp (-q * τ s)) * Real.exp (q * τ t)
        = (1 - laplaceTransform P q) *
            (Real.exp (q * τ t) * ∫ s in Ici t, Real.exp (-q * τ s)) := by ring
      _ = (1 - laplaceTransform P q) * ∫ s in Ici t, Real.exp (q * (τ t - τ s)) := by
            rw [hpull]
  rw [hlhs, hrhs] at hmul
  rw [hmul, renewalScaledLaplace_of_pos P F₀ t hq]

/-- **Identification of time-rescaled strong solution with `renewalScaledMeasure`**
(`solutions.tex:155, 184-186`): for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`,
and `t ≥ 0`, the measure `u(x, τ(t)) dx` equals `renewalScaledMeasure P F₀ t`. -/
theorem densityMeasure_strongSolution_rescaled_eq_renewalScaledMeasure {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace)
    {t : ℝ} (ht : 0 ≤ t) :
    densityMeasure (fun x ↦ strongSolution p u₀ x
        (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t)) =
      renewalScaledMeasure (densityMeasure p) (densityMeasure u₀) t := by
  have hτ_nn : 0 ≤ renewalTimeScale (densityMeasure p) (densityMeasure u₀) t := by
    rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t
  have hprob : IsProbabilityMeasure (densityMeasure (fun x ↦ strongSolution p u₀ x
      (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t))) :=
    isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace
      (strongSolution_mem_classicalDensitySpace hp hu₀ hτ_nn))
  have hrep : RepresentsLaplace
      (densityMeasure (fun x ↦ strongSolution p u₀ x
        (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t)))
      (renewalScaledLaplace (densityMeasure p) (densityMeasure u₀) t) := by
    rw [representsLaplace_iff]
    refine ⟨inferInstance, fun q hq ↦ ?_⟩
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · rw [renewalScaledLaplace_zero, laplaceTransform_zero, probReal_univ]
    · exact (laplaceTransform_strongSolution_rescaled hp hu₀ ht hq_pos).symm
  rw [renewalScaledMeasure_def]
  exact eq_bernsteinMeasure _ hrep

/-- **Strong solutions rescaled by expected renewals are renewal-scaled solutions**
(`solutions.tex:123-156, 184-186`, Definition 3): for `p ∈ ContinuousDensitySpace` and
`u₀ ∈ ClassicalDensitySpace`, the family `t ↦ u(x, τ(t)) dx` satisfies
`IsRenewalScaledSolution (densityMeasure p) (densityMeasure u₀)`. -/
theorem isRenewalScaledSolution_strongSolution_rescaled {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) :
    IsRenewalScaledSolution (densityMeasure p) (densityMeasure u₀)
      (fun t ↦ densityMeasure (fun x ↦ strongSolution p u₀ x
        (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t))) := by
  rw [isRenewalScaledSolution_iff]
  refine ⟨isProbabilityMeasure_densityMeasure hp,
    isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace hu₀),
    fun t _ ↦ ?_, fun t ht q hq ↦ ?_⟩
  · have hτ_nn : 0 ≤ renewalTimeScale (densityMeasure p) (densityMeasure u₀) t := by
      rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t
    exact isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace
      (strongSolution_mem_classicalDensitySpace hp hu₀ hτ_nn))
  · rw [laplaceTransform_strongSolution_rescaled hp hu₀ ht hq, renewalScaledLaplace_of_pos _ _ t hq]

end Papers.arxiv_1807_01819
