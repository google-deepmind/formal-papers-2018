module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Stenger, "Indefinite Integration
   Operators Identities and their Approximations", arXiv:1809.05607v2,
   https://arxiv.org/abs/1809.05607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HolomorphicCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_1809_05607.HalfLineFourier
public import Papers.arxiv_1809_05607.IndefiniteConvolution
public import Papers.arxiv_1809_05607.IndefiniteOperators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Operational Convolution Identities, Fourier Inversion, and Laplace Reduction

This module formalizes Subsections 2.4–2.5 (Theorems 2.5 and 2.6, together with Remark 2.7) of
Frank Stenger, *Indefinite Integration Operators Identities and their Approximations*
(`arXiv:1809.05607v2`), under standard Lean axioms, building on the convolution and resolvent
infrastructure in `Papers.arxiv_1809_05607.IndefiniteConvolution`.

For a finite interval $(0, b)$ with $0 < b$, we formalize:
- **Theorem 2.5** (Equation (2.10)): for every $f \in L^2((0, \infty); \mathbb{C})$ and
  $g \in L^2((0, b); \mathbb{C})$, $\widehat{f^\mp}(\mp i / (\mathcal{J}^\mp + \delta I)) g$
  converges in $L^2((0, b); \mathbb{C})$ as $\delta \to 0^+$ to the forward and backward indefinite
  convolutions (together with the negative-half-line formulation in Equation (2.9) and
  Subsection 4.3(iii));
- **Theorem 2.6** (Equations (2.13)–(2.14)): operational Fourier transform inversion recovering $f$
  from $\widehat{f^+}(i / (\mathcal{J}^+ + \delta I)) 1$ via $(\mathcal{J}^+)^{-1} = \frac{d}{dx}$,
  together with the exact reflected recovery for $\widehat{f^-}(-i / (\mathcal{J}^- + \delta I)) 1$
  and a counterexample showing why unreflected backward evaluation evaluates at $b - x$;
- **Remark 2.7**: reduction of both the upper half-plane Fourier operational calculus
  $\widehat{f^+}(i / (\mathcal{J}^+ + \delta I))$ and the lower half-plane Fourier operational
  calculus $\widehat{f^-}(-i / (\mathcal{J}^- + \delta I))$ to the right half-plane Laplace
  transform calculus $F((\mathcal{J}^\mp + \delta I)^{-1})$, together with forward and backward
  Laplace transform inversion limits.

## Main declarations

- `Papers.arxiv_1809_05607.tendsto_regFourierOpPos_indefConvPosCLM`,
  `Papers.arxiv_1809_05607.tendsto_regFourierOpNeg_indefConvNegCLM`,
  `Papers.arxiv_1809_05607.tendsto_regFourierOpNeg_indefConvNegCLM_negArg`:
  Theorem 2.5 operational convolution limits on $L^2((0, b); \mathbb{C})$.
- `Papers.arxiv_1809_05607.constOneL2`,
  `Papers.arxiv_1809_05607.tendsto_regFourierOpPos_constOneL2`,
  `Papers.arxiv_1809_05607.deriv_indefConvPosFun_one`,
  `Papers.arxiv_1809_05607.tendsto_regFourierOpNeg_constOneL2`,
  `Papers.arxiv_1809_05607.neg_deriv_indefConvNegPosArgFun_one`,
  `Papers.arxiv_1809_05607.counterexample_backward_fourier_inversion_reflection`:
  Theorem 2.6 Fourier transform inversion and backward reflection analysis.
- `Papers.arxiv_1809_05607.halfLineLaplace`,
  `Papers.arxiv_1809_05607.halfLineFourierPos_mul_I_eq_halfLineLaplace`,
  `Papers.arxiv_1809_05607.halfLineFourierNeg_mul_neg_I_eq_halfLineLaplace`,
  `Papers.arxiv_1809_05607.holoCalc_halfLineLaplace_regInvPosCLM`,
  `Papers.arxiv_1809_05607.holoCalc_halfLineLaplace_regInvNegCLM`,
  `Papers.arxiv_1809_05607.tendsto_holoCalc_halfLineLaplace_indefConvPosCLM`,
  `Papers.arxiv_1809_05607.tendsto_holoCalc_halfLineLaplace_indefConvNegCLM`,
  `Papers.arxiv_1809_05607.tendsto_holoCalc_halfLineLaplace_constOneL2`,
  `Papers.arxiv_1809_05607.tendsto_holoCalc_halfLineLaplace_regInvNegCLM_constOneL2`,
  `Papers.arxiv_1809_05607.laplace_inversion_neg_reflection`:
  Remark 2.7 forward and backward Laplace operational calculus identities and inversion.

## Source correspondence

- Subsection 2.4, Theorem 2.5 & Equations (2.10), (2.12):
  `tendsto_regFourierOpPos_indefConvPosCLM`, `tendsto_regFourierOpNeg_indefConvNegCLM`,
  `tendsto_regFourierOpNeg_indefConvNegCLM_negArg`.
- Subsection 2.5, Theorem 2.6 & Equations (2.13)–(2.15):
  `constOneL2`, `tendsto_regFourierOpPos_constOneL2`, `deriv_indefConvPosFun_one`,
  `tendsto_regFourierOpNeg_constOneL2`, `neg_deriv_indefConvNegPosArgFun_one`,
  `counterexample_backward_fourier_inversion_reflection`.
- Subsection 2.5, Remark 2.7: `halfLineLaplace`,
  `halfLineFourierPos_mul_I_eq_halfLineLaplace`,
  `halfLineFourierNeg_mul_neg_I_eq_halfLineLaplace`,
  `holoCalc_halfLineLaplace_regInvPosCLM`, `holoCalc_halfLineLaplace_regInvNegCLM`,
  `tendsto_holoCalc_halfLineLaplace_indefConvPosCLM`,
  `tendsto_holoCalc_halfLineLaplace_indefConvNegCLM`,
  `tendsto_holoCalc_halfLineLaplace_constOneL2`,
  `tendsto_holoCalc_halfLineLaplace_regInvNegCLM_constOneL2`,
  `laplace_inversion_neg_reflection`.

## Formalization notes

1. **Backward operational Fourier inversion evaluates at the reflected point $b - x$ in Theorem 2.6,
   Equation (2.14) (`arXiv:1809.05607v2`, lines 544–549)**:
   Because $\widehat{f^-}(-i / (\mathcal{J}^- + \delta I)) 1$ converges in $L^2((0, b); \mathbb{C})$
   as $\delta \to 0^+$ to $x \mapsto \int_x^b f(t - x)\,dt = \int_0^{b - x} f(u)\,du$, applying
   $(\mathcal{J}^-)^{-1} = -\frac{d}{dx}$ yields $f(b - x)$ rather than $f(x)$ unless composed
   with reflection $x \mapsto b - x$ (equivalently, taking $f^-$ supported on $(-\infty, 0)$ with
   $f(u) = f^-(-u)$ evaluates $f^-(x - b)$); see `neg_deriv_indefConvNegPosArgFun_one` and
   `counterexample_backward_fourier_inversion_reflection`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

namespace Papers.arxiv_1809_05607

/-! ### 1. Exponential Operator Semigroup and Theorem 2.5 -/

private lemma holoCalc_exp_neg_regInvPosCLM {b δ y : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re}
      (fun z : ℂ ↦ Complex.exp (-(y : ℂ) * z)) (regInvPosCLM b δ) =
      NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hspec : spectrum ℂ (regInvPosCLM b δ) ⊆ U := by
    rw [spectrum_regInvPosCLM hb hδ, singleton_subset_iff, Set.mem_ofPred_eq]
    simpa using inv_pos.mpr hδ
  have hspec_ball : spectrum ℂ (regInvPosCLM b δ) ⊆ Metric.ball (0 : ℂ) (δ⁻¹ + 1) := by
    rw [spectrum_regInvPosCLM hb hδ, singleton_subset_iff, Metric.mem_ball, dist_zero_right,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le]; linarith
  have hdiff : Differentiable (ℂ) (fun z : ℂ ↦ Complex.exp (-(y : ℂ) * z)) :=
    ((differentiable_const (-(y : ℂ))).mul differentiable_id).cexp
  rw [ContinuousLinearMap.holoCalc_domain_indep hU isOpen_univ hspec (subset_univ _)
    hdiff.differentiableOn hdiff.differentiableOn]
  have hcalc := ContinuousLinearMap.holoCalc_hasSum_pow isOpen_univ (subset_univ _) hspec_ball
    hdiff.differentiableOn fun z _ ↦ by
      rw [Complex.exp_eq_exp_ℂ, congrFun NormedSpace.exp_eq_tsum_div (-(y : ℂ) * z)]
      exact (NormedSpace.expSeries_div_summable (-(y : ℂ) * z)).hasSum.congr_fun
        fun n ↦ by rw [mul_pow, mul_div_right_comm]
  exact hcalc.unique <| (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((-(y : ℂ)) • regInvPosCLM b δ)).congr_fun fun n ↦ by
      rw [smul_pow, smul_smul, div_eq_mul_inv, mul_comm]

private lemma norm_exp_neg_regInvPosCLM_le {b δ y : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (hy : 0 ≤ y) :
    ‖NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
  rw [one_mul]
  let A := regInvPosCLM b δ
  let F : ℝ → intervalL2 0 b := fun t ↦ NormedSpace.exp ((-(t : ℂ)) • A) g
  have hderiv : ∀ t : ℝ, HasDerivAt F (- (A (F t))) t := fun t ↦ by
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t
    let happ := (ContinuousLinearMap.apply ℂ (intervalL2 0 b) g).restrictScalars ℝ
    have h1' := (happ.hasFDerivAt (x := NormedSpace.exp (t • (-A)))).comp_hasDerivAt t h1
    change HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • (-A))) g)
      ((-A) ((NormedSpace.exp (t • (-A))) g)) t at h1'
    have heqF : (fun u : ℝ ↦ (NormedSpace.exp (u • (-A))) g) = F := by
      ext u; dsimp [F]; rw [show ((-(u : ℂ)) • A) = u • (-A) by ext1 v; simp; rfl]
    rw [heqF] at h1'
    refine h1'.congr_deriv ?_
    dsimp [F]; rw [show ((-(t : ℂ)) • A) = t • (-A) by ext1 v; simp; rfl]; simp
  let N : ℝ → ℝ := fun t ↦ ‖F t‖ ^ 2
  have hN_deriv : ∀ t : ℝ, HasDerivAt N (-2 * Complex.re ⟪F t, A (F t)⟫_ℂ) t := fun t ↦ by
    have hd := HasDerivAt.norm_sq (hderiv t)
    have hreal : @inner ℝ (intervalL2 0 b) _ (F t) (-(A (F t))) =
        Complex.re ⟪F t, -(A (F t))⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def, ← Complex.reCLM_apply,
        ← (Complex.reCLM).integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (F t) (-(A (F t))))]
      exact integral_congr_ae (.of_forall fun _ ↦ by
        simp [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im])
    exact (show 2 * @inner ℝ (intervalL2 0 b) _ (F t) (-(A (F t))) =
      -2 * Complex.re ⟪F t, A (F t)⟫_ℂ by rw [hreal, inner_neg_right, Complex.neg_re]; ring) ▸ hd
  have hle : N y ≤ N 0 := by
    by_cases hy0 : y = 0
    · subst hy0; rfl
    · exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 y)
        (fun t _ ↦ (hN_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hN_deriv t).hasDerivWithinAt)
        (fun t _ ↦ by linarith [re_inner_regInvPosCLM_nonneg hb hδ (F t)])
        ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  have hF0 : N 0 = ‖g‖ ^ 2 := by dsimp [N, F]; simp [NormedSpace.exp_zero]
  rw [hF0] at hle
  simpa [N, F, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

private lemma range_indefIntPosCLM_dense {b : ℝ} (hb : 0 < b) :
    Dense ((LinearMap.range (indefIntPosCLM 0 b).toLinearMap : Submodule ℂ (intervalL2 0 b)) :
      Set (intervalL2 0 b)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  ext g; simp only [Submodule.mem_bot, Submodule.mem_orthogonal]
  refine ⟨fun hg ↦ ?_, fun h ↦ by subst h; simp⟩
  have hker : indefIntNegCLM 0 b g = 0 := by
    rw [← adjoint_indefIntPosCLM]
    refine ext_inner_left ℂ fun h ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact hg _ (Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr ⟨h, rfl⟩))
  have hfun_ae : (fun x : ℝ ↦ ∫ t in x..b, (g : ℝ → ℂ) t) =ᵐ[intervalMeasure 0 b] 0 := by
    filter_upwards [coeFn_indefIntNegCLM 0 b g,
      show (indefIntNegCLM 0 b g : ℝ → ℂ) =ᵐ[intervalMeasure 0 b] 0 by
        rw [hker]; exact Lp.coeFn_zero ℂ 2 (intervalMeasure 0 b)] with x h1 h2
    rw [← indefIntNegFun_apply b (g : ℝ → ℂ) x, ← h1, h2]
  have hg_Ioc := intervalIntegrable_coeFn_L2 hb.le g
  have hG_cont : ContinuousOn (fun x : ℝ ↦ ∫ t in x..b, (g : ℝ → ℂ) t) (Icc 0 b) := by
    refine ((continuousOn_const (c := ∫ t in (0 : ℝ)..b, (g : ℝ → ℂ) t)).sub
      ((intervalIntegral.continuousOn_primitive_interval' hg_Ioc
        (by rw [uIcc_of_le hb.le]; exact ⟨le_rfl, hb.le⟩)).mono
        (by rw [uIcc_of_le hb.le]))).congr fun x hx ↦ ?_
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_Ioc.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le hb.le]; exact Icc_subset_Icc le_rfl hx.2))
      (hg_Ioc.mono_set (by
        rw [uIcc_of_le hx.2, uIcc_of_le hb.le]; exact Icc_subset_Icc hx.1 le_rfl))
    simp only [Pi.sub_apply]
    linear_combination hadd
  have hG_zero : EqOn (fun x : ℝ ↦ ∫ t in x..b, (g : ℝ → ℂ) t) (fun _ ↦ 0) (Icc 0 b) :=
    Measure.eqOn_Icc_of_ae_eq volume hb.ne
      (by rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]) hG_cont continuousOn_const
  have hF_zero : EqOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (g : ℝ → ℂ) t) (fun _ ↦ 0) (Icc 0 b) :=
    fun x hx ↦ by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_Ioc.mono_set (by
          rw [uIcc_of_le hx.1, uIcc_of_le hb.le]; exact Icc_subset_Icc le_rfl hx.2))
        (hg_Ioc.mono_set (by
          rw [uIcc_of_le hx.2, uIcc_of_le hb.le]; exact Icc_subset_Icc hx.1 le_rfl))
      have h0b : ∫ t in (0 : ℝ)..b, (g : ℝ → ℂ) t = 0 := hG_zero ⟨le_rfl, hb.le⟩
      have hxb : ∫ t in x..b, (g : ℝ → ℂ) t = 0 := hG_zero hx
      exact (eq_sub_of_add_eq hadd).trans (by rw [h0b, hxb, sub_zero])
  have hae : ∀ᵐ x ∂intervalMeasure 0 b, (g : ℝ → ℂ) x = (0 : ℂ) := by
    rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg_Ioc.ae_hasDerivAt_integral] with x hx_deriv hx_mem
    have hd := hx_deriv (by rw [uIcc_of_le hb.le]; exact ⟨hx_mem.1.le, hx_mem.2.le⟩) 0
      (by rw [uIcc_of_le hb.le]; exact ⟨le_rfl, hb.le⟩)
    have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) ((g : ℝ → ℂ) x) x :=
      hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx_mem.1 hx_mem.2)
        fun u hu ↦ (hF_zero ⟨hu.1.le, hu.2.le⟩).symm)
    exact hd0.unique (hasDerivAt_const x (0 : ℂ))
  refine Lp.ext ?_
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 (intervalMeasure 0 b)] with x hx hz
  exact hx.trans hz.symm

private lemma shiftPosCLM_indefIntPosCLM {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (h : intervalL2 0 b) :
    shiftPosCLM b t (indefIntPosCLM 0 b h) = indefIntPosCLM 0 b (shiftPosCLM b t h) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftPosCLM b t (indefIntPosCLM 0 b h),
    ae_shiftSub_of_ae ht (coeFn_indefIntPosCLM 0 b h),
    coeFn_indefIntPosCLM 0 b (shiftPosCLM b t h), ae_mem_interval0 b] with x h1 hsub h2 hx
  rw [h1, h2, indefIntPosFun_apply]
  have hae := ae_Ioc_of_ae_interval0 le_rfl hx.2.le (coeFn_shiftPosCLM b t h)
  rw [intervalIntegral.integral_of_le hx.1.le, setIntegral_congr_ae measurableSet_Ioc hae,
    ← intervalIntegral.integral_of_le hx.1.le]
  by_cases htx : t < x
  · have h_int : IntervalIntegrable
        (fun u : ℝ ↦ if 0 ≤ t ∧ t < u then (h : ℝ → ℂ) (u - t) else 0) volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
      exact ((intervalIntegrable_coeFn_L2 hb.le (shiftPosCLM b t h)).mono_set
        (by rw [uIcc_of_le hx.1.le, uIcc_of_le hb.le]; exact Icc_subset_Icc le_rfl hx.2.le)).1.congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr hae)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (h_int.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le hx.1.le]; exact Icc_subset_Icc le_rfl htx.le))
      (h_int.mono_set (by
        rw [uIcc_of_le htx.le, uIcc_of_le hx.1.le]; exact Icc_subset_Icc ht le_rfl))
    have hz1 : (∫ u in (0 : ℝ)..t, if 0 ≤ t ∧ t < u then (h : ℝ → ℂ) (u - t) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      exact (setIntegral_congr_ae measurableSet_Ioc (.of_forall fun u hu ↦
        show _ = (0 : ℂ) by simp [not_lt.mpr hu.2])).trans (by simp)
    have hz2 : (∫ u in t..x, if 0 ≤ t ∧ t < u then (h : ℝ → ℂ) (u - t) else 0) =
        ∫ u in t..x, (h : ℝ → ℂ) (u - t) := by
      rw [intervalIntegral.integral_of_le htx.le, intervalIntegral.integral_of_le htx.le]
      exact setIntegral_congr_ae measurableSet_Ioc (.of_forall fun u hu ↦ by simp [ht, hu.1])
    have hif : (if 0 ≤ t ∧ t < x then (indefIntPosCLM 0 b h : ℝ → ℂ) (x - t) else 0) =
        (indefIntPosCLM 0 b h : ℝ → ℂ) (x - t) := by simp [ht, htx]
    rw [hif, hsub htx, indefIntPosFun_apply, ← hsplit, hz1, zero_add, hz2,
      intervalIntegral.integral_comp_sub_right (h : ℝ → ℂ) t, sub_self]
  · have hz : (∫ u in (0 : ℝ)..x, if 0 ≤ t ∧ t < u then (h : ℝ → ℂ) (u - t) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hx.1.le]
      exact (setIntegral_congr_ae measurableSet_Ioc (.of_forall fun u hu ↦
        show _ = (0 : ℂ) by simp [not_lt.mpr (hu.2.trans (not_lt.mp htx))])).trans (by simp)
    simp [htx, hz]

private lemma indefIntPosCLM_sub_shiftPosCLM_eq_integral {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y)
    (h : intervalL2 0 b) :
    indefIntPosCLM 0 b h - shiftPosCLM b y (indefIntPosCLM 0 b h) =
      ∫ t in (0 : ℝ)..y, shiftPosCLM b (max 0 t) h := by
  let k : ℝ → ℂ := (Ioo 0 y).indicator 1
  have hk : MemLp k 2 (volume.restrict (Ioi 0)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 y)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hind : MemLp k 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (memLp_const 1)
    exact MemLp.mono_measure Measure.restrict_le_self hind
  have hconv_int : indefConvPosCLM b k hk h = ∫ t in (0 : ℝ)..y, shiftPosCLM b (max 0 t) h := by
    rw [indefConvPosCLM_apply]
    have heq : ∀ t : ℝ, k t • shiftPosCLM b t h =
        (Ioo 0 y).indicator (fun t ↦ shiftPosCLM b (max 0 t) h) t := fun t ↦ by
      by_cases ht : t ∈ Ioo 0 y
      · simp [k, ht, max_eq_right ht.1.le]
      · simp [k, ht]
    simp_rw [heq]; rw [setIntegral_indicator measurableSet_Ioo,
      show Ioi (0 : ℝ) ∩ Ioo 0 y = Ioo 0 y from inter_eq_right.2 fun _ ht ↦ ht.1,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy]
  rw [← hconv_int]; symm; refine Lp.ext ?_
  have hh_Ioc := intervalIntegrable_coeFn_L2 hb.le h
  filter_upwards [Lp.coeFn_sub (indefIntPosCLM 0 b h) (shiftPosCLM b y (indefIntPosCLM 0 b h)),
    coeFn_indefIntPosCLM 0 b h, coeFn_shiftPosCLM b y (indefIntPosCLM 0 b h),
    ae_shiftSub_of_ae hy (coeFn_indefIntPosCLM 0 b h), coeFn_indefConvPosCLM b k hk h,
    ae_mem_interval0 b] with x hsub hJ hS hJsub hC hx
  rw [hsub, Pi.sub_apply, hJ, hS, hC, indefIntPosFun_apply, indefConvPosFun_apply]
  by_cases hyx : y < x
  · have hxy0 : 0 ≤ x - y := sub_nonneg.mpr hyx.le
    have hxyx : x - y ≤ x := sub_le_self x hy
    have hh_x := hh_Ioc.mono_set
      (by rw [uIcc_of_le hx.1.le, uIcc_of_le hb.le]; exact Icc_subset_Icc le_rfl hx.2.le)
    have hk_int : IntervalIntegrable (fun s : ℝ ↦ k (x - s) * (h : ℝ → ℂ) s) volume 0 x :=
      hh_x.mono_fun (((measurable_one.indicator measurableSet_Ioo).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        (by rw [uIoc_of_le hx.1.le]; exact hh_x.1.1))
        (.of_forall fun s ↦ by dsimp [k]; rw [Set.indicator_apply]; split_ifs <;> simp)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hk_int.mono_set (by
        rw [uIcc_of_le hxy0, uIcc_of_le hx.1.le]; exact Icc_subset_Icc le_rfl hxyx))
      (hk_int.mono_set (by
        rw [uIcc_of_le hxyx, uIcc_of_le hx.1.le]; exact Icc_subset_Icc hxy0 le_rfl))
    have hz1 : (∫ s in (0 : ℝ)..(x - y), k (x - s) * (h : ℝ → ℂ) s) = 0 := by
      rw [intervalIntegral.integral_of_le hxy0, integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_congr_ae measurableSet_Ioo (.of_forall fun s hs ↦ show _ = (0 : ℂ) by
        simp [k, show x - s ∉ Ioo 0 y from fun hc ↦ by linarith [hs.2, hc.2]])).trans (by simp)
    have hz2 : (∫ s in (x - y)..x, k (x - s) * (h : ℝ → ℂ) s) =
        ∫ s in (x - y)..x, (h : ℝ → ℂ) s := by
      rw [intervalIntegral.integral_of_le hxyx, intervalIntegral.integral_of_le hxyx,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo (.of_forall fun s hs ↦ by
        simp [k, (⟨by linarith [hs.2], by linarith [hs.1]⟩ : x - s ∈ Ioo 0 y)])
    have hsplit_h := intervalIntegral.integral_add_adjacent_intervals
      (hh_Ioc.mono_set (by
        rw [uIcc_of_le hxy0, uIcc_of_le hb.le]; exact Icc_subset_Icc le_rfl (hxyx.trans hx.2.le)))
      (hh_Ioc.mono_set (by
        rw [uIcc_of_le hxyx, uIcc_of_le hb.le]; exact Icc_subset_Icc hxy0 hx.2.le))
    simp only [hy, hyx, and_self, ↓reduceIte, hJsub hyx, indefIntPosFun_apply, ← hsplit,
      hz1, zero_add, hz2]
    linear_combination hsplit_h
  · simp only [hyx, and_false, ↓reduceIte, sub_zero]
    rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_ae measurableSet_Ioo (.of_forall fun s hs ↦ by
      simp [k, (⟨by linarith [hs.2], by linarith [hs.1, not_lt.mp hyx]⟩ : x - s ∈ Ioo 0 y)])

/-- Strong convergence of $\exp(-y (\mathcal{J}^+ + \delta I)^{-1})$ to `shiftPosCLM b y` as
$\delta \to 0^+$. -/
theorem tendsto_exp_neg_regInvPosCLM_shiftPosCLM {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y)
    (g : intervalL2 0 b) :
    Tendsto (fun δ : ℝ ↦ NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)
      (𝓝[>] 0) (𝓝 (shiftPosCLM b y g)) := by
  let J := indefIntPosCLM 0 b
  have hcore : ∀ (h : intervalL2 0 b) {δ : ℝ}, 0 < δ →
      ‖shiftPosCLM b y (J (J h)) - NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) (J (J h))‖ ≤
        2 * δ * ‖h‖ * y := by
    intro h δ hδ
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [shiftPosCLM_zero, NormedSpace.exp_zero]
    · let A := regInvPosCLM b δ
      let toR : (intervalL2 0 b →L[ℂ] intervalL2 0 b) →L[ℝ]
          (intervalL2 0 b →L[ℝ] intervalL2 0 b) :=
        LinearMap.mkContinuous
          { toFun T := T.restrictScalars ℝ, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1
          fun T ↦ by
            simp only [one_mul]
            exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ T.le_opNorm v
      let E : ℝ → intervalL2 0 b →L[ℂ] intervalL2 0 b := fun t ↦ NormedSpace.exp ((y - t) • (-A))
      let U : ℝ → intervalL2 0 b :=
        fun t ↦ J (J h) - ∫ u in (0 : ℝ)..t, shiftPosCLM b (max 0 u) (J h)
      let Φ : ℝ → intervalL2 0 b := fun t ↦ E t (U t)
      have hcont_S : Continuous (fun u : ℝ ↦ shiftPosCLM b (max 0 u) (J h)) :=
        (continuousOn_shiftPosCLM_apply b (J h)).comp_continuous
          (continuous_const.max continuous_id) fun u ↦ le_max_left 0 u
      have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
          ((E t * A) (U t) + E t (-shiftPosCLM b (max 0 t) (J h))) t := fun t ↦ by
        have hsub_d : HasDerivAt (fun s : ℝ ↦ y - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub y
        have hE' := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) (y - t)).scomp t hsub_d
        have hE : HasDerivAt E (E t * A) t :=
          hE'.congr_deriv (by
            dsimp [E]; simp only [neg_smul, smul_neg, one_smul, mul_neg, neg_neg]
            congr 2; exact smul_neg (y - t) A)
        have hU : HasDerivAt U (-shiftPosCLM b (max 0 t) (J h)) t :=
          ((hcont_S.integral_hasStrictDerivAt 0 t).hasDerivAt).const_sub (J (J h))
        exact ((toR.hasFDerivAt.comp_hasDerivAt t hE).clm_apply hU)
      have hAJ : ∀ v : intervalL2 0 b, A (J v) - v = -(δ : ℂ) • A v := fun v ↦ by
        have hm := DFunLike.congr_fun (regInvPosCLM_mul_add (b := b) hδ.ne') v
        change A (J v + (δ : ℂ) • v) = v at hm
        rw [map_add, map_smul] at hm
        calc A (J v) - v = (A (J v) + (δ : ℂ) • A v) - v - (δ : ℂ) • A v := by abel
          _ = -(δ : ℂ) • A v := by rw [hm, sub_self, zero_sub, neg_smul]
      have hneg_smul : ∀ r : ℝ, r • (-A) = (-(r : ℂ)) • A := fun r ↦ by
        rw [smul_neg, neg_smul, ← Complex.coe_algebraMap, algebraMap_smul]
      have hbound : ∀ t ∈ Ico 0 y,
          ‖(E t * A) (U t) + E t (-shiftPosCLM b (max 0 t) (J h))‖ ≤ 2 * δ * ‖h‖ := by
        intro t ht
        have hUt : U t = shiftPosCLM b t (J (J h)) := by
          dsimp [U]; rw [← indefIntPosCLM_sub_shiftPosCLM_eq_integral hb ht.1 (J h), sub_sub_cancel]
        have hId : (E t * A) (U t) + E t (-shiftPosCLM b (max 0 t) (J h)) =
            ((- (δ : ℂ)) • E t (shiftPosCLM b t h - (δ : ℂ) • A (shiftPosCLM b t h))) := by
          change E t (A (U t)) + E t (-shiftPosCLM b (max 0 t) (J h)) = _
          rw [hUt, max_eq_right ht.1, map_neg, ← sub_eq_add_neg, ← map_sub,
            shiftPosCLM_indefIntPosCLM hb ht.1 (J h), hAJ (shiftPosCLM b t (J h)),
            shiftPosCLM_indefIntPosCLM hb ht.1 h]
          have h2' : A (J (shiftPosCLM b t h)) =
              shiftPosCLM b t h - (δ : ℂ) • A (shiftPosCLM b t h) := by
            rw [sub_eq_add_neg, ← neg_smul, add_comm]
            exact sub_eq_iff_eq_add.mp (hAJ (shiftPosCLM b t h))
          rw [h2', neg_smul, map_neg, map_smul, neg_smul]
        rw [hId, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        have hE_le : ‖E t‖ ≤ 1 := by
          rw [show E t = NormedSpace.exp ((-(y - t : ℝ) : ℂ) • A) by
            dsimp [E]; rw [hneg_smul (y - t)]]
          simpa using norm_exp_neg_regInvPosCLM_le hb.le hδ (sub_nonneg.mpr ht.2.le)
        have hS_le : ‖shiftPosCLM b t h‖ ≤ ‖h‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg h) (norm_shiftPosCLM_le b t))
        have hAS_le : ‖(δ : ℂ) • A (shiftPosCLM b t h)‖ ≤ ‖h‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
          exact (mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
            (mul_le_mul (norm_regInvPosCLM_le hb.le hδ) hS_le (norm_nonneg _)
              (inv_nonneg.mpr hδ.le))) hδ.le).trans_eq
            (by rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul])
        calc δ * ‖E t (shiftPosCLM b t h - (δ : ℂ) • A (shiftPosCLM b t h))‖
            ≤ δ * (1 * (‖h‖ + ‖h‖)) := mul_le_mul_of_nonneg_left
              (((E t).le_opNorm _).trans (mul_le_mul hE_le
                ((norm_sub_le _ _).trans (add_le_add hS_le hAS_le)) (norm_nonneg _) zero_le_one))
              hδ.le
          _ = 2 * δ * ‖h‖ := by ring
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t _ ↦ (hΦ_deriv t).hasDerivWithinAt) hbound y ⟨hy_pos.le, le_rfl⟩
      have hΦy : Φ y = shiftPosCLM b y (J (J h)) := by
        dsimp [Φ, E, U]; rw [sub_self, zero_smul, NormedSpace.exp_zero]
        change J (J h) - ∫ u in (0 : ℝ)..y, shiftPosCLM b (max 0 u) (J h) = _
        rw [← indefIntPosCLM_sub_shiftPosCLM_eq_integral hb hy_pos.le (J h), sub_sub_cancel]
      have hΦ0 : Φ 0 = NormedSpace.exp ((-(y : ℂ)) • A) (J (J h)) := by
        dsimp [Φ, E, U]; rw [sub_zero, intervalIntegral.integral_same, sub_zero, hneg_smul y]
      rw [hΦy, hΦ0, sub_zero] at hmvt; exact hmvt
  rw [Metric.tendsto_nhds]; intro ε hε
  have hdense := Metric.dense_iff.mp (range_indefIntPosCLM_dense hb)
  obtain ⟨_, hw₁_ball, ⟨u, rfl⟩⟩ := hdense g (ε / 6) (by positivity)
  obtain ⟨_, hw₂_ball, ⟨h, rfl⟩⟩ := hdense u ((ε / 6) / (‖J‖ + 1)) (by positivity)
  have hJJ_lt : ‖J (J h) - g‖ < ε / 3 := by
    have h1 : ‖J (J h) - J u‖ < ε / 6 := by
      rw [← map_sub]
      calc ‖J (J h - u)‖ ≤ (‖J‖ + 1) * ‖J h - u‖ :=
            (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        _ < (‖J‖ + 1) * ((ε / 6) / (‖J‖ + 1)) := mul_lt_mul_of_pos_left
            (by simpa [dist_eq_norm, norm_sub_rev] using hw₂_ball) (by positivity)
        _ = ε / 6 := mul_div_cancel₀ _ (by positivity)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add h1 (by simpa [dist_eq_norm, norm_sub_rev] using hw₁_ball)).trans_eq (by ring))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (ε / 3) / (2 * ‖h‖ * y + 1) by positivity)]
    with δ ⟨hδ0, hδ_lt⟩
  rw [dist_eq_norm]
  have h1 : ‖NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) (g - J (J h))‖ < ε / 3 :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (norm_exp_neg_regInvPosCLM_le hb.le hδ0 hy))).trans_lt (by rwa [norm_sub_rev])
  have h2 : ‖NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) (J (J h)) -
      shiftPosCLM b y (J (J h))‖ < ε / 3 := by
    rw [norm_sub_rev]
    exact (hcore h hδ0).trans_lt <| (show 2 * δ * ‖h‖ * y ≤ δ * (2 * ‖h‖ * y + 1) by
      nlinarith [norm_nonneg h]).trans_lt <|
      (mul_lt_mul_of_pos_right hδ_lt (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
  have h3 : ‖shiftPosCLM b y (J (J h) - g)‖ < ε / 3 :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_shiftPosCLM_le b y))).trans_lt hJJ_lt
  rw [show NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g - shiftPosCLM b y g =
      NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) (g - J (J h)) +
      (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) (J (J h)) - shiftPosCLM b y (J (J h))) +
      shiftPosCLM b y (J (J h) - g) by simp only [map_sub]; abel]
  exact norm_add₃_le.trans_lt ((add_lt_add (add_lt_add h1 h2) h3).trans_eq (by ring))

/-- Right half-plane Laplace transform $F(z) = \int_0^\infty f(t)\,e^{-t z}\,dt$ (Remark 2.7). -/
def halfLineLaplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), f y * Complex.exp (-(y : ℂ) * z)

theorem halfLineLaplace_def (f : ℝ → ℂ) :
    halfLineLaplace f = fun z ↦ ∫ y in Ioi (0 : ℝ), f y * Complex.exp (-(y : ℂ) * z) := rfl

@[simp, grind =]
theorem halfLineLaplace_apply (f : ℝ → ℂ) (z : ℂ) :
    halfLineLaplace f z = ∫ y in Ioi (0 : ℝ), f y * Complex.exp (-(y : ℂ) * z) := rfl

/-- Identification $\widehat{f^+}(i z) = F(z)$ relating the positive half-line Fourier transform on
$\{\mathrm{Im}\,w > 0\}$ to the Laplace transform on $\{\mathrm{Re}\,z > 0\}$. -/
theorem halfLineFourierPos_mul_I_eq_halfLineLaplace (f : ℝ → ℂ) (z : ℂ) :
    halfLineFourierPos f (Complex.I * z) = halfLineLaplace f z := by
  rw [halfLineFourierPos_apply, halfLineLaplace_apply]
  refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
  congr 2; rw [← mul_assoc, Complex.I_mul_I]; ring

/-- Identification $\widehat{f^-}(-i z) = F(z)$ relating the negative half-line Fourier transform on
$\{\mathrm{Im}\,w < 0\}$ to the Laplace transform on $\{\mathrm{Re}\,z > 0\}$. -/
theorem halfLineFourierNeg_mul_neg_I_eq_halfLineLaplace (f : ℝ → ℂ) (z : ℂ) :
    halfLineFourierNeg f (-Complex.I * z) = halfLineLaplace f z := by
  rw [halfLineFourierNeg_apply, halfLineLaplace_apply]
  refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
  congr 2
  calc -Complex.I * (-Complex.I * z) * (y : ℂ) = (Complex.I * Complex.I) * z * (y : ℂ) := by ring
    _ = -(y : ℂ) * z := by rw [Complex.I_mul_I]; ring

/-- Holomorphicity of `halfLineLaplace f` on the open right half-plane $\{\mathrm{Re}\,z > 0\}$
for $f \in L^2((0, \infty); \mathbb{C})$. -/
theorem differentiableOn_halfLineLaplace_of_memLp {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    DifferentiableOn ℂ (halfLineLaplace f) {z : ℂ | 0 < z.re} := by
  rw [show halfLineLaplace f = (halfLineFourierPos f) ∘ (fun z : ℂ ↦ Complex.I * z) by
    ext z; exact (halfLineFourierPos_mul_I_eq_halfLineLaplace f z).symm]
  exact (differentiableOn_halfLineFourierPos_of_memLp hf).comp
    ((differentiable_const Complex.I).mul differentiable_id).differentiableOn
    fun z hz ↦ by rw [Set.mem_ofPred_eq] at hz ⊢; simpa using hz

/-- Operational equivalence $F((\mathcal{J}^+ + \delta I)^{-1}) =
\widehat{f^+}(i / (\mathcal{J}^+ + \delta I))$ on $L^2((0, b); \mathbb{C})$ (Remark 2.7). -/
theorem holoCalc_halfLineLaplace_regInvPosCLM {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re} (halfLineLaplace f) (regInvPosCLM b δ) =
      regFourierOpPos b δ f := by
  let W : Set ℂ := {z : ℂ | 0 < z.re}; let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hW : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hTW : spectrum ℂ (regInvPosCLM b δ) ⊆ W := by
    rw [spectrum_regInvPosCLM hb hδ, singleton_subset_iff, Set.mem_ofPred_eq]
    simpa using inv_pos.mpr hδ
  have hcomp := ContinuousLinearMap.holoCalc_comp (T := regInvPosCLM b δ)
    (ψ := fun z : ℂ ↦ Complex.I * z) hW hU hTW (fun _ _ ↦
      ((differentiableAt_const Complex.I).mul differentiableAt_id).differentiableWithinAt)
    (fun z hz ↦ by dsimp [W, U] at hz ⊢; simpa using hz)
    (differentiableOn_halfLineFourierPos_of_memLp hf)
  have hI : ContinuousLinearMap.holoCalc W (fun z : ℂ ↦ Complex.I * z) (regInvPosCLM b δ) =
      Complex.I • regInvPosCLM b δ := by
    have hs := ContinuousLinearMap.holoCalc_smul W Complex.I id (regInvPosCLM b δ)
    rwa [ContinuousLinearMap.holoCalc_id hW hTW] at hs
  rw [regFourierOpPos_def, ← hI]
  exact (ContinuousLinearMap.holoCalc_congr hW hTW fun z _ ↦
    (halfLineFourierPos_mul_I_eq_halfLineLaplace f z).symm).trans hcomp.2

/-- Operational equivalence $F((\mathcal{J}^- + \delta I)^{-1}) =
\widehat{f^-}(-i / (\mathcal{J}^- + \delta I))$ on $L^2((0, b); \mathbb{C})$ (Remark 2.7). -/
theorem holoCalc_halfLineLaplace_regInvNegCLM {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re} (halfLineLaplace f) (regInvNegCLM b δ) =
      regFourierOpNeg b δ f := by
  let W : Set ℂ := {z : ℂ | 0 < z.re}; let V : Set ℂ := {w : ℂ | w.im < 0}
  have hW : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen V := isOpen_lt Complex.continuous_im continuous_const
  have hTW : spectrum ℂ (regInvNegCLM b δ) ⊆ W := by
    rw [spectrum_regInvNegCLM hb hδ, singleton_subset_iff, Set.mem_ofPred_eq]
    simpa using inv_pos.mpr hδ
  have hcomp := ContinuousLinearMap.holoCalc_comp (T := regInvNegCLM b δ)
    (ψ := fun z : ℂ ↦ (-Complex.I) * z) hW hV hTW (fun _ _ ↦
      ((differentiableAt_const (-Complex.I)).mul differentiableAt_id).differentiableWithinAt)
    (fun z hz ↦ by dsimp [W, V] at hz ⊢; simpa using hz)
    (differentiableOn_halfLineFourierNeg_of_memLp hf)
  have hI : ContinuousLinearMap.holoCalc W (fun z : ℂ ↦ (-Complex.I) * z) (regInvNegCLM b δ) =
      (-Complex.I) • regInvNegCLM b δ := by
    have hs := ContinuousLinearMap.holoCalc_smul W (-Complex.I) id (regInvNegCLM b δ)
    rwa [ContinuousLinearMap.holoCalc_id hW hTW] at hs
  rw [regFourierOpNeg_def, ← hI]
  exact (ContinuousLinearMap.holoCalc_congr hW hTW fun z _ ↦
    (halfLineFourierNeg_mul_neg_I_eq_halfLineLaplace f z).symm).trans hcomp.2

private lemma integrableOn_norm_mul_exp_neg_of_memLp {c : ℝ} (hc : 0 < c) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    IntegrableOn (fun y : ℝ ↦ ‖f y‖ * Real.exp (-c * y)) (Ioi 0) volume := by
  have hexp_L2 : MemLp (fun y : ℝ ↦ Real.exp (-c * y)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-c * y)).aestronglyMeasurable).2 ?_
    have heq : (fun y : ℝ ↦ Real.exp (-c * y) ^ 2) = fun y : ℝ ↦ Real.exp ((-2 * c) * y) := by
      ext y; rw [sq, ← Real.exp_add]; ring_nf
    rw [heq]; exact integrableOn_exp_mul_Ioi (by linarith) 0
  exact hf.norm.integrable_mul hexp_L2

private lemma regInvPos_riesz_circle {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ((regInvPosCLM b δ).toLinearMap.toPMap ⊤).IsSpectralCycle
        (spectrum ℂ (regInvPosCLM b δ)) (TauCeti.Contour.circleCycle (δ⁻¹ : ℂ) (2 * δ)⁻¹) ∧
      Metric.closedBall (δ⁻¹ : ℂ) (2 * δ)⁻¹ ⊆ {z : ℂ | 0 < z.re} ∧
      (∀ θ : ℝ, (2 * δ)⁻¹ ≤ (circleMap (δ⁻¹ : ℂ) (2 * δ)⁻¹ θ).re) ∧
      Continuous (fun θ : ℝ ↦ ((regInvPosCLM b δ).toLinearMap.toPMap ⊤).resolvent
        (circleMap (δ⁻¹ : ℂ) (2 * δ)⁻¹ θ)) ∧
      Continuous (deriv (circleMap (δ⁻¹ : ℂ) (2 * δ)⁻¹)) ∧
      ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ {z : ℂ | 0 < z.re} →
        ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re} φ (regInvPosCLM b δ) =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            ∫ θ in Icc 0 (2 * Real.pi), deriv (circleMap (δ⁻¹ : ℂ) (2 * δ)⁻¹) θ •
              (φ (circleMap (δ⁻¹ : ℂ) (2 * δ)⁻¹ θ) •
                ((regInvPosCLM b δ).toLinearMap.toPMap ⊤).resolvent
                  (circleMap (δ⁻¹ : ℂ) (2 * δ)⁻¹ θ)) := by
  let W : Set ℂ := {z : ℂ | 0 < z.re}
  have hW : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  let A := regInvPosCLM b δ
  let z₀ : ℂ := (δ⁻¹ : ℂ)
  let ρ : ℝ := (2 * δ)⁻¹
  have hρ : 0 < ρ := by positivity
  let C := TauCeti.Contour.circleCycle z₀ ρ
  have hiso : Metric.ball z₀ δ⁻¹ ∩ (A.toLinearMap.toPMap ⊤).spectrum = {z₀} := by
    rw [A.spectrum_toPMap_top, spectrum_regInvPosCLM hb hδ]
    exact inter_eq_right.mpr (singleton_subset_iff.mpr (Metric.mem_ball_self (inv_pos.mpr hδ)))
  have hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) C := by
    rw [spectrum_regInvPosCLM hb hδ]
    exact LinearPMap.isSpectralCycle_circleCycle hiso hρ
      (by dsimp [ρ]; rw [mul_inv]; linarith [inv_pos.mpr hδ])
  have hcball_re : ∀ z ∈ Metric.closedBall z₀ ρ, ρ ≤ z.re := fun z hz ↦ by
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have hre : |z.re - δ⁻¹| ≤ ρ := by simpa [z₀] using (Complex.abs_re_le_norm (z - z₀)).trans hz
    have h2 : ρ = δ⁻¹ / 2 := by dsimp [ρ]; ring
    linarith [(abs_le.mp hre).1]
  have hcball : Metric.closedBall z₀ ρ ⊆ W := fun z hz ↦ by
    rw [Set.mem_ofPred_eq]; exact hρ.trans_le (hcball_re z hz)
  have hre_ge : ∀ θ : ℝ, ρ ≤ (circleMap z₀ ρ θ).re := fun θ ↦
    hcball_re _ (circleMap_mem_closedBall z₀ hρ.le θ)
  have hCW : C.IsIn W := by
    rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hρ]
    exact Metric.sphere_subset_closedBall.trans hcball
  have hnull : C.IsNullHomologous W := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]; intro w hw
    refine TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ.le ?_
    by_contra! hle; exact hw (hcball hle)
  let Rθ : ℝ → intervalL2 0 b →L[ℂ] intervalL2 0 b :=
    fun θ ↦ (A.toLinearMap.toPMap ⊤).resolvent (circleMap z₀ ρ θ)
  have hRθ_cont : Continuous Rθ :=
    ((A.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
      (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet)).comp_continuous
      (continuous_circleMap z₀ ρ) fun θ ↦ by
        rw [TauCeti.Contour.Cycle.trace_circleCycle]; exact circleMap_mem_sphere' z₀ ρ θ
  have hd_cont : Continuous (deriv (circleMap z₀ ρ)) := by
    rw [funext (deriv_circleMap z₀ ρ)]; fun_prop
  refine ⟨hC, hcball, hre_ge, hRθ_cont, hd_cont, fun φ hφ ↦ ?_⟩
  rw [ContinuousLinearMap.holoCalc_eq_rieszIntegral hW hφ hC hCW hnull,
    LinearPMap.rieszIntegral_def, TauCeti.Contour.Cycle.integral_circleCycle,
    circleIntegral_def_Icc]
  rfl

private lemma regFourierOpPos_eq_integral_exp {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    regFourierOpPos b δ f g =
      ∫ y in Ioi (0 : ℝ), f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g) := by
  rw [← holoCalc_halfLineLaplace_regInvPosCLM hb hδ hf]
  let W : Set ℂ := {z : ℂ | 0 < z.re}
  let A := regInvPosCLM b δ
  let z₀ : ℂ := (δ⁻¹ : ℂ)
  let ρ : ℝ := (2 * δ)⁻¹
  have hρ : 0 < ρ := by positivity
  let Rθ : ℝ → intervalL2 0 b →L[ℂ] intervalL2 0 b :=
    fun θ ↦ (A.toLinearMap.toPMap ⊤).resolvent (circleMap z₀ ρ θ)
  obtain ⟨_, hcball, hre_ge, hRθ_cont, hd_cont, hhol⟩ := regInvPos_riesz_circle hb hδ
  have hhol_eq : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ W →
      (ContinuousLinearMap.holoCalc W φ A) g = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∫ θ in Icc 0 (2 * Real.pi),
          deriv (circleMap z₀ ρ) θ • (φ (circleMap z₀ ρ θ) • (Rθ θ g)) := fun φ hφ ↦ by
    rw [hhol φ hφ, smul_apply]; congr 1
    have hint : IntegrableOn (fun θ ↦ deriv (circleMap z₀ ρ) θ •
        (φ (circleMap z₀ ρ θ) • Rθ θ)) (Icc 0 (2 * Real.pi)) volume :=
      ContinuousOn.integrableOn_Icc (hd_cont.continuousOn.smul
        (((hφ.continuousOn.comp (continuous_circleMap z₀ ρ).continuousOn fun θ _ ↦
          hcball (circleMap_mem_closedBall z₀ hρ.le θ))).smul
          hRθ_cont.continuousOn))
    exact ((ContinuousLinearMap.apply ℂ (intervalL2 0 b) g).integral_comp_comm hint).symm
  rw [hhol_eq (halfLineLaplace f) (differentiableOn_halfLineLaplace_of_memLp hf)]
  let μ₁ := volume.restrict (Icc 0 (2 * Real.pi))
  let μ₂ := volume.restrict (Ioi (0 : ℝ))
  let Ψ : ℝ × ℝ → intervalL2 0 b := fun p ↦ f p.2 • (deriv (circleMap z₀ ρ) p.1 •
    (Complex.exp (-(p.2 : ℂ) * circleMap z₀ ρ p.1) • (Rθ p.1 g)))
  have hΨ2_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (circleMap z₀ ρ) p.1 •
      (Complex.exp (-(p.2 : ℂ) * circleMap z₀ ρ p.1) • (Rθ p.1 g))) :=
    (hd_cont.comp continuous_fst).smul (((Complex.continuous_ofReal.comp continuous_snd).neg.mul
      ((continuous_circleMap z₀ ρ).comp continuous_fst)).cexp.smul
      ((hRθ_cont.comp continuous_fst).clm_apply continuous_const))
  have hΨ_meas : AEStronglyMeasurable Ψ (μ₁.prod μ₂) :=
    hf.aestronglyMeasurable.comp_snd.smul hΨ2_cont.aestronglyMeasurable
  have hexp_le : ∀ θ : ℝ, ∀ y > (0 : ℝ),
      ‖Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ)‖ ≤ Real.exp (-ρ * y) := fun θ y hy ↦ by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    nlinarith [hre_ge θ]
  have hf_exp_int : Integrable (fun y : ℝ ↦ ‖f y‖ * Real.exp (-ρ * y)) μ₂ :=
    integrableOn_norm_mul_exp_neg_of_memLp hρ hf
  have hΨ_bound : ∀ θ : ℝ, ∀ y > (0 : ℝ),
      ‖Ψ (θ, y)‖ ≤ (‖deriv (circleMap z₀ ρ) θ‖ * ‖Rθ θ g‖) * (‖f y‖ * Real.exp (-ρ * y)) :=
    fun θ y hy ↦ by
      dsimp [Ψ]; rw [norm_smul, norm_smul, norm_smul]
      calc ‖f y‖ * (‖deriv (circleMap z₀ ρ) θ‖ *
              (‖Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ)‖ * ‖Rθ θ g‖))
          ≤ ‖f y‖ * (‖deriv (circleMap z₀ ρ) θ‖ * (Real.exp (-ρ * y) * ‖Rθ θ g‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hexp_le θ y hy) (norm_nonneg _)) (norm_nonneg _))
              (norm_nonneg _)
        _ = (‖deriv (circleMap z₀ ρ) θ‖ * ‖Rθ θ g‖) * (‖f y‖ * Real.exp (-ρ * y)) := by ring
  have hΨ_slice : ∀ θ : ℝ, Integrable (fun y ↦ Ψ (θ, y)) μ₂ := fun θ ↦
    Integrable.mono' (hf_exp_int.const_mul (‖deriv (circleMap z₀ ρ) θ‖ * ‖Rθ θ g‖))
      (hf.aestronglyMeasurable.smul
        (hΨ2_cont.comp (Continuous.prodMk_right θ)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hΨ_bound θ y hy)
  have hΨ_int : Integrable Ψ (μ₁.prod μ₂) := (integrable_prod_iff hΨ_meas).mpr
    ⟨.of_forall hΨ_slice, Integrable.mono'
      (((hd_cont.norm.mul (hRθ_cont.clm_apply continuous_const).norm).mul_const
        (∫ y, ‖f y‖ * Real.exp (-ρ * y) ∂μ₂)).integrableOn_Icc)
      hΨ_meas.norm.integral_prod_right' (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact (integral_mono_ae (hΨ_slice θ).norm (hf_exp_int.const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hΨ_bound θ y hy)).trans_eq
          (integral_const_mul _ _))⟩
  have hLHS : (∫ θ, deriv (circleMap z₀ ρ) θ •
      (halfLineLaplace f (circleMap z₀ ρ θ) • (Rθ θ g)) ∂μ₁) =
      ∫ θ, ∫ y, Ψ (θ, y) ∂μ₂ ∂μ₁ := by
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only; rw [halfLineLaplace_apply]
    set dθ := deriv (circleMap z₀ ρ) θ
    let L : ℂ →L[ℂ] intervalL2 0 b :=
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dθ • (Rθ θ g))
    have hf_exp : Integrable (fun y : ℝ ↦ f y * Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ)) μ₂ :=
      Integrable.mono' hf_exp_int (hf.aestronglyMeasurable.mul
        (((Complex.continuous_ofReal.neg.mul continuous_const).cexp).aestronglyMeasurable))
        ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hexp_le θ y hy) (norm_nonneg _))
    exact (show dθ • ((∫ y, f y * Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) ∂μ₂) • Rθ θ g) =
        L (∫ y, f y * Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) ∂μ₂) by
          simp [L, smul_comm dθ]).trans
      ((L.integral_comp_comm hf_exp).symm.trans (integral_congr_ae (.of_forall fun y ↦ by
        simp only [L, Ψ, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, mul_smul]
        rw [smul_comm (Complex.exp _)])))
  rw [hLHS, integral_integral_swap hΨ_int, ← integral_smul]
  refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y _ ↦ ?_)
  have hpull : (∫ θ, Ψ (θ, y) ∂μ₁) = f y • ∫ θ, deriv (circleMap z₀ ρ) θ •
      (Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) • (Rθ θ g)) ∂μ₁ := integral_smul (f y) _
  rw [hpull, smul_comm, ← hhol_eq (fun s ↦ Complex.exp (-(y : ℂ) * s))
    (((differentiable_const (-(y : ℂ))).mul differentiable_id).cexp).differentiableOn,
    holoCalc_exp_neg_regInvPosCLM hb hδ]

private lemma norm_exp_neg_regInvPosCLM_le_exp_tail {b δ y : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hy : 12 * b ≤ y) :
    ‖NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ)‖ ≤
      3 * (‖indefIntPosCLM 0 b‖ + δ) * b⁻¹ * Real.exp (-y / (8 * δ)) := by
  let J := indefIntPosCLM 0 b; let A := regInvPosCLM b δ
  let z₀ : ℂ := (δ⁻¹ : ℂ); let ρ : ℝ := (2 * δ)⁻¹
  have hρ : 0 < ρ := by positivity
  let C := TauCeti.Contour.circleCycle z₀ ρ
  let Rθ : ℝ → intervalL2 0 b →L[ℂ] intervalL2 0 b :=
    fun θ ↦ (A.toLinearMap.toPMap ⊤).resolvent (circleMap z₀ ρ θ)
  obtain ⟨hC, _, hre_ge, hRθ_cont, hd_cont, hhol⟩ := regInvPos_riesz_circle hb hδ
  have hexp_int : NormedSpace.exp ((-(y : ℂ)) • A) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∫ θ in Icc 0 (2 * Real.pi),
        deriv (circleMap z₀ ρ) θ • (Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) • Rθ θ) :=
    (holoCalc_exp_neg_regInvPosCLM hb hδ).symm.trans (hhol _
      (((differentiable_const (-(y : ℂ))).mul differentiable_id).cexp.differentiableOn))
  have hR_bound : ∀ θ : ℝ, ‖Rθ θ‖ ≤ 6 * (‖J‖ + δ) * Real.exp (3 * b / δ) := by
    intro θ
    set w : ℂ := circleMap z₀ ρ θ
    have hw_dist : ‖w - z₀‖ = ρ := by simp [w, abs_of_pos hρ]
    have hw_re : ρ ≤ w.re := hre_ge θ
    have hw_lower : ρ ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_lower; linarith
    have hw_upper : ‖w‖ ≤ 3 * ρ := by
      calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ = ρ + δ⁻¹ := by rw [hw_dist, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        _ = 3 * ρ := by dsimp [ρ]; ring
    set c : ℂ := (δ : ℂ) - w⁻¹
    have hc_eq : c = (δ : ℂ) * (w - z₀) * w⁻¹ := by
      dsimp [c, z₀]
      have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      field_simp [hw_ne, hδC]
    have hc_norm_ge : δ / 3 ≤ ‖c‖ := by
      rw [hc_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, hw_dist,
        norm_inv]
      have hwinv : (3 * ρ)⁻¹ ≤ ‖w‖⁻¹ := inv_anti₀ (hρ.trans_le hw_lower) hw_upper
      calc δ / 3 = δ * ρ * (3 * ρ)⁻¹ := by dsimp [ρ]; field_simp [hδ.ne']
        _ ≤ δ * ρ * ‖w‖⁻¹ := by gcongr
    have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc_norm_ge; linarith
    have hcinv_le : ‖c‖⁻¹ ≤ 3 / δ := by
      rw [inv_le_comm₀ (norm_pos_iff.mpr hc_ne) (by positivity), inv_div]
      exact hc_norm_ge
    let U : intervalL2 0 b →L[ℂ] intervalL2 0 b := (-c⁻¹) • J
    have hU_pow : ∀ m : ℕ, ‖U ^ m‖ ≤ (3 * b / δ) ^ m / (m.factorial : ℝ) := fun m ↦ by
      have hpow_eq : U ^ m = (-c⁻¹) ^ m • J ^ m := smul_pow (-c⁻¹) J m
      rw [hpow_eq, norm_smul, norm_pow, norm_neg, norm_inv]
      have hJm := norm_indefIntPosCLM_pow_le hb.le m; rw [sub_zero] at hJm
      calc ‖c‖⁻¹ ^ m * ‖J ^ m‖
          ≤ (3 / δ) ^ m * (b ^ m / (m.factorial : ℝ)) :=
            mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hcinv_le m) hJm
              (norm_nonneg _) (by positivity)
        _ = (3 * b / δ) ^ m / (m.factorial : ℝ) := by rw [div_pow, div_pow, mul_pow]; ring
    have hsum : Summable (fun m : ℕ ↦ U ^ m) :=
      Summable.of_norm_bounded (Real.summable_pow_div_factorial (3 * b / δ)) hU_pow
    let S : intervalL2 0 b →L[ℂ] intervalL2 0 b := ∑' m : ℕ, U ^ m
    have hsum_norm : Summable (fun m : ℕ ↦ ‖U ^ m‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hU_pow
        (Real.summable_pow_div_factorial (3 * b / δ))
    have hS_norm : ‖S‖ ≤ Real.exp (3 * b / δ) := by
      refine (norm_tsum_le_tsum_norm hsum_norm).trans
        ((Summable.tsum_le_tsum hU_pow hsum_norm
          (Real.summable_pow_div_factorial (3 * b / δ))).trans_eq ?_)
      rw [Real.exp_eq_exp_ℝ, congrFun NormedSpace.exp_eq_tsum_div (3 * b / δ)]
    have hUS1 : (1 - U) * S = 1 := by
      have hs0 : HasSum (fun m : ℕ ↦ U ^ m) S := hsum.hasSum
      have hs1 : HasSum (fun m : ℕ ↦ U ^ (m + 1)) (U * S) := by
        simpa [pow_succ'] using hs0.mul_left U
      have hsub : HasSum (fun m : ℕ ↦ U ^ m - U ^ (m + 1)) (S - U * S) := hs0.sub hs1
      have hshift : HasSum (fun m : ℕ ↦ U ^ (m + 1)) (S - 1) := by
        have h := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ U ^ m) 1).mpr hsum.hasSum
        simpa only [Finset.sum_range_one, pow_zero] using h
      have hsub' : HasSum (fun m : ℕ ↦ U ^ m - U ^ (m + 1)) 1 := by
        simpa [sub_sub_cancel_left] using hs0.sub hshift
      calc (1 - U) * S = S - U * S := sub_mul 1 U S
        _ = 1 := hsub.unique hsub'
    let Rw : intervalL2 0 b →L[ℂ] intervalL2 0 b := (w⁻¹ * c⁻¹) • ((J + (δ : ℂ) • 1) * S)
    have h1U_eq : c • (1 - U) = c • (1 : intervalL2 0 b →L[ℂ] intervalL2 0 b) + J := by
      ext1 v; simp [U, sub_eq_add_neg, smul_add, smul_smul, mul_inv_cancel₀ hc_ne]
    have hwA_fac : (algebraMap ℂ (intervalL2 0 b →L[ℂ] intervalL2 0 b) w - A) *
        (J + (δ : ℂ) • 1) = w • (c • (1 : intervalL2 0 b →L[ℂ] intervalL2 0 b) + J) := by
      rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      change w • (J + (δ : ℂ) • 1) - regInvPosCLM b δ * (indefIntPosCLM 0 b + (δ : ℂ) • 1) = _
      rw [regInvPosCLM_mul_add hδ.ne']; ext1 v
      change w • (J v + (δ : ℂ) • v) - v = w • ((((δ : ℂ) - w⁻¹) • v) + J v)
      rw [smul_add, smul_add, sub_smul, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hw_ne,
        one_smul]; abel
    have hRwL : (algebraMap ℂ (intervalL2 0 b →L[ℂ] intervalL2 0 b) w - A) * Rw = 1 := by
      calc (algebraMap ℂ _ w - A) * Rw
          = (w⁻¹ * c⁻¹) • (((algebraMap ℂ _ w - A) * (J + (δ : ℂ) • 1)) * S) := by
              dsimp [Rw]; rw [mul_smul_comm, mul_assoc]
        _ = ((w⁻¹ * c⁻¹) * w) • ((c • (1 - U)) * S) := by
              rw [hwA_fac, h1U_eq, smul_mul_assoc, smul_smul]
        _ = (c⁻¹ * c) • ((1 - U) * S) := by
              rw [mul_right_comm w⁻¹ c⁻¹ w, inv_mul_cancel₀ hw_ne, one_mul, smul_mul_assoc,
                smul_smul]
        _ = 1 := by rw [inv_mul_cancel₀ hc_ne, one_smul, hUS1]
    have hRwR : Rw * (algebraMap ℂ (intervalL2 0 b →L[ℂ] intervalL2 0 b) w - A) = 1 := by
      have hcommA : (algebraMap ℂ (intervalL2 0 b →L[ℂ] intervalL2 0 b) w - A) *
          (J + (δ : ℂ) • 1) =
          (J + (δ : ℂ) • 1) * (algebraMap ℂ (intervalL2 0 b →L[ℂ] intervalL2 0 b) w - A) := by
        rw [sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          mul_smul_comm, mul_one]; congr 1
        change regInvPosCLM b δ * (indefIntPosCLM 0 b + (δ : ℂ) • 1) =
          (indefIntPosCLM 0 b + (δ : ℂ) • 1) * regInvPosCLM b δ
        rw [regInvPosCLM_mul_add hδ.ne', add_mul_regInvPosCLM hδ.ne']
      have hcomm_J : Commute A J := by
        change A * J = J * A
        have h1 : (J + (δ : ℂ) • 1) * A = 1 := add_mul_regInvPosCLM hδ.ne'
        have h2 : A * (J + (δ : ℂ) • 1) = 1 := regInvPosCLM_mul_add hδ.ne'
        rw [add_mul, smul_mul_assoc, one_mul] at h1
        rw [mul_add, mul_smul_comm, mul_one] at h2
        exact add_right_cancel (h2.trans h1.symm)
      have hcommAS : (algebraMap ℂ (intervalL2 0 b →L[ℂ] intervalL2 0 b) w - A) * S =
          S * (algebraMap ℂ (intervalL2 0 b →L[ℂ] intervalL2 0 b) w - A) := by
        rw [sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          mul_smul_comm, mul_one]; congr 1
        have hpow_A : ∀ m : ℕ, A * U ^ m = U ^ m * A := fun m ↦ by
          rw [smul_pow, mul_smul_comm, smul_mul_assoc, (hcomm_J.pow_right m).eq]
        have hsL := (hsum.hasSum).mul_left A; simp_rw [hpow_A] at hsL
        exact hsL.unique ((hsum.hasSum).mul_right A)
      calc Rw * (algebraMap ℂ _ w - A)
          = (w⁻¹ * c⁻¹) • ((J + (δ : ℂ) • 1) * (S * (algebraMap ℂ _ w - A))) := by
              dsimp [Rw]; rw [smul_mul_assoc, mul_assoc]
        _ = (w⁻¹ * c⁻¹) • (((algebraMap ℂ _ w - A) * (J + (δ : ℂ) • 1)) * S) := by
              rw [← hcommAS, ← mul_assoc, hcommA]
        _ = (algebraMap ℂ _ w - A) * Rw := by dsimp [Rw]; rw [mul_smul_comm, mul_assoc]
        _ = 1 := hRwL
    have hwR := (A.mem_resolventSet_toPMap_top_iff w).mp
      (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet (by
        rw [TauCeti.Contour.Cycle.trace_circleCycle]; exact circleMap_mem_sphere' z₀ ρ θ))
    have hR_eq : Rθ θ = Rw := by
      have hres := A.resolvent_toPMap_top hwR; change Rθ θ = _ at hres
      rw [hres, _root_.resolvent]; exact Ring.inverse_unit ⟨_, _, hRwL, hRwR⟩
    rw [hR_eq]; dsimp [Rw]; rw [norm_smul, norm_mul, norm_inv, norm_inv]
    have hwinv_le : ‖w‖⁻¹ ≤ 2 * δ :=
      (inv_le_comm₀ (norm_pos_iff.mpr hw_ne) (by positivity)).mpr hw_lower
    have hJδ_le : ‖J + (δ : ℂ) • (1 : intervalL2 0 b →L[ℂ] intervalL2 0 b)‖ ≤ ‖J‖ + δ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact mul_le_of_le_one_right hδ.le
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp)
    calc ‖w‖⁻¹ * ‖c‖⁻¹ * ‖(J + (δ : ℂ) • 1) * S‖
        ≤ (2 * δ) * (3 / δ) * ((‖J‖ + δ) * Real.exp (3 * b / δ)) :=
          mul_le_mul (mul_le_mul hwinv_le hcinv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
            ((norm_mul_le _ _).trans (mul_le_mul hJδ_le hS_norm (norm_nonneg _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = 6 * (‖J‖ + δ) * Real.exp (3 * b / δ) := by field_simp [hδ.ne']; ring
  let M : ℝ := ρ * (Real.exp (-y / (2 * δ)) * (6 * (‖J‖ + δ) * Real.exp (3 * b / δ)))
  have hM_nn : 0 ≤ M := by positivity
  have hint_norm : ‖∫ θ in Icc 0 (2 * Real.pi),
      deriv (circleMap z₀ ρ) θ • (Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) • Rθ θ)‖ ≤
      M * (2 * Real.pi) := by
    have hpt : ∀ θ ∈ Icc 0 (2 * Real.pi),
        ‖deriv (circleMap z₀ ρ) θ • (Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) • Rθ θ)‖ ≤ M := by
      intro θ _
      rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero,
        abs_of_pos hρ, Complex.norm_I, mul_one, Complex.norm_exp]
      have hexp_pt : Real.exp (-(y : ℂ) * circleMap z₀ ρ θ).re ≤ Real.exp (-y / (2 * δ)) := by
        refine Real.exp_le_exp.mpr ?_
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have h1 : y * ρ ≤ y * (circleMap z₀ ρ θ).re :=
          mul_le_mul_of_nonneg_left (hre_ge θ) (by linarith)
        have h2 : -(y * ρ) = -y / (2 * δ) := by dsimp [ρ]; ring
        linarith
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hexp_pt (hR_bound θ) (norm_nonneg _) (Real.exp_nonneg _)) hρ.le
    have hexp_c : Continuous (fun θ : ℝ ↦ Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ)) :=
      ((continuous_const.mul (continuous_circleMap z₀ ρ)).cexp)
    calc ‖∫ θ in Icc 0 (2 * Real.pi),
            deriv (circleMap z₀ ρ) θ • (Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) • Rθ θ)‖
        ≤ ∫ θ in Icc 0 (2 * Real.pi),
            ‖deriv (circleMap z₀ ρ) θ • (Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) • Rθ θ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc 0 (2 * Real.pi), M :=
          setIntegral_mono_on
            (ContinuousOn.integrableOn_Icc
              (hd_cont.continuousOn.smul (hexp_c.continuousOn.smul hRθ_cont.continuousOn)).norm)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
      _ = M * (2 * Real.pi) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hraw : ‖NormedSpace.exp ((-(y : ℂ)) • A)‖ ≤
      3 * (‖J‖ + δ) * δ⁻¹ * Real.exp (-(y - 6 * b) / (2 * δ)) := by
    rw [hexp_int, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in Icc 0 (2 * Real.pi),
            deriv (circleMap z₀ ρ) θ • (Complex.exp (-(y : ℂ) * circleMap z₀ ρ θ) • Rθ θ)‖
        ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = M := by field_simp [hpi_ne]
      _ = 3 * (‖J‖ + δ) * δ⁻¹ * (Real.exp (-y / (2 * δ)) * Real.exp (3 * b / δ)) := by
          dsimp [M, ρ]; field_simp [hδ.ne']; ring
      _ = 3 * (‖J‖ + δ) * δ⁻¹ * Real.exp (-(y - 6 * b) / (2 * δ)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hexp_split : Real.exp (-(y - 6 * b) / (2 * δ)) ≤
      Real.exp (-b / δ) * Real.exp (-y / (8 * δ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiff : (-b / δ + -y / (8 * δ)) - (-(y - 6 * b) / (2 * δ)) =
        (3 * y - 32 * b) / (8 * δ) := by field_simp [hδ.ne']; ring
    have hnn : 0 ≤ (3 * y - 32 * b) / (8 * δ) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hbδ_le : δ⁻¹ * Real.exp (-b / δ) ≤ b⁻¹ := by
    have h1 : b / δ ≤ Real.exp (b / δ) := (le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (b / δ))
    have h2 : (b / δ) * Real.exp (-b / δ) ≤ 1 := by
      calc (b / δ) * Real.exp (-b / δ) ≤ Real.exp (b / δ) * Real.exp (-b / δ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    calc δ⁻¹ * Real.exp (-b / δ) = b⁻¹ * ((b / δ) * Real.exp (-b / δ)) := by
          field_simp [hb.ne', hδ.ne']
      _ ≤ b⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hb.le)
      _ = b⁻¹ := mul_one _
  calc ‖NormedSpace.exp ((-(y : ℂ)) • A)‖
      ≤ 3 * (‖J‖ + δ) * δ⁻¹ * Real.exp (-(y - 6 * b) / (2 * δ)) := hraw
    _ ≤ 3 * (‖J‖ + δ) * δ⁻¹ * (Real.exp (-b / δ) * Real.exp (-y / (8 * δ))) :=
        mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = 3 * (‖J‖ + δ) * (δ⁻¹ * Real.exp (-b / δ)) * Real.exp (-y / (8 * δ)) := by ring
    _ ≤ 3 * (‖J‖ + δ) * b⁻¹ * Real.exp (-y / (8 * δ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbδ_le (by positivity)) (Real.exp_nonneg _)

private lemma integral_Ici_exp_neg_div_sq_le {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    IntegrableOn (fun y : ℝ ↦ (Real.exp (-y / (8 * δ))) ^ 2) (Ici (12 * b)) volume ∧
      (∫ y in Ici (12 * b), (Real.exp (-y / (8 * δ))) ^ 2) ≤ 4 * δ := by
  let c : ℝ := (4 * δ)⁻¹
  have hc : 0 < c := by positivity
  have hfun : (fun y : ℝ ↦ (Real.exp (-y / (8 * δ))) ^ 2) = fun y : ℝ ↦ Real.exp (-c * y) := by
    ext y; rw [sq, ← Real.exp_add]; congr 1; dsimp [c]; field_simp [hδ.ne']; ring
  rw [hfun, integral_Ici_eq_integral_Ioi]
  have hint : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * y)) (Ioi (12 * b)) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) (12 * b)
  refine ⟨hint.congr_set_ae Ioi_ae_eq_Ici.symm, ?_⟩
  have hd : ∀ y ∈ Ici (12 * b),
      HasDerivAt (fun t : ℝ ↦ -c⁻¹ * Real.exp (-c * t)) (Real.exp (-c * y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) y := by
      simpa using (hasDerivAt_id y).const_mul (-c)
    refine (h1.exp.const_mul (-c⁻¹)).congr_deriv ?_
    calc -c⁻¹ * (Real.exp (-c * y) * -c) = (c * c⁻¹) * Real.exp (-c * y) := by ring
      _ = Real.exp (-c * y) := by rw [mul_inv_cancel₀ hc.ne', one_mul]
  have htend : Tendsto (fun t : ℝ ↦ -c⁻¹ * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-c⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend, zero_sub, neg_mul, neg_neg]
  have hexp_le : Real.exp (-c * (12 * b)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc c⁻¹ * Real.exp (-c * (12 * b)) ≤ c⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hc.le)
    _ = 4 * δ := by dsimp [c]; rw [mul_one, inv_inv]

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu2 : Integrable (fun y ↦ u y ^ 2) μ) (hv2 : Integrable (fun y ↦ v y ^ 2) μ)
    (huv : Integrable (fun y ↦ u y * v y) μ) :
    ∫ y, u y * v y ∂μ ≤ Real.sqrt (∫ y, u y ^ 2 ∂μ) * Real.sqrt (∫ y, v y ^ 2 ∂μ) := by
  set Iu : ℝ := ∫ y, u y ^ 2 ∂μ; set Iv : ℝ := ∫ y, v y ^ 2 ∂μ
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun _ ↦ sq_nonneg _
  have hIv_nn : 0 ≤ Iv := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hIu0 : Iu = 0
  · rw [hIu0, Real.sqrt_zero, zero_mul]
    have hu_ae : u =ᵐ[μ] 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu2).mp hIu0).mono
        fun _ hy ↦ sq_eq_zero_iff.mp hy
    have huv_ae : (fun y ↦ u y * v y) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hu_ae.mono fun y (hy : u y = 0) ↦ by dsimp only; rw [hy, zero_mul]
    rw [integral_congr_ae huv_ae]; simp
  · by_cases hIv0 : Iv = 0
    · rw [hIv0, Real.sqrt_zero, mul_zero]
      have hv_ae : v =ᵐ[μ] 0 :=
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv2).mp hIv0).mono
          fun _ hy ↦ sq_eq_zero_iff.mp hy
      have huv_ae : (fun y ↦ u y * v y) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        hv_ae.mono fun y (hy : v y = 0) ↦ by dsimp only; rw [hy, mul_zero]
      rw [integral_congr_ae huv_ae]; simp
    · have hIu_pos : 0 < Iu := lt_of_le_of_ne hIu_nn (Ne.symm hIu0)
      have hIv_pos : 0 < Iv := lt_of_le_of_ne hIv_nn (Ne.symm hIv0)
      let t : ℝ := Real.sqrt Iv / Real.sqrt Iu
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hIv_pos) (Real.sqrt_pos.mpr hIu_pos)
      have hpt : ∀ y : ℝ, 2 * (u y * v y) ≤ t * u y ^ 2 + t⁻¹ * v y ^ 2 := fun y ↦ by
        have hsq : 0 ≤ (Real.sqrt t * u y - (Real.sqrt t)⁻¹ * v y) ^ 2 := sq_nonneg _
        have hexpand : (Real.sqrt t * u y - (Real.sqrt t)⁻¹ * v y) ^ 2 =
            t * u y ^ 2 + t⁻¹ * v y ^ 2 - 2 * (u y * v y) := by
          calc (Real.sqrt t * u y - (Real.sqrt t)⁻¹ * v y) ^ 2
              = (Real.sqrt t ^ 2) * u y ^ 2 + ((Real.sqrt t)⁻¹ ^ 2) * v y ^ 2 -
                  2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (u y * v y) := by ring
            _ = t * u y ^ 2 + t⁻¹ * v y ^ 2 - 2 * (u y * v y) := by
                  rw [Real.sq_sqrt ht.le, inv_pow, Real.sq_sqrt ht.le,
                    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ht), mul_one]
        linarith
      have hint_le : 2 * ∫ y, u y * v y ∂μ ≤ t * Iu + t⁻¹ * Iv := by
        rw [← integral_const_mul]
        refine (integral_mono_ae (huv.const_mul 2)
          ((hu2.const_mul t).add (hv2.const_mul t⁻¹)) (.of_forall hpt)).trans_eq ?_
        change ∫ x, (t * u x ^ 2 + t⁻¹ * v x ^ 2) ∂μ = t * Iu + t⁻¹ * Iv
        rw [integral_add (hu2.const_mul t) (hv2.const_mul t⁻¹),
          integral_const_mul, integral_const_mul]
      have halg : t * Iu + t⁻¹ * Iv = 2 * (Real.sqrt Iu * Real.sqrt Iv) := by
        dsimp [t]
        have hsIu : Real.sqrt Iu ≠ 0 := Real.sqrt_ne_zero'.mpr hIu_pos
        have hsIv : Real.sqrt Iv ≠ 0 := Real.sqrt_ne_zero'.mpr hIv_pos
        rw [inv_div]
        calc (Real.sqrt Iv / Real.sqrt Iu) * Iu + (Real.sqrt Iu / Real.sqrt Iv) * Iv
            = (Real.sqrt Iv / Real.sqrt Iu) * (Real.sqrt Iu ^ 2) +
                (Real.sqrt Iu / Real.sqrt Iv) * (Real.sqrt Iv ^ 2) := by
              rw [Real.sq_sqrt hIu_nn, Real.sq_sqrt hIv_nn]
          _ = 2 * (Real.sqrt Iu * Real.sqrt Iv) := by field_simp [hsIu, hsIv]; ring
      linarith

/-- **Forward operational convolution identity (Theorem 2.5)**: for $0 < b$,
$f \in L^2((0, \infty); \mathbb{C})$, and $g \in L^2((0, b); \mathbb{C})$,
$\widehat{f^+}(i / (\mathcal{J}^+ + \delta I)) g \to (f *^+ g)$ in $L^2((0, b); \mathbb{C})$ as
$\delta \to 0^+$. -/
theorem tendsto_regFourierOpPos_indefConvPosCLM {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    Tendsto (fun δ : ℝ ↦ regFourierOpPos b δ f g) (𝓝[>] 0) (𝓝 (indefConvPosCLM b f hf g)) := by
  have heq : (fun δ : ℝ ↦ regFourierOpPos b δ f g) =ᶠ[𝓝[>] 0]
      fun δ ↦ ∫ y in Ioi (0 : ℝ),
        f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      regFourierOpPos_eq_integral_exp hb hδ hf g
  rw [tendsto_congr' heq, indefConvPosCLM_apply]
  have h12b : (0 : ℝ) < 12 * b := by positivity
  have hunion : Ioi (0 : ℝ) = Ioo 0 (12 * b) ∪ Ici (12 * b) := (Set.Ioo_union_Ici_eq_Ioi h12b).symm
  have hdisj : Disjoint (Ioo 0 (12 * b)) (Ici (12 * b)) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ not_le.mpr hx.2 hy
  have hfin_head : IsFiniteMeasure (volume.restrict (Ioo 0 (12 * b))) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf_head : IntegrableOn f (Ioo 0 (12 * b)) volume :=
    (MemLp.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hf).integrable
      one_le_two
  have hcont_exp : ∀ δ : ℝ, Continuous (fun y : ℝ ↦
      NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g) := fun δ ↦ by
    have hexp_c : Continuous (fun z : ℂ ↦ NormedSpace.exp (z • (-regInvPosCLM b δ))) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-regInvPosCLM b δ) z).continuousAt
    have heq' : (fun y : ℝ ↦ NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g) =
        fun y : ℝ ↦ (NormedSpace.exp ((y : ℂ) • (-regInvPosCLM b δ))) g := by
      ext y; rw [smul_neg, neg_smul]
    rw [heq']; exact (hexp_c.comp Complex.continuous_ofReal).clm_apply continuous_const
  have hhead_tendsto : Tendsto (fun δ : ℝ ↦ ∫ y in Ioo 0 (12 * b),
      f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)) (𝓝[>] 0)
      (𝓝 (∫ y in Ioo 0 (12 * b), f y • shiftPosCLM b y g)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖ * ‖g‖) ?_ ?_
      (hf_head.norm.mul_const ‖g‖) ?_
    · filter_upwards [self_mem_nhdsWithin] with δ _
      exact hf_head.aestronglyMeasurable.smul (hcont_exp δ).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg g)
          (norm_exp_neg_regInvPosCLM_le hb.le hδ hy.1.le))) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact (tendsto_exp_neg_regInvPosCLM_shiftPosCLM hb hy.1.le g).const_smul (f y)
  have htail_rhs : (∫ y in Ici (12 * b), f y • shiftPosCLM b y g) = 0 := by
    have h0 : EqOn (fun y : ℝ ↦ f y • shiftPosCLM b y g) (fun _ ↦ (0 : intervalL2 0 b))
        (Ici (12 * b)) := fun y hy ↦ by
      dsimp only; rw [shiftPosCLM_eq_zero_of_le (by linarith [mem_Ici.mp hy])]; simp
    rw [setIntegral_congr_fun measurableSet_Ici h0]; simp
  have hf_sq_int : Integrable (fun y : ℝ ↦ ‖f y‖ ^ 2) (volume.restrict (Ici (12 * b))) := by
    have hmem : MemLp f 2 (volume.restrict (Ici (12 * b))) :=
      MemLp.mono_measure (Measure.restrict_mono (Ici_subset_Ioi.mpr h12b) le_rfl) hf
    exact hmem.integrable_norm_pow (by norm_num)
  let C₀ : ℝ := 3 * (‖indefIntPosCLM 0 b‖ + 1) * b⁻¹
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have htail_int : ∀ {δ : ℝ}, 0 < δ → IntegrableOn (fun y : ℝ ↦
      f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)) (Ici (12 * b)) volume := by
    intro δ hδ
    have h1 := integrableOn_norm_mul_exp_neg_of_memLp
      (inv_pos.mpr (by positivity : (0 : ℝ) < 8 * δ)) hf
    have h2 := h1.mono_set (Ici_subset_Ioi.mpr h12b)
    let K : ℝ := 3 * (‖indefIntPosCLM 0 b‖ + δ) * b⁻¹ * ‖g‖
    refine Integrable.mono' (h2.const_mul K)
      ((hf.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Ici_subset_Ioi.mpr h12b) le_rfl)).smul
        (hcont_exp δ).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ici).mono fun y hy ↦ ?_)
    rw [norm_smul]
    calc ‖f y‖ * ‖NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g‖
        ≤ ‖f y‖ * (‖NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ)‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ g) (norm_nonneg _)
      _ ≤ ‖f y‖ * ((3 * (‖indefIntPosCLM 0 b‖ + δ) * b⁻¹ * Real.exp (-y / (8 * δ))) * ‖g‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_exp_neg_regInvPosCLM_le_exp_tail hb hδ hy)
              (norm_nonneg g)) (norm_nonneg _)
      _ = K * (‖f y‖ * Real.exp (-(8 * δ)⁻¹ * y)) := by
          dsimp [K]
          have hexp_eq : -y / (8 * δ) = -(8 * δ)⁻¹ * y := by rw [div_eq_mul_inv]; ring
          rw [hexp_eq]; ring
  have htail_bound : ∀ δ ∈ Ioo (0 : ℝ) 1,
      ‖∫ y in Ici (12 * b), f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)‖ ≤
        C₀ * ‖g‖ * Real.sqrt (∫ y in Ici (12 * b), ‖f y‖ ^ 2) * Real.sqrt (4 * δ) := by
    intro δ ⟨hδ0, hδ1⟩
    obtain ⟨hexp_sq_int, hexp_sq_le⟩ := integral_Ici_exp_neg_div_sq_le hb hδ0
    have h1 := integrableOn_norm_mul_exp_neg_of_memLp
      (inv_pos.mpr (by positivity : (0 : ℝ) < 8 * δ)) hf
    have h2 := h1.mono_set (Ici_subset_Ioi.mpr h12b)
    have h2_eq : IntegrableOn (fun y : ℝ ↦ ‖f y‖ * Real.exp (-y / (8 * δ)))
        (Ici (12 * b)) volume := by
      refine h2.congr_fun (fun y _ ↦ ?_) measurableSet_Ici
      dsimp only
      have hexp_eq : -(8 * δ)⁻¹ * y = -y / (8 * δ) := by rw [div_eq_mul_inv]; ring
      rw [hexp_eq]
    have hint_prod : IntegrableOn
        (fun y : ℝ ↦ ‖f y‖ * (C₀ * ‖g‖ * Real.exp (-y / (8 * δ)))) (Ici (12 * b)) volume :=
      IntegrableOn.congr_fun (h2_eq.const_mul (C₀ * ‖g‖))
        (fun y _ ↦ by ring) measurableSet_Ici
    have hpt_tail : ∀ y ∈ Ici (12 * b),
        ‖f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)‖ ≤
          ‖f y‖ * (C₀ * ‖g‖ * Real.exp (-y / (8 * δ))) := fun y hy ↦ by
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        (norm_nonneg _)
      have hle1 := norm_exp_neg_regInvPosCLM_le_exp_tail hb hδ0 hy
      have hle2 : 3 * (‖indefIntPosCLM 0 b‖ + δ) * b⁻¹ ≤ C₀ := by
        dsimp [C₀]; gcongr
      calc ‖NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ)‖ * ‖g‖
          ≤ (C₀ * Real.exp (-y / (8 * δ))) * ‖g‖ :=
            mul_le_mul_of_nonneg_right
              (hle1.trans (mul_le_mul_of_nonneg_right hle2 (Real.exp_nonneg _))) (norm_nonneg g)
        _ = C₀ * ‖g‖ * Real.exp (-y / (8 * δ)) := by ring
    have hcs := integral_mul_le_sqrt_mul_sqrt hf_sq_int hexp_sq_int h2_eq
    calc ‖∫ y in Ici (12 * b), f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)‖
        ≤ ∫ y in Ici (12 * b),
            ‖f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ici (12 * b), ‖f y‖ * (C₀ * ‖g‖ * Real.exp (-y / (8 * δ))) :=
          setIntegral_mono_on (htail_int hδ0).norm hint_prod measurableSet_Ici hpt_tail
      _ = (C₀ * ‖g‖) * ∫ y in Ici (12 * b), ‖f y‖ * Real.exp (-y / (8 * δ)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_ae measurableSet_Ici (.of_forall fun y _ ↦ by ring)
      _ ≤ (C₀ * ‖g‖) *
            (Real.sqrt (∫ y in Ici (12 * b), ‖f y‖ ^ 2) *
              Real.sqrt (∫ y in Ici (12 * b), (Real.exp (-y / (8 * δ))) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (C₀ * ‖g‖) *
            (Real.sqrt (∫ y in Ici (12 * b), ‖f y‖ ^ 2) * Real.sqrt (4 * δ)) := by
          gcongr
      _ = C₀ * ‖g‖ * Real.sqrt (∫ y in Ici (12 * b), ‖f y‖ ^ 2) * Real.sqrt (4 * δ) := by ring
  have htail_tendsto : Tendsto (fun δ : ℝ ↦ ∫ y in Ici (12 * b),
      f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun δ : ℝ ↦
        C₀ * ‖g‖ * Real.sqrt (∫ y in Ici (12 * b), ‖f y‖ ^ 2) * Real.sqrt (4 * δ))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦
          C₀ * ‖g‖ * Real.sqrt (∫ y in Ici (12 * b), ‖f y‖ ^ 2) * Real.sqrt (4 * δ)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    exact htail_bound δ hδ
  have hsplit_lhs : (fun δ : ℝ ↦ ∫ y in Ioi (0 : ℝ),
      f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)) =ᶠ[𝓝[>] 0]
      fun δ ↦ (∫ y in Ioo 0 (12 * b),
        f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)) +
        (∫ y in Ici (12 * b),
          f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hint1 : IntegrableOn (fun y : ℝ ↦
        f y • (NormedSpace.exp ((-(y : ℂ)) • regInvPosCLM b δ) g)) (Ioo 0 (12 * b)) volume :=
      Integrable.mono' (hf_head.norm.mul_const ‖g‖)
        (hf_head.aestronglyMeasurable.smul (hcont_exp δ).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg g)
              (norm_exp_neg_regInvPosCLM_le hb.le hδ hy.1.le))) (norm_nonneg _))
    rw [hunion, setIntegral_union hdisj measurableSet_Ici hint1 (htail_int hδ)]
  have hsplit_rhs : (∫ y in Ioi (0 : ℝ), f y • shiftPosCLM b y g) =
      (∫ y in Ioo 0 (12 * b), f y • shiftPosCLM b y g) + 0 := by
    have hcont_s : ContinuousOn (fun y : ℝ ↦ shiftPosCLM b y g) (Ioo 0 (12 * b)) :=
      (continuousOn_shiftPosCLM_apply b g).mono fun _ hy ↦ hy.1.le
    have hint1 : IntegrableOn (fun y : ℝ ↦ f y • shiftPosCLM b y g) (Ioo 0 (12 * b)) volume :=
      Integrable.mono' (hf_head.norm.mul_const ‖g‖)
        (hf_head.aestronglyMeasurable.smul (hcont_s.aestronglyMeasurable measurableSet_Ioo))
        (.of_forall fun y ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg g) (norm_shiftPosCLM_le b y))) (norm_nonneg _))
    have hint2 : IntegrableOn (fun y : ℝ ↦ f y • shiftPosCLM b y g) (Ici (12 * b)) volume :=
      (integrableOn_zero).congr_fun (fun y hy ↦ by
        rw [shiftPosCLM_eq_zero_of_le (by linarith [mem_Ici.mp hy])]; simp) measurableSet_Ici
    rw [hunion, setIntegral_union hdisj measurableSet_Ici hint1 hint2, htail_rhs]
  rw [tendsto_congr' hsplit_lhs, hsplit_rhs]
  exact hhead_tendsto.add htail_tendsto

/-- **Backward operational convolution identity (Theorem 2.5)**: for $0 < b$,
$f \in L^2((0, \infty); \mathbb{C})$, and $g \in L^2((0, b); \mathbb{C})$,
$\widehat{f^-}(-i / (\mathcal{J}^- + \delta I)) g \to \mathrm{indefConvNegCLM}\ b\ f\ hf\ g$ in
$L^2((0, b); \mathbb{C})$ as $\delta \to 0^+$. -/
theorem tendsto_regFourierOpNeg_indefConvNegCLM {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    Tendsto (fun δ : ℝ ↦ regFourierOpNeg b δ f g) (𝓝[>] 0) (𝓝 (indefConvNegCLM b f hf g)) := by
  have heq : (fun δ : ℝ ↦ regFourierOpNeg b δ f g) =ᶠ[𝓝[>] 0]
      fun δ ↦ reflectL2 b (regFourierOpPos b δ f (reflectL2 b g)) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      (DFunLike.congr_fun (reflectL2_conj_regFourierOpPos b δ hb hδ f hf) g).symm
  rw [tendsto_congr' heq]
  change Tendsto (fun δ : ℝ ↦ reflectL2 b (regFourierOpPos b δ f (reflectL2 b g))) (𝓝[>] 0)
    (𝓝 (reflectL2 b (indefConvPosCLM b f hf (reflectL2 b g))))
  exact (reflectL2 b).continuous.continuousAt.tendsto.comp
    (tendsto_regFourierOpPos_indefConvPosCLM hb hf (reflectL2 b g))

/-- **Backward operational convolution identity for negative-half-line kernels (Equation (2.9))**:
for $f^-$ with $u \mapsto f^-(-u)$ in $L^2((0, \infty); \mathbb{C})$, the backward operational
calculus converges in $L^2((0, b); \mathbb{C})$ to
`indefConvNegCLM b (fun u ↦ fNeg (-u)) hfNeg g`. -/
theorem tendsto_regFourierOpNeg_indefConvNegCLM_negArg {b : ℝ} (hb : 0 < b) {fNeg : ℝ → ℂ}
    (hfNeg : MemLp (fun u ↦ fNeg (-u)) 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    Tendsto (fun δ : ℝ ↦ regFourierOpNeg b δ (fun u ↦ fNeg (-u)) g) (𝓝[>] 0)
      (𝓝 (indefConvNegCLM b (fun u ↦ fNeg (-u)) hfNeg g)) :=
  tendsto_regFourierOpNeg_indefConvNegCLM hb hfNeg g

/-! ### 2. Operational Fourier Transform Inversion (Theorem 2.6) and Reflection Analysis -/

/-- The constant function $1$ as an element of $L^2((0, b); \mathbb{C})$. -/
def constOneL2 (b : ℝ) : intervalL2 0 b :=
  let _ : IsFiniteMeasure (intervalMeasure 0 b) := ⟨by
    rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))

theorem coeFn_constOneL2 (b : ℝ) :
    (constOneL2 b : ℝ → ℂ) =ᵐ[intervalMeasure 0 b] fun _ ↦ (1 : ℂ) := by
  let _ : IsFiniteMeasure (intervalMeasure 0 b) := ⟨by
    rw [intervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  exact (memLp_const (1 : ℂ)).coeFn_toLp

/-- Pointwise a.e. identification `(indefConvPosCLM b f hf (constOneL2 b)) x = ∫ t in 0..x, f t`. -/
theorem coeFn_indefConvPosCLM_constOneL2 (b : ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    (indefConvPosCLM b f hf (constOneL2 b) : ℝ → ℂ) =ᵐ[intervalMeasure 0 b] indefIntPosFun 0 f := by
  filter_upwards [coeFn_indefConvPosCLM b f hf (constOneL2 b), ae_mem_interval0 b] with x hx hmem
  rw [hx, indefConvPosFun_apply, ← indefConvPosFun_one f x, indefConvPosFun_apply,
    intervalIntegral.integral_of_le hmem.1.le, intervalIntegral.integral_of_le hmem.1.le]
  exact setIntegral_congr_ae measurableSet_Ioc
    ((ae_Ioc_of_ae_interval0 le_rfl hmem.2.le (coeFn_constOneL2 b)).mono fun t ht h ↦ by rw [ht h])

/-- **Operational Fourier inversion limit, forward half-line (Theorem 2.6, Eq. (2.14))**:
$\widehat{f^+}(i / (\mathcal{J}^+ + \delta I)) 1 \to \mathcal{J}^+ f$ in $L^2((0, b); \mathbb{C})$
as $\delta \to 0^+$. -/
theorem tendsto_regFourierOpPos_constOneL2 {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    Tendsto (fun δ : ℝ ↦ regFourierOpPos b δ f (constOneL2 b)) (𝓝[>] 0)
      (𝓝 (indefConvPosCLM b f hf (constOneL2 b))) :=
  tendsto_regFourierOpPos_indefConvPosCLM hb hf (constOneL2 b)

private lemma intervalIntegrable_of_memLp_Ioi {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) : IntervalIntegrable f volume 0 R := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 R)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
    ((MemLp.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hf).integrable
      one_le_two)

/-- **Forward operational Fourier inversion by differentiation (Theorem 2.6, Eq. (2.14))**:
applying $(\mathcal{J}^+)^{-1} = \frac{d}{dx}$ to $x \mapsto \int_0^x f(t)\,dt$ recovers $f(x)$ at
every continuity point $x > 0$ for any $f \in L^2((0, \infty); \mathbb{C})$. -/
theorem deriv_indefConvPosFun_one {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    {x : ℝ} (hx : 0 < x) (hcont : ContinuousAt f x) :
    deriv (indefConvPosFun f (fun _ ↦ 1)) x = f x := by
  rw [show indefConvPosFun f (fun _ ↦ 1) = fun u ↦ ∫ t in (0 : ℝ)..u, f t by
    ext u; exact indefConvPosFun_one f u]
  exact (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_memLp_Ioi hx hf)
    ⟨Ioi 0, Ioi_mem_nhds hx, hf.aestronglyMeasurable⟩ hcont).deriv

/-- Almost-everywhere recovery of $f(x)$ on $(0, b)$ by differentiating $\int_0^x f(t)\,dt$ for an
arbitrary $f \in L^2((0, \infty); \mathbb{C})$. -/
theorem ae_hasDerivAt_indefConvPosFun_one {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    ∀ᵐ x ∂intervalMeasure 0 b, HasDerivAt (indefConvPosFun f (fun _ ↦ 1)) (f x) x := by
  rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(intervalIntegrable_of_memLp_Ioi hb hf).ae_hasDerivAt_integral] with x hx hmem
  rw [show indefConvPosFun f (fun _ ↦ 1) = fun u ↦ ∫ t in (0 : ℝ)..u, f t by
    ext u; exact indefConvPosFun_one f u]
  exact hx (by rw [uIcc_of_le hb.le]; exact ⟨hmem.1.le, hmem.2.le⟩) 0
    (by rw [uIcc_of_le hb.le]; exact ⟨le_rfl, hb.le⟩)

/-- Pointwise a.e. identification `(indefConvNegCLM b f hf (constOneL2 b)) x = ∫ t in x..b,
f (t - x)`. -/
theorem coeFn_indefConvNegCLM_constOneL2 (b : ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    (indefConvNegCLM b f hf (constOneL2 b) : ℝ → ℂ) =ᵐ[intervalMeasure 0 b]
      indefConvNegPosArgFun b f (fun _ ↦ 1) := by
  filter_upwards [coeFn_indefConvNegCLM b f hf (constOneL2 b), ae_mem_interval0 b] with x hx hmem
  rw [hx, indefConvNegPosArgFun_apply, indefConvNegPosArgFun_apply,
    intervalIntegral.integral_of_le hmem.2.le, intervalIntegral.integral_of_le hmem.2.le]
  exact setIntegral_congr_ae measurableSet_Ioc
    ((ae_Ioc_of_ae_interval0 hmem.1.le le_rfl (coeFn_constOneL2 b)).mono
      fun t ht h ↦ by rw [ht h, mul_one])

/-- **Operational Fourier inversion limit, backward half-line (Theorem 2.6, Eq. (2.14))**:
$\widehat{f^-}(-i / (\mathcal{J}^- + \delta I)) 1 \to \mathrm{indefConvNegCLM}\ b\ f\ hf\ 1$ in
$L^2((0, b); \mathbb{C})$ as $\delta \to 0^+$. -/
theorem tendsto_regFourierOpNeg_constOneL2 {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    Tendsto (fun δ : ℝ ↦ regFourierOpNeg b δ f (constOneL2 b)) (𝓝[>] 0)
      (𝓝 (indefConvNegCLM b f hf (constOneL2 b))) :=
  tendsto_regFourierOpNeg_indefConvNegCLM hb hf (constOneL2 b)

/-- **Repaired backward operational Fourier inversion (Theorem 2.6, Eq. (2.14))**: applying
$(\mathcal{J}^-)^{-1} = -\frac{d}{dx}$ to $x \mapsto \int_x^b f(t - x)\,dt$ evaluates at the
reflected point $f(b - x)$ (and reflecting $x \mapsto b - x$ recovers $f(x)$). -/
theorem neg_deriv_indefConvNegPosArgFun_one {b : ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) {x : ℝ} (hx : x < b)
    (hcont : ContinuousAt f (b - x)) :
    -deriv (indefConvNegPosArgFun b f (fun _ ↦ 1)) x = f (b - x) := by
  have heq : indefConvNegPosArgFun b f (fun _ ↦ 1) =
      (indefConvPosFun f (fun _ ↦ 1)) ∘ (fun u : ℝ ↦ b - u) := by
    ext u; rw [Function.comp_apply, indefConvNegPosArgFun_one, indefConvPosFun_one]
  rw [heq]
  have hpos : 0 < b - x := sub_pos.mpr hx
  have hd_outer : HasDerivAt (indefConvPosFun f (fun _ ↦ 1)) (f (b - x)) (b - x) := by
    rw [show indefConvPosFun f (fun _ ↦ 1) = fun v ↦ ∫ t in (0 : ℝ)..v, f t by
      ext v; exact indefConvPosFun_one f v]
    exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_memLp_Ioi hpos hf)
      ⟨Ioi 0, Ioi_mem_nhds hpos, hf.aestronglyMeasurable⟩ hcont
  have hd_inner : HasDerivAt (fun u : ℝ ↦ b - u) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub b
  change -deriv ((indefConvPosFun f fun _ ↦ 1) ∘ fun u : ℝ ↦ b - u) x = f (b - x)
  rw [(hd_outer.scomp x hd_inner).deriv]; simp

/-- Concrete counterexample on $b = 1$, $f(y) = \max(0, 1 - y) \in L^2(0, \infty)$, and
$x = 1/4 \in (0, 1)$ demonstrating that $-\frac{d}{dx} \int_x^b f(t - x)\,dt = f(b - x) \ne f(x)$
without reflection. -/
theorem counterexample_backward_fourier_inversion_reflection :
    let b : ℝ := 1
    let f : ℝ → ℂ := fun y ↦ ((max (0 : ℝ) (1 - y) : ℝ) : ℂ)
    let x : ℝ := 1 / 4
    0 < b ∧ x ∈ Ioo 0 b ∧ MemLp f 2 (volume.restrict (Ioi 0)) ∧ Continuous f ∧
      -deriv (indefConvNegPosArgFun b f (fun _ ↦ 1)) x = f (b - x) ∧
      -deriv (indefConvNegPosArgFun b f (fun _ ↦ 1)) x ≠ f x := by
  dsimp only
  let f : ℝ → ℂ := fun y ↦ ((max (0 : ℝ) (1 - y) : ℝ) : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub continuous_id))
  have hf_mem : MemLp f 2 (volume.restrict (Ioi 0)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hf_Icc : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      MemLp.of_bound hf_cont.aestronglyMeasurable 1 ((ae_restrict_mem measurableSet_Icc).mono
        fun y hy ↦ by
          dsimp [f]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
          exact max_le zero_le_one (by linarith [hy.1]))
    have hind : MemLp ((Icc (0 : ℝ) 1).indicator f) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hf_Icc
    refine (MemLp.mono_measure Measure.restrict_le_self hind).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    by_cases hy1 : y ≤ 1
    · exact Set.indicator_of_mem (⟨(mem_Ioi.mp hy).le, hy1⟩ : y ∈ Icc (0 : ℝ) 1) f
    · rw [Set.indicator_of_notMem (fun h : y ∈ Icc (0 : ℝ) 1 ↦ hy1 h.2)]
      dsimp [f]; rw [max_eq_left (by linarith : 1 - y ≤ 0), Complex.ofReal_zero]
  have hval := neg_deriv_indefConvNegPosArgFun_one (b := 1) hf_mem
    (show (1 / 4 : ℝ) < 1 by norm_num) hf_cont.continuousAt
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, hf_mem, hf_cont, hval, ?_⟩
  rw [hval]; intro heq
  have hre := congrArg Complex.re heq
  simp only [f, Complex.ofReal_re] at hre; norm_num at hre

/-! ### 3. Laplace Operational Calculus Reduction (Remark 2.7) -/

/-- **Operational Laplace convolution limit, forward half-line (Remark 2.7)**: for $0 < b$,
$f \in L^2((0, \infty); \mathbb{C})$, and $g \in L^2((0, b); \mathbb{C})$,
$F((\mathcal{J}^+ + \delta I)^{-1}) g \to (f *^+ g)$ in $L^2((0, b); \mathbb{C})$ as
$\delta \to 0^+$. -/
theorem tendsto_holoCalc_halfLineLaplace_indefConvPosCLM {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    Tendsto (fun δ : ℝ ↦
        ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re} (halfLineLaplace f) (regInvPosCLM b δ) g)
      (𝓝[>] 0) (𝓝 (indefConvPosCLM b f hf g)) :=
  (tendsto_regFourierOpPos_indefConvPosCLM hb hf g).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hδ ↦ by
      dsimp only; rw [holoCalc_halfLineLaplace_regInvPosCLM hb hδ hf])

/-- **Operational Laplace transform inversion, forward half-line (Remark 2.7)**:
$F((\mathcal{J}^+ + \delta I)^{-1}) 1 \to \mathcal{J}^+ f$ in $L^2((0, b); \mathbb{C})$ as
$\delta \to 0^+$, from which $(\mathcal{J}^+)^{-1} = \frac{d}{dx}$ recovers $f$ via
`deriv_indefConvPosFun_one` and `ae_hasDerivAt_indefConvPosFun_one`. -/
theorem tendsto_holoCalc_halfLineLaplace_constOneL2 {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    Tendsto (fun δ : ℝ ↦
        ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re} (halfLineLaplace f) (regInvPosCLM b δ)
          (constOneL2 b))
      (𝓝[>] 0) (𝓝 (indefConvPosCLM b f hf (constOneL2 b))) :=
  tendsto_holoCalc_halfLineLaplace_indefConvPosCLM hb hf (constOneL2 b)

/-- **Operational Laplace convolution limit, backward half-line (Remark 2.7)**: for $0 < b$,
$f \in L^2((0, \infty); \mathbb{C})$, and $g \in L^2((0, b); \mathbb{C})$,
$F((\mathcal{J}^- + \delta I)^{-1}) g \to \mathrm{indefConvNegCLM}\ b\ f\ hf\ g$ in
$L^2((0, b); \mathbb{C})$ as $\delta \to 0^+$. -/
theorem tendsto_holoCalc_halfLineLaplace_indefConvNegCLM {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) (g : intervalL2 0 b) :
    Tendsto (fun δ : ℝ ↦
        ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re} (halfLineLaplace f) (regInvNegCLM b δ) g)
      (𝓝[>] 0) (𝓝 (indefConvNegCLM b f hf g)) :=
  (tendsto_regFourierOpNeg_indefConvNegCLM hb hf g).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hδ ↦ by
      dsimp only; rw [holoCalc_halfLineLaplace_regInvNegCLM hb hδ hf])

/-- **Operational Laplace transform inversion limit, backward half-line (Remark 2.7)**:
$F((\mathcal{J}^- + \delta I)^{-1}) 1 \to \mathrm{indefConvNegCLM}\ b\ f\ hf\ 1$ in
$L^2((0, b); \mathbb{C})$ as $\delta \to 0^+$. -/
theorem tendsto_holoCalc_halfLineLaplace_regInvNegCLM_constOneL2 {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    Tendsto (fun δ : ℝ ↦
        ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re} (halfLineLaplace f) (regInvNegCLM b δ)
          (constOneL2 b))
      (𝓝[>] 0) (𝓝 (indefConvNegCLM b f hf (constOneL2 b))) :=
  tendsto_holoCalc_halfLineLaplace_indefConvNegCLM hb hf (constOneL2 b)

/-- **Backward Laplace transform inversion via reflection (Remark 2.7 & Theorem 2.6)**:
$F((\mathcal{J}^- + \delta I)^{-1}) 1$ converges in $L^2((0, b); \mathbb{C})$ to
$x \mapsto \int_x^b f(t - x)\,dt$, whose negative derivative recovers $f(b - x)$ at every point
$x < b$ where $f$ is continuous at $b - x$. -/
theorem laplace_inversion_neg_reflection {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    Tendsto (fun δ : ℝ ↦
        ContinuousLinearMap.holoCalc {z : ℂ | 0 < z.re} (halfLineLaplace f) (regInvNegCLM b δ)
          (constOneL2 b))
      (𝓝[>] 0) (𝓝 (indefConvNegCLM b f hf (constOneL2 b))) ∧
    (indefConvNegCLM b f hf (constOneL2 b) : ℝ → ℂ) =ᵐ[intervalMeasure 0 b]
      indefConvNegPosArgFun b f (fun _ ↦ 1) ∧
    ∀ {x : ℝ}, x < b → ContinuousAt f (b - x) →
      -deriv (indefConvNegPosArgFun b f (fun _ ↦ 1)) x = f (b - x) :=
  ⟨tendsto_holoCalc_halfLineLaplace_regInvNegCLM_constOneL2 hb hf,
    coeFn_indefConvNegCLM_constOneL2 b hf,
    fun hx hcont ↦ neg_deriv_indefConvNegPosArgFun_one hf hx hcont⟩

end Papers.arxiv_1809_05607
