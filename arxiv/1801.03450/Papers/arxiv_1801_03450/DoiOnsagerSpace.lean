module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1801_03450.DegreeDefs
public import TauCeti.Analysis.Sobolev.RellichKondrachov
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 2D Doi–Onsager Function Spaces, Cosine Eigenbasis, and Galerkin Filtration

This module formalizes the 2D Doi–Onsager Hilbert spaces $X$ and $Y$ from Section 4 of
Mohammad Niksirat, *"A new generalization of Browder's degree"* (`arXiv:1801.03450v4`):

* `DoiX ≤ L2TwoPi`: closed subspace of square-integrable functions on `(0, 2π)` satisfying
  `u(θ + π) = u(θ)` a.e. on `(0, π)`, `u(2π - θ) = u(θ)` a.e. on `(0, 2π)`,
  and `∫_0^{2π} u(θ) dθ = 0`.
* `DoiY ≤ W12TwoPi`: closed subspace of `W^{1,2}(0, 2π)` functions with value in `DoiX`
  and periodic trace `u(0) = u(2π)`, equipped with the canonical embedding
  `doiEmbed : DoiY →L[ℝ] DoiX`, continuous representative `doiRep`, cosine eigenbases
  `doiBasisX` and `doiBasisY`, Galerkin filtration `doiGalerkinFiltration`,
  Rellich–Kondrachov compactness `isCompactOperator_doiEmbed`, and subinterval measure
  restrictions `restrict_Ioo_2pi_Ioo_pi` and `restrict_Ioo_2pi_Ioo_pi_two_pi`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1801_03450

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal NNReal InnerProductSpace Interval Topology

/-! ### Part 1: The 2D Doi–Onsager Function Spaces `DoiX` and `DoiY` -/

/-- The open interval `(0, 2π)` in `ℝ`. -/
noncomputable abbrev I2pi : Opens ℝ := ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩

/-- The ambient `L²(0, 2π)` space. -/
noncomputable abbrev L2TwoPi := Lp ℝ 2 (volume.restrict (Ioo 0 (2 * Real.pi)))

/-- The ambient `W^{1,2}(0, 2π)` Sobolev space. -/
noncomputable abbrev W12TwoPi := TauCeti.W1p volume I2pi 2

local instance instIsFiniteMeasureIoo2pi :
    IsFiniteMeasure (volume.restrict (Ioo 0 (2 * Real.pi))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

local instance instIsFiniteMeasureI2pi :
    IsFiniteMeasure (volume.restrict (I2pi : Set ℝ)) :=
  instIsFiniteMeasureIoo2pi

local instance instIsFiniteMeasureIooPi :
    IsFiniteMeasure (volume.restrict (Ioo 0 Real.pi)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

theorem measurePreserving_sub_two_pi_Ioo :
    MeasurePreserving (fun θ : ℝ ↦ 2 * Real.pi - θ)
      (volume.restrict (Ioo 0 (2 * Real.pi)))
      (volume.restrict (Ioo 0 (2 * Real.pi))) := by
  have hmp : MeasurePreserving (fun θ : ℝ ↦ 2 * Real.pi - θ) volume volume := by
    convert (measurePreserving_add_left volume (2 * Real.pi)).comp
      (LinearIsometryEquiv.neg ℝ).measurePreserving using 1
    ext θ; simp [sub_eq_add_neg]
  have hpre : (fun θ : ℝ ↦ 2 * Real.pi - θ) ⁻¹' Ioo 0 (2 * Real.pi) = Ioo 0 (2 * Real.pi) := by
    ext θ; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa [hpre] using hmp.restrict_preimage (s := Ioo 0 (2 * Real.pi)) measurableSet_Ioo

theorem measurePreserving_add_pi_Ioo :
    MeasurePreserving (fun θ : ℝ ↦ θ + Real.pi)
      (volume.restrict (Ioo 0 Real.pi))
      (volume.restrict (Ioo Real.pi (2 * Real.pi))) := by
  have hpre : (fun θ : ℝ ↦ θ + Real.pi) ⁻¹' Ioo Real.pi (2 * Real.pi) = Ioo 0 Real.pi := by
    ext θ; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa [hpre] using (measurePreserving_add_right volume Real.pi).restrict_preimage
    (s := Ioo Real.pi (2 * Real.pi)) measurableSet_Ioo

theorem restrict_Ioo_2pi_Ioo_pi :
    (volume.restrict (Ioo 0 (2 * Real.pi))).restrict (Ioo 0 Real.pi) =
      volume.restrict (Ioo 0 Real.pi) :=
  Measure.restrict_restrict_of_subset fun _ ⟨h1, h2⟩ ↦ ⟨h1, by linarith [Real.pi_pos]⟩

theorem restrict_Ioo_2pi_Ioo_pi_two_pi :
    (volume.restrict (Ioo 0 (2 * Real.pi))).restrict (Ioo Real.pi (2 * Real.pi)) =
      volume.restrict (Ioo Real.pi (2 * Real.pi)) :=
  Measure.restrict_restrict_of_subset fun _ ⟨h1, h2⟩ ↦ ⟨by linarith [Real.pi_pos], h2⟩

/-- Restriction `L²(0, 2π) →L[ℝ] L²(0, π)`. -/
noncomputable def restrictIooPiCLM : L2TwoPi →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi)) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) restrict_Ioo_2pi_Ioo_pi).toLinearIsometry.toContinuousLinearMap.comp
    (LpToLpRestrictCLM ℝ ℝ ℝ (volume.restrict (Ioo 0 (2 * Real.pi))) 2 (Ioo 0 Real.pi))

/-- Restriction `L²(0, 2π) →L[ℝ] L²(π, 2π)`. -/
noncomputable def restrictIooPiTwoPiCLM :
    L2TwoPi →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo Real.pi (2 * Real.pi))) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ)
    restrict_Ioo_2pi_Ioo_pi_two_pi).toLinearIsometry.toContinuousLinearMap.comp
      (LpToLpRestrictCLM ℝ ℝ ℝ (volume.restrict (Ioo 0 (2 * Real.pi))) 2
        (Ioo Real.pi (2 * Real.pi)))

/-- Continuous linear operator `u ↦ (θ ↦ u(2π - θ)) - u` on `L2TwoPi`. -/
noncomputable def doiXReflectCLM : L2TwoPi →L[ℝ] L2TwoPi :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun θ : ℝ ↦ 2 * Real.pi - θ)
    measurePreserving_sub_two_pi_Ioo).toContinuousLinearMap -
    ContinuousLinearMap.id ℝ L2TwoPi

/-- Continuous linear operator `u ↦ (θ ↦ u(θ + π) - u(θ))` from `L2TwoPi` to `L²(0, π)`. -/
noncomputable def doiXShiftDiffCLM :
    L2TwoPi →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun θ : ℝ ↦ θ + Real.pi)
    measurePreserving_add_pi_Ioo).toContinuousLinearMap.comp restrictIooPiTwoPiCLM -
    restrictIooPiCLM

/-- Continuous linear functional `u ↦ ∫₀^{2π} u(θ) dθ` on `L2TwoPi`. -/
noncomputable def doiXMeanCLM : L2TwoPi →L[ℝ] ℝ :=
  innerSL ℝ (Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ))

private lemma doiXMeanCLM_apply (u : L2TwoPi) :
    doiXMeanCLM u = ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ := by
  rw [doiXMeanCLM, innerSL_apply_apply, L2.inner_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ)] with θ hθ
  rw [hθ]
  simp [RCLike.inner_apply, conj_trivial]

/-- The 2D Doi–Onsager `L²` space `X` of square-integrable functions on `(0, 2π)` satisfying
`u(θ + π) = u(θ)` a.e. on `(0, π)`, `u(2π - θ) = u(θ)` a.e. on `(0, 2π)`, and zero mean. -/
noncomputable def DoiX : Submodule ℝ L2TwoPi :=
  LinearMap.ker doiXShiftDiffCLM.toLinearMap ⊓
    (LinearMap.ker doiXReflectCLM.toLinearMap ⊓ LinearMap.ker doiXMeanCLM.toLinearMap)

/-- `DoiX` is closed in `L2TwoPi`, hence a complete real Hilbert space. -/
theorem isClosed_doiX : IsClosed (DoiX : Set L2TwoPi) :=
  (doiXShiftDiffCLM.isClosed_ker).inter
    ((doiXReflectCLM.isClosed_ker).inter doiXMeanCLM.isClosed_ker)

instance instCompleteSpaceDoiX : CompleteSpace DoiX :=
  isClosed_doiX.completeSpace_coe

/-- Characterization of membership in `DoiX`. -/
theorem mem_doiX_iff (u : L2TwoPi) :
    u ∈ DoiX ↔
      (∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi), u (θ + Real.pi) = u θ) ∧
      (∀ᵐ θ ∂volume.restrict (Ioo 0 (2 * Real.pi)), u (2 * Real.pi - θ) = u θ) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ = 0 := by
  have hmem : u ∈ DoiX ↔
      doiXShiftDiffCLM u = 0 ∧ doiXReflectCLM u = 0 ∧ doiXMeanCLM u = 0 := by
    simp only [DoiX, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [hmem, doiXMeanCLM_apply]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [doiXShiftDiffCLM, sub_apply, sub_eq_zero, Lp.ext_iff]
    have hrest2 :
        (restrictIooPiTwoPiCLM u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo Real.pi (2 * Real.pi))] u := by
      have hc : (LpToLpRestrictCLM ℝ ℝ ℝ (volume.restrict (Ioo 0 (2 * Real.pi))) 2
          (Ioo Real.pi (2 * Real.pi)) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo Real.pi (2 * Real.pi))]
          u :=
        restrict_Ioo_2pi_Ioo_pi_two_pi ▸
          LpToLpRestrictCLM_coeFn ℝ (Ioo Real.pi (2 * Real.pi)) u
      filter_upwards [hc] with θ hθ
      simp only [restrictIooPiTwoPiCLM, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        TauCeti.coeFn_castLpₗᵢ]
      exact hθ
    have hshift :
        (((Lp.compMeasurePreservingₗᵢ ℝ (fun θ : ℝ ↦ θ + Real.pi)
          measurePreserving_add_pi_Ioo).toContinuousLinearMap.comp restrictIooPiTwoPiCLM) u :
          ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] fun θ ↦ u (θ + Real.pi) :=
      (Lp.coeFn_compMeasurePreserving (restrictIooPiTwoPiCLM u)
        measurePreserving_add_pi_Ioo).trans
        (measurePreserving_add_pi_Ioo.quasiMeasurePreserving.ae_eq_comp hrest2)
    have hrest1 :
        (restrictIooPiCLM u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] u := by
      have hc : (LpToLpRestrictCLM ℝ ℝ ℝ (volume.restrict (Ioo 0 (2 * Real.pi))) 2
          (Ioo 0 Real.pi) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] u :=
        restrict_Ioo_2pi_Ioo_pi ▸ LpToLpRestrictCLM_coeFn ℝ (Ioo 0 Real.pi) u
      filter_upwards [hc] with θ hθ
      simp only [restrictIooPiCLM, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        TauCeti.coeFn_castLpₗᵢ]
      exact hθ
    exact ⟨fun h ↦ by
        filter_upwards [h, hshift, hrest1] with θ hθ hs hr
        exact hs.symm.trans (hθ.trans hr),
      fun h ↦ by
        filter_upwards [h, hshift, hrest1] with θ hθ hs hr
        exact hs.trans (hθ.trans hr.symm)⟩
  · rw [doiXReflectCLM, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, Lp.ext_iff]
    have href := Lp.coeFn_compMeasurePreserving u measurePreserving_sub_two_pi_Ioo
    exact ⟨fun h ↦ by filter_upwards [h, href] with θ hθ hr; exact hr.symm.trans hθ,
      fun h ↦ by filter_upwards [h, href] with θ hθ hr; exact hr.trans hθ⟩

theorem DoiX.ae_add_pi (u : DoiX) :
    ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi), u.1 (θ + Real.pi) = u.1 θ :=
  ((mem_doiX_iff u.1).mp u.2).1

theorem DoiX.ae_two_pi_sub (u : DoiX) :
    ∀ᵐ θ ∂volume.restrict (Ioo 0 (2 * Real.pi)), u.1 (2 * Real.pi - θ) = u.1 θ :=
  ((mem_doiX_iff u.1).mp u.2).2.1

theorem DoiX.integral_eq_zero (u : DoiX) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), u.1 θ = 0 :=
  ((mem_doiX_iff u.1).mp u.2).2.2

/-- Continuous linear functional `u ↦ u(2π) - u(0)` on `W12TwoPi`. -/
noncomputable def doiYBoundaryCLM : W12TwoPi →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (TauCeti.W1p.intervalTraceL Real.two_pi_pos)

/-- The 2D Doi–Onsager Sobolev space `Y` of `W^{1,2}(0, 2π)` functions whose value lies in `DoiX`
and whose endpoint trace satisfies periodic boundary conditions `u(0) = u(2π)`. -/
noncomputable def DoiY : Submodule ℝ W12TwoPi :=
  DoiX.comap TauCeti.W1p.valueL.toLinearMap ⊓ LinearMap.ker doiYBoundaryCLM.toLinearMap

/-- `DoiY` is closed in `W12TwoPi`, hence a complete real Hilbert space. -/
theorem isClosed_doiY : IsClosed (DoiY : Set W12TwoPi) :=
  (isClosed_doiX.preimage TauCeti.W1p.valueL.continuous).inter doiYBoundaryCLM.isClosed_ker

instance instCompleteSpaceDoiY : CompleteSpace DoiY :=
  isClosed_doiY.completeSpace_coe

/-- Characterization of membership in `DoiY`. -/
theorem mem_doiY_iff (u : W12TwoPi) :
    u ∈ DoiY ↔
      TauCeti.W1p.value u ∈ DoiX ∧
      TauCeti.W1p.intervalTraceL Real.two_pi_pos u =
        (TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos u
          ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩,
         TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos u
          ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩) := by
  have hmem : u ∈ DoiY ↔ TauCeti.W1p.valueL u ∈ DoiX ∧ doiYBoundaryCLM u = 0 := by
    simp only [DoiY, Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
  rw [hmem, TauCeti.W1p.valueL_apply]
  refine and_congr Iff.rfl ?_
  rw [doiYBoundaryCLM, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', sub_eq_zero,
    TauCeti.W1p.intervalTraceL_apply, Prod.mk.injEq]
  simp

private lemma inner_eq_norm_add_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    ⟪a, b⟫_ℝ = (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 := by
  rw [norm_add_sq_real]; ring

/-- The inner product on `W12TwoPi` splits into the `L²` inner products of values and gradients. -/
theorem inner_w12_eq (u v : W12TwoPi) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ +
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := by
  rw [inner_eq_norm_add_sq_sub u v,
    inner_eq_norm_add_sq_sub (TauCeti.W1p.value u) (TauCeti.W1p.value v),
    inner_eq_norm_add_sq_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v),
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u + v),
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v,
    ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
    TauCeti.W1p.gradient_add]
  ring

/-- The inner product on `DoiY` splits into the `L²` inner products of values and gradients. -/
theorem inner_doiY_eq (u v : DoiY) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value v.1⟫_ℝ +
      ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient v.1⟫_ℝ :=
  inner_w12_eq u.1 v.1

/-! #### Continuous Embedding, Continuous Representative, and Poincaré Bound -/

/-- Canonical continuous linear embedding `doiEmbed : DoiY →L[ℝ] DoiX`. -/
noncomputable def doiEmbed : DoiY →L[ℝ] DoiX :=
  ContinuousLinearMap.codRestrict (TauCeti.W1p.valueL.comp DoiY.subtypeL) DoiX fun u ↦ u.2.1

theorem coe_doiEmbed_apply (u : DoiY) :
    (doiEmbed u : L2TwoPi) = TauCeti.W1p.value u.1 :=
  TauCeti.W1p.valueL_apply u.1

theorem doiEmbed_injective : Function.Injective doiEmbed := fun u v h ↦
  Subtype.ext (TauCeti.W1p.ext_value
    (by simpa only [coe_doiEmbed_apply] using congrArg Subtype.val h))

theorem norm_doiEmbed_le (u : DoiY) : ‖doiEmbed u‖ ≤ ‖u‖ := by
  change ‖TauCeti.W1p.valueL u.1‖ ≤ ‖u.1‖
  rw [TauCeti.W1p.valueL_apply]
  exact TauCeti.W1p.norm_value_le u.1

/-- Continuous representative on `[0, 2π]` of an element of `DoiY`. -/
@[expose]
noncomputable def doiRep (u : DoiY) : C(Icc 0 (2 * Real.pi), ℝ) :=
  TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos u.1

theorem doiRep_def (u : DoiY) :
    doiRep u = TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos u.1 := rfl

theorem doiRep_periodic (u : DoiY) :
    doiRep u ⟨2 * Real.pi, right_mem_Icc.mpr Real.two_pi_pos.le⟩ =
      doiRep u ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ := by
  have htr := ((mem_doiY_iff u.1).mp u.2).2
  rw [TauCeti.W1p.intervalTraceL_apply, Prod.mk.injEq] at htr
  exact htr.2

theorem norm_doiRep_le (u : DoiY) :
    ‖doiRep u‖ ≤
      (((2 * Real.pi - 0)⁻¹ + 1) *
        (ENNReal.ofReal (2 * Real.pi - 0) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) * ‖u‖ :=
  TauCeti.W1p.norm_intervalRepresentativeL_le Real.two_pi_pos u.1

/-- Zero-mean Poincaré supremum bound on `DoiY`: `‖doiRep u‖ ≤ √(2π) ‖u'‖_{L²}`. -/
theorem norm_doiRep_le_sqrt_two_pi_mul_gradient (u : DoiY) :
    ‖doiRep u‖ ≤ Real.sqrt (2 * Real.pi) * ‖TauCeti.W1p.gradient u.1‖ := by
  let g : ℝ → ℝ := fun θ ↦ doiRep u (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ)
  have hg_cont : Continuous g := (doiRep u).continuous.comp continuous_projIcc
  have hg_int_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0 := by
    have hae : TauCeti.W1p.value u.1 =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] g :=
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.two_pi_pos u.1
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact ((mem_doiX_iff (TauCeti.W1p.value u.1)).mp ((mem_doiY_iff u.1).mp u.2).1).2.2
  have hex_zero : ∃ θ₀ ∈ Icc 0 (2 * Real.pi), g θ₀ = 0 := by
    by_contra hno; push Not at hno
    have hconn := (isConnected_Icc Real.two_pi_pos.le).image g hg_cont.continuousOn
    have h0_not : (0 : ℝ) ∉ g '' Icc 0 (2 * Real.pi) := fun ⟨θ, hθ, h0⟩ ↦ hno θ hθ h0
    have h0_mem : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.mpr Real.two_pi_pos.le
    have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    rcases lt_or_gt_of_ne (hno 0 h0_mem) with hneg | hpos
    · have hlt : ∫ θ in (0 : ℝ)..(2 * Real.pi), (-g θ) > 0 :=
        intervalIntegral.integral_pos Real.two_pi_pos hg_cont.neg.continuousOn
          (fun θ hθ ↦ neg_nonneg.mpr (le_of_not_gt fun hgt ↦
            h0_not (hconn.Icc_subset (mem_image_of_mem g h0_mem)
              (mem_image_of_mem g (Ioc_subset_Icc_self hθ)) ⟨hneg.le, hgt.le⟩)))
          ⟨Real.pi, hpi_mem, neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt fun hgt ↦
            h0_not (hconn.Icc_subset (mem_image_of_mem g h0_mem)
              (mem_image_of_mem g hpi_mem) ⟨hneg.le, hgt.le⟩)) (hno Real.pi hpi_mem))⟩
      rw [intervalIntegral.integral_neg] at hlt; linarith
    · have hgt : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ > 0 :=
        intervalIntegral.integral_pos Real.two_pi_pos hg_cont.continuousOn
          (fun θ hθ ↦ le_of_not_gt fun hlt ↦
            h0_not (hconn.Icc_subset (mem_image_of_mem g (Ioc_subset_Icc_self hθ))
              (mem_image_of_mem g h0_mem) ⟨hlt.le, hpos.le⟩))
          ⟨Real.pi, hpi_mem, lt_of_le_of_ne (le_of_not_gt fun hlt ↦
            h0_not (hconn.Icc_subset (mem_image_of_mem g hpi_mem)
              (mem_image_of_mem g h0_mem) ⟨hlt.le, hpos.le⟩)) (hno Real.pi hpi_mem).symm⟩
      linarith
  obtain ⟨θ₀, hθ₀, hgθ₀⟩ := hex_zero
  have hgrad_int : ∫ r in Ioo 0 (2 * Real.pi), ‖TauCeti.W1p.gradient u.1 r‖ ≤
      Real.sqrt (2 * Real.pi) * ‖TauCeti.W1p.gradient u.1‖ := by
    have h := Lp.integral_norm_le_mul_norm (TauCeti.W1p.gradient u.1)
    simp only [Measure.restrict_apply_univ, Opens.coe_mk, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofNat] at h
    have hrpow : (ENNReal.ofReal (2 * Real.pi) ^ ((1 : ℝ) - 1 / 2)).toReal =
        Real.sqrt (2 * Real.pi) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, ← Real.sqrt_eq_rpow]
    rwa [hrpow] at h
  apply (ContinuousMap.norm_le _ (by positivity)).2; intro t
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
    Real.two_pi_pos u.1 ⟨θ₀, hθ₀⟩ t
  have hrep_θ₀ : doiRep u ⟨θ₀, hθ₀⟩ = 0 := by
    simpa [g, projIcc_of_mem Real.two_pi_pos.le hθ₀] using hgθ₀
  rw [← doiRep_def, hrep_θ₀, sub_zero] at hftc
  have hint_grad : IntegrableOn (fun r ↦ ‖TauCeti.W1p.gradient u.1 r‖) (Ioc 0 (2 * Real.pi)) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((Lp.memLp (TauCeti.W1p.gradient u.1)).integrable one_le_two).norm
  have habs : ‖doiRep u t‖ ≤ ∫ r in Ioo 0 (2 * Real.pi), ‖TauCeti.W1p.gradient u.1 r‖ := by
    rw [← hftc, ← integral_Ioc_eq_integral_Ioo]
    rcases le_total θ₀ t.1 with hle | hge
    · rw [intervalIntegral.integral_of_le hle]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hint_grad (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc hθ₀.1 t.2.2 hx))
    · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hge]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hint_grad (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc t.2.1 hθ₀.2 hx))
  exact habs.trans hgrad_int

/-! #### Orthonormal Cosine Basis, Fourier Density, and Galerkin Filtration -/

/-- The `n`-th Doi–Onsager cosine basis function `θ ↦ (1 / √π) cos(2(n + 1)θ)`. -/
noncomputable def doiBasisFn (n : ℕ) (θ : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * Real.cos (2 * ((n : ℝ) + 1) * θ)

theorem doiBasisFn_apply (n : ℕ) (θ : ℝ) :
    doiBasisFn n θ = (1 / Real.sqrt Real.pi) * Real.cos (2 * ((n : ℝ) + 1) * θ) := by
  dsimp only [doiBasisFn]

/-- Classical derivative of `doiBasisFn n`. -/
noncomputable def doiBasisDerivFn (n : ℕ) (θ : ℝ) : ℝ :=
  -(2 * ((n : ℝ) + 1) / Real.sqrt Real.pi) * Real.sin (2 * ((n : ℝ) + 1) * θ)

private lemma hasDerivAt_doiBasisFn (n : ℕ) (θ : ℝ) :
    HasDerivAt (doiBasisFn n) (doiBasisDerivFn n θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * ((n : ℝ) + 1) * t) (2 * ((n : ℝ) + 1)) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * ((n : ℝ) + 1))
  refine (((Real.hasDerivAt_cos _).comp θ h1).const_mul (1 / Real.sqrt Real.pi)).congr_deriv ?_
  dsimp only [doiBasisDerivFn]; ring

private lemma hasDerivAt_doiBasisDerivFn (n : ℕ) (θ : ℝ) :
    HasDerivAt (doiBasisDerivFn n) (-4 * (((n : ℝ) + 1) ^ 2) * doiBasisFn n θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * ((n : ℝ) + 1) * t) (2 * ((n : ℝ) + 1)) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * ((n : ℝ) + 1))
  refine (((Real.hasDerivAt_sin _).comp θ h1).const_mul
    (-(2 * ((n : ℝ) + 1) / Real.sqrt Real.pi))).congr_deriv ?_
  dsimp only [doiBasisFn]; ring

/-- Orthogonality of `θ ↦ cos(k θ)` against constants on `[0, 2π]` for `k ≠ 0`. -/
theorem integral_cos_nat_mul_two_pi {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ :=
    fun θ _ ↦ (((Real.hasDerivAt_sin _).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)).congr_deriv
        (by field_simp [hk0])
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _),
    show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]
  simp

theorem memLp_doiBasisFn (n : ℕ) :
    MemLp (doiBasisFn n) 2 (volume.restrict (Ioo 0 (2 * Real.pi))) := by
  have hc : Continuous (doiBasisFn n) := by
    change Continuous fun θ ↦ (1 / Real.sqrt Real.pi) * Real.cos (2 * ((n : ℝ) + 1) * θ)
    fun_prop
  refine (memLp_top_of_bound hc.aestronglyMeasurable (1 / Real.sqrt Real.pi)
    (ae_of_all _ fun θ ↦ ?_)).mono_exponent le_top
  simp only [doiBasisFn, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_right (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _)

/-- The `n`-th orthonormal cosine basis element in `DoiX`. -/
noncomputable def doiBasisX (n : ℕ) : DoiX :=
  ⟨(memLp_doiBasisFn n).toLp (doiBasisFn n), by
    rw [mem_doiX_iff]
    have h1 := (memLp_doiBasisFn n).coeFn_toLp
    refine ⟨?_, ?_, ?_⟩
    · have h2 := measurePreserving_add_pi_Ioo.quasiMeasurePreserving.ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left Real.pi_pos.le) h1)
      have h3 := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right (by linarith [Real.pi_pos])) h1
      filter_upwards [h2, h3] with θ hθ1 hθ2
      dsimp only [Function.comp_apply] at hθ1
      rw [hθ1, hθ2, doiBasisFn, doiBasisFn,
        show 2 * ((n : ℝ) + 1) * (θ + Real.pi) =
          2 * ((n : ℝ) + 1) * θ + ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_add_nat_mul_pi, Even.neg_one_pow ⟨n + 1, by ring⟩, one_mul]
    · have h2 := measurePreserving_sub_two_pi_Ioo.quasiMeasurePreserving.ae_eq_comp h1
      filter_upwards [h2, h1] with θ hθ1 hθ2
      dsimp only [Function.comp_apply] at hθ1
      rw [hθ1, hθ2, doiBasisFn, doiBasisFn,
        show 2 * ((n : ℝ) + 1) * (2 * Real.pi - θ) =
          (-(2 * ((n : ℝ) + 1) * θ)) + ((4 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_add_nat_mul_pi, Real.cos_neg, Even.neg_one_pow ⟨2 * (n + 1), by ring⟩, one_mul]
    · rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae h1, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp only [doiBasisFn, intervalIntegral.integral_const_mul,
        show ∀ θ : ℝ, 2 * ((n : ℝ) + 1) * θ = ((2 * (n + 1) : ℕ) : ℝ) * θ by
          intro θ; push_cast; ring]
      rw [integral_cos_nat_mul_two_pi (by positivity), mul_zero]⟩

theorem coeFn_doiBasisX (n : ℕ) :
    ((doiBasisX n : L2TwoPi) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] doiBasisFn n :=
  (memLp_doiBasisFn n).coeFn_toLp

private lemma integral_cos_two_sub_mul_two_pi (n m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((n : ℝ) - (m : ℝ)) * θ) =
      if n = m then 2 * Real.pi else 0 := by
  split_ifs with hnm
  · subst hnm; simp [intervalIntegral.integral_const]
  · rcases le_total n m with hle | hge
    · simp_rw [show ∀ θ : ℝ, Real.cos (2 * ((n : ℝ) - (m : ℝ)) * θ) =
          Real.cos (((2 * (m - n) : ℕ) : ℝ) * θ) from fun θ ↦ by
        rw [← Real.cos_neg]; congr 1
        have hsub : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hle
        push_cast; rw [hsub]; ring]
      exact integral_cos_nat_mul_two_pi (by omega)
    · simp_rw [(show ∀ θ : ℝ, Real.cos (2 * ((n : ℝ) - (m : ℝ)) * θ) =
          Real.cos (((2 * (n - m) : ℕ) : ℝ) * θ) from fun θ ↦ by
        congr 1
        have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hge
        push_cast; rw [hsub])]
      exact integral_cos_nat_mul_two_pi (by omega)

/-- Orthonormality of `doiBasisX` in `DoiX`. -/
theorem inner_doiBasisX_eq (n m : ℕ) :
    ⟪doiBasisX n, doiBasisX m⟫_ℝ = if n = m then 1 else 0 := by
  have hinner : ⟪doiBasisX n, doiBasisX m⟫_ℝ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), doiBasisFn n θ * doiBasisFn m θ := by
    change ⟪(doiBasisX n : L2TwoPi), (doiBasisX m : L2TwoPi)⟫_ℝ = _
    rw [L2.inner_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_doiBasisX n, coeFn_doiBasisX m] with θ hn hm
    rw [hn, hm, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner]
  have hprod : ∀ θ : ℝ, doiBasisFn n θ * doiBasisFn m θ =
      (1 / (2 * Real.pi)) *
        (Real.cos (((2 * (n + m + 2) : ℕ) : ℝ) * θ) +
         Real.cos (2 * ((n : ℝ) - (m : ℝ)) * θ)) := fun θ ↦ by
    dsimp only [doiBasisFn]
    have hcos := Real.two_mul_cos_mul_cos (2 * ((n : ℝ) + 1) * θ) (2 * ((m : ℝ) + 1) * θ)
    rw [show 2 * ((n : ℝ) + 1) * θ + 2 * ((m : ℝ) + 1) * θ =
          ((2 * (n + m + 2) : ℕ) : ℝ) * θ by push_cast; ring,
        show 2 * ((n : ℝ) + 1) * θ - 2 * ((m : ℝ) + 1) * θ =
          2 * ((n : ℝ) - (m : ℝ)) * θ by ring] at hcos
    calc
      (1 / Real.sqrt Real.pi * Real.cos (2 * ((n : ℝ) + 1) * θ)) *
          (1 / Real.sqrt Real.pi * Real.cos (2 * ((m : ℝ) + 1) * θ))
          = (1 / (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi))) *
              (2 * Real.cos (2 * ((n : ℝ) + 1) * θ) * Real.cos (2 * ((m : ℝ) + 1) * θ)) := by ring
      _ = (1 / (2 * Real.pi)) *
            (Real.cos (((2 * (n + m + 2) : ℕ) : ℝ) * θ) +
             Real.cos (2 * ((n : ℝ) - (m : ℝ)) * θ)) := by
            rw [Real.mul_self_sqrt Real.pi_pos.le, hcos, add_comm]
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_nat_mul_two_pi (by omega), zero_add, integral_cos_two_sub_mul_two_pi]
  split_ifs
  · field_simp [Real.pi_pos.ne']
  · ring

theorem exists_doiBasisY_raw (n : ℕ) :
    ∃ u : W12TwoPi,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] doiBasisFn n ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] doiBasisDerivFn n := by
  have hcont : ContDiff ℝ 1 (doiBasisFn n) := by
    change ContDiff ℝ 1 fun θ ↦ (1 / Real.sqrt Real.pi) * Real.cos (2 * ((n : ℝ) + 1) * θ)
    fun_prop
  obtain ⟨u, hv, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := I2pi) (p := 2) isOpen_univ hcont.contDiffOn
    isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  refine ⟨u, hv, ?_⟩
  filter_upwards [hg] with θ hθ
  simp [hθ, gradient_eq_deriv, (hasDerivAt_doiBasisFn n θ).deriv]

/-- The `n`-th orthogonal cosine basis element in `DoiY`. -/
noncomputable def doiBasisY (n : ℕ) : DoiY :=
  ⟨(exists_doiBasisY_raw n).choose, by
    rw [mem_doiY_iff]
    have hv := (exists_doiBasisY_raw n).choose_spec.1
    have hval_eq : TauCeti.W1p.value (exists_doiBasisY_raw n).choose = (doiBasisX n).1 :=
      Lp.ext (hv.trans (coeFn_doiBasisX n).symm)
    refine ⟨hval_eq ▸ (doiBasisX n).2, ?_⟩
    let w : C(Icc 0 (2 * Real.pi), ℝ) :=
      ⟨fun t ↦ doiBasisFn n t.1, by dsimp only [doiBasisFn]; fun_prop⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos
        (exists_doiBasisY_raw n).choose = w := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.two_pi_pos _ w).2
      filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with θ hθ hmem
      rwa [projIcc_of_mem Real.two_pi_pos.le (Ioo_subset_Icc_self hmem)]
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]
    refine Prod.ext rfl ?_
    simp only [w, ContinuousMap.coe_mk, doiBasisFn,
      show 2 * ((n : ℝ) + 1) * (2 * Real.pi) = ((4 * (n + 1) : ℕ) : ℝ) * Real.pi by
        push_cast; ring,
      Real.cos_nat_mul_pi,
      (Even.neg_one_pow (⟨2 * (n + 1), by ring⟩ : Even (4 * (n + 1))))]
    simp⟩

theorem value_doiBasisY (n : ℕ) :
    TauCeti.W1p.value (doiBasisY n).1 = (doiBasisX n).1 :=
  Lp.ext ((exists_doiBasisY_raw n).choose_spec.1.trans (coeFn_doiBasisX n).symm)

theorem doiEmbed_doiBasisY (n : ℕ) :
    doiEmbed (doiBasisY n) = doiBasisX n :=
  Subtype.ext ((coe_doiEmbed_apply (doiBasisY n)).trans (value_doiBasisY n))

theorem gradient_doiBasisY_ae (n : ℕ) :
    (TauCeti.W1p.gradient (doiBasisY n).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
      doiBasisDerivFn n :=
  (exists_doiBasisY_raw n).choose_spec.2

/-- Orthogonality and norm squared of `doiBasisY` in `DoiY`. -/
theorem inner_doiBasisY_eq (n m : ℕ) :
    ⟪doiBasisY n, doiBasisY m⟫_ℝ = if n = m then 1 + 4 * (((n : ℝ) + 1) ^ 2) else 0 := by
  rw [inner_doiY_eq, value_doiBasisY, value_doiBasisY]
  have hval : ⟪(doiBasisX n : L2TwoPi), (doiBasisX m : L2TwoPi)⟫_ℝ = if n = m then 1 else 0 :=
    inner_doiBasisX_eq n m
  have hgrad : ⟪TauCeti.W1p.gradient (doiBasisY n).1, TauCeti.W1p.gradient (doiBasisY m).1⟫_ℝ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), doiBasisDerivFn n θ * doiBasisDerivFn m θ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_doiBasisY_ae n, gradient_doiBasisY_ae m] with θ hn hm
    rw [hn, hm, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hval, hgrad]
  have hprod : ∀ θ : ℝ, doiBasisDerivFn n θ * doiBasisDerivFn m θ =
      (2 * ((n : ℝ) + 1) * ((m : ℝ) + 1) / Real.pi) *
        (Real.cos (2 * ((n : ℝ) - (m : ℝ)) * θ) -
         Real.cos (((2 * (n + m + 2) : ℕ) : ℝ) * θ)) := fun θ ↦ by
    dsimp only [doiBasisDerivFn]
    have hsin := Real.two_mul_sin_mul_sin (2 * ((n : ℝ) + 1) * θ) (2 * ((m : ℝ) + 1) * θ)
    rw [show 2 * ((n : ℝ) + 1) * θ + 2 * ((m : ℝ) + 1) * θ =
          ((2 * (n + m + 2) : ℕ) : ℝ) * θ by push_cast; ring,
        show 2 * ((n : ℝ) + 1) * θ - 2 * ((m : ℝ) + 1) * θ =
          2 * ((n : ℝ) - (m : ℝ)) * θ by ring] at hsin
    calc
      (-(2 * ((n : ℝ) + 1) / Real.sqrt Real.pi) * Real.sin (2 * ((n : ℝ) + 1) * θ)) *
          (-(2 * ((m : ℝ) + 1) / Real.sqrt Real.pi) * Real.sin (2 * ((m : ℝ) + 1) * θ))
          = (2 * ((n : ℝ) + 1) * ((m : ℝ) + 1) / (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
              (2 * Real.sin (2 * ((n : ℝ) + 1) * θ) * Real.sin (2 * ((m : ℝ) + 1) * θ)) := by ring
      _ = (2 * ((n : ℝ) + 1) * ((m : ℝ) + 1) / Real.pi) *
            (Real.cos (2 * ((n : ℝ) - (m : ℝ)) * θ) -
             Real.cos (((2 * (n + m + 2) : ℕ) : ℝ) * θ)) := by
            rw [Real.mul_self_sqrt Real.pi_pos.le, hsin]
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_nat_mul_two_pi (by omega), sub_zero, integral_cos_two_sub_mul_two_pi]
  split_ifs with hnm
  · subst hnm
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  · ring

private lemma intervalIntegrable_bdd_mul_L2 (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ)
    (hC : ∀ θ : ℝ, |f θ| ≤ C) (u : L2TwoPi) :
    IntervalIntegrable (fun θ : ℝ ↦ f θ * u θ) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  exact ((Lp.memLp u).integrable one_le_two).bdd_mul (c := C)
    hf.aestronglyMeasurable (ae_of_all _ hC)

private lemma eq_zero_of_forall_inner_doiBasisX_eq_zero (u : DoiX)
    (hu : ∀ n : ℕ, ⟪doiBasisX n, u⟫_ℝ = 0) : u = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let fC : ℝ → ℂ := fun θ ↦ (u.1 θ : ℂ)
  have hf_mem_Ioo : MemLp fC 2 (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    Complex.ofRealCLM.comp_memLp u.1
  have hf_mem_Ioc0 : MemLp fC 2 (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) := by
    rw [zero_add, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hf_mem_Ioo
  have hf_mem_circle : MemLp (AddCircle.liftIoc (2 * Real.pi) 0 fC) 2 AddCircle.haarAddCircle :=
    hf_mem_Ioc0.memLp_liftIoc.haarAddCircle
  let F : Lp ℂ 2 AddCircle.haarAddCircle := hf_mem_circle.toLp _
  have hF_zero : F = 0 := by
    apply fourierBasis.repr.injective; ext k
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, fourierBasis_repr,
      fourierCoeff_congr_ae hf_mem_circle.coeFn_toLp, fourierCoeff_liftIoc_eq,
      fourierCoeffOn_eq_integral]
    simp only [sub_zero, one_div, Complex.real_smul, smul_eq_mul, mul_eq_zero]; right
    have : Fact (0 < 0 + 2 * Real.pi - 0) := ⟨by linarith [Real.two_pi_pos]⟩
    have hexp : ∀ θ : ℝ, fourier (-k) (θ : AddCircle (0 + 2 * Real.pi - 0)) * fC θ =
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * (u.1 θ : ℂ) := fun θ ↦ by
      rw [fourier_coe_apply]; congr 1
      have h2pi : ((0 + 2 * Real.pi - 0 : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_pos.ne']
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast; simp only [zero_add, sub_zero]; field_simp [h2pi, hpi]
    rw [intervalIntegral.integral_congr fun θ _ ↦ hexp θ, zero_add]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
        intervalIntegral.integral_ofReal, DoiX.integral_eq_zero u, Complex.ofReal_zero]
    · by_cases hodd : k % 2 ≠ 0
      · have hint_f : IntervalIntegrable
            (fun θ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * (u.1 θ : ℂ))
            volume 0 (2 * Real.pi) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le,
            integrableOn_Ioc_iff_integrableOn_Ioo]
          refine (hf_mem_Ioo.integrable one_le_two).bdd_mul (c := 1)
            (by fun_prop : Continuous fun θ : ℝ ↦
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))).aestronglyMeasurable
            (ae_of_all _ fun θ ↦ ?_)
          rw [show -Complex.I * (k : ℂ) * (θ : ℂ) = ((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hsub1 : uIcc 0 Real.pi ⊆ uIcc 0 (2 * Real.pi) := by
          rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le Real.two_pi_pos.le]
          exact Icc_subset_Icc_right (by linarith [Real.pi_pos])
        have hsub2 : uIcc Real.pi (2 * Real.pi) ⊆ uIcc 0 (2 * Real.pi) := by
          rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le Real.two_pi_pos.le]
          exact Icc_subset_Icc_left Real.pi_pos.le
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_f.mono_set hsub1) (hint_f.mono_set hsub2)]
        have hshift :
            (∫ θ in Real.pi..(2 * Real.pi),
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * (u.1 θ : ℂ)) =
            -∫ θ in (0 : ℝ)..Real.pi,
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * (u.1 θ : ℂ) := by
          have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
            (fun θ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * (u.1 θ : ℂ)) Real.pi
          rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
          rw [← hcomp, ← intervalIntegral.integral_neg,
            intervalIntegral.integral_of_le Real.pi_pos.le,
            intervalIntegral.integral_of_le Real.pi_pos.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [DoiX.ae_add_pi u] with θ hθ
          rw [hθ, show -Complex.I * (k : ℂ) * ((θ + Real.pi : ℝ) : ℂ) =
              -Complex.I * (k : ℂ) * (θ : ℂ) + (k : ℂ) * (((-Real.pi : ℝ) : ℂ) * Complex.I) by
              push_cast; ring, Complex.exp_add, Complex.exp_int_mul,
            show ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
            (Int.not_even_iff_odd.mp (by rwa [Int.even_iff])).neg_one_zpow]
          ring
        rw [hshift, add_neg_cancel]
      · push Not at hodd
        obtain ⟨m, rfl⟩ := Int.even_iff.mpr hodd
        have hm0 : m ≠ 0 := by omega
        let n : ℕ := m.natAbs - 1
        have hn_succ : ((n + 1 : ℕ) : ℝ) = (m.natAbs : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm0))
        have hcos_eq : ∀ θ : ℝ, Real.cos (((m + m : ℤ) : ℝ) * θ) =
            Real.sqrt Real.pi * doiBasisFn n θ := fun θ ↦ by
          dsimp only [doiBasisFn]
          have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
          have hcos_abs : Real.cos (((m + m : ℤ) : ℝ) * θ) =
              Real.cos (2 * ((n : ℝ) + 1) * θ) := by
            rcases le_total 0 m with hm_pos | hm_neg
            · have hm_abs : (m.natAbs : ℝ) = (m : ℝ) := by
                rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm_pos]
              have harg : ((m + m : ℤ) : ℝ) * θ = 2 * ((n : ℝ) + 1) * θ := by
                have h2 : ((m + m : ℤ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by
                  rw [hn_succ, hm_abs]; push_cast; ring
                rw [h2]; push_cast; ring
              rw [harg]
            · have hm_abs : (m.natAbs : ℝ) = -(m : ℝ) := by
                rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hm_neg, Int.cast_neg]
              have harg : ((m + m : ℤ) : ℝ) * θ = -(2 * ((n : ℝ) + 1) * θ) := by
                have h2 : ((m + m : ℤ) : ℝ) = -(2 * ((n + 1 : ℕ) : ℝ)) := by
                  rw [hn_succ, hm_abs]; push_cast; ring
                rw [h2]; push_cast; ring
              rw [harg, Real.cos_neg]
          rw [hcos_abs]; field_simp [hpi]
        have hre : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((m + m : ℤ) : ℝ) * θ) * u.1 θ = 0 := by
          simp_rw [hcos_eq, mul_assoc]
          rw [intervalIntegral.integral_const_mul]
          have hinner_u : ∫ θ in (0 : ℝ)..(2 * Real.pi), doiBasisFn n θ * u.1 θ =
              ⟪doiBasisX n, u⟫_ℝ := by
            change _ = ⟪(doiBasisX n : L2TwoPi), u.1⟫_ℝ
            rw [L2.inner_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
              integral_Ioc_eq_integral_Ioo]
            refine integral_congr_ae ?_
            filter_upwards [coeFn_doiBasisX n] with θ hθ
            rw [hθ, RCLike.inner_apply, conj_trivial, mul_comm]
          rw [hinner_u, hu n, mul_zero]
        have him : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.sin (((m + m : ℤ) : ℝ) * θ) * u.1 θ = 0 := by
          have href := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
            (fun θ : ℝ ↦ Real.sin (((m + m : ℤ) : ℝ) * θ) * u.1 θ) (2 * Real.pi)
          rw [sub_zero, sub_self] at href
          have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.sin (((m + m : ℤ) : ℝ) * (2 * Real.pi - θ)) * u.1 (2 * Real.pi - θ) =
              -∫ θ in (0 : ℝ)..(2 * Real.pi),
                Real.sin (((m + m : ℤ) : ℝ) * θ) * u.1 θ := by
            rw [← intervalIntegral.integral_neg,
              intervalIntegral.integral_of_le Real.two_pi_pos.le,
              intervalIntegral.integral_of_le Real.two_pi_pos.le,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine integral_congr_ae ?_
            filter_upwards [DoiX.ae_two_pi_sub u] with θ hθ
            rw [hθ, show ((m + m : ℤ) : ℝ) * (2 * Real.pi - θ) =
                (-(((m + m : ℤ) : ℝ) * θ)) + (m + m : ℤ) * (2 * Real.pi) by ring,
              Real.sin_add_int_mul_two_pi, Real.sin_neg]
            ring
          linarith
        have hsplit_c : ∀ θ : ℝ,
            Complex.exp (-Complex.I * ((m + m : ℤ) : ℂ) * (θ : ℂ)) * (u.1 θ : ℂ) =
              ((Real.cos (((m + m : ℤ) : ℝ) * θ) * u.1 θ : ℝ) : ℂ) -
                Complex.I * ((Real.sin (((m + m : ℤ) : ℝ) * θ) * u.1 θ : ℝ) : ℂ) := fun θ ↦ by
          rw [show -Complex.I * ((m + m : ℤ) : ℂ) * (θ : ℂ) =
            (((-(((m + m : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
          push_cast; ring
        simp_rw [hsplit_c]
        have hint_re_r := intervalIntegrable_bdd_mul_L2
          (fun θ : ℝ ↦ Real.cos (((m + m : ℤ) : ℝ) * θ)) (by fun_prop) 1
          (fun θ ↦ Real.abs_cos_le_one _) u.1
        have hint_im_r := intervalIntegrable_bdd_mul_L2
          (fun θ : ℝ ↦ Real.sin (((m + m : ℤ) : ℝ) * θ)) (by fun_prop) 1
          (fun θ ↦ Real.abs_sin_le_one _) u.1
        have hint_im_c : IntervalIntegrable
            (fun θ : ℝ ↦ ((Real.sin (((m + m : ℤ) : ℝ) * θ) * u.1 θ : ℝ) : ℂ))
            volume 0 (2 * Real.pi) :=
          ⟨hint_im_r.1.ofReal, hint_im_r.2.ofReal⟩
        have hsub_int := intervalIntegral.integral_sub
          ⟨hint_re_r.1.ofReal, hint_re_r.2.ofReal⟩ (hint_im_c.const_mul Complex.I)
        have hre_c : (∫ x in (0 : ℝ)..(2 * Real.pi),
            RCLike.ofReal (Real.cos (((m + m : ℤ) : ℝ) * x) * u.1 x)) =
            (RCLike.ofReal (∫ x in (0 : ℝ)..(2 * Real.pi),
              Real.cos (((m + m : ℤ) : ℝ) * x) * u.1 x) : ℂ) :=
          intervalIntegral.integral_ofReal
        have him_c : (∫ x in (0 : ℝ)..(2 * Real.pi),
            RCLike.ofReal (Real.sin (((m + m : ℤ) : ℝ) * x) * u.1 x)) =
            (RCLike.ofReal (∫ x in (0 : ℝ)..(2 * Real.pi),
              Real.sin (((m + m : ℤ) : ℝ) * x) * u.1 x) : ℂ) :=
          intervalIntegral.integral_ofReal
        refine hsub_int.trans ?_
        rw [intervalIntegral.integral_const_mul]
        change (∫ x in (0 : ℝ)..(2 * Real.pi),
            RCLike.ofReal (Real.cos (((m + m : ℤ) : ℝ) * x) * u.1 x)) -
          Complex.I * (∫ x in (0 : ℝ)..(2 * Real.pi),
            RCLike.ofReal (Real.sin (((m + m : ℤ) : ℝ) * x) * u.1 x)) = 0
        rw [hre_c, him_c, hre, him]
        simp
  have hae_F : (F : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] 0 := by
    rw [hF_zero]; exact Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
  have hae_vol : AddCircle.liftIoc (2 * Real.pi) 0 fC =ᵐ[volume] 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure (hf_mem_circle.coeFn_toLp.symm.trans hae_F) _
  have hae_Ioc : fC =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 := by
    have hpre := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).quasiMeasurePreserving.ae_eq_comp
      hae_vol
    rw [zero_add] at hpre
    filter_upwards [hpre, ae_restrict_mem measurableSet_Ioc] with θ hθ hmem
    have hlift : AddCircle.liftIoc (2 * Real.pi) 0 fC (θ : AddCircle (2 * Real.pi)) = fC θ := by
      simpa only [zero_add] using AddCircle.liftIoc_coe_apply (a := 0) (f := fC)
        (by simpa only [zero_add] using hmem)
    exact hlift ▸ hθ
  apply Subtype.ext; apply Lp.ext
  have hae_Ioo : (u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] 0 :=
    (hae_Ioc.mono fun θ hθ ↦ Complex.ofReal_eq_zero.mp hθ).filter_mono
      (le_of_eq (congrArg MeasureTheory.ae (Measure.restrict_congr_set Ioo_ae_eq_Ioc)))
  filter_upwards [hae_Ioo, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (2 * Real.pi)))] with θ hθ hz
  exact hθ.trans hz.symm

/-- Density of `Submodule.span ℝ (Set.range doiBasisX)` in `DoiX`. -/
theorem dense_span_doiBasisX : Dense (Submodule.span ℝ (Set.range doiBasisX) : Set DoiX) := by
  let S : Submodule ℝ DoiX := Submodule.span ℝ (Set.range doiBasisX)
  have hS_bot : Sᗮ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    exact eq_zero_of_forall_inner_doiBasisX_eq_zero x fun n ↦
      hx (doiBasisX n) (Submodule.subset_span ⟨n, rfl⟩)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    ← Submodule.orthogonal_orthogonal_eq_closure, hS_bot, Submodule.bot_orthogonal_eq_top]
  simp

private lemma inner_gradient_doiBasisY_eq (w : DoiY) (n : ℕ) :
    ⟪TauCeti.W1p.gradient (doiBasisY n).1, TauCeti.W1p.gradient w.1⟫_ℝ =
      4 * (((n : ℝ) + 1) ^ 2) * ⟪doiBasisX n, doiEmbed w⟫_ℝ := by
  have hcont : ContDiff ℝ 1 (doiBasisDerivFn n) := by
    change ContDiff ℝ 1 fun θ ↦
      -(2 * ((n : ℝ) + 1) / Real.sqrt Real.pi) * Real.sin (2 * ((n : ℝ) + 1) * θ)
    fun_prop
  obtain ⟨φ, hφ_val, hφ_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := I2pi) (p := 2) isOpen_univ hcont.contDiffOn
      isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  let φRep : C(Icc 0 (2 * Real.pi), ℝ) :=
    ⟨fun t ↦ doiBasisDerivFn n t.1, by dsimp only [doiBasisDerivFn]; fun_prop⟩
  have hφ_rep : TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos φ = φRep := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.two_pi_pos _ φRep).2
    filter_upwards [hφ_val, ae_restrict_mem measurableSet_Ioo] with θ hθ hmem
    rwa [projIcc_of_mem Real.two_pi_pos.le (Ioo_subset_Icc_self hmem)]
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    Real.two_pi_pos w.1 φ
  have hsin0 : φRep ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ = 0 := by
    simp [φRep, doiBasisDerivFn]
  have hsin2pi : φRep ⟨2 * Real.pi, right_mem_Icc.mpr Real.two_pi_pos.le⟩ = 0 := by
    simp only [φRep, ContinuousMap.coe_mk, doiBasisDerivFn,
      show 2 * ((n : ℝ) + 1) * (2 * Real.pi) = ((4 * (n + 1) : ℕ) : ℝ) * Real.pi by
        push_cast; ring,
      Real.sin_nat_mul_pi, mul_zero]
  simp only [← doiRep_def, TauCeti.W1p.intervalTraceL_apply, hφ_rep, hsin2pi, hsin0,
    mul_zero, sub_self, zero_sub] at hibp
  have hlhs : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      doiRep w (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ) *
        TauCeti.W1p.gradient φ θ =
      -4 * (((n : ℝ) + 1) ^ 2) * ⟪doiBasisX n, doiEmbed w⟫_ℝ := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    have hae : (fun θ : ℝ ↦ doiRep w (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ) *
        TauCeti.W1p.gradient φ θ) =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))]
        fun θ : ℝ ↦ (-4 * (((n : ℝ) + 1) ^ 2)) *
          (doiBasisFn n θ * TauCeti.W1p.value w.1 θ) := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.two_pi_pos w.1,
        hφ_grad] with θ hv hg
      rw [doiRep_def, ← hv, hg]
      simp only [gradient_eq_deriv, (hasDerivAt_doiBasisDerivFn n θ).deriv, conj_trivial]
      ring
    rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    congr 1
    change _ = ⟪(doiBasisX n : L2TwoPi), (doiEmbed w : L2TwoPi)⟫_ℝ
    rw [L2.inner_def, coe_doiEmbed_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_doiBasisX n] with θ hθ
    rw [hθ, RCLike.inner_apply, conj_trivial, mul_comm]
  have hrhs : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      TauCeti.W1p.gradient w.1 θ *
        φRep (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ) =
      ⟪TauCeti.W1p.gradient (doiBasisY n).1, TauCeti.W1p.gradient w.1⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_doiBasisY_ae n, ae_restrict_mem measurableSet_Ioo] with θ hg hmem
    rw [hg, RCLike.inner_apply, conj_trivial,
      projIcc_of_mem Real.two_pi_pos.le (Ioo_subset_Icc_self hmem)]
    rfl
  linarith

theorem inner_doiBasisY_eq_mul_inner_doiBasisX (w : DoiY) (n : ℕ) :
    ⟪doiBasisY n, w⟫_ℝ = (1 + 4 * (((n : ℝ) + 1) ^ 2)) * ⟪doiBasisX n, doiEmbed w⟫_ℝ := by
  rw [inner_doiY_eq, value_doiBasisY, inner_gradient_doiBasisY_eq]
  have hx : ⟪(doiBasisX n : L2TwoPi), TauCeti.W1p.value w.1⟫_ℝ = ⟪doiBasisX n, doiEmbed w⟫_ℝ := by
    rw [← coe_doiEmbed_apply]; rfl
  rw [hx]; ring

/-- Density of `Submodule.span ℝ (Set.range doiBasisY)` in `DoiY`. -/
theorem dense_span_doiBasisY : Dense (Submodule.span ℝ (Set.range doiBasisY) : Set DoiY) := by
  let S : Submodule ℝ DoiY := Submodule.span ℝ (Set.range doiBasisY)
  have hS_bot : Sᗮ = ⊥ := by
    rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_bot]
    refine doiEmbed_injective
      ((eq_zero_of_forall_inner_doiBasisX_eq_zero (doiEmbed w) fun n ↦ ?_).trans
        (map_zero doiEmbed).symm)
    have hy := hw (doiBasisY n) (Submodule.subset_span ⟨n, rfl⟩)
    rw [inner_doiBasisY_eq_mul_inner_doiBasisX] at hy
    exact (mul_eq_zero.mp hy).resolve_left (by positivity)
  have htop : S.topologicalClosure = ⊤ := by
    have h1 : Sᗮᗮ = S.topologicalClosure := Submodule.orthogonal_orthogonal_eq_closure S
    have h2 : (⊥ : Submodule ℝ DoiY)ᗮ = ⊤ := Submodule.bot_orthogonal_eq_top
    exact h1.symm.trans ((congrArg Submodule.orthogonal hS_bot).trans h2)
  rw [dense_iff_closure_eq]
  change closure (S : Set DoiY) = Set.univ
  rw [← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- The Galerkin filtration on `DoiY` generated by the orthogonal cosine eigenbasis `doiBasisY`. -/
@[expose]
noncomputable def doiGalerkinFiltration : GalerkinFiltration DoiY where
  basisVec := doiBasisY
  linearIndependent := by
    rw [linearIndependent_iff']
    intro s g hg n hn
    have hgX : ∑ i ∈ s, g i • doiBasisX i = 0 := by
      have h1 := congrArg doiEmbed hg
      rw [map_sum, map_zero] at h1
      simpa only [map_smul, doiEmbed_doiBasisY] using h1
    have hinner := congrArg (fun u : DoiX ↦ ⟪u, doiBasisX n⟫_ℝ) hgX
    simp only [sum_inner, inner_smul_left, starRingEnd_apply, star_trivial, inner_zero_left,
      inner_doiBasisX_eq] at hinner
    rw [Finset.sum_eq_single n] at hinner
    · simpa using hinner
    · intro m _ hmn; simp [hmn]
    · intro hnot; exact absurd hn hnot
  dense_iSup_span := by
    have hunion : (⋃ n : ℕ, (Submodule.span ℝ (doiBasisY '' Iio n) : Set DoiY)) =
        (Submodule.span ℝ (Set.range doiBasisY) : Set DoiY) := by
      ext u; simp only [mem_iUnion, SetLike.mem_coe]
      refine ⟨fun ⟨n, hu⟩ ↦ Submodule.span_mono (image_subset_range _ _) hu, fun hu ↦ ?_⟩
      induction hu using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨k, rfl⟩ := hmem
        exact ⟨k + 1, Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩⟩
      | zero => exact ⟨0, Submodule.zero_mem _⟩
      | add _ _ _ _ ih1 ih2 =>
        obtain ⟨n₁, h1⟩ := ih1; obtain ⟨n₂, h2⟩ := ih2
        exact ⟨max n₁ n₂, Submodule.add_mem _
          (Submodule.span_mono (image_mono (Iio_subset_Iio (le_max_left _ _))) h1)
          (Submodule.span_mono (image_mono (Iio_subset_Iio (le_max_right _ _))) h2)⟩
      | smul r _ _ ih =>
        obtain ⟨n, h⟩ := ih; exact ⟨n, Submodule.smul_mem _ r h⟩
    rw [hunion]; exact dense_span_doiBasisY

/-! #### Rellich–Kondrachov Compactness of `doiEmbed` -/

/-- Rellich–Kondrachov compact embedding `doiEmbed : DoiY →L[ℝ] DoiX`. -/
theorem isCompactOperator_doiEmbed : IsCompactOperator doiEmbed := by
  let c : DoiY →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ : Icc 0 (2 * Real.pi))).comp
      ((TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos).comp DoiY.subtypeL)
  have hrep_const : TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos
      (TauCeti.W1p.const (mu := volume) (Omega := I2pi) (p := 2) (1 : ℝ)) =
      ContinuousMap.const _ 1 := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.two_pi_pos _ _).2
    rw [TauCeti.W1p.value_const]
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ)] with θ hθ
    change ((Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ) : ℝ → ℝ) θ) = 1
    rw [hθ]; rfl
  let diffCLM : DoiY →L[ℝ] W12TwoPi :=
    DoiY.subtypeL - c.smulRight (TauCeti.W1p.const (mu := volume) (Omega := I2pi) (p := 2) (1 : ℝ))
  let lift0 : DoiY →L[ℝ] TauCeti.W1p0 volume I2pi 2 :=
    ContinuousLinearMap.codRestrict diffCLM
      (TauCeti.w1p0Submodule volume I2pi 2).toSubmodule fun u ↦ by
        change diffCLM u ∈ TauCeti.w1p0Submodule volume I2pi 2
        rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) Real.two_pi_pos]
        simp only [diffCLM, sub_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
          ContinuousLinearMap.smulRight_apply, map_sub, map_smul, TauCeti.W1p.intervalTraceL_apply,
          hrep_const]
        rw [← TauCeti.W1p.intervalTraceL_apply, ((mem_doiY_iff u.1).mp u.2).2]
        ext <;> simp [c]
  let T_amb : DoiY →L[ℝ] L2TwoPi :=
    (TauCeti.W1p0.valueL (mu := volume) (Omega := I2pi) (p := 2)).comp lift0 +
      c.smulRight (Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ))
  have hT_comp : IsCompactOperator T_amb := by
    have h1 : IsCompactOperator
        ((TauCeti.W1p0.valueL (mu := volume) (Omega := I2pi) (p := 2)).comp lift0) :=
      (TauCeti.W1p0.isCompactOperator_valueL (by norm_num)
        (by simpa using Metric.isBounded_Ioo 0 (2 * Real.pi))).comp_clm lift0
    let rank1 : ℝ →L[ℝ] L2TwoPi :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight
        (Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ))
    have hrank1 : IsCompactOperator rank1 := by
      refine (isCompactOperator_iff_isCompact_closure_image_ball rank1.toLinearMap one_pos).mpr ?_
      have hcomp := (isCompact_closedBall (0 : ℝ) 1).image rank1.continuous
      exact hcomp.of_isClosed_subset isClosed_closure
        (closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hcomp.isClosed)
    have hsmul : c.smulRight (Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ)) =
        rank1.comp c := ContinuousLinearMap.ext fun u ↦ by simp [rank1]
    exact h1.add (hsmul ▸ hrank1.comp_clm c)
  have hfactor : DoiX.subtypeL.comp doiEmbed = T_amb := by
    apply ContinuousLinearMap.ext; intro u
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      coe_doiEmbed_apply, T_amb, add_apply, TauCeti.W1p0.valueL_apply,
      ContinuousLinearMap.smulRight_apply]
    change TauCeti.W1p.value u.1 =
      TauCeti.W1p.value (diffCLM u) +
        c u • Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ)
    simp only [diffCLM, sub_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      ContinuousLinearMap.smulRight_apply]
    rw [← TauCeti.W1p.valueL_apply (u := u.1),
      ← TauCeti.W1p.valueL_apply
        (u := u.1 - c u • TauCeti.W1p.const (mu := volume) (Omega := I2pi) (p := 2) (1 : ℝ)),
      map_sub, map_smul, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.value_const]
    change TauCeti.W1p.value u.1 =
      TauCeti.W1p.value u.1 - c u • Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ) +
        c u • Lp.const 2 (volume.restrict (Ioo 0 (2 * Real.pi))) (1 : ℝ)
    abel
  refine (isCompactOperator_iff_isCompact_closure_image_ball doiEmbed.toLinearMap one_pos).mpr ?_
  have hclosed_embed : Topology.IsClosedEmbedding (DoiX.subtypeL : DoiX →L[ℝ] L2TwoPi) :=
    isClosed_doiX.isClosedEmbedding_subtypeVal
  have himg : (DoiX.subtypeL : DoiX →L[ℝ] L2TwoPi) '' (doiEmbed '' Metric.ball (0 : DoiY) 1) =
      T_amb '' Metric.ball (0 : DoiY) 1 := by
    rw [← Set.image_comp]
    exact Set.image_congr fun u _ ↦ congrArg (fun f : DoiY →L[ℝ] L2TwoPi ↦ f u) hfactor
  have hcomp_emb : IsCompact
      ((DoiX.subtypeL : DoiX →L[ℝ] L2TwoPi) '' closure (doiEmbed '' Metric.ball (0 : DoiY) 1)) := by
    rw [← hclosed_embed.closure_image_eq, himg]
    exact hT_comp.isCompact_closure_image_ball 1
  exact hclosed_embed.toIsInducing.isCompact_iff.mpr hcomp_emb

end Papers.arxiv_1801_03450
