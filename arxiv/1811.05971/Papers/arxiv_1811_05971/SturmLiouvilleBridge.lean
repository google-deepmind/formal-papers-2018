module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Rundell, Masahiro Yamamoto,
   "Recovery of a potential in a fractional diffusion equation", arXiv:1811.05971 (v1),
   https://arxiv.org/abs/1811.05971. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SingularSturmLiouville.Basic
public import TauCeti.Analysis.Complex.GrowthOrder

import PaperLib.Analysis.Complex.HadamardQuotient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sturm–Liouville Bridge for `L²(0, 1)` Potentials

This module bridges the regular Sturm–Liouville initial-value problem
`-φ''(x) + q(x) φ(x) = λ φ(x)`, `φ(0) = 0`, `φ'(0) = 1` (Equation (16) in `pot_paper.tex`) for
`q ∈ L²(0, 1)` to the Savchuk–Shkalikov
Carathéodory fundamental solutions `SingularSturmLiouville.fundS` and `fundSQuasi` with
primitive potential `σ_q(x) = ∫₀ˣ q(t) dt`.

## Main declarations

* `potentialPrimitive`, `continuousOn_potentialPrimitive`, `memLp_potentialPrimitive`,
  `ae_eq_of_potentialPrimitive_eq_add_const`: primitive `σ_q(x) = ∫₀ˣ q(t) dt`, its continuity and
  `L²(0, 1)` membership, and recovery of `q` modulo `a.e.` equality from `σ_{q₁} = σ_{q₂} + c`.
* `slSol`, `slSolDeriv`, `hasDerivWithinAt_slSol`, `slSolDeriv_eq_one_add_integral`,
  `slSol_ae_second_deriv`, `eq_slSol_of_integral_ode`, `eq_slSol_of_hasDerivWithinAt`:
  Carathéodory representation of `φ(x; q, λ)` and `φ'(x; q, λ)`, regularity, conjugation, and
  uniqueness among integral and classical solutions.
* `orderLE_slSol_end`, `orderLE_slSolDeriv_end`: entire growth order `≤ 1/2` of
  `λ ↦ φ(1; q, λ)` and `λ ↦ φ'(1; q, λ)` via a smooth energy estimate.
* `slSol_neg_sq_asymptotic`, `slSolDeriv_neg_sq_asymptotic`: large negative spectral asymptotics
  `r e^{-r} φ(1; q, -r²) → 1/2` and `e^{-r} φ'(1; q, -r²) → 1/2` as `r → +∞`.
* `im_eq_zero_of_slSolDeriv_end_eq_zero`, `deriv_slSolDeriv_end_ne_zero_of_eq_zero`,
  `slSol_end_eq_of_same_dirichlet_spectrum`, `slSolDeriv_end_eq_of_same_neumann_spectrum`:
  reality and simplicity of Dirichlet and Neumann eigenvalues and Hadamard determination of
  `φ(1; q, ·)` and `φ'(1; q, ·)` from their zero sets.

## Source correspondence

Corresponds to Section 3 (Equation (16), `pot_paper.tex:373–496`) of Rundell–Yamamoto (2018),
establishing the analytic properties of `φ(x; q, λ)` needed for Borg's two-spectrum theorem and
Gel'fand–Levitan endpoint-norming conversion under standard Lean axioms.
-/

namespace Papers.arxiv_1811_05971

open Bornology Filter MeasureTheory Set Topology

public section

/-! ### 1. Potential Primitive `σ_q` -/

/-- Primitive `σ_q(x) = ∫₀ˣ q(t) dt` representing an `L²(0, 1)` potential in the
Savchuk–Shkalikov Carathéodory Sturm–Liouville formulation. -/
noncomputable def potentialPrimitive (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, q t

theorem potentialPrimitive_def (q : ℝ → ℝ) :
    potentialPrimitive q = fun x ↦ ∫ t in (0 : ℝ)..x, q t := by rfl

@[simp, grind =]
theorem potentialPrimitive_apply (q : ℝ → ℝ) (x : ℝ) :
    potentialPrimitive q x = ∫ t in (0 : ℝ)..x, q t := by rfl

@[grind =]
theorem potentialPrimitive_zero (q : ℝ → ℝ) : potentialPrimitive q 0 = 0 := by
  simp [potentialPrimitive_apply]

private lemma isFiniteMeasure_Ioc_unit : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_unit_of_memLp {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) : IntervalIntegrable q volume 0 1 := by
  have hfin := isFiniteMeasure_Ioc_unit
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hq.integrable one_le_two)

/-- For `q ∈ L²(0, 1)`, its primitive `potentialPrimitive q` is continuous on `[0, 1]`. -/
theorem continuousOn_potentialPrimitive {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    ContinuousOn (potentialPrimitive q) (Icc 0 1) := by
  rw [potentialPrimitive_def, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_unit_of_memLp hq) left_mem_uIcc

/-- For `q ∈ L²(0, 1)`, its primitive `potentialPrimitive q` lies in `L²(0, 1)`. -/
theorem memLp_potentialPrimitive {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    MemLp (potentialPrimitive q) 2 (volume.restrict (Ioc 0 1)) := by
  have hfin := isFiniteMeasure_Ioc_unit
  have hcont := continuousOn_potentialPrimitive hq
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound
    ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

private lemma eqOn_Ioo_of_ae_eq_zero_continuousOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_ae : f =ᵐ[volume.restrict (Ioc 0 1)] 0) : Set.EqOn f 0 (Ioo 0 1) := by
  intro x hx
  by_contra hx0
  have hnh : {t | f t ≠ 0} ∈ 𝓝[Icc 0 1] x :=
    (hf_cont x (Ioo_subset_Icc_self hx)).eventually_ne hx0
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx.1 hx.2)] at hnh
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hx) hnh)
  have hnull : volume.restrict (Ioc 0 1) {t : ℝ | f t ≠ 0} = 0 := ae_iff.mp hf_ae
  have hpos : 0 < volume (Metric.ball x ε) := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hle : volume (Metric.ball x ε) ≤ volume.restrict (Ioc 0 1) {t : ℝ | f t ≠ 0} := by
    rw [Measure.restrict_apply₀ (NullMeasurableSet.of_null hnull)]
    calc volume (Metric.ball x ε)
        = volume (Metric.ball x ε ∩ Ioc 0 1) := by
          congr 1; ext t; exact ⟨fun ht ↦ ⟨ht, Ioo_subset_Ioc_self (hball ht).1⟩, fun ht ↦ ht.1⟩
      _ ≤ volume ({t : ℝ | f t ≠ 0} ∩ Ioc 0 1) :=
          measure_mono fun t ht ↦ ⟨(hball ht.1).2, ht.2⟩
  exact hpos.ne' (le_antisymm (hle.trans hnull.le) bot_le)

/-- If `σ_{q₁} = σ_{q₂} + c` a.e. on `(0, 1]` for `q₁, q₂ ∈ L²(0, 1)`, then `c = 0`. -/
theorem eq_zero_of_potentialPrimitive_ae_eq_add_const {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1))) {c : ℝ}
    (h : potentialPrimitive q₁ =ᵐ[volume.restrict (Ioc 0 1)]
      fun t ↦ potentialPrimitive q₂ t + c) : c = 0 := by
  let d (t : ℝ) : ℝ := potentialPrimitive q₁ t - (potentialPrimitive q₂ t + c)
  have hd_cont : ContinuousOn d (Icc 0 1) :=
    (continuousOn_potentialPrimitive hq₁).fun_sub
      ((continuousOn_potentialPrimitive hq₂).fun_add continuousOn_const)
  have hd_ae : d =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
    filter_upwards [h] with t ht; dsimp only [d]; rw [ht, sub_self]; rfl
  have hd_Ioo := eqOn_Ioo_of_ae_eq_zero_continuousOn hd_cont hd_ae
  have hd_tend : Tendsto d (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (d 0)) :=
    (hd_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hzero_tend : Tendsto d (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hd_Ioo ht).symm)
  have hmem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have : NeBot (𝓝[Ioo (0 : ℝ) 1] 0) := mem_closure_iff_nhdsWithin_neBot.mp hmem
  simpa [d] using tendsto_nhds_unique hd_tend hzero_tend

/-- If `potentialPrimitive q₁` and `potentialPrimitive q₂` agree modulo an additive constant a.e.
on `(0, 1]` for `q₁, q₂ ∈ L²(0, 1)`, then `q₁ = q₂` a.e. on `(0, 1]`. -/
theorem ae_eq_of_potentialPrimitive_eq_add_const {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    (h : ∃ c : ℝ, potentialPrimitive q₁ =ᵐ[volume.restrict (Ioc 0 1)]
      fun t ↦ potentialPrimitive q₂ t + c) :
    q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ := by
  obtain ⟨c, hc⟩ := h
  obtain rfl := eq_zero_of_potentialPrimitive_ae_eq_add_const hq₁ hq₂ hc
  let d (t : ℝ) : ℝ := potentialPrimitive q₁ t - potentialPrimitive q₂ t
  have hd_cont : ContinuousOn d (Icc 0 1) :=
    (continuousOn_potentialPrimitive hq₁).fun_sub (continuousOn_potentialPrimitive hq₂)
  have hd_ae : d =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
    filter_upwards [hc] with t ht; dsimp only [d]; rw [ht, add_zero, sub_self]; rfl
  have hd_Ioo := eqOn_Ioo_of_ae_eq_zero_continuousOn hd_cont hd_ae
  have h1 := ae_restrict_of_ae (s := Ioc (0 : ℝ) 1)
    (intervalIntegrable_unit_of_memLp hq₁).ae_hasDerivAt_integral
  have h2 := ae_restrict_of_ae (s := Ioc (0 : ℝ) 1)
    (intervalIntegrable_unit_of_memLp hq₂).ae_hasDerivAt_integral
  have hne1 : ∀ᵐ x ∂volume.restrict (Ioc 0 1), x ≠ (1 : ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 1))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, h1, h2] with x hx hne hx1 hx2
  have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  have hx_u : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact Ioo_subset_Icc_self hx_Ioo
  have hev : (fun t ↦ ∫ s in (0 : ℝ)..t, q₁ s) =ᶠ[𝓝 x] fun t ↦ ∫ s in (0 : ℝ)..t, q₂ s :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_Ioo) fun t ht ↦ by
      simpa only [d, potentialPrimitive_apply, Pi.zero_apply, sub_eq_zero] using hd_Ioo ht
  exact ((hx1 hx_u 0 left_mem_uIcc).congr_of_eventuallyEq hev.symm).unique
    (hx2 hx_u 0 left_mem_uIcc)

/-! ### 2. Sturm–Liouville Solution `φ(x; q, λ)` and Carathéodory ODE Bridge -/

/-- Canonical Sturm–Liouville solution `φ(x; q, λ)` of `-φ'' + q φ = λ φ` with `φ(0) = 0`,
`φ'(0) = 1` (Equation (16)), defined via `SingularSturmLiouville.fundS 1 (potentialPrimitive q)`. -/
noncomputable def slSol (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  SingularSturmLiouville.fundS 1 (potentialPrimitive q) x lam

/-- Classical derivative `φ'(x; q, λ) = σ_q(x) φ(x; q, λ) + φ^[1](x; q, λ)`. -/
noncomputable def slSolDeriv (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) : ℂ :=
  (potentialPrimitive q x : ℂ) * slSol q x lam +
    SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) x lam

theorem slSol_def (q : ℝ → ℝ) :
    slSol q = fun x lam ↦ SingularSturmLiouville.fundS 1 (potentialPrimitive q) x lam := by rfl

@[simp, grind =]
theorem slSol_apply (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    slSol q x lam = SingularSturmLiouville.fundS 1 (potentialPrimitive q) x lam := by rfl

theorem slSolDeriv_def (q : ℝ → ℝ) :
    slSolDeriv q = fun x lam ↦ (potentialPrimitive q x : ℂ) * slSol q x lam +
      SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) x lam := by rfl

@[simp, grind =]
theorem slSolDeriv_apply (q : ℝ → ℝ) (x : ℝ) (lam : ℂ) :
    slSolDeriv q x lam = (potentialPrimitive q x : ℂ) * slSol q x lam +
      SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) x lam := by rfl

@[grind =]
theorem slSol_zero (q : ℝ → ℝ) (lam : ℂ) : slSol q 0 lam = 0 := by simp [slSol_apply]

@[grind =]
theorem slSolDeriv_zero (q : ℝ → ℝ) (lam : ℂ) : slSolDeriv q 0 lam = 1 := by
  simp [slSolDeriv_apply]

/-- Joint continuity of `(x, λ) ↦ slSol q x λ` on `[0, 1] × ℂ` for `q ∈ L²(0, 1)`. -/
theorem continuousOn_slSol {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    ContinuousOn (fun p : ℝ × ℂ ↦ slSol q p.1 p.2) (Icc 0 1 ×ˢ univ) := by
  simpa only [slSol_def] using
    SingularSturmLiouville.continuousOn_fundS zero_le_one (memLp_potentialPrimitive hq)

/-- Joint continuity of `(x, λ) ↦ slSolDeriv q x λ` on `[0, 1] × ℂ` for `q ∈ L²(0, 1)`. -/
theorem continuousOn_slSolDeriv {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    ContinuousOn (fun p : ℝ × ℂ ↦ slSolDeriv q p.1 p.2) (Icc 0 1 ×ˢ univ) := by
  have hσ : ContinuousOn (fun p : ℝ × ℂ ↦ (potentialPrimitive q p.1 : ℂ)) (Icc 0 1 ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_potentialPrimitive hq).comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
  have hQ := SingularSturmLiouville.continuousOn_fundSQuasi zero_le_one
    (memLp_potentialPrimitive hq)
  simpa only [slSolDeriv_apply] using (hσ.fun_mul (continuousOn_slSol hq)).fun_add hQ

/-- Entire analyticity of `λ ↦ slSol q x λ` for `q ∈ L²(0, 1)` and `x ∈ [0, 1]`. -/
theorem differentiable_slSol {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1)))
    {x : ℝ} (hx : x ∈ Icc 0 1) : Differentiable ℂ (fun lam ↦ slSol q x lam) := by
  simpa only [slSol_def] using
    SingularSturmLiouville.differentiable_fundS zero_le_one (memLp_potentialPrimitive hq) hx

/-- Entire analyticity of `λ ↦ slSolDeriv q x λ` for `q ∈ L²(0, 1)` and `x ∈ [0, 1]`. -/
theorem differentiable_slSolDeriv {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1)))
    {x : ℝ} (hx : x ∈ Icc 0 1) : Differentiable ℂ (fun lam ↦ slSolDeriv q x lam) := by
  simpa only [slSolDeriv_def, slSol_def] using
    ((differentiable_slSol hq hx).const_mul (potentialPrimitive q x : ℂ)).fun_add
      (SingularSturmLiouville.differentiable_fundSQuasi zero_le_one
        (memLp_potentialPrimitive hq) hx)

/-- Schwarz reflection symmetry `slSol q x (conj λ) = conj (slSol q x λ)` for `x ∈ [0, 1]`. -/
theorem slSol_conj {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1)))
    {x : ℝ} (hx : x ∈ Icc 0 1) (lam : ℂ) :
    slSol q x (starRingEnd ℂ lam) = starRingEnd ℂ (slSol q x lam) := by
  simpa only [slSol_apply] using
    SingularSturmLiouville.fundS_conj zero_le_one (memLp_potentialPrimitive hq) hx lam

/-- Schwarz reflection symmetry `slSolDeriv q x (conj λ) = conj (slSolDeriv q x λ)`. -/
theorem slSolDeriv_conj {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1)))
    {x : ℝ} (hx : x ∈ Icc 0 1) (lam : ℂ) :
    slSolDeriv q x (starRingEnd ℂ lam) = starRingEnd ℂ (slSolDeriv q x lam) := by
  have hQ := SingularSturmLiouville.fundSQuasi_conj zero_le_one (memLp_potentialPrimitive hq) hx lam
  simp only [slSolDeriv_apply, slSol_conj hq hx lam, hQ, map_add, map_mul, Complex.conj_ofReal]

/-- `slSol q x r` is real-valued for real `r` and `x ∈ [0, 1]`. -/
theorem slSol_im_eq_zero {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1)))
    {x : ℝ} (hx : x ∈ Icc 0 1) (r : ℝ) : (slSol q x (r : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (slSol_conj hq hx (r : ℂ)).symm)

/-- `slSolDeriv q x r` is real-valued for real `r` and `x ∈ [0, 1]`. -/
theorem slSolDeriv_im_eq_zero {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1)))
    {x : ℝ} (hx : x ∈ Icc 0 1) (r : ℝ) : (slSolDeriv q x (r : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (slSolDeriv_conj hq hx (r : ℂ)).symm)

private lemma continuousOn_slSol_space {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (lam : ℂ) :
    ContinuousOn (fun x ↦ slSol q x lam) (Icc 0 1) :=
  (continuousOn_slSol hq).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, trivial⟩

private lemma continuousOn_slSolDeriv_space {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (lam : ℂ) :
    ContinuousOn (fun x ↦ slSolDeriv q x lam) (Icc 0 1) :=
  (continuousOn_slSolDeriv hq).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, trivial⟩

private lemma hasDerivWithinAt_integral_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (fun u ↦ ∫ t in (0 : ℝ)..u, f t) (f x) (Icc 0 1) x := by
  have := Fact.mk hx
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf.continuousWithinAt hx)

/-- `slSol q · lam` is differentiable within `[0, 1]` with derivative `slSolDeriv q · lam`. -/
theorem hasDerivWithinAt_slSol {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1)))
    (lam : ℂ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (fun t ↦ slSol q t lam) (slSolDeriv q x lam) (Icc 0 1) x := by
  have hsol := SingularSturmLiouville.isSturmLiouvilleSol_fundS zero_le_one
    (memLp_potentialPrimitive hq) lam
  refine (hasDerivWithinAt_integral_of_continuousOn
    (continuousOn_slSolDeriv_space hq lam) hx).congr_of_eventuallyEq
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_) ?_
  · simpa [slSol_apply, slSolDeriv_apply] using hsol.eq_add_integral ht
  · simpa [slSol_apply, slSolDeriv_apply] using hsol.eq_add_integral hx

private lemma uIcc_subset_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : uIcc 0 x ⊆ uIcc 0 1 :=
  uIcc_subset_uIcc_left (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a b : ℝ}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma real_integral_mul_add_mul_eq_sub {f g f' g' : ℝ → ℝ}
    (hf' : IntervalIntegrable f' volume 0 1) (hg' : IntervalIntegrable g' volume 0 1)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  have hsub := uIcc_subset_unit hx
  have hAC (c : ℝ) {u' : ℝ → ℝ} (hu' : IntervalIntegrable u' volume 0 1) :
      AbsolutelyContinuousOnInterval (fun t ↦ c + ∫ s in (0 : ℝ)..t, u' s) 0 x :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hu'.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod :=
    AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub (hAC (f 0) hf') (hAC (g 0) hg')
  simp only [intervalIntegral.integral_same, add_zero] at hprod
  rw [(hf x hx).symm, (hg x hx).symm] at hprod
  rw [← hprod]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hf'.mono_set hsub).ae_hasDerivAt_integral,
    (hg'.mono_set hsub).ae_hasDerivAt_integral] with t hFt hGt ht
  have ht_u : t ∈ uIcc 0 x := uIoc_subset_uIcc ht
  have ht_I : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hsub ht_u
  rw [((hFt ht_u 0 left_mem_uIcc).const_add (f 0)).deriv,
    ((hGt ht_u 0 left_mem_uIcc).const_add (g 0)).deriv, (hf t ht_I).symm, (hg t ht_I).symm]

private lemma complex_integral_mul_add_mul_eq_sub {f g f' g' : ℝ → ℂ}
    (hf' : IntervalIntegrable f' volume 0 1) (hg' : IntervalIntegrable g' volume 0 1)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  have hsub := uIcc_subset_unit hx
  have hcont {u u' : ℝ → ℂ} (hu' : IntervalIntegrable u' volume 0 1)
      (hu : ∀ t ∈ Icc (0 : ℝ) 1, u t = u 0 + ∫ s in (0 : ℝ)..t, u' s) :
      ContinuousOn u (uIcc 0 1) :=
    (continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hu' left_mem_uIcc)).congr
      fun t ht ↦ hu t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
  have hf_c := hcont hf' hf
  have hg_c := hcont hg' hg
  have hint := ((hf'.mul_continuousOn hg_c).add (hg'.continuousOn_mul hf_c)).mono_set hsub
  let P (L₁ L₂ : ℂ →L[ℝ] ℝ) (t : ℝ) : ℝ := L₁ (f' t) * L₂ (g t) + L₁ (f t) * L₂ (g' t)
  have hclm (L₁ L₂ : ℂ →L[ℝ] ℝ) :
      ∫ t in (0 : ℝ)..x, P L₁ L₂ t = L₁ (f x) * L₂ (g x) - L₁ (f 0) * L₂ (g 0) :=
    real_integral_mul_add_mul_eq_sub (intervalIntegrable_clm_comp L₁ hf')
      (intervalIntegrable_clm_comp L₂ hg')
      (fun t ht ↦ by rw [hf t ht, map_add, L₁.intervalIntegral_comp_comm
        (hf'.mono_set (uIcc_subset_unit ht))])
      (fun t ht ↦ by rw [hg t ht, map_add, L₂.intervalIntegral_comp_comm
        (hg'.mono_set (uIcc_subset_unit ht))]) hx
  have hip (L₁ L₂ : ℂ →L[ℝ] ℝ) : IntervalIntegrable (P L₁ L₂) volume 0 x :=
    (((intervalIntegrable_clm_comp L₁ hf').mul_continuousOn
        (L₂.continuous.comp_continuousOn hg_c)).add
      ((intervalIntegrable_clm_comp L₂ hg').continuousOn_mul
        (L₁.continuous.comp_continuousOn hf_c))).mono_set hsub
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint,
      show (fun t ↦ Complex.reCLM (f' t * g t + f t * g' t)) =
        fun t ↦ P Complex.reCLM Complex.reCLM t - P Complex.imCLM Complex.imCLM t by
          ext t; simp [P, Complex.mul_re]; ring,
      intervalIntegral.integral_sub (hip _ _) (hip _ _), hclm, hclm]
    simp [Complex.mul_re]; ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint,
      show (fun t ↦ Complex.imCLM (f' t * g t + f t * g' t)) =
        fun t ↦ P Complex.reCLM Complex.imCLM t + P Complex.imCLM Complex.reCLM t by
          ext t; simp [P, Complex.mul_im]; ring,
      intervalIntegral.integral_add (hip _ _) (hip _ _), hclm, hclm]
    simp [Complex.mul_im]; ring

private lemma intervalIntegrable_coe_of_memLp {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    IntervalIntegrable (fun t ↦ (q t : ℂ)) volume 0 1 :=
  intervalIntegrable_clm_comp Complex.ofRealCLM (intervalIntegrable_unit_of_memLp hq)

private lemma potentialPrimitive_coe_eq {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (potentialPrimitive q t : ℂ) =
      (potentialPrimitive q 0 : ℂ) + ∫ s in (0 : ℝ)..t, (q s : ℂ) := by
  rw [potentialPrimitive_zero, Complex.ofReal_zero, zero_add, potentialPrimitive_apply]
  exact (Complex.ofRealCLM.intervalIntegral_comp_comm
    ((intervalIntegrable_unit_of_memLp hq).mono_set (uIcc_subset_unit ht))).symm

/-- Integral Sturm–Liouville equation for `slSolDeriv q · lam` on `[0, 1]` when `q ∈ L²(0, 1)`:
`φ'(x; q, λ) = 1 + ∫₀ˣ (q(t) - λ) φ(t; q, λ) dt`. -/
theorem slSolDeriv_eq_one_add_integral {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (lam : ℂ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    slSolDeriv q x lam = 1 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * slSol q t lam := by
  have hσ := memLp_potentialPrimitive hq
  have hsol := SingularSturmLiouville.isSturmLiouvilleSol_fundS zero_le_one hσ lam
  have hq_int := intervalIntegrable_coe_of_memLp hq
  have hy_c := continuousOn_slSol_space hq lam
  have hy'_c := continuousOn_slSolDeriv_space hq lam
  have hy'_int : IntervalIntegrable (fun t ↦ slSolDeriv q t lam) volume 0 1 :=
    hy'_c.intervalIntegrable_of_Icc zero_le_one
  have hy_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      slSol q t lam = slSol q 0 lam + ∫ s in (0 : ℝ)..t, slSolDeriv q s lam := fun t ht ↦ by
    simpa [slSol_apply, slSolDeriv_apply] using hsol.eq_add_integral ht
  have hprod := complex_integral_mul_add_mul_eq_sub hq_int hy'_int
    (fun t ht ↦ potentialPrimitive_coe_eq hq ht) hy_eq hx
  simp only [potentialPrimitive_zero, Complex.ofReal_zero, slSol_zero, mul_zero, sub_zero] at hprod
  have hsub := uIcc_subset_unit hx
  have hσ_c : ContinuousOn (fun t ↦ (potentialPrimitive q t : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_potentialPrimitive hq)
  have h1 : IntervalIntegrable
      (fun t ↦ (q t : ℂ) * slSol q t lam + (potentialPrimitive q t : ℂ) * slSolDeriv q t lam)
      volume 0 x :=
    ((hq_int.mul_continuousOn (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy_c)).add
      ((hσ_c.fun_mul hy'_c).intervalIntegrable_of_Icc zero_le_one)).mono_set hsub
  have h2 := (hsol.intervalIntegrable_quasiDrift hσ).mono_set hsub
  have hQ := hsol.quasi_eq_sub_integral hx
  simp only [SingularSturmLiouville.fundSQuasi_zero] at hQ
  rw [slSolDeriv_apply, ← hprod, hQ, sub_eq_add_neg, add_left_comm]
  congr 1
  rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [slSol_apply, slSolDeriv_apply]; ring

/-- Second derivative a.e. on `(0, 1]` for `slSolDeriv q · lam` when `q ∈ L²(0, 1)`. -/
theorem slSol_ae_second_deriv {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (lam : ℂ) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1),
      HasDerivAt (fun t ↦ slSolDeriv q t lam) (((q x : ℂ) - lam) * slSol q x lam) x := by
  let f (t : ℝ) : ℂ := ((q t : ℂ) - lam) * slSol q t lam
  have hf_int : IntervalIntegrable f volume 0 1 :=
    ((intervalIntegrable_coe_of_memLp hq).sub intervalIntegrable_const).mul_continuousOn
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ continuousOn_slSol_space hq lam)
  have hdrv : ∀ᵐ x ∂volume.restrict (Ioc 0 1), x ∈ uIcc (0 : ℝ) 1 → ∀ a ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ ∫ s in a..t, f s) (f x) x :=
    ae_restrict_of_ae hf_int.ae_hasDerivAt_integral
  have hne1 : ∀ᵐ x ∂volume.restrict (Ioc 0 1), x ≠ (1 : ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 1))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, hdrv] with x hx hne hx_d
  have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  have hx_u : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact Ioo_subset_Icc_self hx_Ioo
  refine ((hx_d hx_u 0 left_mem_uIcc).const_add (1 : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx_Ioo] with t ht
  exact slSolDeriv_eq_one_add_integral hq lam (Ioo_subset_Icc_self ht)

/-- Classical second-derivative identity within `[0, 1]` when `q` is continuous on `[0, 1]`. -/
theorem hasDerivWithinAt_slSolDeriv_of_continuousOn {q : ℝ → ℝ} (hq_c : ContinuousOn q (Icc 0 1))
    (lam : ℂ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (fun t ↦ slSolDeriv q t lam) (((q x : ℂ) - lam) * slSol q x lam)
      (Icc 0 1) x := by
  have hfin := isFiniteMeasure_Ioc_unit
  have hq : MemLp q 2 (volume.restrict (Ioc 0 1)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_c
    refine MemLp.of_bound
      ((hq_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  let f (t : ℝ) : ℂ := ((q t : ℂ) - lam) * slSol q t lam
  have hf_c : ContinuousOn f (Icc 0 1) :=
    ((Complex.continuous_ofReal.comp_continuousOn hq_c).fun_sub continuousOn_const).fun_mul
      (continuousOn_slSol_space hq lam)
  refine ((hasDerivWithinAt_integral_of_continuousOn hf_c hx).const_add
    (1 : ℂ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      slSolDeriv_eq_one_add_integral hq lam ht) (slSolDeriv_eq_one_add_integral hq lam hx)

/-- Any `C¹([0, 1])` integral solution of `-y'' + q y = λ y` reduces to a Carathéodory
Sturm–Liouville solution `(y, y' - σ_q y)`. -/
theorem isSturmLiouvilleSol_of_integral_ode {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {lam : ℂ} {y y' : ℝ → ℂ}
    (hy' : ContinuousOn y' (Icc 0 1))
    (hdy : ∀ x ∈ Icc 0 1, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t)
    (hdy' : ∀ x ∈ Icc 0 1, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t) :
    SingularSturmLiouville.IsSturmLiouvilleSol 1 (potentialPrimitive q) lam
      y (fun x ↦ y' x - (potentialPrimitive q x : ℂ) * y x) := by
  have hy'_int : IntervalIntegrable y' volume 0 1 := hy'.intervalIntegrable_of_Icc zero_le_one
  have hy_c : ContinuousOn y (Icc 0 1) := by
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hy'_int left_mem_uIcc)).congr
      fun t ht ↦ hdy t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
  have hσ_c : ContinuousOn (fun t ↦ (potentialPrimitive q t : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_potentialPrimitive hq)
  refine SingularSturmLiouville.isSturmLiouvilleSol_iff.mpr
    ⟨zero_le_one, hy_c, hy'.fun_sub (hσ_c.fun_mul hy_c), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hdy x hx]; congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  · have hq_int := intervalIntegrable_coe_of_memLp hq
    have hprod := complex_integral_mul_add_mul_eq_sub hq_int hy'_int
      (fun t ht ↦ potentialPrimitive_coe_eq hq ht) hdy hx
    simp only [potentialPrimitive_zero, Complex.ofReal_zero, zero_mul, sub_zero] at hprod
    have hsub := uIcc_subset_unit hx
    have h1 : IntervalIntegrable (fun t ↦ ((q t : ℂ) - lam) * y t) volume 0 x :=
      ((hq_int.sub intervalIntegrable_const).mul_continuousOn
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy_c)).mono_set hsub
    have h2 : IntervalIntegrable (fun t ↦ (q t : ℂ) * y t +
        (potentialPrimitive q t : ℂ) * y' t) volume 0 x :=
      ((hq_int.mul_continuousOn (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy_c)).add
        ((hσ_c.fun_mul hy').intervalIntegrable_of_Icc zero_le_one)).mono_set hsub
    rw [potentialPrimitive_zero, Complex.ofReal_zero, zero_mul, sub_zero, hdy' x hx, ← hprod,
      add_sub_assoc, ← intervalIntegral.integral_sub h1 h2, sub_eq_add_neg (y' 0)]
    congr 1
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Uniqueness of `slSol` among `C¹([0, 1])` integral solutions of Equation (16). -/
theorem eq_slSol_of_integral_ode {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {lam : ℂ} {y y' : ℝ → ℂ}
    (hy' : ContinuousOn y' (Icc 0 1))
    (hdy : ∀ x ∈ Icc 0 1, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t)
    (hdy' : ∀ x ∈ Icc 0 1, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t)
    (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    ∀ x ∈ Icc 0 1, y x = slSol q x lam ∧ y' x = slSolDeriv q x lam := by
  have heq := SingularSturmLiouville.eq_of_isSturmLiouvilleSol (memLp_potentialPrimitive hq)
    (isSturmLiouvilleSol_of_integral_ode hq hy' hdy hdy')
    (SingularSturmLiouville.isSturmLiouvilleSol_fundS zero_le_one (memLp_potentialPrimitive hq) lam)
    (by simp [hy0]) (by simp [hy0, hy'0])
  intro x hx
  obtain ⟨hx1, hx2⟩ := heq x hx
  refine ⟨hx1, ?_⟩
  rw [slSolDeriv_apply, slSol_apply, ← hx1]
  exact sub_eq_iff_eq_add'.mp hx2

/-- Uniqueness of `slSol` among classical `C²`-type solutions of Equation (16) on `[0, 1]`. -/
theorem eq_slSol_of_hasDerivWithinAt {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {lam : ℂ} {y y' : ℝ → ℂ}
    (hy' : ContinuousOn y' (Icc 0 1))
    (hdy : ∀ x ∈ Icc 0 1, HasDerivWithinAt y (y' x) (Icc 0 1) x)
    (hdy' : ∀ x ∈ Icc 0 1, HasDerivWithinAt y' (((q x : ℂ) - lam) * y x) (Icc 0 1) x)
    (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    ∀ x ∈ Icc 0 1, y x = slSol q x lam ∧ y' x = slSolDeriv q x lam := by
  have hy_c : ContinuousOn y (Icc 0 1) := fun x hx ↦ (hdy x hx).continuousWithinAt
  have hy'_int : IntervalIntegrable y' volume 0 1 := hy'.intervalIntegrable_of_Icc zero_le_one
  have hrhs_int : IntervalIntegrable (fun t ↦ ((q t : ℂ) - lam) * y t) volume 0 1 :=
    ((intervalIntegrable_coe_of_memLp hq).sub intervalIntegrable_const).mul_continuousOn
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy_c)
  refine eq_slSol_of_integral_ode hq hy' (fun x hx ↦ ?_) (fun x hx ↦ ?_) hy0 hy'0
  · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hy_c.mono (Icc_subset_Icc le_rfl hx.2))
      (fun t ht ↦ (hdy t (Ioo_subset_Icc_self ⟨ht.1, ht.2.trans_le hx.2⟩)).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
      (hy'_int.mono_set (uIcc_subset_unit hx))
    linear_combination -hint
  · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hy'.mono (Icc_subset_Icc le_rfl hx.2))
      (fun t ht ↦ (hdy' t (Ioo_subset_Icc_self ⟨ht.1, ht.2.trans_le hx.2⟩)).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
      (hrhs_int.mono_set (uIcc_subset_unit hx))
    linear_combination -hint

/-- Closed form for zero potential `q = 0`: `slSol 0 x (ρ²) = sin (ρ x) / ρ`. -/
theorem slSol_zero_potential {x : ℝ} (hx : x ∈ Icc 0 1) {ρ : ℂ} (hρ : ρ ≠ 0) :
    slSol 0 x (ρ ^ 2) = Complex.sin (ρ * (x : ℂ)) / ρ := by
  have hσ : potentialPrimitive 0 = 0 := by ext t; simp [potentialPrimitive_apply]
  rw [slSol_apply, hσ]
  exact SingularSturmLiouville.fundS_zero_potential zero_le_one hx hρ

/-- Closed form for zero potential `q = 0`: `slSolDeriv 0 x (ρ²) = cos (ρ x)`. -/
theorem slSolDeriv_zero_potential {x : ℝ} (hx : x ∈ Icc 0 1) (ρ : ℂ) :
    slSolDeriv 0 x (ρ ^ 2) = Complex.cos (ρ * (x : ℂ)) := by
  have hσ : potentialPrimitive 0 = 0 := by ext t; simp [potentialPrimitive_apply]
  rw [slSolDeriv_apply, slSol_apply, hσ]
  simp [SingularSturmLiouville.fundSQuasi_zero_potential zero_le_one hx ρ]

/-! ### 3. Growth Order `≤ 1/2` of `slSol q 1` and `slSolDeriv q 1` -/

private lemma hasDerivWithinAt_norm_sq {z : ℝ → ℂ} {z' : ℂ} {s : Set ℝ} {x : ℝ}
    (hz : HasDerivWithinAt z z' s x) :
    HasDerivWithinAt (fun t ↦ ‖z t‖ ^ 2) (2 * (starRingEnd ℂ (z x) * z').re) s x := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x hz
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x hz
  have hd := (hre.fun_mul hre).fun_add (him.fun_mul him)
  dsimp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hd
  have heq : (fun t ↦ (z t).re * (z t).re + (z t).im * (z t).im) = fun t ↦ ‖z t‖ ^ 2 := by
    ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hval : z'.re * (z x).re + (z x).re * z'.re + (z'.im * (z x).im + (z x).im * z'.im) =
      2 * (starRingEnd ℂ (z x) * z').re := by
    simp [Complex.mul_re]; ring
  rwa [heq, hval] at hd

private lemma abs_re_conj_mul_le (u v : ℂ) : |(starRingEnd ℂ u * v).re| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])

private lemma re_conj_mul_ofReal_mul (c : ℝ) (u : ℂ) :
    (starRingEnd ℂ u * ((c : ℂ) * u)).re = c * ‖u‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.mul_re]; ring

private lemma energy_bound_fundS_unit {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (lam : ℂ) :
    ‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 lam‖ ≤
        Real.exp ((∫ t in (0 : ℝ)..1, (2 * |potentialPrimitive q t| +
          potentialPrimitive q t ^ 2)) / 2) * Real.exp (Real.sqrt (max 1 ‖lam‖)) ∧
      ‖SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam‖ ≤
        Real.exp ((∫ t in (0 : ℝ)..1, (2 * |potentialPrimitive q t| +
          potentialPrimitive q t ^ 2)) / 2) * Real.exp (Real.sqrt (max 1 ‖lam‖)) := by
  let y (t : ℝ) : ℂ := SingularSturmLiouville.fundS 1 (potentialPrimitive q) t lam
  let yQ (t : ℝ) : ℂ := SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) t lam
  have hσ_c := continuousOn_potentialPrimitive hq
  have hsol := SingularSturmLiouville.isSturmLiouvilleSol_fundS zero_le_one
    (memLp_potentialPrimitive hq) lam
  have hf1_c : ContinuousOn
      (fun t ↦ (potentialPrimitive q t : ℂ) * y t + yQ t) (Icc 0 1) :=
    ((Complex.continuous_ofReal.comp_continuousOn hσ_c).fun_mul hsol.continuousOn).fun_add
      hsol.continuousOn_quasi
  have hf2_c : ContinuousOn (fun t ↦
      -((potentialPrimitive q t : ℂ) * yQ t +
        ((potentialPrimitive q t : ℂ) ^ 2 + lam) * y t)) (Icc 0 1) :=
    (((Complex.continuous_ofReal.comp_continuousOn hσ_c).fun_mul hsol.continuousOn_quasi).fun_add
      ((((Complex.continuous_ofReal.comp_continuousOn hσ_c).pow 2).fun_add
        continuousOn_const).fun_mul hsol.continuousOn)).neg
  have hy_d : ∀ x ∈ Icc 0 1,
      HasDerivWithinAt y ((potentialPrimitive q x : ℂ) * y x + yQ x) (Icc 0 1) x := fun x hx ↦
    (hasDerivWithinAt_integral_of_continuousOn hf1_c hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simpa [y, yQ] using hsol.eq_add_integral ht)
      (by simpa [y, yQ] using hsol.eq_add_integral hx)
  have hyQ_d : ∀ x ∈ Icc 0 1,
      HasDerivWithinAt yQ (-((potentialPrimitive q x : ℂ) * yQ x +
        ((potentialPrimitive q x : ℂ) ^ 2 + lam) * y x)) (Icc 0 1) x := fun x hx ↦
    ((hasDerivWithinAt_integral_of_continuousOn hf2_c hx).const_add (yQ 0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simp only [intervalIntegral.integral_neg, ← sub_eq_add_neg]
        exact hsol.quasi_eq_sub_integral ht)
      (by
        simp only [intervalIntegral.integral_neg, ← sub_eq_add_neg]
        exact hsol.quasi_eq_sub_integral hx)
  let R : ℝ := max 1 ‖lam‖
  let sR : ℝ := Real.sqrt R
  have hR1 : 1 ≤ R := le_max_left 1 ‖lam‖
  have hsR_sq : sR ^ 2 = R := Real.sq_sqrt (zero_lt_one.trans_le hR1).le
  let W (t : ℝ) : ℝ := R * ‖y t‖ ^ 2 + ‖yQ t‖ ^ 2
  let M' (t : ℝ) : ℝ := 2 * sR + 2 * |potentialPrimitive q t| + potentialPrimitive q t ^ 2
  let M (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, M' s
  have hM'_c : ContinuousOn M' (Icc 0 1) :=
    (continuousOn_const.fun_add (continuousOn_const.fun_mul hσ_c.abs)).fun_add (hσ_c.pow 2)
  have hM_c : ContinuousOn M (Icc 0 1) := by
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hM'_c.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
  have hW_c : ContinuousOn W (Icc 0 1) :=
    (continuousOn_const.fun_mul
      ((continuous_norm.comp_continuousOn hsol.continuousOn).pow 2)).fun_add
      ((continuous_norm.comp_continuousOn hsol.continuousOn_quasi).pow 2)
  have hF_d : ∀ x ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt (fun t ↦ W t * Real.exp (-M t))
        (((R * (2 * (starRingEnd ℂ (y x) *
            ((potentialPrimitive q x : ℂ) * y x + yQ x)).re) +
          2 * (starRingEnd ℂ (yQ x) * (-((potentialPrimitive q x : ℂ) * yQ x +
            ((potentialPrimitive q x : ℂ) ^ 2 + lam) * y x))).re) - M' x * W x) *
          Real.exp (-M x)) (interior (Icc (0 : ℝ) 1)) x := by
    intro x hx
    have hxI := interior_subset hx
    have hW_d := ((hasDerivWithinAt_norm_sq (hy_d x hxI)).const_mul R).fun_add
      (hasDerivWithinAt_norm_sq (hyQ_d x hxI))
    have hE_d := ((hasDerivWithinAt_integral_of_continuousOn hM'_c hxI).fun_neg).exp
    convert (hW_d.fun_mul hE_d).mono interior_subset using 1
    dsimp only [M]; ring
  have hF_nonpos : ∀ x ∈ interior (Icc (0 : ℝ) 1),
      ((R * (2 * (starRingEnd ℂ (y x) *
          ((potentialPrimitive q x : ℂ) * y x + yQ x)).re) +
        2 * (starRingEnd ℂ (yQ x) * (-((potentialPrimitive q x : ℂ) * yQ x +
          ((potentialPrimitive q x : ℂ) ^ 2 + lam) * y x))).re) - M' x * W x) *
        Real.exp (-M x) ≤ 0 := by
    intro x _
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    let a : ℝ := ‖y x‖
    let b : ℝ := ‖yQ x‖
    let s : ℝ := potentialPrimitive q x
    have h1 : (starRingEnd ℂ (y x) * ((s : ℂ) * y x + yQ x)).re =
        s * a ^ 2 + (starRingEnd ℂ (y x) * yQ x).re := by
      rw [mul_add, Complex.add_re, re_conj_mul_ofReal_mul]
    have h2 : (starRingEnd ℂ (yQ x) * (-((s : ℂ) * yQ x + ((s : ℂ) ^ 2 + lam) * y x))).re =
        -(s * b ^ 2) - s ^ 2 * (starRingEnd ℂ (yQ x) * y x).re -
          (starRingEnd ℂ (yQ x) * (lam * y x)).re := by
      have hmid : (starRingEnd ℂ (yQ x) * ((s : ℂ) ^ 2 * y x)).re =
          s ^ 2 * (starRingEnd ℂ (yQ x) * y x).re := by
        simp [Complex.mul_re, sq]; ring
      rw [mul_neg, Complex.neg_re, mul_add, Complex.add_re, add_mul, mul_add, Complex.add_re,
        re_conj_mul_ofReal_mul, hmid]
      ring
    have hb1 : (starRingEnd ℂ (y x) * yQ x).re ≤ a * b :=
      (le_abs_self _).trans (abs_re_conj_mul_le (y x) (yQ x))
    have hb2 : -(starRingEnd ℂ (yQ x) * y x).re ≤ a * b :=
      (neg_le_abs _).trans ((abs_re_conj_mul_le (yQ x) (y x)).trans_eq (mul_comm b a))
    have hb3 : -(starRingEnd ℂ (yQ x) * (lam * y x)).re ≤ R * (a * b) :=
      (neg_le_abs _).trans ((abs_re_conj_mul_le (yQ x) (lam * y x)).trans (by
        rw [norm_mul]
        calc b * (‖lam‖ * a) ≤ b * (R * a) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_right 1 ‖lam‖) (norm_nonneg _)) (norm_nonneg _)
          _ = R * (a * b) := by ring))
    have hcross : 2 * R * (a * b) ≤ sR * (R * a ^ 2 + b ^ 2) := by
      rw [← hsR_sq]; nlinarith [sq_nonneg (sR * a - b), Real.sqrt_nonneg R]
    have hσab : 2 * s ^ 2 * (a * b) ≤ s ^ 2 * (R * a ^ 2 + b ^ 2) := by
      have hab_le : 2 * (a * b) ≤ R * a ^ 2 + b ^ 2 := by
        linarith [sq_nonneg (a - b), le_mul_of_one_le_left (sq_nonneg a) hR1]
      calc 2 * s ^ 2 * (a * b) = s ^ 2 * (2 * (a * b)) := by ring
        _ ≤ s ^ 2 * (R * a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left hab_le (sq_nonneg s)
    have hσ_term : s * (R * a ^ 2 - b ^ 2) ≤ |s| * (R * a ^ 2 + b ^ 2) := by
      calc s * (R * a ^ 2 - b ^ 2) = s * (R * a ^ 2) + (-s) * b ^ 2 := by ring
        _ ≤ |s| * (R * a ^ 2) + |s| * b ^ 2 := add_le_add
            (mul_le_mul_of_nonneg_right (le_abs_self s) (by positivity))
            (mul_le_mul_of_nonneg_right (neg_le_abs s) (sq_nonneg b))
        _ = |s| * (R * a ^ 2 + b ^ 2) := by ring
    have ht2 : 2 * R * (starRingEnd ℂ (y x) * yQ x).re ≤ 2 * R * (a * b) :=
      mul_le_mul_of_nonneg_left hb1 (by positivity)
    have ht3 : 2 * s ^ 2 * (-(starRingEnd ℂ (yQ x) * y x).re) ≤ 2 * s ^ 2 * (a * b) :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    rw [h1, h2]
    calc (R * (2 * (s * a ^ 2 + (starRingEnd ℂ (y x) * yQ x).re)) +
          2 * (-(s * b ^ 2) - s ^ 2 * (starRingEnd ℂ (yQ x) * y x).re -
            (starRingEnd ℂ (yQ x) * (lam * y x)).re)) -
          (2 * sR + 2 * |s| + s ^ 2) * (R * a ^ 2 + b ^ 2)
        = 2 * (s * (R * a ^ 2 - b ^ 2) - |s| * (R * a ^ 2 + b ^ 2)) +
            (2 * R * (starRingEnd ℂ (y x) * yQ x).re - 2 * R * (a * b)) +
            (2 * s ^ 2 * (-(starRingEnd ℂ (yQ x) * y x).re) - 2 * s ^ 2 * (a * b)) +
            2 * (-(starRingEnd ℂ (yQ x) * (lam * y x)).re - R * (a * b)) +
            2 * (2 * R * (a * b) - sR * (R * a ^ 2 + b ^ 2)) +
            (2 * s ^ 2 * (a * b) - s ^ 2 * (R * a ^ 2 + b ^ 2)) := by ring
      _ ≤ 0 := by linarith [hσ_term, ht2, ht3, hb3, hcross, hσab]
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (hW_c.fun_mul (Real.continuous_exp.comp_continuousOn hM_c.neg)) hF_d hF_nonpos
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hW0 : W 0 = 1 := by simp [W, y, yQ]
  have hM0 : M 0 = 0 := by simp [M]
  change W 1 * Real.exp (-M 1) ≤ W 0 * Real.exp (-M 0) at hle
  rw [hW0, hM0, neg_zero, Real.exp_zero, mul_one] at hle
  let K := ∫ t in (0 : ℝ)..1, (2 * |potentialPrimitive q t| + potentialPrimitive q t ^ 2)
  have hM1 : M 1 = 2 * sR + K := by
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ 2 * |potentialPrimitive q t| + potentialPrimitive q t ^ 2) volume 0 1 :=
      ((continuousOn_const.fun_mul hσ_c.abs).fun_add (hσ_c.pow 2)).intervalIntegrable_of_Icc
        zero_le_one
    dsimp only [M, M']
    rw [show (fun t ↦ 2 * sR + 2 * |potentialPrimitive q t| + potentialPrimitive q t ^ 2) =
        fun t ↦ (2 * sR) + (2 * |potentialPrimitive q t| + potentialPrimitive q t ^ 2) by
          ext t; ring,
      intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, one_mul]
  have hW1 : W 1 ≤ Real.exp (2 * sR + K) := by
    rw [← hM1]
    calc W 1 = (W 1 * Real.exp (-M 1)) * Real.exp (M 1) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (M 1) := by simpa using mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hsqrt_exp : Real.sqrt (Real.exp (2 * sR + K)) = Real.exp (K / 2) * Real.exp sR := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · calc ‖y 1‖ = Real.sqrt (‖y 1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (Real.exp (2 * sR + K)) := Real.sqrt_le_sqrt
          ((le_add_of_le_of_nonneg (le_mul_of_one_le_left (sq_nonneg _) hR1)
            (sq_nonneg _)).trans hW1)
      _ = Real.exp (K / 2) * Real.exp sR := hsqrt_exp
  · calc ‖yQ 1‖ = Real.sqrt (‖yQ 1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (Real.exp (2 * sR + K)) := Real.sqrt_le_sqrt
          ((le_add_of_nonneg_of_le (by positivity) le_rfl).trans hW1)
      _ = Real.exp (K / 2) * Real.exp sR := hsqrt_exp

private lemma orderLE_half_of_bound_exp_sqrt {f : ℂ → ℂ} {C : ℝ}
    (hf : ∀ lam : ℂ, ‖f lam‖ ≤ C * Real.exp (Real.sqrt (max 1 ‖lam‖))) :
    TauCeti.OrderLE f (1 / 2) := by
  have hf_bigO : f =O[cobounded ℂ] fun lam : ℂ ↦ Real.exp (1 * ‖lam‖ ^ (1 / 2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with lam h1
    have hsqrt : Real.sqrt (max (1 : ℝ) ‖lam‖) = 1 * ‖lam‖ ^ (1 / 2 : ℝ) := by
      rw [max_eq_right h1, one_mul, Real.sqrt_eq_rpow]
    simpa only [Real.norm_eq_abs, Real.abs_exp, hsqrt] using hf lam
  rw [TauCeti.orderLE_def]
  exact fun _ hA' ↦ hf_bigO.trans (TauCeti.isBigO_exp_mul_norm_rpow 1 hA')

/-- Entire growth order `≤ 1/2` for `λ ↦ slSol q 1 λ` when `q ∈ L²(0, 1)`. -/
theorem orderLE_slSol_end {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    TauCeti.OrderLE (fun lam ↦ slSol q 1 lam) (1 / 2) :=
  orderLE_half_of_bound_exp_sqrt fun lam ↦ by
    simpa only [slSol_apply] using (energy_bound_fundS_unit hq lam).1

/-- Entire growth order `≤ 1/2` for `λ ↦ slSolDeriv q 1 λ` when `q ∈ L²(0, 1)`. -/
theorem orderLE_slSolDeriv_end {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    TauCeti.OrderLE (fun lam ↦ slSolDeriv q 1 lam) (1 / 2) := by
  let K := ∫ t in (0 : ℝ)..1, (2 * |potentialPrimitive q t| + potentialPrimitive q t ^ 2)
  refine orderLE_half_of_bound_exp_sqrt
    (C := (|potentialPrimitive q 1| + 1) * Real.exp (K / 2)) fun lam ↦ ?_
  obtain ⟨hS, hQ⟩ := energy_bound_fundS_unit hq lam
  rw [slSolDeriv_apply, slSol_apply]
  calc ‖(potentialPrimitive q 1 : ℂ) *
          SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 lam +
          SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam‖
      ≤ ‖(potentialPrimitive q 1 : ℂ) *
          SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 lam‖ +
          ‖SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam‖ := norm_add_le _ _
    _ = |potentialPrimitive q 1| *
          ‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 lam‖ +
          ‖SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |potentialPrimitive q 1| * (Real.exp (K / 2) * Real.exp (Real.sqrt (max 1 ‖lam‖))) +
          Real.exp (K / 2) * Real.exp (Real.sqrt (max 1 ‖lam‖)) := by gcongr
    _ = (|potentialPrimitive q 1| + 1) * Real.exp (K / 2) *
          Real.exp (Real.sqrt (max 1 ‖lam‖)) := by ring

/-! ### 4. Large Negative Spectral Asymptotics at `λ = -r²` -/

private lemma intervalIntegrable_ker_q_slSol {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (lam : ℂ) {ker : ℝ → ℂ}
    (hker : ContinuousOn ker (Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ ker t * (q t : ℂ) * slSol q t lam) volume 0 1 := by
  have h1 := (intervalIntegrable_coe_of_memLp hq).mul_continuousOn
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (hker.fun_mul (continuousOn_slSol_space hq lam)))
  rw [show (fun t : ℝ ↦ (q t : ℂ) * (ker t * slSol q t lam)) =
      fun t : ℝ ↦ ker t * (q t : ℂ) * slSol q t lam by ext t; ring] at h1
  exact h1

private lemma slSol_exp_ode_identity {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (r : ℝ) {a : ℂ} (ha : a ^ 2 = (r : ℂ) ^ 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Complex.exp (a * (x : ℂ)) *
        (slSolDeriv q x (-(r : ℂ) ^ 2) - a * slSol q x (-(r : ℂ) ^ 2)) =
      1 + ∫ t in (0 : ℝ)..x,
        Complex.exp (a * (t : ℂ)) * (q t : ℂ) * slSol q t (-(r : ℂ) ^ 2) := by
  let lam : ℂ := -(r : ℂ) ^ 2
  let y (t : ℝ) : ℂ := slSol q t lam
  let y' (t : ℝ) : ℂ := slSolDeriv q t lam
  let f (t : ℝ) : ℂ := Complex.exp (a * (t : ℂ))
  let f' (t : ℝ) : ℂ := a * Complex.exp (a * (t : ℂ))
  let g (t : ℝ) : ℂ := y' t - a * y t
  let g' (t : ℝ) : ℂ := ((q t : ℂ) - lam) * y t - a * y' t
  have hf'_c : Continuous f' := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hy_c := continuousOn_slSol_space hq lam
  have hy'_c := continuousOn_slSolDeriv_space hq lam
  have hq_int := intervalIntegrable_coe_of_memLp hq
  have hg'_int : IntervalIntegrable g' volume 0 1 :=
    ((hq_int.sub intervalIntegrable_const).mul_continuousOn
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy_c)).sub
      ((hy'_c.intervalIntegrable_of_Icc zero_le_one).const_mul a)
  have hf_eq : ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 + ∫ s in (0 : ℝ)..t, f' s := fun t _ ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f (f' s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℂ ↦ a * u) a (s : ℂ) := by
        simpa using (hasDerivAt_id (s : ℂ)).const_mul a
      convert (h1.cexp).comp_ofReal using 1; ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf'_c.intervalIntegrable 0 t)
    linear_combination -hi
  have hg_eq : ∀ t ∈ Icc (0 : ℝ) 1, g t = g 0 + ∫ s in (0 : ℝ)..t, g' s := fun t ht ↦ by
    have h1 := slSolDeriv_eq_one_add_integral hq lam ht
    have h2 := (SingularSturmLiouville.isSturmLiouvilleSol_fundS zero_le_one
      (memLp_potentialPrimitive hq) lam).eq_add_integral ht
    have hsub := uIcc_subset_unit ht
    have hi1 : IntervalIntegrable (fun s ↦ ((q s : ℂ) - lam) * y s) volume 0 t :=
      ((hq_int.sub intervalIntegrable_const).mul_continuousOn
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy_c)).mono_set hsub
    have hi2 : IntervalIntegrable (fun s ↦ a * y' s) volume 0 t :=
      ((hy'_c.intervalIntegrable_of_Icc zero_le_one).const_mul a).mono_set hsub
    have hy_int : y t = ∫ s in (0 : ℝ)..t, y' s := by
      simpa [y, y', slSol_apply, slSolDeriv_apply] using h2
    dsimp only [g, g']
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, ← hy_int]
    simp only [y, y', slSol_zero, slSolDeriv_zero, mul_zero, sub_zero]
    rw [h1]; ring
  have hprod := complex_integral_mul_add_mul_eq_sub (hf'_c.intervalIntegrable 0 1) hg'_int
    hf_eq hg_eq hx
  have hf0 : f 0 = 1 := by simp [f]
  have hg0 : g 0 = 1 := by simp [g, y, y']
  rw [hf0, hg0, mul_one] at hprod
  have hcongr : ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) =
      ∫ t in (0 : ℝ)..x, Complex.exp (a * (t : ℂ)) * (q t : ℂ) * y t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [f, f', g, g', lam]; linear_combination -Complex.exp (a * (t : ℂ)) * y t * ha
  rw [hcongr] at hprod
  linear_combination -hprod

private lemma slSol_variation_of_constants {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (r : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    2 * (r : ℂ) * Complex.exp (-(r : ℂ) * (x : ℂ)) * slSol q x (-(r : ℂ) ^ 2) =
      (1 - Complex.exp (-2 * (r : ℂ) * (x : ℂ))) +
        ∫ t in (0 : ℝ)..x,
          (1 - Complex.exp (-2 * (r : ℂ) * ((x : ℂ) - (t : ℂ)))) * (q t : ℂ) *
            (Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2)) ∧
      2 * Complex.exp (-(r : ℂ) * (x : ℂ)) * slSolDeriv q x (-(r : ℂ) ^ 2) =
        (1 + Complex.exp (-2 * (r : ℂ) * (x : ℂ))) +
          ∫ t in (0 : ℝ)..x,
            (1 + Complex.exp (-2 * (r : ℂ) * ((x : ℂ) - (t : ℂ)))) * (q t : ℂ) *
              (Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2)) := by
  let y (t : ℝ) : ℂ := slSol q t (-(r : ℂ) ^ 2)
  let y' (t : ℝ) : ℂ := slSolDeriv q t (-(r : ℂ) ^ 2)
  have hplus : Complex.exp (-(r : ℂ) * (x : ℂ)) * (y' x + (r : ℂ) * y x) =
      1 + ∫ t in (0 : ℝ)..x, Complex.exp (-(r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t := by
    simpa [y, y', neg_mul, sub_neg_eq_add] using
      slSol_exp_ode_identity hq r (a := -(r : ℂ)) (by ring) hx
  have hminus := slSol_exp_ode_identity hq r (a := (r : ℂ)) rfl hx
  have hsub := uIcc_subset_unit hx
  have hi_neg : IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (-(r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t) volume 0 x :=
    (intervalIntegrable_ker_q_slSol hq (-(r : ℂ) ^ 2)
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      ).mono_set hsub
  have hi_pos : IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
        (Complex.exp ((r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t)) volume 0 x := by
    have hc_ker : Continuous (fun t : ℝ ↦
        Complex.exp (-2 * (r : ℂ) * (x : ℂ)) * Complex.exp ((r : ℂ) * (t : ℂ))) :=
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have h := (intervalIntegrable_ker_q_slSol hq (-(r : ℂ) ^ 2) hc_ker.continuousOn).mono_set hsub
    rwa [show (fun t : ℝ ↦ (Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
        Complex.exp ((r : ℂ) * (t : ℂ))) * (q t : ℂ) * slSol q t (-(r : ℂ) ^ 2)) =
        fun t : ℝ ↦ Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
          (Complex.exp ((r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t) by ext t; ring] at h
  have hminus' : Complex.exp (-(r : ℂ) * (x : ℂ)) * (y' x - (r : ℂ) * y x) =
      Complex.exp (-2 * (r : ℂ) * (x : ℂ)) +
        ∫ t in (0 : ℝ)..x, Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
          (Complex.exp ((r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t) := by
    have hm := congrArg (Complex.exp (-2 * (r : ℂ) * (x : ℂ)) * ·) hminus
    change Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
        (Complex.exp ((r : ℂ) * (x : ℂ)) * (y' x - (r : ℂ) * y x)) =
        Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
          (1 + ∫ t in (0 : ℝ)..x, Complex.exp ((r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t) at hm
    rw [← mul_assoc, ← Complex.exp_add, mul_add, mul_one,
      ← intervalIntegral.integral_const_mul] at hm
    rwa [show -2 * (r : ℂ) * (x : ℂ) + (r : ℂ) * (x : ℂ) = -(r : ℂ) * (x : ℂ) by ring] at hm
  have hker (s : ℂ) (t : ℝ) :
      Complex.exp (-(r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t +
        s * (Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
          (Complex.exp ((r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t)) =
      (1 + s * Complex.exp (-2 * (r : ℂ) * ((x : ℂ) - (t : ℂ)))) * (q t : ℂ) *
        (Complex.exp (-(r : ℂ) * (t : ℂ)) * y t) := by
    have he1 : Complex.exp (-2 * (r : ℂ) * ((x : ℂ) - (t : ℂ))) *
        Complex.exp (-(r : ℂ) * (t : ℂ)) =
        Complex.exp (-2 * (r : ℂ) * (x : ℂ)) * Complex.exp ((r : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [show Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
        (Complex.exp ((r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t) =
        (Complex.exp (-2 * (r : ℂ) * (x : ℂ)) * Complex.exp ((r : ℂ) * (t : ℂ))) *
          ((q t : ℂ) * y t) by ring, ← he1]; ring
  refine ⟨?_, ?_⟩
  · have hdiff : 2 * (r : ℂ) * Complex.exp (-(r : ℂ) * (x : ℂ)) * y x =
        (1 - Complex.exp (-2 * (r : ℂ) * (x : ℂ))) +
          ∫ t in (0 : ℝ)..x, (Complex.exp (-(r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t -
            Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
              (Complex.exp ((r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t)) := by
      calc 2 * (r : ℂ) * Complex.exp (-(r : ℂ) * (x : ℂ)) * y x
          = Complex.exp (-(r : ℂ) * (x : ℂ)) * (y' x + (r : ℂ) * y x) -
              Complex.exp (-(r : ℂ) * (x : ℂ)) * (y' x - (r : ℂ) * y x) := by ring
        _ = _ := by rw [hplus, hminus', intervalIntegral.integral_sub hi_neg hi_pos]; ring
    change 2 * (r : ℂ) * Complex.exp (-(r : ℂ) * (x : ℂ)) * y x = _
    rw [hdiff]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hker (-1) t
  · have hsum : 2 * Complex.exp (-(r : ℂ) * (x : ℂ)) * y' x =
        (1 + Complex.exp (-2 * (r : ℂ) * (x : ℂ))) +
          ∫ t in (0 : ℝ)..x, (Complex.exp (-(r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t +
            Complex.exp (-2 * (r : ℂ) * (x : ℂ)) *
              (Complex.exp ((r : ℂ) * (t : ℂ)) * (q t : ℂ) * y t)) := by
      calc 2 * Complex.exp (-(r : ℂ) * (x : ℂ)) * y' x
          = Complex.exp (-(r : ℂ) * (x : ℂ)) * (y' x + (r : ℂ) * y x) +
              Complex.exp (-(r : ℂ) * (x : ℂ)) * (y' x - (r : ℂ) * y x) := by ring
        _ = _ := by rw [hplus, hminus', intervalIntegral.integral_add hi_neg hi_pos]; ring
    change 2 * Complex.exp (-(r : ℂ) * (x : ℂ)) * y' x = _
    rw [hsum]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simpa only [one_mul] using hker 1 t

private lemma norm_one_sub_cexp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    ‖(1 : ℂ) - Complex.exp (-(u : ℂ))‖ ≤ 1 := by
  have he : (1 : ℂ) - Complex.exp (-(u : ℂ)) = ((1 - Real.exp (-u) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))]
  linarith [Real.exp_pos (-u)]

private lemma slSol_neg_sq_uniform_bound {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {r : ℝ}
    (hr : (∫ t in (0 : ℝ)..1, |q t|) + 1 ≤ r) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      ‖(r : ℂ) * Complex.exp (-(r : ℂ) * (x : ℂ)) * slSol q x (-(r : ℂ) ^ 2)‖ ≤ 1 := by
  let Q : ℝ := ∫ t in (0 : ℝ)..1, |q t|
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hr_pos : 0 < r := by linarith
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let u (t : ℝ) : ℂ :=
    (r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2)
  have hu_c : ContinuousOn u (Icc 0 1) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn.fun_mul
      (continuousOn_slSol_space hq (-(r : ℂ) ^ 2))
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), le_rfl, zero_le_one⟩ (continuous_norm.comp_continuousOn hu_c)
  let M : ℝ := ‖u x₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hvoc := (slSol_variation_of_constants hq r hx₀).1
  have h2u : 2 * u x₀ = (1 - Complex.exp (-2 * (r : ℂ) * (x₀ : ℂ))) +
      ∫ t in (0 : ℝ)..x₀,
        (1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))) * ((q t : ℂ) / (r : ℂ)) * u t := by
    rw [show 2 * u x₀ = 2 * (r : ℂ) * Complex.exp (-(r : ℂ) * (x₀ : ℂ)) *
        slSol q x₀ (-(r : ℂ) ^ 2) by dsimp [u]; ring, hvoc]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp [u]; field_simp [hr_ne]
  have hq_abs_int : IntervalIntegrable (fun t ↦ |q t|) volume 0 1 :=
    (intervalIntegrable_unit_of_memLp hq).abs
  have hint_norm : IntervalIntegrable (fun t : ℝ ↦
      (1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))) * ((q t : ℂ) / (r : ℂ)) * u t)
      volume 0 x₀ := by
    have hker : ContinuousOn (fun t : ℝ ↦
        (1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))) *
          Complex.exp (-(r : ℂ) * (t : ℂ))) (Icc 0 1) :=
      ((continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub Complex.continuous_ofReal)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    have h := (intervalIntegrable_ker_q_slSol hq (-(r : ℂ) ^ 2) hker).mono_set
      (uIcc_subset_unit hx₀)
    rwa [show (fun t : ℝ ↦ (1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))) *
        Complex.exp (-(r : ℂ) * (t : ℂ)) * (q t : ℂ) * slSol q t (-(r : ℂ) ^ 2)) =
        fun t : ℝ ↦ (1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))) *
          ((q t : ℂ) / (r : ℂ)) * u t by ext t; dsimp [u]; field_simp [hr_ne]] at h
  have hint_le : ‖∫ t in (0 : ℝ)..x₀,
      (1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))) * ((q t : ℂ) / (r : ℂ)) * u t‖ ≤
      (Q / r) * M := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hq_abs_int.div_const r).mul_const M |>.mono_set (uIcc_subset_unit hx₀))
      ((hq_abs_int.div_const r).mul_const M |>.mono_set
        (uIcc_subset_uIcc_right (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx₀)))
    have htail : 0 ≤ ∫ t in x₀..1, (|q t| / r) * M :=
      intervalIntegral.integral_nonneg hx₀.2 fun _ _ ↦ by positivity
    calc ‖∫ t in (0 : ℝ)..x₀, _‖
        ≤ ∫ t in (0 : ℝ)..x₀, ‖(1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))) *
              ((q t : ℂ) / (r : ℂ)) * u t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx₀.1
      _ ≤ ∫ t in (0 : ℝ)..x₀, (|q t| / r) * M := by
          refine intervalIntegral.integral_mono_on hx₀.1 hint_norm.norm
            ((hq_abs_int.div_const r).mul_const M |>.mono_set (uIcc_subset_unit hx₀))
            fun t ht ↦ ?_
          rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos]
          have hk : ‖1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))‖ ≤ 1 := by
            rw [show -2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)) = -((2 * r * (x₀ - t) : ℝ) : ℂ) by
              push_cast; ring]
            exact norm_one_sub_cexp_neg_le (by nlinarith [ht.2])
          calc ‖1 - Complex.exp (-2 * (r : ℂ) * ((x₀ : ℂ) - (t : ℂ)))‖ * (|q t| / r) * ‖u t‖
              ≤ 1 * (|q t| / r) * M := by gcongr; exact hx₀_max ⟨ht.1, ht.2.trans hx₀.2⟩
            _ = (|q t| / r) * M := by ring
      _ ≤ ∫ t in (0 : ℝ)..1, (|q t| / r) * M := by linarith
      _ = (Q / r) * M := by
          simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]; rfl
  have hM2 : 2 * M ≤ 1 + (Q / r) * M := by
    have hk0 : ‖1 - Complex.exp (-2 * (r : ℂ) * (x₀ : ℂ))‖ ≤ 1 := by
      rw [show -2 * (r : ℂ) * (x₀ : ℂ) = -((2 * r * x₀ : ℝ) : ℂ) by push_cast; ring]
      exact norm_one_sub_cexp_neg_le (by nlinarith [hx₀.1])
    calc 2 * M = ‖(2 : ℂ) * u x₀‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ ‖1 - Complex.exp (-2 * (r : ℂ) * (x₀ : ℂ))‖ +
            ‖∫ t in (0 : ℝ)..x₀, _‖ := by rw [h2u]; exact norm_add_le _ _
      _ ≤ 1 + (Q / r) * M := add_le_add hk0 hint_le
  have hQr : Q / r ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [Q]; linarith)
  have hM1 : M ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hQr hM_nn]
  exact fun x hx ↦ (hx₀_max hx).trans hM1

private lemma tendsto_half_of_neg_sq_kernel {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) (F : ℝ → ℂ) (s : ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hsn : ‖s‖ ≤ 1)
    (hker : ∀ (r t : ℝ), 0 < r → t ∈ Icc 0 1 →
      ‖1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))‖ ≤ C)
    (hrep : ∀ r : ℝ, 0 < r →
      F r - 1 / 2 = s * Complex.exp (-2 * (r : ℂ)) / 2 + (1 / (2 * (r : ℂ))) *
        ∫ t in (0 : ℝ)..1,
          (1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) * (q t : ℂ) *
            ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2))) :
    Tendsto F atTop (𝓝 (1 / 2 : ℂ)) := by
  let Q : ℝ := ∫ t in (0 : ℝ)..1, |q t|
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hq_abs_int : IntervalIntegrable (fun t ↦ |q t|) volume 0 1 :=
    (intervalIntegrable_unit_of_memLp hq).abs
  have h_err : Tendsto (fun r : ℝ ↦ Real.exp (-2 * r) / 2 + C * Q / (2 * r)) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).div_const 2).add
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))))
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp h_err ε hε
  refine ⟨max (Q + 1) R₁, fun r hr ↦ ?_⟩
  have hrQ : Q + 1 ≤ r := (le_max_left _ _).trans hr
  have hrR₁ : R₁ ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := by linarith
  have hbound := slSol_neg_sq_uniform_bound hq hrQ
  have hi : IntervalIntegrable (fun t : ℝ ↦
      (1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) * (q t : ℂ) *
        ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2)))
      volume 0 1 := by
    have hkc : ContinuousOn (fun t : ℝ ↦
        (1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) *
          ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)))) (Icc 0 1) :=
      ((continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal))))).mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))).continuousOn
    have h := intervalIntegrable_ker_q_slSol hq (-(r : ℂ) ^ 2) hkc
    rwa [show (fun t : ℝ ↦ (1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) *
        ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ))) * (q t : ℂ) * slSol q t (-(r : ℂ) ^ 2)) =
        fun t : ℝ ↦ (1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) * (q t : ℂ) *
          ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2)) by
        ext t; ring] at h
  have hint_le : ‖∫ t in (0 : ℝ)..1,
      (1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) * (q t : ℂ) *
        ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2))‖ ≤ C * Q := by
    calc ‖∫ t in (0 : ℝ)..1, _‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖(1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) * (q t : ℂ) *
              ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, C * |q t| := by
          refine intervalIntegral.integral_mono_on zero_le_one hi.norm
            (hq_abs_int.const_mul C) fun t ht ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc ‖1 + s * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))‖ * |q t| *
                  ‖(r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2)‖
              ≤ C * |q t| * 1 := by gcongr; exacts [hker r t hr_pos ht, hbound t ht]
            _ = C * |q t| := by ring
      _ = C * Q := intervalIntegral.integral_const_mul _ _
  have herr_r := hR₁ r hrR₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at herr_r
  rw [dist_eq_norm, hrep r hr_pos]
  have hexp_norm : ‖s * Complex.exp (-2 * (r : ℂ)) / 2‖ ≤ Real.exp (-2 * r) / 2 := by
    rw [norm_div, norm_mul, show -2 * (r : ℂ) = ((-2 * r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp, Complex.ofReal_re, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.exp_pos _).le hsn) (by norm_num)
  have hmul_norm : ‖(1 : ℂ) / (2 * (r : ℂ))‖ = 1 / (2 * r) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos]
  calc ‖s * Complex.exp (-2 * (r : ℂ)) / 2 + (1 / (2 * (r : ℂ))) * ∫ t in (0 : ℝ)..1, _‖
      ≤ ‖s * Complex.exp (-2 * (r : ℂ)) / 2‖ + ‖1 / (2 * (r : ℂ))‖ * ‖∫ t in (0 : ℝ)..1, _‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ Real.exp (-2 * r) / 2 + C * Q / (2 * r) := by
        rw [hmul_norm]
        have h := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * r))
        linarith [hexp_norm, h.trans_eq (by ring : 1 / (2 * r) * (C * Q) = C * Q / (2 * r))]
    _ < ε := herr_r

/-- Large negative spectral asymptotic for `slSol q 1 (-r²)`:
`r e^{-r} φ(1; q, -r²) → 1/2` as `r → +∞`. -/
theorem slSol_neg_sq_asymptotic {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-(r : ℂ)) * slSol q 1 (-(r : ℂ) ^ 2))
      atTop (𝓝 (1 / 2 : ℂ)) := by
  refine tendsto_half_of_neg_sq_kernel hq _ (-1) 1 zero_le_one (by simp) (fun r t hr ht ↦ ?_)
    (fun r hr ↦ ?_)
  · rw [show (1 : ℂ) + (-1 : ℂ) * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ))) =
        1 - Complex.exp (-((2 * r * (1 - t) : ℝ) : ℂ)) by
          rw [neg_one_mul, ← sub_eq_add_neg]; congr 2; push_cast; ring]
    exact norm_one_sub_cexp_neg_le (by nlinarith [ht.2])
  · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hvoc := (slSol_variation_of_constants hq r ⟨zero_le_one, le_rfl⟩).1
    simp only [Complex.ofReal_one, mul_one] at hvoc
    have hmul : 2 * (r : ℂ) * Complex.exp (-(r : ℂ)) * slSol q 1 (-(r : ℂ) ^ 2) =
        (1 - Complex.exp (-2 * (r : ℂ))) + (1 / (r : ℂ)) * ∫ t in (0 : ℝ)..1,
          (1 + (-1 : ℂ) * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) * (q t : ℂ) *
            ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2)) := by
      rw [hvoc, ← intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by field_simp [hr_ne]; ring
    linear_combination hmul / 2

/-- Large negative spectral asymptotic for `slSolDeriv q 1 (-r²)`:
`e^{-r} φ'(1; q, -r²) → 1/2` as `r → +∞`. -/
theorem slSolDeriv_neg_sq_asymptotic {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    Tendsto (fun r : ℝ ↦ Complex.exp (-(r : ℂ)) * slSolDeriv q 1 (-(r : ℂ) ^ 2))
      atTop (𝓝 (1 / 2 : ℂ)) := by
  refine tendsto_half_of_neg_sq_kernel hq _ 1 2 (by norm_num) (by simp) (fun r t hr ht ↦ ?_)
    (fun r hr ↦ ?_)
  · have hce : -2 * (r : ℂ) * (1 - (t : ℂ)) = ((-2 * r * (1 - t) : ℝ) : ℂ) := by push_cast; ring
    calc ‖(1 : ℂ) + 1 * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))‖ := by
          simpa using norm_add_le (1 : ℂ) (Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ))))
      _ = 1 + Real.exp (-2 * r * (1 - t)) := by
          rw [norm_one, hce, Complex.norm_exp, Complex.ofReal_re]
      _ ≤ 2 := by
          linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht.2] : -2 * r * (1 - t) ≤ 0)]
  · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hvoc := (slSol_variation_of_constants hq r ⟨zero_le_one, le_rfl⟩).2
    simp only [Complex.ofReal_one, mul_one] at hvoc
    have hmul : 2 * Complex.exp (-(r : ℂ)) * slSolDeriv q 1 (-(r : ℂ) ^ 2) =
        (1 + Complex.exp (-2 * (r : ℂ))) + (1 / (r : ℂ)) * ∫ t in (0 : ℝ)..1,
          (1 + (1 : ℂ) * Complex.exp (-2 * (r : ℂ) * (1 - (t : ℂ)))) * (q t : ℂ) *
            ((r : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) * slSol q t (-(r : ℂ) ^ 2)) := by
      rw [hvoc, ← intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by field_simp [hr_ne]
    linear_combination hmul / 2

/-- Non-vanishing of the entire function `λ ↦ slSol q 1 λ` when `q ∈ L²(0, 1)`. -/
theorem slSol_end_ne_zero {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    (fun lam ↦ slSol q 1 lam) ≠ 0 := fun h0 ↦
  absurd (tendsto_nhds_unique tendsto_const_nhds ((slSol_neg_sq_asymptotic hq).congr fun r ↦ by
    rw [show slSol q 1 (-(r : ℂ) ^ 2) = 0 from congrFun h0 _, mul_zero])) (by norm_num)

/-- Non-vanishing of the entire function `λ ↦ slSolDeriv q 1 λ` when `q ∈ L²(0, 1)`. -/
theorem slSolDeriv_end_ne_zero {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) :
    (fun lam ↦ slSolDeriv q 1 lam) ≠ 0 := fun h0 ↦
  absurd (tendsto_nhds_unique tendsto_const_nhds ((slSolDeriv_neg_sq_asymptotic hq).congr fun r ↦ by
    rw [show slSolDeriv q 1 (-(r : ℂ) ^ 2) = 0 from congrFun h0 _, mul_zero])) (by norm_num)

/-! ### 5. Reality and Simplicity of Eigenvalues and Hadamard Determination -/

/-- Every Dirichlet zero `λ` of `slSol q 1` (`q ∈ L²(0, 1)`) is real (`λ.im = 0`). -/
theorem im_eq_zero_of_slSol_end_eq_zero {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {lam : ℂ} (hz : slSol q 1 lam = 0) :
    lam.im = 0 :=
  SingularSturmLiouville.im_eq_zero_of_fundS_eq_zero zero_lt_one
    (memLp_potentialPrimitive hq) (by simpa [slSol_apply] using hz)

/-- Every Dirichlet zero `λ` of `slSol q 1` (`q ∈ L²(0, 1)`) is simple. -/
theorem deriv_slSol_end_ne_zero_of_eq_zero {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {lam : ℂ} (hz : slSol q 1 lam = 0) :
    deriv (fun z ↦ slSol q 1 z) lam ≠ 0 := by
  have him := im_eq_zero_of_slSol_end_eq_zero hq hz
  have hre : (lam.re : ℂ) = lam := Complex.ext rfl (by simp [him])
  rw [← hre] at hz ⊢
  simpa only [slSol_def] using SingularSturmLiouville.deriv_fundS_ne_zero_of_eq_zero
    zero_lt_one (memLp_potentialPrimitive hq) (by simpa [slSol_apply] using hz)

/-- Every Neumann zero `λ` of `slSolDeriv q 1` (`q ∈ L²(0, 1)`) is real (`λ.im = 0`). -/
theorem im_eq_zero_of_slSolDeriv_end_eq_zero {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {lam : ℂ} (hz : slSolDeriv q 1 lam = 0) :
    lam.im = 0 := by
  have hσ := memLp_potentialPrimitive hq
  have hsol := SingularSturmLiouville.isSturmLiouvilleSol_fundS zero_le_one hσ lam
  have hW := SingularSturmLiouville.wronskian_sub_eq_mul_integral hσ hsol hsol.conj
    ⟨zero_le_one, le_rfl⟩
  have hW1 : SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 lam *
      starRingEnd ℂ (SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam) -
      SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam *
      starRingEnd ℂ (SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 lam) = 0 := by
    have hq1 : SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam =
        -(potentialPrimitive q 1 : ℂ) * slSol q 1 lam := by
      rw [slSolDeriv_apply] at hz; linear_combination hz
    rw [← slSol_apply, hq1, map_mul, map_neg, Complex.conj_ofReal]; ring
  simp only [SingularSturmLiouville.wronskian_apply, SingularSturmLiouville.fundS_zero,
    map_zero, mul_zero, zero_mul, sub_zero, hW1] at hW
  have hcont_sq : ContinuousOn
      (fun t ↦ ‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) t lam‖ ^ 2) (Icc 0 1) :=
    (continuous_norm.comp_continuousOn hsol.continuousOn).pow 2
  rw [show (fun t ↦ SingularSturmLiouville.fundS 1 (potentialPrimitive q) t lam *
        starRingEnd ℂ (SingularSturmLiouville.fundS 1 (potentialPrimitive q) t lam)) =
      fun t ↦ ((‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) t lam‖ ^ 2 : ℝ) : ℂ) by
        ext t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq],
    show (∫ t in (0 : ℝ)..1,
        ((‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) t lam‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ t in (0 : ℝ)..1,
        ‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) t lam‖ ^ 2 : ℝ) : ℂ) by
        simpa using Complex.ofRealCLM.intervalIntegral_comp_comm
          (hcont_sq.intervalIntegrable_of_Icc zero_le_one)] at hW
  have him := congrArg Complex.im <| (mul_eq_zero.mp hW.symm).resolve_right
    (Complex.ofReal_ne_zero.mpr (SingularSturmLiouville.integral_fundS_norm_sq_pos
      zero_lt_one hσ lam).ne')
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
  linarith

/-- Wronskian–derivative identity at a Neumann zero `μ` of `slSolDeriv q 1`:
`deriv (fun lam ↦ slSolDeriv q 1 lam) μ * slSol q 1 μ = -(∫₀¹ slSol q x μ ^ 2 dx)`. -/
theorem deriv_slSolDeriv_end_mul_slSol_eq_integral_sq {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {μ : ℂ} (hμ : slSolDeriv q 1 μ = 0) :
    deriv (fun lam ↦ slSolDeriv q 1 lam) μ * slSol q 1 μ =
      -(∫ x in (0 : ℝ)..1, slSol q x μ ^ 2) := by
  have hσ := memLp_potentialPrimitive hq
  have hlhs : Tendsto (fun lam ↦
      ((lam - μ)⁻¹ * (slSolDeriv q 1 lam - slSolDeriv q 1 μ)) * slSol q 1 μ) (𝓝[≠] μ)
      (𝓝 (deriv (fun lam ↦ slSolDeriv q 1 lam) μ * slSol q 1 μ)) := by
    simpa [slope, vsub_eq_sub, smul_eq_mul] using (hasDerivAt_iff_tendsto_slope.mp
      ((differentiable_slSolDeriv hq ⟨zero_le_one, le_rfl⟩ μ).hasDerivAt)).mul_const (slSol q 1 μ)
  have hrhs : Tendsto (fun lam ↦ -(∫ x in (0 : ℝ)..1, slSol q x lam * slSol q x μ)) (𝓝[≠] μ)
      (𝓝 (-(∫ x in (0 : ℝ)..1, slSol q x μ ^ 2))) := by
    refine Tendsto.neg (Tendsto.mono_left (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
      nhdsWithin_le_nhds)
    have hcμ := continuousOn_slSol_space hq μ
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcμ
    let M' : ℝ := max M 0
    let δ : ℝ := ε / (M' + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (SingularSturmLiouville.tendstoUniformlyOn_fundS zero_le_one hσ μ) δ hδ] with lam hlam
    have hclam := continuousOn_slSol_space hq lam
    have hi1 : IntervalIntegrable (fun x ↦ slSol q x lam * slSol q x μ) volume 0 1 :=
      (hclam.fun_mul hcμ).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun x ↦ slSol q x μ ^ 2) volume 0 1 :=
      (hcμ.pow 2).intervalIntegrable_of_Icc zero_le_one
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1 hi2,
      show (fun x ↦ slSol q x lam * slSol q x μ - slSol q x μ ^ 2) =
        fun x ↦ (slSol q x lam - slSol q x μ) * slSol q x μ by ext x; ring]
    calc ‖∫ x in (0 : ℝ)..1, (slSol q x lam - slSol q x μ) * slSol q x μ‖
        ≤ ∫ x in (0 : ℝ)..1, ‖(slSol q x lam - slSol q x μ) * slSol q x μ‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, δ * M' :=
          intervalIntegral.integral_mono_on zero_le_one
            (((hclam.fun_sub hcμ).fun_mul hcμ).norm.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun x hx ↦ by
              rw [norm_mul]
              have h1 := hlam x hx; rw [dist_comm, dist_eq_norm] at h1
              exact mul_le_mul h1.le ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _) hδ.le
      _ = δ * M' := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      _ < ε := by dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  refine tendsto_nhds_unique (hlhs.congr' ?_) hrhs
  filter_upwards [self_mem_nhdsWithin] with lam hne
  have hW := SingularSturmLiouville.wronskian_sub_eq_mul_integral hσ
    (SingularSturmLiouville.isSturmLiouvilleSol_fundS zero_le_one hσ lam)
    (SingularSturmLiouville.isSturmLiouvilleSol_fundS zero_le_one hσ μ) ⟨zero_le_one, le_rfl⟩
  have hW_eq : SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 lam *
      SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 μ -
      SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam *
      SingularSturmLiouville.fundS 1 (potentialPrimitive q) 1 μ =
      -(slSolDeriv q 1 lam * slSol q 1 μ) := by
    have hqμ : SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 μ =
        -(potentialPrimitive q 1 : ℂ) * slSol q 1 μ := by
      rw [slSolDeriv_apply] at hμ; linear_combination hμ
    simp only [slSolDeriv_apply, ← slSol_apply, hqμ]; ring
  simp only [SingularSturmLiouville.wronskian_apply, SingularSturmLiouville.fundS_zero,
    mul_zero, zero_mul, sub_zero, hW_eq] at hW
  rw [hμ, sub_zero, mul_assoc, show slSolDeriv q 1 lam * slSol q 1 μ =
      -((lam - μ) * ∫ x in (0 : ℝ)..1, slSol q x lam * slSol q x μ) by
        simp only [slSol_apply] at hW ⊢; linear_combination -hW,
    mul_neg, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]

/-- Every Neumann zero `λ` of `slSolDeriv q 1` (`q ∈ L²(0, 1)`) is simple. -/
theorem deriv_slSolDeriv_end_ne_zero_of_eq_zero {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {lam : ℂ} (hz : slSolDeriv q 1 lam = 0) :
    deriv (fun z ↦ slSolDeriv q 1 z) lam ≠ 0 := by
  intro hd
  have him := im_eq_zero_of_slSolDeriv_end_eq_zero hq hz
  have hre : (lam.re : ℂ) = lam := Complex.ext rfl (by simp [him])
  have hid := deriv_slSolDeriv_end_mul_slSol_eq_integral_sq hq hz
  rw [hd, zero_mul] at hid
  have hint_zero : ∫ x in (0 : ℝ)..1, slSol q x lam ^ 2 = 0 := by rw [← neg_eq_zero]; exact hid.symm
  have hnorm_eq : (∫ x in (0 : ℝ)..1, slSol q x lam ^ 2) =
      ((∫ x in (0 : ℝ)..1,
        ‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) x lam‖ ^ 2 : ℝ) : ℂ) := by
    have hc : IntervalIntegrable (fun x ↦
        ‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) x lam‖ ^ 2) volume 0 1 :=
      ((continuous_norm.comp_continuousOn
        (continuousOn_slSol_space hq lam)).pow 2).intervalIntegrable_of_Icc zero_le_one
    rw [show ((∫ x in (0 : ℝ)..1,
          ‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) x lam‖ ^ 2 : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..1,
          ((‖SingularSturmLiouville.fundS 1 (potentialPrimitive q) x lam‖ ^ 2 : ℝ) : ℂ) by
        simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm hc).symm]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have himx := slSol_im_eq_zero hq (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx) lam.re
    rw [hre] at himx
    rw [← slSol_apply, Complex.ext rfl himx (z := slSol q x lam) (w := ((slSol q x lam).re : ℂ)),
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  rw [hnorm_eq] at hint_zero
  exact (SingularSturmLiouville.integral_fundS_norm_sq_pos zero_lt_one
    (memLp_potentialPrimitive hq) lam).ne' (Complex.ofReal_eq_zero.mp hint_zero)

/-- Dirichlet and Neumann eigenvalues never coincide: if `slSolDeriv q 1 λ = 0`, then
`slSol q 1 λ ≠ 0`. -/
theorem slSol_end_ne_zero_of_slSolDeriv_end_eq_zero {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 1))) {lam : ℂ} (hz : slSolDeriv q 1 lam = 0) :
    slSol q 1 lam ≠ 0 := by
  intro hS
  have hQ : SingularSturmLiouville.fundSQuasi 1 (potentialPrimitive q) 1 lam = 0 := by
    rw [slSolDeriv_apply, hS, mul_zero, zero_add] at hz; exact hz
  have hre : (lam.re : ℂ) = lam :=
    Complex.ext rfl (by simp [im_eq_zero_of_slSolDeriv_end_eq_zero hq hz])
  rw [← hre] at hS hQ
  exact SingularSturmLiouville.fundSQuasi_ne_zero_of_fundS_eq_zero zero_lt_one
    (memLp_potentialPrimitive hq) (by simpa only [slSol_apply] using hS) hQ

private lemma analyticOrderNatAt_eq_one_of_zero_deriv_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hana : AnalyticAt ℂ f z₀) (hz : f z₀ = 0) (hd : deriv f z₀ ≠ 0) :
    analyticOrderNatAt f z₀ = 1 := by
  have htop : analyticOrderAt f z₀ ≠ ⊤ := fun h ↦ by
    have h0 : f =ᶠ[𝓝 z₀] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp h
    exact hd (by rw [h0.deriv_eq]; exact deriv_const z₀ 0)
  obtain ⟨g, hg, hgz0, hev⟩ := hana.analyticOrderAt_ne_top.mp htop
  match hn : analyticOrderNatAt f z₀ with
  | 0 =>
    have hs := hev.self_of_nhds; dsimp only at hs
    rw [hn, pow_zero, one_smul] at hs; exact absurd (hs.symm.trans hz) hgz0
  | 1 => rfl
  | k + 2 =>
    exfalso; apply hd
    have hev' : f =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (k + 2) * g z := by
      simpa [hn, smul_eq_mul] using hev
    have hd1 : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ (k + 2)) 0 z₀ := by
      simpa [zero_pow (Nat.succ_ne_zero k)] using
        ((hasDerivAt_id z₀).sub_const z₀).fun_pow (k + 2)
    rw [hev'.deriv_eq, deriv_fun_mul hd1.differentiableAt hg.differentiableAt, hd1.deriv]
    simp [zero_pow (Nat.succ_ne_zero (k + 1))]

private lemma eq_of_same_simple_zeros_orderLE_half {F G : ℂ → ℂ} {w : ℝ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hoF : TauCeti.OrderLE F (1 / 2)) (hoG : TauCeti.OrderLE G (1 / 2))
    (hFd : ∀ z, F z = 0 → deriv F z ≠ 0) (hGd : ∀ z, G z = 0 → deriv G z ≠ 0)
    (hz : ∀ z, F z = 0 ↔ G z = 0)
    (htF : Tendsto (fun r : ℝ ↦ w r * F (-(r : ℂ) ^ 2)) atTop (𝓝 (1 / 2 : ℂ)))
    (htG : Tendsto (fun r : ℝ ↦ w r * G (-(r : ℂ) ^ 2)) atTop (𝓝 (1 / 2 : ℂ))) :
    ∀ lam, F lam = G lam := by
  have hmult : ∀ z : ℂ, analyticOrderNatAt F z = analyticOrderNatAt G z := fun z ↦ by
    by_cases hFz : F z = 0
    · have hGz : G z = 0 := (hz z).mp hFz
      rw [analyticOrderNatAt_eq_one_of_zero_deriv_ne_zero (hF.analyticAt z) hFz (hFd z hFz),
        analyticOrderNatAt_eq_one_of_zero_deriv_ne_zero (hG.analyticAt z) hGz (hGd z hGz)]
    · have hGz : G z ≠ 0 := mt (hz z).mpr hFz
      rw [analyticOrderNatAt, analyticOrderNatAt,
        (hF.analyticAt z).analyticOrderAt_eq_zero.mpr hFz,
        (hG.analyticAt z).analyticOrderAt_eq_zero.mpr hGz]
  obtain ⟨P, hP_deg, hP_eq⟩ := Complex.exists_polynomial_cexp_mul_of_orderLE
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hF hG hF0 hG0 hoF hoG hmult
  have hfloor : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  rw [hfloor, Nat.le_zero] at hP_deg
  have hP_const : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by
    nth_rw 1 [Polynomial.eq_C_of_natDegree_le_zero hP_deg.le]; simp
  let c : ℂ := Complex.exp (P.coeff 0)
  have hc_eq : ∀ z : ℂ, F z = c * G z := fun z ↦ by simpa [c, hP_const z] using hP_eq z
  have ht1' : Tendsto (fun r : ℝ ↦ c * (w r * G (-(r : ℂ) ^ 2))) atTop (𝓝 (1 / 2 : ℂ)) :=
    htF.congr fun r ↦ by rw [hc_eq (-(r : ℂ) ^ 2)]; ring
  have hc_half : (1 / 2 : ℂ) = c * (1 / 2 : ℂ) := tendsto_nhds_unique ht1' (htG.const_mul c)
  have hc1 : c = 1 := by linear_combination -2 * hc_half
  intro lam; rw [hc_eq lam, hc1, one_mul]

/-- Hadamard determination of `slSol q 1` by its Dirichlet zero set over `ℂ`: if
`q₁, q₂ ∈ L²(0, 1)` share the same zeros of `λ ↦ slSol · 1 λ`, then
`slSol q₁ 1 λ = slSol q₂ 1 λ` for all `λ : ℂ`. -/
theorem slSol_end_eq_of_same_dirichlet_spectrum {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    (hz : ∀ lam : ℂ, slSol q₁ 1 lam = 0 ↔ slSol q₂ 1 lam = 0) (lam : ℂ) :
    slSol q₁ 1 lam = slSol q₂ 1 lam :=
  eq_of_same_simple_zeros_orderLE_half
    (differentiable_slSol hq₁ ⟨zero_le_one, le_rfl⟩)
    (differentiable_slSol hq₂ ⟨zero_le_one, le_rfl⟩)
    (slSol_end_ne_zero hq₁) (slSol_end_ne_zero hq₂)
    (orderLE_slSol_end hq₁) (orderLE_slSol_end hq₂)
    (fun _ h ↦ deriv_slSol_end_ne_zero_of_eq_zero hq₁ h)
    (fun _ h ↦ deriv_slSol_end_ne_zero_of_eq_zero hq₂ h)
    hz (slSol_neg_sq_asymptotic hq₁) (slSol_neg_sq_asymptotic hq₂) lam

/-- Real-spectrum version of `slSol_end_eq_of_same_dirichlet_spectrum`. -/
theorem slSol_end_eq_of_same_real_dirichlet_spectrum {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    (hz : ∀ lam : ℝ, slSol q₁ 1 (lam : ℂ) = 0 ↔ slSol q₂ 1 (lam : ℂ) = 0) (lam : ℂ) :
    slSol q₁ 1 lam = slSol q₂ 1 lam := by
  refine slSol_end_eq_of_same_dirichlet_spectrum hq₁ hq₂ (fun z ↦ ?_) lam
  constructor
  · intro hz1
    have hre : (z.re : ℂ) = z := Complex.ext rfl (by simp [im_eq_zero_of_slSol_end_eq_zero hq₁ hz1])
    rw [← hre] at hz1 ⊢; exact (hz z.re).mp hz1
  · intro hz2
    have hre : (z.re : ℂ) = z := Complex.ext rfl (by simp [im_eq_zero_of_slSol_end_eq_zero hq₂ hz2])
    rw [← hre] at hz2 ⊢; exact (hz z.re).mpr hz2

/-- Hadamard determination of `slSolDeriv q 1` by its Neumann zero set over `ℂ`: if
`q₁, q₂ ∈ L²(0, 1)` share the same zeros of `λ ↦ slSolDeriv · 1 λ`, then
`slSolDeriv q₁ 1 λ = slSolDeriv q₂ 1 λ` for all `λ : ℂ`. -/
theorem slSolDeriv_end_eq_of_same_neumann_spectrum {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    (hz : ∀ lam : ℂ, slSolDeriv q₁ 1 lam = 0 ↔ slSolDeriv q₂ 1 lam = 0) (lam : ℂ) :
    slSolDeriv q₁ 1 lam = slSolDeriv q₂ 1 lam :=
  eq_of_same_simple_zeros_orderLE_half
    (differentiable_slSolDeriv hq₁ ⟨zero_le_one, le_rfl⟩)
    (differentiable_slSolDeriv hq₂ ⟨zero_le_one, le_rfl⟩)
    (slSolDeriv_end_ne_zero hq₁) (slSolDeriv_end_ne_zero hq₂)
    (orderLE_slSolDeriv_end hq₁) (orderLE_slSolDeriv_end hq₂)
    (fun _ h ↦ deriv_slSolDeriv_end_ne_zero_of_eq_zero hq₁ h)
    (fun _ h ↦ deriv_slSolDeriv_end_ne_zero_of_eq_zero hq₂ h)
    hz (slSolDeriv_neg_sq_asymptotic hq₁) (slSolDeriv_neg_sq_asymptotic hq₂) lam

/-- Real-spectrum version of `slSolDeriv_end_eq_of_same_neumann_spectrum`. -/
theorem slSolDeriv_end_eq_of_same_real_neumann_spectrum {q₁ q₂ : ℝ → ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Ioc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Ioc 0 1)))
    (hz : ∀ lam : ℝ, slSolDeriv q₁ 1 (lam : ℂ) = 0 ↔ slSolDeriv q₂ 1 (lam : ℂ) = 0)
    (lam : ℂ) : slSolDeriv q₁ 1 lam = slSolDeriv q₂ 1 lam := by
  refine slSolDeriv_end_eq_of_same_neumann_spectrum hq₁ hq₂ (fun z ↦ ?_) lam
  constructor
  · intro hz1
    have hre : (z.re : ℂ) = z :=
      Complex.ext rfl (by simp [im_eq_zero_of_slSolDeriv_end_eq_zero hq₁ hz1])
    rw [← hre] at hz1 ⊢; exact (hz z.re).mp hz1
  · intro hz2
    have hre : (z.re : ℂ) = z :=
      Complex.ext rfl (by simp [im_eq_zero_of_slSolDeriv_end_eq_zero hq₂ hz2])
    rw [← hre] at hz2 ⊢; exact (hz z.re).mpr hz2

end

end Papers.arxiv_1811_05971
