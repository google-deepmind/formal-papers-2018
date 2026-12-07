module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Basic.Real.Sign

import TauCeti.Analysis.Fourier.Inversion

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v2 (2018-09-30), https://arxiv.org/abs/1810.00382v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Mellin Inversion and Discrete Jump Discontinuities (Lemma 8)

This module formalizes Definition 7 and Lemma 8 (Mellin inversion at continuity points and at
discrete jump discontinuities) from Section 2 of Michael Montoro's *The Hlawka Zeta Function as a
Respectable Object* (`arXiv:1810.00382v2`), using standard Lean axioms only.

In addition to Mathlib's continuous-point Mellin inversion (`mellinInv_mellin_continuousAt`,
`tendsto_truncatedMellinInv_mellin`), we prove truncated symmetric Mellin inversion at jump
discontinuities under one-sided Dini regularity (`tendsto_truncatedMellinInv_mellin_dini`),
recovering `jumpMidpoint ϕ y` (`tendsto_truncatedMellinInv_mellin_jumpMidpoint`) without assuming
`ContinuousAt` or `VerticalIntegrable`, together with the step-function corollary
`tendsto_truncatedMellinInv_mellin_of_eventually_const`.

## Main declarations

- `Papers.arxiv_1810_00382.mellinInv_eq_inv_two_pi_mul_integral`,
  `Papers.arxiv_1810_00382.mellinInv_mellin_continuousAt`,
  `Papers.arxiv_1810_00382.tendsto_truncatedMellinInv_mellin`: vertical contour Mellin inversion
  at continuity points.
- `Papers.arxiv_1810_00382.signDiscontinuity`, `Papers.arxiv_1810_00382.jumpMidpoint`,
  `Papers.arxiv_1810_00382.jumpMidpoint_eq_avg`: discontinuity sign (Definition 7) and symmetric
  jump midpoint.
- `Papers.arxiv_1810_00382.tendsto_truncatedMellinInv_mellin_dini`,
  `Papers.arxiv_1810_00382.tendsto_truncatedMellinInv_mellin_jumpMidpoint`,
  `Papers.arxiv_1810_00382.tendsto_truncatedMellinInv_mellin_of_eventually_const`: Lemma 8
  truncated symmetric Mellin inversion at jump discontinuities under one-sided Dini regularity.

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 2 (lines 234–250):
  - Definition 7 (lines 234–241): `signDiscontinuity`, `jumpMidpoint`, `jumpMidpoint_eq_avg`.
  - Lemma 8 (lines 243–250): `mellinInv_mellin_continuousAt`, `tendsto_truncatedMellinInv_mellin`,
    `tendsto_truncatedMellinInv_mellin_dini`, `tendsto_truncatedMellinInv_mellin_jumpMidpoint`,
    `tendsto_truncatedMellinInv_mellin_of_eventually_const`.
-/

@[expose] public section

namespace Papers.arxiv_1810_00382

open Complex Filter MeasureTheory Topology
open scoped FourierTransform Pointwise Real

/-! ### 1. Continuous-Point Mellin Inversion and Jump Midpoint -/

section MellinInversionAndJumps

/-- Identification of `mellinInv σ f y` with the symmetric vertical line integral prefactor
`(2 * π : ℂ)⁻¹`. -/
theorem mellinInv_eq_inv_two_pi_mul_integral (σ : ℝ) (f : ℂ → ℂ) (y : ℝ) :
    mellinInv σ f y =
      (2 * π : ℂ)⁻¹ *
        ∫ τ : ℝ, f ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I)) := by
  rw [mellinInv, Complex.real_smul]
  have hpref : ((1 / (2 * π) : ℝ) : ℂ) = (2 * π : ℂ)⁻¹ := by
    push_cast
    rw [one_div]
  rw [hpref]
  congr 1
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Mellin inversion at a continuity point `y > 0`, written directly in terms of the vertical
line integral of `mellin ϕ`. -/
theorem mellinInv_mellin_continuousAt {ϕ : ℝ → ℂ} {σ y : ℝ} (hy : 0 < y)
    (hconv : MellinConvergent ϕ σ) (hvert : VerticalIntegrable (mellin ϕ) σ)
    (hcont : ContinuousAt ϕ y) :
    (2 * π : ℂ)⁻¹ *
        ∫ τ : ℝ, mellin ϕ ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I)) =
      ϕ y := by
  rw [← mellinInv_eq_inv_two_pi_mul_integral]
  exact mellinInv_mellin_eq σ ϕ hy hconv hvert hcont

/-- Truncated symmetric Mellin inversion formula: as `T → +∞`, the truncated vertical integral
converges to `ϕ y` at every continuity point `y > 0`. -/
theorem tendsto_truncatedMellinInv_mellin {ϕ : ℝ → ℂ} {σ y : ℝ} (hy : 0 < y)
    (hconv : MellinConvergent ϕ σ) (hvert : VerticalIntegrable (mellin ϕ) σ)
    (hcont : ContinuousAt ϕ y) :
    Tendsto
      (fun T : ℝ ↦
        (2 * π : ℂ)⁻¹ *
          ∫ τ in (-T)..T, mellin ϕ ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I)))
      atTop (𝓝 (ϕ y)) := by
  have hg_cont : Continuous fun τ : ℝ ↦ (y : ℂ) ^ (-((σ : ℂ) + τ * I)) := by
    have hline : Continuous fun τ : ℝ ↦ -((σ : ℂ) + τ * I) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    exact (continuous_iff_continuousAt.mpr fun _ ↦
      continuousAt_id.const_cpow (Or.inl hy0)).comp hline
  have hint : Integrable
      (fun τ : ℝ ↦ mellin ϕ ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I))) := by
    refine Integrable.mono' (hvert.norm.const_mul (y ^ (-σ)))
      (hvert.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable) (.of_forall fun τ ↦ ?_)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp [mul_comm]
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral hint
    tendsto_neg_atTop_atBot tendsto_id
  have hlim' := hlim.const_mul (2 * π : ℂ)⁻¹
  rwa [mellinInv_mellin_continuousAt hy hconv hvert hcont] at hlim'

/-- Sign of a jump discontinuity of `ϕ : ℝ → ℝ` at `y`: `+1` if `ϕ y` equals the left limit,
and `-1` otherwise. -/
noncomputable def signDiscontinuity (ϕ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if ϕ y = limUnder (𝓝[<] y) ϕ then 1 else -1

/-- Definitional unfolding of `signDiscontinuity` as a function of `y`. -/
theorem signDiscontinuity_def (ϕ : ℝ → ℝ) :
    signDiscontinuity ϕ = fun y : ℝ ↦ if ϕ y = limUnder (𝓝[<] y) ϕ then 1 else -1 :=
  rfl

/-- Pointwise defining equation of `signDiscontinuity`. -/
theorem signDiscontinuity_apply (ϕ : ℝ → ℝ) (y : ℝ) :
    signDiscontinuity ϕ y = if ϕ y = limUnder (𝓝[<] y) ϕ then 1 else -1 :=
  rfl

/-- When `ϕ` tends to `lminus` from the left at `y` and `ϕ y = lminus`, `signDiscontinuity ϕ y`
equals `1`. -/
theorem signDiscontinuity_eq_one_of_eq_left {ϕ : ℝ → ℝ} {y lminus : ℝ}
    (hlm : Tendsto ϕ (𝓝[<] y) (𝓝 lminus)) (heq : ϕ y = lminus) :
    signDiscontinuity ϕ y = 1 := by
  rw [signDiscontinuity_apply, hlm.limUnder_eq]
  exact ite_eq_left heq

/-- When `ϕ` tends to `lminus` from the left at `y` and `ϕ y ≠ lminus`, `signDiscontinuity ϕ y`
equals `-1`. -/
theorem signDiscontinuity_eq_neg_one_of_ne_left {ϕ : ℝ → ℝ} {y lminus : ℝ}
    (hlm : Tendsto ϕ (𝓝[<] y) (𝓝 lminus)) (hne : ϕ y ≠ lminus) :
    signDiscontinuity ϕ y = -1 := by
  rw [signDiscontinuity_apply, hlm.limUnder_eq]
  exact ite_eq_right hne

/-- Jump-corrected midpoint value of `ϕ : ℝ → ℝ` at `y`:
`ϕ y + (signDiscontinuity ϕ y * Real.sign L) * (|L| / 2)`, where `L` is the jump from the left
limit to the right limit. -/
noncomputable def jumpMidpoint (ϕ : ℝ → ℝ) (y : ℝ) : ℝ :=
  let L := limUnder (𝓝[>] y) ϕ - limUnder (𝓝[<] y) ϕ
  ϕ y + (signDiscontinuity ϕ y * Real.sign L) * (|L| / 2)

/-- Definitional unfolding of `jumpMidpoint` as a function of `y`. -/
theorem jumpMidpoint_def (ϕ : ℝ → ℝ) :
    jumpMidpoint ϕ = fun y : ℝ ↦
      let L := limUnder (𝓝[>] y) ϕ - limUnder (𝓝[<] y) ϕ
      ϕ y + (signDiscontinuity ϕ y * Real.sign L) * (|L| / 2) :=
  rfl

/-- Pointwise defining equation of `jumpMidpoint`. -/
theorem jumpMidpoint_apply (ϕ : ℝ → ℝ) (y : ℝ) :
    jumpMidpoint ϕ y =
      let L := limUnder (𝓝[>] y) ϕ - limUnder (𝓝[<] y) ϕ
      ϕ y + (signDiscontinuity ϕ y * Real.sign L) * (|L| / 2) :=
  rfl

private theorem real_sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]
    ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr]
    ring

/-- At any point `y` where `ϕ` admits finite left and right limits `lminus, lplus` and satisfies
`ϕ y = lminus ∨ ϕ y = lplus`, the jump-corrected value `jumpMidpoint ϕ y` equals the symmetric
midpoint `(lminus + lplus) / 2`. -/
theorem jumpMidpoint_eq_avg {ϕ : ℝ → ℝ} {y lminus lplus : ℝ}
    (hlm : Tendsto ϕ (𝓝[<] y) (𝓝 lminus)) (hlp : Tendsto ϕ (𝓝[>] y) (𝓝 lplus))
    (hval : ϕ y = lminus ∨ ϕ y = lplus) :
    jumpMidpoint ϕ y = (lminus + lplus) / 2 := by
  rw [jumpMidpoint_apply, hlm.limUnder_eq, hlp.limUnder_eq]
  dsimp only
  have hmul : Real.sign (lplus - lminus) * |lplus - lminus| = lplus - lminus :=
    real_sign_mul_abs (lplus - lminus)
  by_cases hleft : ϕ y = lminus
  · rw [signDiscontinuity_eq_one_of_eq_left hlm hleft, hleft, one_mul]
    have h1 : Real.sign (lplus - lminus) * (|lplus - lminus| / 2) = (lplus - lminus) / 2 := by
      calc Real.sign (lplus - lminus) * (|lplus - lminus| / 2)
          = (Real.sign (lplus - lminus) * |lplus - lminus|) / 2 := by ring
        _ = (lplus - lminus) / 2 := by rw [hmul]
    rw [h1]
    ring
  · have hright : ϕ y = lplus := hval.resolve_left hleft
    rw [signDiscontinuity_eq_neg_one_of_ne_left hlm hleft, hright]
    have h1 : (-1 * Real.sign (lplus - lminus)) * (|lplus - lminus| / 2) =
        -(lplus - lminus) / 2 := by
      calc (-1 * Real.sign (lplus - lminus)) * (|lplus - lminus| / 2)
          = -(Real.sign (lplus - lminus) * |lplus - lminus|) / 2 := by ring
        _ = -(lplus - lminus) / 2 := by rw [hmul]
    rw [h1]
    ring

/-! ### 2. One-Sided Dini Mellin Inversion at Jump Discontinuities (Lemma 8) -/

private theorem tendsto_fourierInv_dini_sides {g : ℝ → ℂ} (hg : Integrable g) {x R : ℝ}
    (hR : 0 < R) {lm lp : ℂ}
    (hlm : IntegrableOn (fun u : ℝ ↦ (u : ℂ)⁻¹ * (g (x - u) - lm)) (Set.Ioc 0 R))
    (hlp : IntegrableOn (fun u : ℝ ↦ (u : ℂ)⁻¹ * (g (x + u) - lp)) (Set.Ioc 0 R)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, 𝐞 (t * x) • 𝓕 g t) atTop (𝓝 ((lm + lp) / 2)) := by
  let gSym : ℝ → ℂ := Function.update (fun t ↦ (g t + g (2 * x - t)) / 2) x ((lm + lp) / 2)
  have hgSym_ae : gSym =ᵐ[volume] fun t ↦ (g t + g (2 * x - t)) / 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with t ht
    exact Function.update_of_ne (by simpa using ht) _ _
  have hgSym : Integrable gSym :=
    ((hg.add (hg.comp_sub_left (2 * x))).div_const 2).congr hgSym_ae.symm
  have hint_eq (T : ℝ) :
      ∫ t in (-T)..T, 𝐞 (t * x) • 𝓕 gSym t = ∫ t in (-T)..T, 𝐞 (t * x) • 𝓕 g t := by
    rw [hgSym.intervalIntegral_fourierInv_fourier_eq_integral_sinc x T,
      hg.intervalIntegral_fourierInv_fourier_eq_integral_sinc x T]
    let K : ℝ → ℂ := fun u ↦ (2 * T * Real.sinc (2 * π * T * u) : ℂ)
    have hK_bd (u : ℝ) : ‖K u‖ ≤ |2 * T| := by
      rw [show ‖K u‖ = |2 * T * Real.sinc (2 * π * T * u)| by simp [K], abs_mul]
      have hsinc : |Real.sinc (2 * π * T * u)| ≤ 1 := by
        by_cases hz : 2 * π * T * u = 0
        · simp [hz]
        · rw [Real.sinc_of_ne_zero hz, abs_div]
          exact div_le_one_of_le₀ Real.abs_sin_le_abs (abs_nonneg _)
      exact mul_le_of_le_one_right (abs_nonneg _) hsinc
    have hK_int : ∀ {h : ℝ → ℂ}, Integrable h → Integrable (fun u ↦ K u • h u) := fun hh ↦
      (hh.norm.const_mul |2 * T|).mono'
        ((by fun_prop : Continuous K).aestronglyMeasurable.smul hh.1)
        (.of_forall fun u ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hK_bd u) (norm_nonneg _))
    have h1 : Integrable (fun u ↦ K u • (g (x - u) / 2)) :=
      hK_int ((hg.comp_sub_left x).div_const 2)
    have h2 : Integrable (fun u ↦ K u • (g (x + u) / 2)) :=
      hK_int ((hg.comp_add_left x).div_const 2)
    have hae : (fun u ↦ K u • gSym (x - u)) =ᵐ[volume]
        fun u ↦ K u • (g (x - u) / 2) + K u • (g (x + u) / 2) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
      have hu0 : u ≠ 0 := by simpa using hu
      have hne : x - u ≠ x := fun h ↦ hu0 (by linarith)
      dsimp only [gSym]
      rw [Function.update_of_ne hne, show 2 * x - (x - u) = x + u by ring, add_div, smul_add]
    rw [integral_congr_ae hae, integral_add h1 h2]
    have hswap : ∫ u, K u • (g (x + u) / 2) = ∫ u, K u • (g (x - u) / 2) := by
      rw [← integral_neg_eq_self (fun u ↦ K u • (g (x + u) / 2))]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp only [K, mul_neg, Real.sinc_neg, ← sub_eq_add_neg]
    rw [hswap, ← integral_add h1 h1]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp only [smul_eq_mul]; ring
  let q : ℝ → ℂ := fun u ↦ (u : ℂ)⁻¹ • (gSym (x - u) - gSym x)
  have hq_pos : IntegrableOn q (Set.Ioc 0 R) := by
    refine IntegrableOn.congr_fun ((hlm.add hlp).div_const 2) (fun u hu ↦ ?_) measurableSet_Ioc
    have hne : x - u ≠ x := fun h ↦ hu.1.ne' (by linarith)
    dsimp only [q, gSym, Pi.add_apply]
    rw [Function.update_of_ne hne, Function.update_self, show 2 * x - (x - u) = x + u by ring,
      smul_eq_mul]
    ring
  have hq_neg : IntegrableOn q (Set.Ioc (-R) 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have h1 : Integrable ((Set.Ioo 0 R).indicator q) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (hq_pos.mono_set Set.Ioo_subset_Ioc_self)
    have h2 : Integrable ((Set.Ioo (-R) 0).indicator (fun u ↦ q (-u))) := by
      refine h1.comp_neg.congr (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioo (-R) 0
      · have hmu : -u ∈ Set.Ioo 0 R := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        simp [hu, hmu]
      · have hmu : -u ∉ Set.Ioo 0 R := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [hu, hmu]
    have hcomp : IntegrableOn (fun u ↦ -q (-u)) (Set.Ioo (-R) 0) :=
      ((integrable_indicator_iff measurableSet_Ioo).mp h2).neg
    refine IntegrableOn.congr_fun hcomp (fun u hu ↦ ?_) measurableSet_Ioo
    have hne1 : x - u ≠ x := fun h ↦ hu.2.ne (by linarith)
    have hne2 : x - (-u) ≠ x := fun h ↦ hu.2.ne (by linarith)
    dsimp only [q, gSym]
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
      show 2 * x - (x - u) = x - (-u) by ring, show 2 * x - (x - (-u)) = x - u by ring,
      add_comm (g (x - (-u))), Complex.ofReal_neg, inv_neg, smul_eq_mul, smul_eq_mul]
    ring
  have hq : IntervalIntegrable q volume (-R) R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith),
      ← Set.Ioc_union_Ioc_eq_Ioc (by linarith) hR.le]
    exact hq_neg.union hq_pos
  have hlim := (hgSym.tendsto_intervalIntegral_fourierInv_fourier hR.ne' hq).congr hint_eq
  simpa only [gSym, Function.update_self] using hlim

private theorem truncatedMellinInv_eq_fourierInv (ϕ : ℝ → ℂ) (σ : ℝ) {y : ℝ} (hy : 0 < y) (T : ℝ) :
    (2 * π : ℂ)⁻¹ *
        ∫ τ in (-T)..T, mellin ϕ ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I)) =
      (y : ℂ) ^ (-(σ : ℂ)) *
        ∫ t in (-(T / (2 * π)))..(T / (2 * π)),
          𝐞 (t * (-Real.log y)) • 𝓕 (fun u : ℝ ↦ Real.exp (-σ * u) • ϕ (Real.exp (-u))) t := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have h2πc : (2 * π : ℂ) ≠ 0 := by exact_mod_cast h2π
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  let F : ℝ → ℂ := fun τ ↦ mellin ϕ ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I))
  have hsub := intervalIntegral.smul_integral_comp_mul_left F (2 * π)
    (a := -(T / (2 * π))) (b := T / (2 * π))
  rw [show (2 * π) * -(T / (2 * π)) = -T by field_simp,
    show (2 * π) * (T / (2 * π)) = T by field_simp] at hsub
  change (2 * π : ℂ)⁻¹ * ∫ τ in (-T)..T, F τ = _
  rw [← hsub, Complex.real_smul, ← mul_assoc]
  have hcancel : (2 * π : ℂ)⁻¹ * ((2 * π : ℝ) : ℂ) = 1 := by
    push_cast; exact inv_mul_cancel₀ h2πc
  rw [hcancel, one_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [F]
  have hre : ((σ : ℂ) + ((2 * π * t : ℝ) : ℂ) * I).re = σ := by simp
  have him : ((σ : ℂ) + ((2 * π * t : ℝ) : ℂ) * I).im = 2 * π * t := by simp
  have hcpow : (y : ℂ) ^ (-(((2 * π * t : ℝ) : ℂ) * I)) =
      Complex.exp (↑(2 * π * (t * -Real.log y)) * I) := by
    rw [Complex.cpow_def_of_ne_zero hy0, ← Complex.ofReal_log hy.le]
    congr 1; push_cast; ring
  rw [mellin_eq_fourier, hre, him, mul_div_cancel_left₀ t h2π, neg_add,
    Complex.cpow_add _ _ hy0, hcpow, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  ring

private theorem abs_exp_mul_sub_one_le (σ R : ℝ) (hR : 0 < R) :
    ∀ u ∈ Set.Ioc 0 R, |Real.exp (σ * u) - 1| ≤ |σ| * Real.exp (|σ| * R) * u := by
  intro u hu
  have hderiv : ∀ t ∈ Set.Icc 0 R,
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (σ * x)) (σ * Real.exp (σ * t)) (Set.Icc 0 R) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (σ * x)) (Real.exp (σ * t) * (σ * 1)) t :=
        ((hasDerivAt_id t).const_mul σ).exp
      simpa [mul_comm] using h1.hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc 0 R, ‖σ * Real.exp (σ * t)‖ ≤ |σ| * Real.exp (|σ| * R) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle : σ * t ≤ |σ| * R := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg σ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (abs_nonneg σ)
  have hmvt := (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (Set.left_mem_Icc.mpr hR.le) ⟨hu.1.le, hu.2⟩
  simpa [Real.norm_eq_abs, abs_of_pos hu.1] using hmvt

private theorem integrableOn_inv_mul_exp_of_pullback {R a C : ℝ} {ψ ψ' : ℝ → ℝ} {F : ℝ → ℂ}
    (hψc : ContinuousOn ψ (Set.Ioc 0 R)) (hψ'c : ContinuousOn ψ' (Set.Ioc 0 R))
    (hpos : ∀ u ∈ Set.Ioc 0 R, 0 < ψ u ∧ 0 < ψ' u ∧ ψ u ≤ C * ψ' u * u)
    (hpull : IntegrableOn (fun u : ℝ ↦ |ψ' u| • ((ψ u : ℂ)⁻¹ * F u)) (Set.Ioc 0 R)) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ)⁻¹ * ((Real.exp (a * u) : ℝ) • F u)) (Set.Ioc 0 R) := by
  have hratio : ContinuousOn
      (fun u : ℝ ↦ ((ψ u / (u * ψ' u) * Real.exp (a * u) : ℝ) : ℂ)) (Set.Ioc 0 R) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (hψc.div (continuousOn_id.mul hψ'c) fun u hu ↦
      mul_ne_zero hu.1.ne' (hpos u hu).2.1.ne').mul (by fun_prop)
  have hae : (fun u : ℝ ↦ (u : ℂ)⁻¹ * ((Real.exp (a * u) : ℝ) • F u))
      =ᵐ[volume.restrict (Set.Ioc 0 R)] fun u ↦
        ((ψ u / (u * ψ' u) * Real.exp (a * u) : ℝ) : ℂ) *
          (|ψ' u| • ((ψ u : ℂ)⁻¹ * F u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨hψp, hψ'p, _⟩ := hpos u hu
    rw [abs_of_pos hψ'p, Complex.real_smul, Complex.real_smul]
    have h1 : (ψ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψp.ne'
    have h2 : (ψ' u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ'p.ne'
    have h3 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
    push_cast; field_simp [h1, h2, h3]
  refine (hpull.norm.const_mul (C * Real.exp (|a| * R))).mono'
    (((hratio.aestronglyMeasurable measurableSet_Ioc).mul hpull.1).congr hae.symm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  obtain ⟨hψp, hψ'p, hle⟩ := hpos u hu
  have hinv : u⁻¹ ≤ C * ψ' u * (ψ u)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hu.1, mul_assoc, mul_comm (ψ u)⁻¹, ← mul_assoc, ← div_eq_mul_inv,
      one_le_div hψp]
    exact hle
  have hexp : Real.exp (a * u) ≤ Real.exp (|a| * R) := Real.exp_le_exp.mpr <|
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_pos hu.1]; exact mul_le_mul_of_nonneg_left hu.2 (abs_nonneg a)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_smul, Real.norm_eq_abs, abs_abs,
    abs_of_pos hψ'p, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψp]
  have hnn : 0 ≤ u⁻¹ * ‖F u‖ := mul_nonneg (inv_nonneg.mpr hu.1.le) (norm_nonneg _)
  calc u⁻¹ * (Real.exp (a * u) * ‖F u‖)
      = Real.exp (a * u) * (u⁻¹ * ‖F u‖) := by ring
    _ ≤ Real.exp (|a| * R) * (C * ψ' u * (ψ u)⁻¹ * ‖F u‖) :=
        mul_le_mul hexp (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) hnn (Real.exp_pos _).le
    _ = C * Real.exp (|a| * R) * (ψ' u * ((ψ u)⁻¹ * ‖F u‖)) := by ring

/-- **Lemma 8 (General one-sided Dini Mellin inversion)**: if `ϕ : ℝ → ℂ` has convergent Mellin
transform at `σ` and satisfies the one-sided Dini integrability conditions at `y > 0` with left
limit `lminus` and right limit `lplus`, then the truncated symmetric Mellin inversion integral
converges to the midpoint `(lminus + lplus) / 2` as `T → +∞` (without assuming `ContinuousAt` or
`VerticalIntegrable`). -/
theorem tendsto_truncatedMellinInv_mellin_dini {ϕ : ℝ → ℂ} {σ y δ : ℝ} {lminus lplus : ℂ}
    (hy : 0 < y) (hδ0 : 0 < δ)
    (hconv : MellinConvergent ϕ σ)
    (hlm : IntegrableOn (fun h : ℝ ↦ (h : ℂ)⁻¹ * (ϕ (y - h) - lminus)) (Set.Ioc 0 δ))
    (hlp : IntegrableOn (fun h : ℝ ↦ (h : ℂ)⁻¹ * (ϕ (y + h) - lplus)) (Set.Ioc 0 δ)) :
    Tendsto
      (fun T : ℝ ↦
        (2 * π : ℂ)⁻¹ *
          ∫ τ in (-T)..T, mellin ϕ ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I)))
      atTop (𝓝 ((lminus + lplus) / 2)) := by
  let g : ℝ → ℂ := fun u ↦ Real.exp (-σ * u) • ϕ (Real.exp (-u))
  have hg : Integrable g := by
    have hderiv : ∀ x ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) Set.univ x := fun x _ ↦
      mul_neg_one (Real.exp (-x)) ▸
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
    have himg : (Real.exp ∘ Neg.neg) '' Set.univ = Set.Ioi 0 := by
      rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
        Real.range_exp]
    have hinj : Set.univ.InjOn (Real.exp ∘ Neg.neg) :=
      Real.exp_injective.injOn.comp neg_injective.injOn (Set.univ.mapsTo_univ _)
    rw [MellinConvergent, ← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hderiv hinj, integrableOn_univ] at hconv
    refine hconv.congr (.of_forall fun u ↦ ?_)
    have hcexp : ((Real.exp (-u) : ℝ) : ℂ) = Complex.exp (-(u : ℂ)) := by push_cast; rfl
    simp only [Function.comp_apply, abs_neg, abs_of_pos (Real.exp_pos _), g, Complex.real_smul,
      smul_eq_mul, hcexp, ← mul_assoc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg), ← Complex.exp_add,
      Complex.ofReal_exp]
    congr 1; push_cast; ring
  let R : ℝ := Real.log (1 + δ / y)
  have hR : 0 < R := Real.log_pos (by linarith [div_pos hδ0 hy])
  have htail : ∀ (a : ℝ) (c : ℂ),
      IntegrableOn (fun u : ℝ ↦ (u : ℂ)⁻¹ * (((Real.exp (a * u) - 1 : ℝ) : ℂ) * c))
        (Set.Ioc 0 R) := fun a c ↦ by
    refine (integrableOn_const (C := |a| * Real.exp (|a| * R) * ‖c‖)
      (hs := measure_Ioc_lt_top.ne)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc u⁻¹ * (|Real.exp (a * u) - 1| * ‖c‖)
        ≤ u⁻¹ * (|a| * Real.exp (|a| * R) * u * ‖c‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (abs_exp_mul_sub_one_le a R hR u hu) (norm_nonneg _)) (inv_nonneg.mpr hu.1.le)
      _ = |a| * Real.exp (|a| * R) * ‖c‖ := by field_simp [hu.1.ne']
  have hDiniR : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ)⁻¹ * (g (-Real.log y - u) - (y ^ σ : ℝ) • lplus)) (Set.Ioc 0 R) := by
    let ψ : ℝ → ℝ := fun u ↦ y * (Real.exp u - 1)
    have hψ_deriv : ∀ u ∈ Set.Ioc 0 R, HasDerivWithinAt ψ (y * Real.exp u) (Set.Ioc 0 R) u :=
      fun u _ ↦ by
        simpa using (((Real.hasDerivAt_exp u).sub_const 1).const_mul y).hasDerivWithinAt
    have hψ_inj : (Set.Ioc 0 R).InjOn ψ := fun u₁ _ u₂ _ h ↦
      Real.exp_injective (by linarith [mul_left_cancel₀ hy.ne' h])
    have hψ_sub : ψ '' Set.Ioc 0 R ⊆ Set.Ioc 0 δ := by
      rintro _ ⟨u, ⟨hu0, huR⟩, rfl⟩
      refine ⟨mul_pos hy (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu0)), ?_⟩
      have he : Real.exp u ≤ 1 + δ / y := (Real.exp_le_exp.mpr huR).trans_eq
        (Real.exp_log (by positivity))
      calc y * (Real.exp u - 1) ≤ y * (1 + δ / y - 1) := by gcongr
        _ = δ := by field_simp [hy.ne']; ring
    have hpull : IntegrableOn
        (fun u : ℝ ↦ |y * Real.exp u| • ((ψ u : ℂ)⁻¹ * (ϕ (y * Real.exp u) - lplus)))
        (Set.Ioc 0 R) := by
      have h0 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hψ_deriv
        hψ_inj (g := fun h : ℝ ↦ (h : ℂ)⁻¹ * (ϕ (y + h) - lplus))).mp (hlp.mono_set hψ_sub)
      exact h0.congr_fun (fun u _ ↦ by
        dsimp only; rw [show y + ψ u = y * Real.exp u by dsimp [ψ]; ring]) measurableSet_Ioc
    have hmain := integrableOn_inv_mul_exp_of_pullback (a := σ) (C := 1)
      (by fun_prop) (by fun_prop) (fun u hu ↦ by
        refine ⟨mul_pos hy (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu.1)),
          mul_pos hy (Real.exp_pos u), ?_⟩
        have h1 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
        have h2 : ψ u = y * Real.exp u * (1 - Real.exp (-u)) := by
          dsimp [ψ]
          rw [mul_assoc y, mul_sub (Real.exp u), mul_one, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero]
        rw [one_mul, h2]; exact mul_le_mul_of_nonneg_left h1 (mul_pos hy (Real.exp_pos u)).le) hpull
    refine IntegrableOn.congr_fun ((hmain.add (htail σ lplus)).smul (y ^ σ : ℝ))
      (fun u _ ↦ ?_) measurableSet_Ioc
    dsimp only [g, Pi.smul_apply, Pi.add_apply]
    rw [show -σ * (-Real.log y - u) = Real.log y * σ + σ * u by ring, Real.exp_add,
      ← Real.rpow_def_of_pos hy, show -(-Real.log y - u) = Real.log y + u by ring, Real.exp_add,
      Real.exp_log hy]
    simp only [Complex.real_smul]; push_cast; ring
  have hDiniL : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ)⁻¹ * (g (-Real.log y + u) - (y ^ σ : ℝ) • lminus)) (Set.Ioc 0 R) := by
    let ψ : ℝ → ℝ := fun u ↦ y * (1 - Real.exp (-u))
    have hψ_deriv : ∀ u ∈ Set.Ioc 0 R, HasDerivWithinAt ψ (y * Real.exp (-u)) (Set.Ioc 0 R) u :=
      fun u _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_neg u).exp
        simpa using ((h1.const_sub 1).const_mul y).hasDerivWithinAt
    have hψ_inj : (Set.Ioc 0 R).InjOn ψ := fun u₁ _ u₂ _ h ↦
      neg_injective <| Real.exp_injective (by linarith [mul_left_cancel₀ hy.ne' h])
    have hψ_sub : ψ '' Set.Ioc 0 R ⊆ Set.Ioc 0 δ := by
      rintro _ ⟨u, ⟨hu0, huR⟩, rfl⟩
      refine ⟨mul_pos hy (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0))), ?_⟩
      have he : (1 + δ / y)⁻¹ ≤ Real.exp (-u) := by
        rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos u)
          ((Real.exp_le_exp.mpr huR).trans_eq (Real.exp_log (by positivity)))
      have h1 : 1 - Real.exp (-u) ≤ δ / (y + δ) := by
        have : 1 - (1 + δ / y)⁻¹ = δ / (y + δ) := by
          field_simp [hy.ne', (add_pos hy hδ0).ne']; ring
        linarith
      calc y * (1 - Real.exp (-u)) ≤ y * (δ / (y + δ)) := by gcongr
        _ ≤ δ := by rw [mul_div_assoc', div_le_iff₀ (add_pos hy hδ0)]; nlinarith [hδ0]
    have hpull : IntegrableOn
        (fun u : ℝ ↦ |y * Real.exp (-u)| • ((ψ u : ℂ)⁻¹ * (ϕ (y * Real.exp (-u)) - lminus)))
        (Set.Ioc 0 R) := by
      have h0 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hψ_deriv
        hψ_inj (g := fun h : ℝ ↦ (h : ℂ)⁻¹ * (ϕ (y - h) - lminus))).mp (hlm.mono_set hψ_sub)
      exact h0.congr_fun (fun u _ ↦ by
        dsimp only; rw [show y - ψ u = y * Real.exp (-u) by dsimp [ψ]; ring]) measurableSet_Ioc
    have hmain := integrableOn_inv_mul_exp_of_pullback (a := -σ) (C := Real.exp R)
      (by fun_prop) (by fun_prop) (fun u hu ↦ by
        refine ⟨mul_pos hy (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu.1))),
          mul_pos hy (Real.exp_pos (-u)), ?_⟩
        have h1 : ψ u ≤ y * u := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (-u)]) hy.le
        have h2 : y * u = Real.exp u * (y * Real.exp (-u)) * u := by
          rw [mul_comm (Real.exp u), mul_assoc y, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            mul_one]
        have hu0 : 0 ≤ u := hu.1.le
        have hre : Real.exp u ≤ Real.exp R := Real.exp_le_exp.mpr hu.2
        calc ψ u ≤ y * u := h1
          _ = Real.exp u * (y * Real.exp (-u)) * u := h2
          _ ≤ Real.exp R * (y * Real.exp (-u)) * u := by gcongr) hpull
    refine IntegrableOn.congr_fun ((hmain.add (htail (-σ) lminus)).smul (y ^ σ : ℝ))
      (fun u _ ↦ ?_) measurableSet_Ioc
    dsimp only [g, Pi.smul_apply, Pi.add_apply]
    rw [show -σ * (-Real.log y + u) = Real.log y * σ + -σ * u by ring, Real.exp_add,
      ← Real.rpow_def_of_pos hy, show -(-Real.log y + u) = Real.log y + -u by ring, Real.exp_add,
      Real.exp_log hy]
    simp only [Complex.real_smul]; push_cast; ring
  have hfour := (tendsto_fourierInv_dini_sides hg hR hDiniR hDiniL).comp
    (tendsto_id.atTop_div_const Real.two_pi_pos)
  have hscaled := hfour.const_mul ((y : ℂ) ^ (-(σ : ℂ)))
  have hval : (y : ℂ) ^ (-(σ : ℂ)) * (((y ^ σ : ℝ) • lplus + (y ^ σ : ℝ) • lminus) / 2) =
      (lminus + lplus) / 2 := by
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_cpow hy.le, ← mul_add,
      mul_div_assoc', ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'),
      neg_add_cancel, Complex.cpow_zero, one_mul, add_comm]
  rw [hval] at hscaled
  exact hscaled.congr fun T ↦ (truncatedMellinInv_eq_fourierInv ϕ σ hy T).symm

/-- **Lemma 8 (Mellin inversion at a jump discontinuity)**: for `ϕ : ℝ → ℝ` with convergent Mellin
transform at `σ`, finite one-sided limits `lminus, lplus` at `y > 0` with
`ϕ y = lminus ∨ ϕ y = lplus`, and one-sided Dini regularity on `(0, δ)`, the truncated symmetric
Mellin inversion integral converges to `(jumpMidpoint ϕ y : ℂ)` as `T → +∞`. -/
theorem tendsto_truncatedMellinInv_mellin_jumpMidpoint {ϕ : ℝ → ℝ} {σ y δ lminus lplus : ℝ}
    (hy : 0 < y) (hδ0 : 0 < δ)
    (hconv : MellinConvergent (fun x ↦ (ϕ x : ℂ)) σ)
    (htlm : Tendsto ϕ (𝓝[<] y) (𝓝 lminus)) (htlp : Tendsto ϕ (𝓝[>] y) (𝓝 lplus))
    (hval : ϕ y = lminus ∨ ϕ y = lplus)
    (hlm : IntegrableOn (fun h : ℝ ↦ h⁻¹ * (ϕ (y - h) - lminus)) (Set.Ioc 0 δ))
    (hlp : IntegrableOn (fun h : ℝ ↦ h⁻¹ * (ϕ (y + h) - lplus)) (Set.Ioc 0 δ)) :
    Tendsto
      (fun T : ℝ ↦
        (2 * π : ℂ)⁻¹ *
          ∫ τ in (-T)..T,
            mellin (fun x ↦ (ϕ x : ℂ)) ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I)))
      atTop (𝓝 (jumpMidpoint ϕ y : ℂ)) := by
  rw [jumpMidpoint_eq_avg htlm htlp hval]
  push_cast
  refine tendsto_truncatedMellinInv_mellin_dini hy hδ0 hconv ?_ ?_
  · exact (Complex.ofRealCLM.integrable_comp hlm).congr (.of_forall fun h ↦ by
      simp [Complex.ofRealCLM_apply])
  · exact (Complex.ofRealCLM.integrable_comp hlp).congr (.of_forall fun h ↦ by
      simp [Complex.ofRealCLM_apply])

/-- **Lemma 8 (Step-discontinuity corollary)**: if `ϕ : ℝ → ℂ` has convergent Mellin transform at
`σ` and is constant on `(y - δ, y)` with value `lminus` and on `(y, y + δ)` with value `lplus`,
then the truncated symmetric Mellin inversion integral converges to `(lminus + lplus) / 2`. -/
theorem tendsto_truncatedMellinInv_mellin_of_eventually_const {ϕ : ℝ → ℂ} {σ y δ : ℝ}
    {lminus lplus : ℂ} (hy : 0 < y) (hδ0 : 0 < δ)
    (hconv : MellinConvergent ϕ σ)
    (hlm : ∀ h ∈ Set.Ioc 0 δ, ϕ (y - h) = lminus)
    (hlp : ∀ h ∈ Set.Ioc 0 δ, ϕ (y + h) = lplus) :
    Tendsto
      (fun T : ℝ ↦
        (2 * π : ℂ)⁻¹ *
          ∫ τ in (-T)..T, mellin ϕ ((σ : ℂ) + τ * I) * (y : ℂ) ^ (-((σ : ℂ) + τ * I)))
      atTop (𝓝 ((lminus + lplus) / 2)) :=
  tendsto_truncatedMellinInv_mellin_dini hy hδ0 hconv
    (integrableOn_zero.congr_fun
      (fun h hh ↦ by rw [hlm h hh, sub_self, mul_zero]) measurableSet_Ioc)
    (integrableOn_zero.congr_fun
      (fun h hh ↦ by rw [hlp h hh, sub_self, mul_zero]) measurableSet_Ioc)

end MellinInversionAndJumps

end Papers.arxiv_1810_00382
