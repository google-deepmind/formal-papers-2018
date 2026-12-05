module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Yuan, Guozhong Xiu, Bao Shi,
   "Equivalence of the Initialized Riemann-Liouville Derivatives and the Initialized Caputo
   Derivatives", arXiv:1811.11537 (v1), https://arxiv.org/abs/1811.11537v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1811_11537.DiffusiveCalculus

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini Interchange Between the Laplace Transform and Diffusive Integrals

Establishes joint continuity of the frequency-distributed state $(\omega, t) \mapsto z(\omega, t)$,
product integrability on $(0, \infty) \times (0, \infty)$ under exponential bounds, and the
Fubini interchange of `LaplaceTransform.realLaplaceTransform` with the diffusive $\omega$-integral
used throughout Sections 3–5 of Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of the
Initialized Riemann-Liouville Derivatives and the Initialized Caputo Derivatives*
(`arXiv:1811.11537v1`).

## Main declarations

- `Papers.arxiv_1811_11537.integrableOn_exp_neg_mul_diffusiveIntegral`
- `Papers.arxiv_1811_11537.realLaplaceTransform_diffusiveIntegral`

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- §3.1 Eq. (7) (line 126), §3.2 Eq. (13) (line 170), §4.1 Eq. (21) (line 226),
  §4.2 Eq. (29) (line 286), §5.1 Eq. (33) (line 320), §5.2 Eq. (42) (line 414):
  `integrableOn_exp_neg_mul_diffusiveIntegral`, `realLaplaceTransform_diffusiveIntegral`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

private lemma continuous_initDiffusiveState_uncurry {a : ℝ} (ha : 0 ≤ a)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ ↦ initDiffusiveState a f_in f p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ initDiffusiveState0 a f_in p.1) := by
    have h0 := continuous_initDiffusiveState_omega (t := 0) ha hf_in hf
    have h0' : Continuous (fun ω : ℝ ↦ initDiffusiveState0 a f_in ω) := by
      simpa only [initDiffusiveState_zero] using h0
    exact h0'.comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ ↦ uninitDiffusiveState f p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro ⟨ω₀, t₀⟩
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-(|t₀| + 1)) (|t₀| + 1)) hf.continuousOn
    have hprod_eq : (fun p : ℝ × ℝ ↦ uninitDiffusiveState f p.1 p.2) =
        fun p ↦ Real.exp (-p.1 * p.2) * ∫ τ in (0 : ℝ)..p.2, Real.exp (p.1 * τ) * f τ :=
      funext fun p ↦ uninitDiffusiveState_eq_exp_mul f p.1 p.2
    rw [hprod_eq]
    refine (Continuous.continuousAt (by fun_prop)).mul ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let R : ℝ := |t₀| + 1
    let B : ℝ := Real.exp ((|ω₀| + 1) * R) * max Mf 0
    have hB_nn : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have hcont_ω : ContinuousAt (fun ω : ℝ ↦ ∫ τ in (0 : ℝ)..t₀, Real.exp (ω * τ) * f τ) ω₀ := by
      have h0 := continuous_initDiffusiveState_omega (a := 0) (t := t₀) (f_in := fun _ ↦ 0)
        le_rfl (by simp) hf
      have hrel : (fun ω : ℝ ↦ ∫ τ in (0 : ℝ)..t₀, Real.exp (ω * τ) * f τ) =
          fun ω ↦ Real.exp (ω * t₀) * initDiffusiveState 0 (fun _ ↦ 0) f ω t₀ := by
        ext ω
        rw [initDiffusiveState_def, initDiffusiveState0_zero_right, mul_zero, zero_add,
          uninitDiffusiveState_eq_exp_mul, ← mul_assoc, ← Real.exp_add,
          show ω * t₀ + -ω * t₀ = 0 by ring, Real.exp_zero, one_mul]
      rw [hrel]
      exact (Continuous.continuousAt (by fun_prop)).mul h0.continuousAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_ω (ε / 2) (half_pos hε)
    refine ⟨min (min δ₁ 1) (ε / (2 * (B + 1))), by positivity, fun ⟨ω, t⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq] at hdist
    have hdist_ω : dist ω ω₀ < min (min δ₁ 1) (ε / (2 * (B + 1))) :=
      lt_of_le_of_lt (le_max_left _ _) hdist
    have hdist_t : dist t t₀ < min (min δ₁ 1) (ε / (2 * (B + 1))) :=
      lt_of_le_of_lt (le_max_right _ _) hdist
    have hω1 : |ω| ≤ |ω₀| + 1 := by
      have hlt : |ω - ω₀| < 1 := by
        rw [Real.dist_eq] at hdist_ω
        exact lt_of_lt_of_le hdist_ω ((min_le_left _ _).trans (min_le_right _ _))
      have htri := abs_add_le (ω - ω₀) ω₀
      rw [sub_add_cancel] at htri
      linarith
    have htR : |t| ≤ R := by
      have hlt : |t - t₀| < 1 := by
        rw [Real.dist_eq] at hdist_t
        exact lt_of_lt_of_le hdist_t ((min_le_left _ _).trans (min_le_right _ _))
      have htri := abs_add_le (t - t₀) t₀
      rw [sub_add_cancel] at htri
      dsimp [R]; linarith
    have hint_ω : Continuous (fun τ : ℝ ↦ Real.exp (ω * τ) * f τ) := by fun_prop
    have hsplit : (∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * f τ) -
          (∫ τ in (0 : ℝ)..t₀, Real.exp (ω₀ * τ) * f τ) =
        (∫ τ in t₀..t, Real.exp (ω * τ) * f τ) +
          ((∫ τ in (0 : ℝ)..t₀, Real.exp (ω * τ) * f τ) -
            (∫ τ in (0 : ℝ)..t₀, Real.exp (ω₀ * τ) * f τ)) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_ω.intervalIntegrable (μ := volume) 0 t₀)
        (hint_ω.intervalIntegrable (μ := volume) t₀ t)
      linarith
    rw [Real.dist_eq, hsplit]
    have htail : |∫ τ in t₀..t, Real.exp (ω * τ) * f τ| ≤ B * |t - t₀| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      have hτ_mem : τ ∈ Icc (-R) R := by
        have hu := uIoc_subset_uIcc hτ
        have ht0R : |t₀| ≤ R := by dsimp [R]; linarith
        rcases le_total t₀ t with hle | hle
        · rw [uIcc_of_le hle] at hu
          exact ⟨by linarith [(abs_le.mp ht0R).1, hu.1],
            by linarith [(abs_le.mp htR).2, hu.2]⟩
        · rw [uIcc_of_ge hle] at hu
          exact ⟨by linarith [(abs_le.mp htR).1, hu.1],
            by linarith [(abs_le.mp ht0R).2, hu.2]⟩
      have hτ_abs : |τ| ≤ R := abs_le.mpr hτ_mem
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) ((hMf τ hτ_mem).trans (le_max_left _ _))
        (abs_nonneg _) (Real.exp_pos _).le
      calc ω * τ ≤ |ω * τ| := le_abs_self _
        _ = |ω| * |τ| := abs_mul _ _
        _ ≤ (|ω₀| + 1) * R := mul_le_mul hω1 hτ_abs (abs_nonneg _) (by positivity)
    have htail_lt : |∫ τ in t₀..t, Real.exp (ω * τ) * f τ| < ε / 2 := by
      have hdt : |t - t₀| < ε / (2 * (B + 1)) := by
        rw [Real.dist_eq] at hdist_t
        exact lt_of_lt_of_le hdist_t (min_le_right _ _)
      calc |∫ τ in t₀..t, Real.exp (ω * τ) * f τ|
          ≤ B * |t - t₀| := htail
        _ ≤ (B + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
        _ < (B + 1) * (ε / (2 * (B + 1))) := mul_lt_mul_of_pos_left hdt (by positivity)
        _ = ε / 2 := by field_simp [show B + 1 ≠ 0 by positivity]
    have hhead_lt : |(∫ τ in (0 : ℝ)..t₀, Real.exp (ω * τ) * f τ) -
        (∫ τ in (0 : ℝ)..t₀, Real.exp (ω₀ * τ) * f τ)| < ε / 2 := by
      have hdω : dist ω ω₀ < δ₁ :=
        lt_of_lt_of_le hdist_ω ((min_le_left _ _).trans (min_le_left _ _))
      simpa [Real.dist_eq] using hδ₁ hdω
    linarith [abs_add_le (∫ τ in t₀..t, Real.exp (ω * τ) * f τ)
      ((∫ τ in (0 : ℝ)..t₀, Real.exp (ω * τ) * f τ) -
        (∫ τ in (0 : ℝ)..t₀, Real.exp (ω₀ * τ) * f τ))]
  have hfun : (fun p : ℝ × ℝ ↦ initDiffusiveState a f_in f p.1 p.2) =
      fun p ↦ Real.exp (-p.1 * p.2) * initDiffusiveState0 a f_in p.1 +
        uninitDiffusiveState f p.1 p.2 := funext fun p ↦ initDiffusiveState_def a f_in f p.1 p.2
  rw [hfun]
  exact (Continuous.mul (by fun_prop) h1).add h2

private lemma integrableOn_prod_laplace_diffusive {β a C c s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : Continuous f)
    (hbound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t)) :
    Integrable (Function.uncurry fun ω t : ℝ ↦
      Real.exp (-s * t) * (diffusiveKernel β ω * initDiffusiveState a f_in f ω t))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hC : 0 ≤ C := by
    have h0 := hbound 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_in
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  let c₁ : ℝ := (s + max c 0) / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [le_max_right c 0]
  have hcc₁ : c ≤ c₁ := by dsimp [c₁]; linarith [le_max_left c 0]
  have hc₁s : c₁ < s := by dsimp [c₁]; linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  have hcont_z := continuous_initDiffusiveState_uncurry ha hf_in hf
  have hmeas : AEStronglyMeasurable (Function.uncurry fun ω t : ℝ ↦
      Real.exp (-s * t) * (diffusiveKernel β ω * initDiffusiveState a f_in f ω t))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-s * p.2))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ diffusiveKernel β p.1)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
      ((continuousOn_diffusiveKernel β).aestronglyMeasurable measurableSet_Ioi).comp_fst
    exact h1.mul (h2.mul hcont_z.aestronglyMeasurable)
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    have hi := integrableOn_exp_neg_mul_initDiffusiveState (a := a) (f_in := f_in) hs hω hf hbound
    exact IntegrableOn.congr_fun (hi.const_mul (diffusiveKernel β ω))
      (fun t _ ↦ by dsimp [Function.uncurry]; ring) measurableSet_Ioi
  · have hdom : IntegrableOn (fun ω : ℝ ↦
        (M₀ * a) * (diffusiveKernel β ω / (s + ω)) +
          (C / (s - c₁)) * (diffusiveKernel β ω / (c₁ + ω))) (Ioi 0) :=
      ((integrableOn_diffusiveKernel_div_add hβ0 hβ1 hs_pos).const_mul (M₀ * a)).add
        ((integrableOn_diffusiveKernel_div_add hβ0 hβ1 hc₁_pos).const_mul (C / (s - c₁)))
    refine hdom.mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
    have hμ_nn : 0 ≤ diffusiveKernel β ω := diffusiveKernel_nonneg hβ0 hβ1 hω
    have hi0 : |initDiffusiveState0 a f_in ω| ≤ M₀ * a :=
      (abs_initDiffusiveState0_le ha hM₀ hω hf_in
        fun τ hτ ↦ (hM τ hτ).trans (le_max_left _ _)).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hM₀)
    have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s + ω) * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s - c₁) * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hval1 : ∫ t in Ioi (0 : ℝ), Real.exp (-(s + ω) * t) = (s + ω)⁻¹ := by
      rw [integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [show s + ω ≠ 0 by linarith]
    have hval2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(s - c₁) * t) = (s - c₁)⁻¹ := by
      rw [integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]
      field_simp [show s - c₁ ≠ 0 by linarith]
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ‖Real.exp (-s * t) * (diffusiveKernel β ω * initDiffusiveState a f_in f ω t)‖ ≤
          diffusiveKernel β ω * (M₀ * a) * Real.exp (-(s + ω) * t) +
            diffusiveKernel β ω * (C / (c₁ + ω)) * Real.exp (-(s - c₁) * t) := by
      intro t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hμ_nn,
        initDiffusiveState_def]
      have hz1 : |Real.exp (-ω * t) * initDiffusiveState0 a f_in ω| ≤
          Real.exp (-ω * t) * (M₀ * a) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left hi0 (Real.exp_pos _).le
      have hz2 : |uninitDiffusiveState f ω t| ≤ C * Real.exp (c₁ * t) / (c₁ + ω) :=
        abs_uninitDiffusiveState_le_exp_div hC hcc₁ hc₁_pos hω ht.le hf.continuousOn hbound
      have he1 : Real.exp (-s * t) * Real.exp (-ω * t) = Real.exp (-(s + ω) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-s * t) * Real.exp (c₁ * t) = Real.exp (-(s - c₁) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hbound_sum := (abs_add_le _ _).trans (add_le_add hz1 hz2)
      calc Real.exp (-s * t) * (diffusiveKernel β ω *
              |Real.exp (-ω * t) * initDiffusiveState0 a f_in ω + uninitDiffusiveState f ω t|)
          ≤ Real.exp (-s * t) * (diffusiveKernel β ω *
              (Real.exp (-ω * t) * (M₀ * a) + C * Real.exp (c₁ * t) / (c₁ + ω))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbound_sum hμ_nn) (Real.exp_pos _).le
        _ = diffusiveKernel β ω * (M₀ * a) * (Real.exp (-s * t) * Real.exp (-ω * t)) +
              diffusiveKernel β ω * (C / (c₁ + ω)) * (Real.exp (-s * t) * Real.exp (c₁ * t)) :=
            by ring
        _ = diffusiveKernel β ω * (M₀ * a) * Real.exp (-(s + ω) * t) +
              diffusiveKernel β ω * (C / (c₁ + ω)) * Real.exp (-(s - c₁) * t) := by
            rw [he1, he2]
    have hint_lhs : IntegrableOn (fun t : ℝ ↦
        ‖Real.exp (-s * t) * (diffusiveKernel β ω * initDiffusiveState a f_in f ω t)‖) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_initDiffusiveState (a := a) (f_in := f_in) hs hω hf
          hbound).const_mul (diffusiveKernel β ω)).norm
        (fun t _ ↦ by simp [mul_left_comm]) measurableSet_Ioi
    have hint_rhs : IntegrableOn (fun t : ℝ ↦
        diffusiveKernel β ω * (M₀ * a) * Real.exp (-(s + ω) * t) +
          diffusiveKernel β ω * (C / (c₁ + ω)) * Real.exp (-(s - c₁) * t)) (Ioi 0) :=
      (hint1.const_mul (diffusiveKernel β ω * (M₀ * a))).add
        (hint2.const_mul (diffusiveKernel β ω * (C / (c₁ + ω))))
    have hle := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, hval1, hval2] at hle
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine hle.trans_eq ?_
    ring

/-- Exponential Laplace integrability on $(0, \infty)$ of the diffusive integral
$t \mapsto \int_0^\infty \mu_\beta(\omega) z(\omega, t)\,\mathrm{d}\omega$ for
$s > \max(c, 0)$. -/
theorem integrableOn_exp_neg_mul_diffusiveIntegral {β a C c s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : Continuous f)
    (hbound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω * initDiffusiveState a f_in f ω t) (Ioi 0) := by
  have h1 := (integrableOn_prod_laplace_diffusive hβ0 hβ1 ha hs hf_in hf hbound).integral_prod_right
  refine IntegrableOn.congr_fun h1 (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp [Function.uncurry]
  rw [integral_const_mul]

/-- Fubini interchange of `realLaplaceTransform` with the diffusive $\omega$-integral
for $s > \max(c, 0)$:
$\mathcal{L}\left\{\int_0^\infty \mu_\beta(\omega) z(\omega, \cdot)\,\mathrm{d}\omega\right\}(s) =
\int_0^\infty \mu_\beta(\omega) \mathcal{L}\{z(\omega, \cdot)\}(s)\,\mathrm{d}\omega$. -/
theorem realLaplaceTransform_diffusiveIntegral {β a C c s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : Continuous f)
    (hbound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform
      (fun t : ℝ ↦ ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω * initDiffusiveState a f_in f ω t) s =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel β ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s := by
  have hprod := integrableOn_prod_laplace_diffusive hβ0 hβ1 ha hs hf_in hf hbound
  have hswap := integral_integral_swap hprod
  rw [realLaplaceTransform_def]
  have hlhs : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω * initDiffusiveState a f_in f ω t =
      ∫ t in Ioi (0 : ℝ), ∫ ω in Ioi (0 : ℝ),
        Real.exp (-s * t) * (diffusiveKernel β ω * initDiffusiveState a f_in f ω t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (integral_const_mul _ _).symm
  have hrhs : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel β ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s =
      ∫ ω in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * (diffusiveKernel β ω * initDiffusiveState a f_in f ω t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
    rw [realLaplaceTransform_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [hlhs, hrhs, ← hswap]

end Papers.arxiv_1811_11537
