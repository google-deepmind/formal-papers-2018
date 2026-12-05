module

public import Papers.arxiv_1809_05251.GrowthDistortion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Covering Theorem, Lower Growth Estimate, and Normal Family for `arXiv:1809.05251v1`

Formalizes Section 2.4 (`Covering Results`, lines 389--455) of B. K. Chinhara, P. Gochhayat,
and S. Maharana, *"A subclass of harmonic univalent mappings with a restricted analytic part"*,
`arXiv:1809.05251v1`:

1. **Lower growth integrand and covering radius (`harmonicLowerIntegrand`,
   `harmonicCoveringRadius`)**: defines the repaired lower-growth integrand
   $\frac{((2-\alpha)2^{\delta-1} - (1-\alpha)\xi)(1-\beta)(1-\xi)}
   {(2-\alpha)2^{\delta-1}(1+\beta\xi)}$ and covering radius
   $k(\delta, \alpha, \beta) = \int_0^1 \text{integrand}(\xi)\,d\xi$, proving continuity on
   $[0, r]$ (`0 ≤ β`, `0 ≤ r`) and positivity on $[0, 1)$ (`0 ≤ δ`, `0 ≤ α < 1`, `0 ≤ β < 1`).
2. **Subdisc ODE ray-lifting covering
   (`IsHarmonicRestrictedAnalytic.ball_integral_subset_image_ball`) and repaired covering theorem
   (Theorem 2.6, `IsHarmonicRestrictedAnalytic.ball_coveringRadius_subset_image`)**: for
   **all** `δ ≥ 0` (without requiring global injectivity on `ball 0 1`), lifts radial rays
   `t ↦ t • w` via the cut-off inverse-differential ODE `ODE.globalSolution` to prove
   $B(0, k(\delta, \alpha, \beta)) \subseteq f(\mathbb{D})$.
3. **Repaired lower growth estimate (Eq. (2.18),
   `IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_injOn`,
   `IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_one_le`)**:
   deduces the repaired lower bound on `‖f z‖` whenever `Set.InjOn f (ball 0 1)` (automatic for
   `δ ≥ 1`).
4. **Normal family property (Corollary 2.2,
   `IsHarmonicRestrictedAnalytic.isLocallyBoundedOn`,
   `IsHarmonicRestrictedAnalytic.isCompact_closure_range`,
   `IsHarmonicRestrictedAnalytic.exists_subseq_tendstoLocallyUniformlyOn`)**: proves Montel
   compactness and locally uniform subsequence extraction for
   $\mathcal{S}_H^\delta[\alpha, \beta]$.

## Main declarations

* `Papers.arxiv_1809_05251.harmonicLowerIntegrand`,
  `Papers.arxiv_1809_05251.harmonicCoveringRadius`,
  `Papers.arxiv_1809_05251.harmonicCoveringRadius_pos`
* `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.ball_integral_subset_image_ball`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.ball_coveringRadius_subset_image`
* `IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_injOn`,
  `IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_one_le`
* `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.isLocallyBoundedOn`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.isCompact_closure_range`,
  `Papers.arxiv_1809_05251.IsHarmonicRestrictedAnalytic.exists_subseq_tendstoLocallyUniformlyOn`

## Source correspondence

* Theorem 2.6 (lines 451--454):
  `harmonicLowerIntegrand`, `harmonicCoveringRadius`, `harmonicCoveringRadius_pos`,
  `IsHarmonicRestrictedAnalytic.ball_coveringRadius_subset_image`.
* Theorem 2.5, Eq. (2.18) (lines 392--424):
  `IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_injOn`,
  `IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_one_le`.
* Corollary 2.2 (lines 437--448):
  `IsHarmonicRestrictedAnalytic.isLocallyBoundedOn`,
  `IsHarmonicRestrictedAnalytic.isCompact_closure_range`,
  `IsHarmonicRestrictedAnalytic.exists_subseq_tendstoLocallyUniformlyOn`.

## Formalization Notes

* In Theorem 2.5 (Eq. (2.18), lines 395, 416, 420, 422) and Theorem 2.6
  (line 453), the source prints `(2 - α) 2^{δ - 1} + (1 - α) ξ` instead of
  `(2 - α) 2^{δ - 1} - (1 - α) ξ` when substituting the lower distortion bound of
  `h'(η)` (Eq. (2.6)); moreover line 407 uses `f^{-1}` without verifying global
  univalence for `0 ≤ δ < 1`. Here Theorem 2.6 is proved with the repaired `-` sign for
  all `δ ≥ 0` via ODE ray-lifting, and repaired Eq. (2.18) is proved under
  `Set.InjOn f (ball 0 1)` (in particular for all `δ ≥ 1`).
-/

public section

namespace Papers.arxiv_1809_05251

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate NNReal RealInnerProductSpace Topology

/-! ### 1. Repaired lower-growth integrand and covering radius -/

section LowerIntegrandAndRadius

/-- Repaired radial lower-growth integrand
$\frac{((2-\alpha)2^{\delta-1} - (1-\alpha)\xi)(1-\beta)(1-\xi)}
{(2-\alpha)2^{\delta-1}(1+\beta\xi)}$ for $\mathcal{S}_H^\delta[\alpha, \beta]$. -/
noncomputable def harmonicLowerIntegrand (δ α β ξ : ℝ) : ℝ :=
  (((2 - α) * (2 : ℝ) ^ (δ - 1) - (1 - α) * ξ) * (1 - β) * (1 - ξ)) /
    ((2 - α) * (2 : ℝ) ^ (δ - 1) * (1 + β * ξ))

/-- Unfolding lemma for `harmonicLowerIntegrand`. -/
lemma harmonicLowerIntegrand_def (δ α β : ℝ) :
    harmonicLowerIntegrand δ α β = fun ξ ↦
      (((2 - α) * (2 : ℝ) ^ (δ - 1) - (1 - α) * ξ) * (1 - β) * (1 - ξ)) /
        ((2 - α) * (2 : ℝ) ^ (δ - 1) * (1 + β * ξ)) := (rfl)

/-- Pointwise evaluation of `harmonicLowerIntegrand`. -/
@[simp, grind =]
lemma harmonicLowerIntegrand_apply (δ α β ξ : ℝ) :
    harmonicLowerIntegrand δ α β ξ =
      (((2 - α) * (2 : ℝ) ^ (δ - 1) - (1 - α) * ξ) * (1 - β) * (1 - ξ)) /
        ((2 - α) * (2 : ℝ) ^ (δ - 1) * (1 + β * ξ)) := (rfl)

/-- Repaired covering radius $k(\delta, \alpha, \beta) = \int_0^1 \text{integrand}(\xi)\,d\xi$
for $\mathcal{S}_H^\delta[\alpha, \beta]$. -/
noncomputable def harmonicCoveringRadius (δ α β : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, harmonicLowerIntegrand δ α β ξ

/-- Unfolding lemma for `harmonicCoveringRadius`. -/
lemma harmonicCoveringRadius_def :
    harmonicCoveringRadius = fun δ α β ↦
      ∫ ξ in (0 : ℝ)..1, harmonicLowerIntegrand δ α β ξ := (rfl)

/-- Pointwise evaluation of `harmonicCoveringRadius`. -/
@[simp, grind =]
lemma harmonicCoveringRadius_apply (δ α β : ℝ) :
    harmonicCoveringRadius δ α β =
      ∫ ξ in (0 : ℝ)..1, harmonicLowerIntegrand δ α β ξ := (rfl)

/-- Factored distortion-times-dilatation form of `harmonicLowerIntegrand`. -/
lemma harmonicLowerIntegrand_eq_mul {δ α β ξ : ℝ} (hα : α < 2) (hβ0 : 0 ≤ β) (hξ0 : 0 ≤ ξ) :
    harmonicLowerIntegrand δ α β ξ =
      (1 - (1 - α) * ξ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) * (1 - (β + ξ) / (1 + β * ξ)) := by
  have h2α : (2 - α) ≠ 0 := (sub_pos.mpr hα).ne'
  have hpow : (2 : ℝ) ^ (δ - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hden : 1 + β * ξ ≠ 0 := by nlinarith
  rw [harmonicLowerIntegrand_apply]
  field_simp [h2α, hpow, hden]
  ring

/-- Continuity of `harmonicLowerIntegrand δ α β` on `[0, r]` when `0 ≤ β` and `0 ≤ r`. -/
lemma continuousOn_harmonicLowerIntegrand {δ α β r : ℝ} (hβ : 0 ≤ β) (_hr : 0 ≤ r) :
    ContinuousOn (harmonicLowerIntegrand δ α β) (Icc 0 r) := by
  have heq : harmonicLowerIntegrand δ α β = fun ξ ↦
      (((2 - α) * (2 : ℝ) ^ (δ - 1) - (1 - α) * ξ) * (1 - β) * (1 - ξ)) /
        (1 + β * ξ) / ((2 - α) * (2 : ℝ) ^ (δ - 1)) := by
    ext ξ
    rw [harmonicLowerIntegrand_apply, div_div, mul_comm (1 + β * ξ)]
  rw [heq]
  refine ContinuousOn.div_const (ContinuousOn.div ?_ ?_ ?_) _
  · exact (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      continuousOn_const).mul (continuousOn_const.sub continuousOn_id))
  · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  · intro ξ hξ
    linarith [mul_nonneg hβ hξ.1]

/-- Strict positivity of `harmonicLowerIntegrand δ α β ξ` on `[0, 1)` when `0 ≤ δ`, `0 ≤ α < 1`,
and `0 ≤ β < 1`. -/
lemma harmonicLowerIntegrand_pos {δ α β ξ : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    0 < harmonicLowerIntegrand δ α β ξ := by
  rw [harmonicLowerIntegrand_eq_mul (by linarith) hβ0 hξ0]
  have h1 := one_sub_kumarDistort_pos hδ hα0 hα1 hξ1
  have h2 : 0 < 1 - (β + ξ) / (1 + β * ξ) := by
    have hden : 0 < 1 + β * ξ := by nlinarith
    have hnum : 0 < (1 - β) * (1 - ξ) := mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hξ1)
    have heq : 1 - (β + ξ) / (1 + β * ξ) = (1 - β) * (1 - ξ) / (1 + β * ξ) := by
      field_simp [hden.ne']
      ring
    rw [heq]
    exact div_pos hnum hden
  exact mul_pos h1 h2

/-- Nonnegativity of `harmonicLowerIntegrand δ α β ξ` on `[0, 1]` when `0 ≤ δ`, `0 ≤ α < 1`,
and `0 ≤ β < 1`. -/
lemma harmonicLowerIntegrand_nonneg {δ α β ξ : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    0 ≤ harmonicLowerIntegrand δ α β ξ := by
  rcases eq_or_lt_of_le hξ1 with rfl | hlt
  · simp [harmonicLowerIntegrand_apply]
  · exact (harmonicLowerIntegrand_pos hδ hα0 hα1 hβ0 hβ1 hξ0 hlt).le

/-- Strict positivity of the subdisc covering radius `∫ ξ in 0..r, harmonicLowerIntegrand δ α β ξ`
for `0 < r ≤ 1` when `0 ≤ δ`, `0 ≤ α < 1`, and `0 ≤ β < 1`. -/
lemma integral_harmonicLowerIntegrand_pos {δ α β r : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < ∫ ξ in (0 : ℝ)..r, harmonicLowerIntegrand δ α β ξ :=
  intervalIntegral.integral_pos hr0 (continuousOn_harmonicLowerIntegrand hβ0 hr0.le)
    (fun _ hξ ↦ harmonicLowerIntegrand_nonneg hδ hα0 hα1 hβ0 hβ1 hξ.1.le (hξ.2.trans hr1))
    ⟨0, left_mem_Icc.mpr hr0.le,
      harmonicLowerIntegrand_pos hδ hα0 hα1 hβ0 hβ1 le_rfl one_pos⟩

/-- Strict positivity of `harmonicCoveringRadius δ α β` when `0 ≤ δ`, `0 ≤ α < 1`,
and `0 ≤ β < 1`. -/
theorem harmonicCoveringRadius_pos {δ α β : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    0 < harmonicCoveringRadius δ α β :=
  integral_harmonicLowerIntegrand_pos hδ hα0 hα1 hβ0 hβ1 one_pos le_rfl

end LowerIntegrandAndRadius

/-! ### 2. Lower directional stretch and ODE ray-lifting covering lemma -/

section SubdiscCoveringODE

private lemma harmonicLowerIntegrand_le_minDirectionalStretch {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicLowerIntegrand δ α β ‖z‖ ≤ minDirectionalStretch f z := by
  obtain ⟨_, _, _, _, _, _, _, _, hdecomp, _⟩ := hf.canonical_parts
  obtain ⟨_, _, _, hg_eq⟩ := hf.2.2.2.2.1.secondDilatation_spec
  obtain ⟨hh_an, hg_an, _, _⟩ := harmonicAnalyticPart_spec hf.2.2.2.2.1.1
  have hev : f =ᶠ[𝓝 z] fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoanalyticPart f w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdecomp
  have hmin : minDirectionalStretch f z =
      ‖deriv (harmonicAnalyticPart f) z‖ * (1 - ‖secondDilatation f z‖) := by
    rw [minDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj (hh_an z hz).differentiableAt (hg_an z hz).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh_an z hz).differentiableAt
        (hg_an z hz).differentiableAt,
      norm_conj, hg_eq z hz, norm_mul]
    have hlt := hf.2.2.2.2.1.secondDilatation_spec.2.2.1 z hz
    have hsub : ‖deriv (harmonicAnalyticPart f) z‖ -
        ‖secondDilatation f z‖ * ‖deriv (harmonicAnalyticPart f) z‖ =
        ‖deriv (harmonicAnalyticPart f) z‖ * (1 - ‖secondDilatation f z‖) := by ring
    rw [hsub, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hlt.le))]
  have h1 := (hf.norm_deriv_analyticPart_bounds hδ hz).1
  have h2 : 1 - (β + ‖z‖) / (1 + β * ‖z‖) ≤ 1 - ‖secondDilatation f z‖ :=
    sub_le_sub_left (hf.norm_secondDilatation_le hz) 1
  have h2_nn : 0 ≤ 1 - (β + ‖z‖) / (1 + β * ‖z‖) := by
    have hβ0 : 0 ≤ β := hf.2.2.1
    have hβ1 : β < 1 := hf.2.2.2.1
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden : 0 < 1 + β * ‖z‖ := by positivity
    have heq : 1 - (β + ‖z‖) / (1 + β * ‖z‖) =
        (1 - β) * (1 - ‖z‖) / (1 + β * ‖z‖) := by
      field_simp [hden.ne']
      ring
    rw [heq]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hβ1.le) (sub_nonneg.mpr hz1.le)) hden.le
  rw [hmin, harmonicLowerIntegrand_eq_mul (by linarith [hf.2.1]) hf.2.2.1 (norm_nonneg z)]
  exact mul_le_mul h1 h2 h2_nn (norm_nonneg _)

private noncomputable def invVecField (h g : ℂ → ℂ) (w z : ℂ) : ℂ :=
  (conj (deriv h z) * w - conj (deriv g z) * conj w) /
    (deriv h z * conj (deriv h z) - deriv g z * conj (deriv g z))

private lemma invVecField_denom_ne_zero {a b : ℂ} (hba : ‖b‖ < ‖a‖) :
    a * conj a - b * conj b ≠ 0 := by
  rw [Complex.mul_conj', Complex.mul_conj']
  have hlt : ‖b‖ ^ 2 < ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hpos : (0 : ℝ) < ‖a‖ ^ 2 - ‖b‖ ^ 2 := sub_pos.mpr hlt
  exact_mod_cast hpos.ne'

private lemma fderiv_apply_invVecField {f h g : ℂ → ℂ} {w z : ℂ}
    (hf_eq : f =ᶠ[𝓝 z] fun ζ ↦ h ζ + conj (g ζ))
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z)
    (hlt : ‖deriv g z‖ < ‖deriv h z‖) :
    fderiv ℝ f z (invVecField h g w z) = w := by
  have hden : deriv h z * conj (deriv h z) - deriv g z * conj (deriv g z) ≠ 0 :=
    invVecField_denom_ne_zero hlt
  have hden' : deriv h z * conj (deriv h z) - conj (deriv g z) * deriv g z ≠ 0 := by
    rwa [mul_comm (conj (deriv g z))]
  have hconj_den : conj (deriv h z * conj (deriv h z) - deriv g z * conj (deriv g z)) =
      deriv h z * conj (deriv h z) - deriv g z * conj (deriv g z) := by
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_sub, Complex.conj_ofReal]
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
    hf_eq.planarWirtingerDeriv, hf_eq.planarWirtingerDerivBar,
    planarWirtingerDeriv_add_conj hh hg, planarWirtingerDerivBar_add_conj hh hg]
  dsimp only [invVecField]
  rw [map_div₀, map_sub, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj,
    Complex.conj_conj, hconj_den]
  field_simp [hden, hden']
  ring

private lemma contDiffOn_invVecField {h g : ℂ → ℂ} (w : ℂ)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) :
    ContDiffOn ℝ 1 (invVecField h g w) (ball (0 : ℂ) 1) := by
  have hdh : ContDiffOn ℝ 1 (deriv h) (ball 0 1) :=
    (hh.deriv.contDiffOn isOpen_ball.uniqueDiffOn (n := 1)).restrict_scalars ℝ
  have hdg : ContDiffOn ℝ 1 (deriv g) (ball 0 1) :=
    (hg.deriv.contDiffOn isOpen_ball.uniqueDiffOn (n := 1)).restrict_scalars ℝ
  have hconj : ContDiff ℝ 1 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hnum : ContDiffOn ℝ 1
      (fun z ↦ conj (deriv h z) * w - conj (deriv g z) * conj w) (ball 0 1) :=
    ((hconj.comp_contDiffOn hdh).mul contDiffOn_const).sub
      ((hconj.comp_contDiffOn hdg).mul contDiffOn_const)
  have hden : ContDiffOn ℝ 1
      (fun z ↦ deriv h z * conj (deriv h z) - deriv g z * conj (deriv g z)) (ball 0 1) :=
    (hdh.mul (hconj.comp_contDiffOn hdh)).sub (hdg.mul (hconj.comp_contDiffOn hdg))
  unfold invVecField
  simp_rw [div_eq_mul_inv]
  exact hnum.mul (hden.inv fun z hz ↦ invVecField_denom_ne_zero (hlt z hz))

private lemma exists_lipschitzOnWith_bound_of_contDiffOn {V₀ : ℂ → ℂ}
    (hV₀ : ContDiffOn ℝ 1 V₀ (ball (0 : ℂ) 1)) {r' : ℝ} (hr'0 : 0 ≤ r') (hr'1 : r' < 1) :
    ∃ K₀ M₀ : ℝ≥0, LipschitzOnWith K₀ V₀ (closedBall (0 : ℂ) r') ∧
      ∀ z ∈ closedBall (0 : ℂ) r', ‖V₀ z‖ ≤ M₀ := by
  have hsub : closedBall (0 : ℂ) r' ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr'1
  have hcpt : IsCompact (closedBall (0 : ℂ) r') := isCompact_closedBall 0 r'
  have hne : (closedBall (0 : ℂ) r').Nonempty := nonempty_closedBall.mpr hr'0
  have hfcont : ContinuousOn (fun z ↦ ‖fderiv ℝ V₀ z‖) (closedBall 0 r') :=
    ((hV₀.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm).mono hsub
  obtain ⟨z₁, _, hz₁_max⟩ := hcpt.exists_isMaxOn hne hfcont
  have hVcont : ContinuousOn (fun z ↦ ‖V₀ z‖) (closedBall 0 r') :=
    (hV₀.continuousOn.norm).mono hsub
  obtain ⟨z₂, _, hz₂_max⟩ := hcpt.exists_isMaxOn hne hVcont
  refine ⟨Real.toNNReal ‖fderiv ℝ V₀ z₁‖, Real.toNNReal ‖V₀ z₂‖, ?_, fun z hz ↦ ?_⟩
  · refine (convex_closedBall (0 : ℂ) r').lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_
    · intro z hz
      exact (hV₀.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hsub hz))
    · intro z hz
      exact NNReal.coe_le_coe.mp (by
        simpa [Real.coe_toNNReal, norm_nonneg] using hz₁_max hz)
  · exact (hz₂_max hz).trans (Real.le_coe_toNNReal _)

private noncomputable def radialCutoff (r r' : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 ((r' - ‖z‖) / (r' - r)))

private lemma radialCutoff_nonneg (r r' : ℝ) (z : ℂ) : 0 ≤ radialCutoff r r' z :=
  le_max_left _ _

private lemma radialCutoff_le_one (r r' : ℝ) (z : ℂ) : radialCutoff r r' z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_eq_one {r r' : ℝ} (hrr' : r < r') {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) r) : radialCutoff r r' z = 1 := by
  have hle : 1 ≤ (r' - ‖z‖) / (r' - r) := by
    rw [one_le_div (sub_pos.mpr hrr')]
    linarith [mem_closedBall_zero_iff.mp hz]
  simp [radialCutoff, min_eq_left hle]

private lemma radialCutoff_eq_zero {r r' : ℝ} (hrr' : r < r') {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) r') : radialCutoff r r' z = 0 := by
  have hr'z : r' ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
  have hle : (r' - ‖z‖) / (r' - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr'z) (sub_pos.mpr hrr').le
  simp [radialCutoff, min_le_right 1 _ |>.trans hle]

private lemma abs_radialCutoff_sub_le {r r' : ℝ} (hrr' : r < r') (x y : ℂ) :
    |radialCutoff r r' x - radialCutoff r r' y| ≤ (r' - r)⁻¹ * ‖x - y‖ := by
  have h1 : ∀ a b : ℝ, |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
    intro a b
    have hm1 : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb, abs_sub_le_iff] <;>
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have hm2 : |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
      rcases le_total 0 (min 1 a) with ha | ha <;>
        rcases le_total 0 (min 1 b) with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb, abs_sub_le_iff] <;>
        constructor <;> linarith [le_abs_self (min 1 a - min 1 b), neg_le_abs (min 1 a - min 1 b)]
    exact hm2.trans hm1
  refine (h1 _ _).trans ?_
  have hdiff : (r' - ‖x‖) / (r' - r) - (r' - ‖y‖) / (r' - r) = (‖y‖ - ‖x‖) / (r' - r) := by
    ring
  rw [hdiff, abs_div, abs_of_pos (sub_pos.mpr hrr'), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x)
    (inv_nonneg.mpr (sub_pos.mpr hrr').le)

private lemma exists_lipschitzWith_cutoff_mul {V₀ : ℂ → ℂ} {r r' : ℝ} (hrr' : r < r')
    {K₀ M₀ : ℝ≥0} (hLip : LipschitzOnWith K₀ V₀ (closedBall (0 : ℂ) r'))
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r', ‖V₀ z‖ ≤ M₀) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z ↦ (radialCutoff r r' z : ℂ) * V₀ z) := by
  let Kχ : ℝ≥0 := ⟨(r' - r)⁻¹, inv_nonneg.mpr (sub_pos.mpr hrr').le⟩
  refine ⟨K₀ + Kχ * M₀, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hcut_le : ∀ u v : ℂ, |radialCutoff r r' u - radialCutoff r r' v| ≤
      (Kχ : ℝ) * ‖u - v‖ := fun u v ↦ abs_radialCutoff_sub_le hrr' u v
  have hcase : ∀ u ∈ closedBall (0 : ℂ) r', ∀ v ∉ closedBall (0 : ℂ) r',
      ‖(radialCutoff r r' u : ℂ) * V₀ u - (radialCutoff r r' v : ℂ) * V₀ v‖ ≤
        ((K₀ + Kχ * M₀ : ℝ≥0) : ℝ) * ‖u - v‖ := by
    intro u hu v hv
    have hv_ball : v ∉ ball (0 : ℂ) r' := fun h ↦ hv (ball_subset_closedBall h)
    rw [radialCutoff_eq_zero hrr' hv_ball, Complex.ofReal_zero, zero_mul, sub_zero]
    calc ‖(radialCutoff r r' u : ℂ) * V₀ u‖
        = |radialCutoff r r' u - radialCutoff r r' v| * ‖V₀ u‖ := by
          rw [radialCutoff_eq_zero hrr' hv_ball, sub_zero, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
      _ ≤ ((Kχ : ℝ) * ‖u - v‖) * (M₀ : ℝ) :=
          mul_le_mul (hcut_le u v) (hbound u hu) (norm_nonneg _)
            (mul_nonneg Kχ.coe_nonneg (norm_nonneg _))
      _ = ((Kχ * M₀ : ℝ≥0) : ℝ) * ‖u - v‖ := by push_cast; ring
      _ ≤ ((K₀ + Kχ * M₀ : ℝ≥0) : ℝ) * ‖u - v‖ := by
          gcongr; simp
  by_cases hx : x ∈ closedBall (0 : ℂ) r' <;> by_cases hy : y ∈ closedBall (0 : ℂ) r'
  · have hsplit : (radialCutoff r r' x : ℂ) * V₀ x - (radialCutoff r r' y : ℂ) * V₀ y =
        (radialCutoff r r' x : ℂ) * (V₀ x - V₀ y) +
          ((radialCutoff r r' x - radialCutoff r r' y : ℝ) : ℂ) * V₀ y := by
      push_cast; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖(radialCutoff r r' x : ℂ) * (V₀ x - V₀ y)‖ ≤ (K₀ : ℝ) * ‖x - y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radialCutoff_nonneg r r' x)]
      calc radialCutoff r r' x * ‖V₀ x - V₀ y‖
          ≤ 1 * ‖V₀ x - V₀ y‖ :=
            mul_le_mul_of_nonneg_right (radialCutoff_le_one r r' x) (norm_nonneg _)
        _ = dist (V₀ x) (V₀ y) := by rw [one_mul, dist_eq_norm]
        _ ≤ (K₀ : ℝ) * dist x y := hLip.dist_le_mul x hx y hy
        _ = (K₀ : ℝ) * ‖x - y‖ := by rw [dist_eq_norm]
    have ht2 : ‖((radialCutoff r r' x - radialCutoff r r' y : ℝ) : ℂ) * V₀ y‖ ≤
        ((Kχ * M₀ : ℝ≥0) : ℝ) * ‖x - y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |radialCutoff r r' x - radialCutoff r r' y| * ‖V₀ y‖
          ≤ ((Kχ : ℝ) * ‖x - y‖) * (M₀ : ℝ) :=
            mul_le_mul (hcut_le x y) (hbound y hy) (norm_nonneg _)
              (mul_nonneg Kχ.coe_nonneg (norm_nonneg _))
        _ = ((Kχ * M₀ : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
    calc ‖(radialCutoff r r' x : ℂ) * (V₀ x - V₀ y)‖ +
          ‖((radialCutoff r r' x - radialCutoff r r' y : ℝ) : ℂ) * V₀ y‖
        ≤ (K₀ : ℝ) * ‖x - y‖ + ((Kχ * M₀ : ℝ≥0) : ℝ) * ‖x - y‖ := add_le_add ht1 ht2
      _ = ((K₀ + Kχ * M₀ : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  · exact hcase x hx y hy
  · rw [norm_sub_rev]
    simpa [norm_sub_rev] using hcase y hy x hx
  · have hx_b : x ∉ ball (0 : ℂ) r' := fun h ↦ hx (ball_subset_closedBall h)
    have hy_b : y ∉ ball (0 : ℂ) r' := fun h ↦ hy (ball_subset_closedBall h)
    simp only [radialCutoff_eq_zero hrr' hx_b, radialCutoff_eq_zero hrr' hy_b,
      Complex.ofReal_zero, zero_mul, sub_self, norm_zero]
    positivity

/-- **Subdisc ODE ray-lifting covering lemma:** for **all** `δ ≥ 0` and every `r ∈ (0, 1)`, any
mapping `f ∈ IsHarmonicRestrictedAnalytic δ α β` covers the open disc of radius
`∫ ξ in 0..r, harmonicLowerIntegrand δ α β ξ` inside `f '' ball 0 r`. -/
theorem IsHarmonicRestrictedAnalytic.ball_integral_subset_image_ball {δ α β r : ℝ}
    (hδ : 0 ≤ δ) (hr0 : 0 < r) (hr1 : r < 1) {f : ℂ → ℂ}
    (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    ball (0 : ℂ) (∫ ξ in (0 : ℝ)..r, harmonicLowerIntegrand δ α β ξ) ⊆ f '' ball (0 : ℂ) r := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  by_cases hw0 : w = 0
  · refine ⟨0, mem_ball_self hr0, ?_⟩
    rw [hw0, hf.map_zero]
  · obtain ⟨_, _, _, _, _, _, _, _, hdecomp, hlt⟩ := hf.canonical_parts
    obtain ⟨hh_an, hg_an, _, _⟩ := harmonicAnalyticPart_spec hf.2.2.2.2.1.1
    let h := harmonicAnalyticPart f
    let g := harmonicCoanalyticPart f
    let r' : ℝ := (r + 1) / 2
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr'1 : r' < 1 := by dsimp [r']; linarith
    let V₀ : ℂ → ℂ := invVecField h g w
    have hV₀_diff : ContDiffOn ℝ 1 V₀ (ball (0 : ℂ) 1) :=
      contDiffOn_invVecField w hh_an hg_an hlt
    obtain ⟨K₀, M₀, hV₀_lip, hV₀_bound⟩ :=
      exists_lipschitzOnWith_bound_of_contDiffOn hV₀_diff (hr0.le.trans hrr'.le) hr'1
    let V : ℂ → ℂ := fun z ↦ (radialCutoff r r' z : ℂ) * V₀ z
    obtain ⟨_, hV_lip⟩ := exists_lipschitzWith_cutoff_mul hrr' hV₀_lip hV₀_bound
    let γ : ℝ → ℂ := ODE.globalSolution V hV_lip 0
    have hγ0 : γ 0 = 0 := ODE.globalSolution_zero V hV_lip 0
    have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hV_lip 0
    have hf_gamma_eq : ∀ {T : ℝ}, (∀ t ∈ Icc (0 : ℝ) T, ‖γ t‖ ≤ r) →
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (f ∘ γ) w t ∧ f (γ t) = (t : ℂ) * w := by
      intro T hγ_le
      have hder : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (f ∘ γ) w t := fun t ht ↦ by
        have hmem_cb : γ t ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr (hγ_le t ht)
        have hmem_ball : γ t ∈ ball (0 : ℂ) 1 :=
          closedBall_subset_ball hr1 hmem_cb
        have hγt_deriv : HasDerivAt γ (V₀ (γ t)) t := by
          have hd := ODE.hasDerivAt_globalSolution V hV_lip 0 t
          simpa [γ, V, radialCutoff_eq_one hrr' hmem_cb] using hd
        have hf_diffAt : DifferentiableAt ℝ f (γ t) :=
          (hf.2.2.2.2.1.1 (γ t) hmem_ball).1.differentiableAt (by norm_num)
        have hf_ev : f =ᶠ[𝓝 (γ t)] fun ζ ↦ h ζ + conj (g ζ) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem_ball) hdecomp
        have hcomp := hf_diffAt.hasFDerivAt.comp_hasDerivAt t hγt_deriv
        rwa [fderiv_apply_invVecField hf_ev (hh_an (γ t) hmem_ball).differentiableAt
          (hg_an (γ t) hmem_ball).differentiableAt (hlt (γ t) hmem_ball)] at hcomp
      intro t ht
      refine ⟨hder t ht, ?_⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hder s (by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
        (continuousOn_const.intervalIntegrable_of_Icc ht.1)
      simp only [Function.comp_apply, hγ0, hf.map_zero, sub_zero,
        intervalIntegral.integral_const] at hftc
      exact hftc.symm.trans (by simp)
    by_cases hreach : ∃ t ∈ Icc (0 : ℝ) 1, r ≤ ‖γ t‖
    · exfalso
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | r ≤ ‖γ t‖}
      have hS_ne : S.Nonempty := hreach
      have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_Ici.preimage hγ_cont.norm)
      let T : ℝ := sInf S
      have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hT0 : 0 ≤ T := hT_mem.1.1
      have hT1 : T ≤ 1 := hT_mem.1.2
      have hrT : r ≤ ‖γ T‖ := hT_mem.2
      have hT_pos : 0 < T := by
        refine lt_of_le_of_ne hT0 ?_
        rintro h0
        have : r ≤ ‖γ 0‖ := h0 ▸ hrT
        rw [hγ0, norm_zero] at this
        linarith
      have hγT_norm : ‖γ T‖ = r := by
        refine le_antisymm ?_ hrT
        by_contra hgt
        push Not at hgt
        have hlt_ev : ∀ᶠ t in 𝓝[<] T, r < ‖γ t‖ :=
          ((hγ_cont.norm.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
            (Ioi_mem_nhds hgt)
        obtain ⟨t, ht_lt, ht_mem⟩ := (hlt_ev.and (Ico_mem_nhdsLT hT_pos)).exists
        have htS : t ∈ S := ⟨⟨ht_mem.1, ht_mem.2.le.trans hT1⟩, ht_lt.le⟩
        exact (csInf_le hS_bdd htS).not_gt ht_mem.2
      have hγ_le_T : ∀ t ∈ Icc (0 : ℝ) T, ‖γ t‖ ≤ r := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt_T
        · exact hγT_norm.le
        · have ht_not : t ∉ S := fun htS ↦ (csInf_le hS_bdd htS).not_gt hlt_T
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT1⟩
          exact (not_le.mp fun hle ↦ ht_not ⟨ht01, hle⟩).le
      have hfgT := hf_gamma_eq hγ_le_T
      let Ψ : ℝ → ℝ := fun s ↦ ∫ ξ in (0 : ℝ)..s, harmonicLowerIntegrand δ α β ξ
      let Φ : ℝ → ℝ := fun s ↦ Ψ ‖γ s‖
      have hint_r' : IntervalIntegrable (harmonicLowerIntegrand δ α β) volume 0 r' :=
        (continuousOn_harmonicLowerIntegrand hf.2.2.1
          (hr0.le.trans hrr'.le)).intervalIntegrable_of_Icc (hr0.le.trans hrr'.le)
      have hΨ_cont : ContinuousOn Ψ (Icc 0 r') := by
        rw [← uIcc_of_le (hr0.le.trans hrr'.le)]
        exact intervalIntegral.continuousOn_primitive_interval' hint_r' left_mem_uIcc
      have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
        hΨ_cont.comp hγ_cont.norm.continuousOn fun t ht ↦
          ⟨norm_nonneg _, (hγ_le_T t ht).trans hrr'.le⟩
      have hΦ_deriv : ∀ t ∈ Ioc (0 : ℝ) T,
          ∃ Φ't : ℝ, HasDerivAt Φ Φ't t ∧ Φ't ≤ ‖w‖ := fun t ht ↦ by
        have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
        have hmem_cb : γ t ∈ closedBall (0 : ℂ) r :=
          mem_closedBall_zero_iff.mpr (hγ_le_T t ht_mem)
        have hmem_ball : γ t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hmem_cb
        have hγt_ne : γ t ≠ 0 := by
          intro hzero
          have h1 : f (γ t) = 0 := hzero ▸ hf.map_zero
          have h2 : f (γ t) = (t : ℂ) * w := (hfgT t ht_mem).2
          rw [h1] at h2
          rcases mul_eq_zero.mp h2.symm with ht0 | hw_zero
          · exact ht.1.ne' (Complex.ofReal_eq_zero.mp ht0)
          · exact hw0 hw_zero
        have hγt_deriv : HasDerivAt γ (V₀ (γ t)) t := by
          have hd := ODE.hasDerivAt_globalSolution V hV_lip 0 t
          simpa [γ, V, radialCutoff_eq_one hrr' hmem_cb] using hd
        have hnorm_deriv : HasDerivAt (fun s ↦ ‖γ s‖)
            (⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖) t := by
          have hsq := hγt_deriv.norm_sq.sqrt (by positivity : ‖γ t‖ ^ 2 ≠ 0)
          have hfun : (fun y ↦ √(‖γ y‖ ^ 2)) = fun y ↦ ‖γ y‖ :=
            funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
          have hval : (2 * ⟪γ t, V₀ (γ t)⟫_ℝ) / (2 * √(‖γ t‖ ^ 2)) =
              ⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖ := by
            rw [Real.sqrt_sq (norm_nonneg _)]
            field_simp
          rwa [hfun, hval] at hsq
        have hnorm_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr hγt_ne
        have hnorm_lt : ‖γ t‖ < r' := (hγ_le_T t ht_mem).trans_lt hrr'
        have hΨ_cont_open : ∀ s ∈ Ioo (0 : ℝ) r',
            ContinuousAt (harmonicLowerIntegrand δ α β) s := fun s hs ↦
          (continuousOn_harmonicLowerIntegrand hf.2.2.1 (hr0.le.trans hrr'.le)).continuousAt
            (Icc_mem_nhds hs.1 hs.2)
        have hΨ_deriv : HasDerivAt Ψ (harmonicLowerIntegrand δ α β ‖γ t‖) ‖γ t‖ :=
          intervalIntegral.integral_hasDerivAt_right
            (hint_r'.mono_set (uIcc_subset_uIcc_left
              (by rw [uIcc_of_le (hr0.le.trans hrr'.le)]; exact ⟨hnorm_pos.le, hnorm_lt.le⟩)))
            (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hΨ_cont_open ‖γ t‖
              ⟨hnorm_pos, hnorm_lt⟩)
            (hΨ_cont_open ‖γ t‖ ⟨hnorm_pos, hnorm_lt⟩)
        have hcomp : HasDerivAt (Ψ ∘ fun s ↦ ‖γ s‖)
            (harmonicLowerIntegrand δ α β ‖γ t‖ * (⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖)) t :=
          hΨ_deriv.comp t hnorm_deriv
        refine ⟨harmonicLowerIntegrand δ α β ‖γ t‖ * (⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖),
          hcomp, ?_⟩
        have hli_nn : 0 ≤ harmonicLowerIntegrand δ α β ‖γ t‖ :=
          harmonicLowerIntegrand_nonneg hδ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1
            (norm_nonneg _) ((hγ_le_T t ht_mem).trans hr1.le)
        have hcs : ⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖ ≤ ‖V₀ (γ t)‖ := by
          rw [div_le_iff₀ hnorm_pos, mul_comm]
          exact real_inner_le_norm (γ t) (V₀ (γ t))
        have hstretch : harmonicLowerIntegrand δ α β ‖γ t‖ * ‖V₀ (γ t)‖ ≤
            minDirectionalStretch f (γ t) * ‖V₀ (γ t)‖ :=
          mul_le_mul_of_nonneg_right
            (harmonicLowerIntegrand_le_minDirectionalStretch hδ hf hmem_ball)
            (norm_nonneg _)
        have hfderiv_eq : fderiv ℝ f (γ t) (V₀ (γ t)) = w := by
          have hf_ev : f =ᶠ[𝓝 (γ t)] fun ζ ↦ h ζ + conj (g ζ) :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem_ball) hdecomp
          exact fderiv_apply_invVecField hf_ev (hh_an (γ t) hmem_ball).differentiableAt
            (hg_an (γ t) hmem_ball).differentiableAt (hlt (γ t) hmem_ball)
        calc harmonicLowerIntegrand δ α β ‖γ t‖ * (⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖)
            ≤ harmonicLowerIntegrand δ α β ‖γ t‖ * ‖V₀ (γ t)‖ :=
              mul_le_mul_of_nonneg_left hcs hli_nn
          _ ≤ minDirectionalStretch f (γ t) * ‖V₀ (γ t)‖ := hstretch
          _ ≤ ‖fderiv ℝ f (γ t) (V₀ (γ t))‖ :=
              minDirectionalStretch_mul_norm_le_norm_fderiv f (γ t) (V₀ (γ t))
          _ = ‖w‖ := by rw [hfderiv_eq]
      have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) T, Φ T ≤ Φ ε + ‖w‖ := fun ε hε ↦ by
        let Φ' : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioc (0 : ℝ) T then
          (hΦ_deriv t ht).choose else 0
        have hle := image_le_of_deriv_right_le_deriv_boundary
          (f := Φ) (f' := Φ') (a := ε) (b := T)
          (hΦ_cont.mono (Icc_subset_Icc hε.1.le le_rfl))
          (fun t ht ↦ by
            have ht' : t ∈ Ioc (0 : ℝ) T := ⟨hε.1.trans_le ht.1, ht.2.le⟩
            dsimp only [Φ']
            rw [dite_eq_left ht']
            exact (hΦ_deriv t ht').choose_spec.1.hasDerivWithinAt)
          (B := fun t ↦ Φ ε + ‖w‖ * (t - ε)) (B' := fun _ ↦ ‖w‖)
          (by simp) (by fun_prop)
          (fun t _ ↦ by
            have hd : HasDerivAt (fun s ↦ Φ ε + ‖w‖ * (s - ε)) ‖w‖ t := by
              simpa using (((hasDerivAt_id' t).sub_const ε).const_mul ‖w‖).const_add (Φ ε)
            exact hd.hasDerivWithinAt)
          (fun t ht ↦ by
            have ht' : t ∈ Ioc (0 : ℝ) T := ⟨hε.1.trans_le ht.1, ht.2.le⟩
            dsimp only [Φ']
            rw [dite_eq_left ht']
            exact (hΦ_deriv t ht').choose_spec.2)
          (right_mem_Icc.mpr hε.2.le)
        have hTε : T - ε ≤ 1 := by linarith [hε.1, hT1]
        nlinarith [norm_nonneg w]
      have hne_bot : (𝓝[Ioo (0 : ℝ) T] 0).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT_pos.ne]
        exact left_mem_Icc.mpr hT0
      have htend : Tendsto (fun ε ↦ Φ ε + ‖w‖) (𝓝[Ioo (0 : ℝ) T] 0) (𝓝 (0 + ‖w‖)) := by
        have h0 : Φ 0 = 0 := by simp [Φ, Ψ, hγ0]
        have htend' : Tendsto (fun ε ↦ Φ ε + ‖w‖) (𝓝[Ioo (0 : ℝ) T] 0) (𝓝 (Φ 0 + ‖w‖)) :=
          ((hΦ_cont 0 (left_mem_Icc.mpr hT0)).tendsto.mono_left
            (nhdsWithin_mono 0 Ioo_subset_Icc_self)).add_const ‖w‖
        simpa [h0] using htend'
      have hΨr_le : Ψ r ≤ ‖w‖ := by
        have hle := ge_of_tendsto htend
          (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)
        simpa [Φ, hγT_norm] using hle
      exact hw.not_ge hΨr_le
    · push Not at hreach
      have hγ_le_1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ r := fun t ht ↦ (hreach t ht).le
      refine ⟨γ 1, mem_ball_zero_iff.mpr (hreach 1 (right_mem_Icc.mpr zero_le_one)), ?_⟩
      simpa using (hf_gamma_eq hγ_le_1 1 (right_mem_Icc.mpr zero_le_one)).2

end SubdiscCoveringODE

/-! ### 3. Repaired covering theorem (Theorem 2.6) and lower growth (Eq. (2.18)) -/

section CoveringAndLowerGrowth

/-- **Repaired covering theorem (Theorem 2.6):** for **all** `δ ≥ 0`, every mapping
`f ∈ IsHarmonicRestrictedAnalytic δ α β` maps `Metric.ball (0 : ℂ) 1` onto a domain containing
`Metric.ball (0 : ℂ) (harmonicCoveringRadius δ α β)`. -/
theorem IsHarmonicRestrictedAnalytic.ball_coveringRadius_subset_image {δ α β : ℝ} (hδ : 0 ≤ δ)
    {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    ball (0 : ℂ) (harmonicCoveringRadius δ α β) ⊆ f '' ball (0 : ℂ) 1 := by
  intro w hw
  rw [mem_ball_zero_iff, harmonicCoveringRadius_apply] at hw
  let Ψ : ℝ → ℝ := fun r ↦ ∫ ξ in (0 : ℝ)..r, harmonicLowerIntegrand δ α β ξ
  have hint1 : IntervalIntegrable (harmonicLowerIntegrand δ α β) volume 0 1 :=
    (continuousOn_harmonicLowerIntegrand hf.2.2.1 zero_le_one).intervalIntegrable_of_Icc
      zero_le_one
  have hΨ_cont : ContinuousOn Ψ (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hint1 left_mem_uIcc
  have htend : Tendsto Ψ (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (Ψ 1)) :=
    (hΨ_cont 1 (right_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 1 Ioo_subset_Icc_self)
  have hne_bot : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  obtain ⟨r, hr_lt, hr_mem⟩ :=
    ((htend.eventually (Ioi_mem_nhds hw)).and self_mem_nhdsWithin).exists
  obtain ⟨z, hz_ball, hfz⟩ :=
    hf.ball_integral_subset_image_ball hδ hr_mem.1 hr_mem.2 (mem_ball_zero_iff.mpr hr_lt)
  exact ⟨z, ball_subset_ball hr_mem.2.le hz_ball, hfz⟩

/-- **Repaired lower growth estimate (Eq. (2.18)) under `Set.InjOn f (ball 0 1)`:**
for `δ ≥ 0` and any globally univalent `f ∈ IsHarmonicRestrictedAnalytic δ α β`,
`∫ ξ in 0..‖z‖, harmonicLowerIntegrand δ α β ξ ≤ ‖f z‖` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_injOn
    {δ α β : ℝ} (hδ : 0 ≤ δ) {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f)
    (hinj : Set.InjOn f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ ξ in (0 : ℝ)..‖z‖, harmonicLowerIntegrand δ α β ξ ≤ ‖f z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    by_contra hlt
    push Not at hlt
    have hmem : f z ∈ ball (0 : ℂ) (∫ ξ in (0 : ℝ)..‖z‖, harmonicLowerIntegrand δ α β ξ) :=
      mem_ball_zero_iff.mpr hlt
    obtain ⟨w, hw_ball, hfw⟩ := hf.ball_integral_subset_image_ball hδ hr0 hr1 hmem
    have hw_unit : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hw_ball
    have hwz : w = z := hinj hw_unit hz hfw
    rw [hwz, mem_ball_zero_iff] at hw_ball
    exact hw_ball.false

/-- **Repaired lower growth estimate (Eq. (2.18)) for `δ ≥ 1`:** since every
`f ∈ IsHarmonicRestrictedAnalytic δ α β` with `δ ≥ 1` is globally univalent on `ball 0 1`,
`∫ ξ in 0..‖z‖, harmonicLowerIntegrand δ α β ξ ≤ ‖f z‖` holds unconditionally on `ball 0 1`. -/
theorem IsHarmonicRestrictedAnalytic.integral_harmonicLowerIntegrand_le_norm_of_one_le
    {δ α β : ℝ} (hδ : 1 ≤ δ) {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ ξ in (0 : ℝ)..‖z‖, harmonicLowerIntegrand δ α β ξ ≤ ‖f z‖ :=
  hf.integral_harmonicLowerIntegrand_le_norm_of_injOn (zero_le_one.trans hδ)
    (hf.injOn_ball hδ) hz

end CoveringAndLowerGrowth

/-! ### 4. Normal family property (Corollary 2.2) -/

section NormalFamily

/-- **Local boundedness (Corollary 2.2):** for `δ ≥ 0`, any family
`F : ι → ℂ → ℂ` in `IsHarmonicRestrictedAnalytic δ α β` is locally (in fact uniformly) bounded on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicRestrictedAnalytic.isLocallyBoundedOn {ι : Type*} {δ α β : ℝ} (hδ : 0 ≤ δ)
    {F : ι → ℂ → ℂ} (hF : ∀ i : ι, IsHarmonicRestrictedAnalytic δ α β (F i)) :
    TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) :=
  TauCeti.isLocallyBoundedOn_of_forall_norm_le fun i _ hz ↦
    (hF i).norm_le_uniform hδ hz

/-- **Normal family compactness (Corollary 2.2):** for `δ ≥ 0`, any family
`F : ι → ℂ → ℂ` in `IsHarmonicRestrictedAnalytic δ α β` has relatively compact closure in
`C(↥(ball (0 : ℂ) 1), ℂ)`. -/
theorem IsHarmonicRestrictedAnalytic.isCompact_closure_range {ι : Type*} {δ α β : ℝ}
    (hδ : 0 ≤ δ) {F : ι → ℂ → ℂ} {f : ι → C(↥(ball (0 : ℂ) 1), ℂ)}
    (hF : ∀ i : ι, IsHarmonicRestrictedAnalytic δ α β (F i))
    (hf : ∀ i : ι, ⇑(f i) = (ball (0 : ℂ) 1).domRestrict (F i)) :
    IsCompact (closure (Set.range f)) :=
  Complex.isCompact_closure_range_of_isLocallyBoundedOn_harmonicOnNhd isOpen_ball
    (fun i ↦ (hF i).2.2.2.2.1.1) (IsHarmonicRestrictedAnalytic.isLocallyBoundedOn hδ hF) hf

/-- **Normal family subsequence extraction (Corollary 2.2):** for `δ ≥ 0`, any sequence
`F : ℕ → ℂ → ℂ` in `IsHarmonicRestrictedAnalytic δ α β` admits a subsequence converging locally
uniformly on `Metric.ball (0 : ℂ) 1` to a harmonic mapping `g : ℂ → ℂ`. -/
theorem IsHarmonicRestrictedAnalytic.exists_subseq_tendstoLocallyUniformlyOn {δ α β : ℝ}
    (hδ : 0 ≤ δ) {F : ℕ → ℂ → ℂ}
    (hF : ∀ n : ℕ, IsHarmonicRestrictedAnalytic δ α β (F n)) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ HarmonicOnNhd g (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) g atTop (ball (0 : ℂ) 1) :=
  Complex.exists_subseq_tendstoLocallyUniformlyOn_harmonicOnNhd isOpen_ball
    (fun n ↦ (hF n).2.2.2.2.1.1) (IsHarmonicRestrictedAnalytic.isLocallyBoundedOn hδ hF)

end NormalFamily

end Papers.arxiv_1809_05251
