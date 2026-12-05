module

public import Papers.arxiv_1809_05251.CoveringNormal

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Disproofs and Sharp Repairs for Distortion, Growth, and Covering in `arXiv:1809.05251v1`

Formalizes the literal counterexamples and sharp repairs for the four erroneous inequalities in
Sections 2.2 and 2.4 of B. K. Chinhara, P. Gochhayat, and S. Maharana, *"A subclass of harmonic
univalent mappings with a restricted analytic part"*, `arXiv:1809.05251v1`, using standard Lean
axioms only:

1. **Co-analytic derivative distortion (Eq. (2.7), lines 241, 265, 314)**:
   `exists_isHarmonicRestrictedAnalytic_not_Veq7bar_lower` refutes the literal `|β - |z||`
   co-analytic lower bound when `0 ≤ β < r < 1`.
2. **Co-analytic lower growth (Theorem 2.3, lines 327, 336)**:
   `exists_isHarmonicRestrictedAnalytic_not_Vthem3_lower` refutes the unrestricted lower bound of
   Theorem 2.3 for `β = 1 / 4`; `abs_coanalyticLowerF_le_norm_coanalyticPart` proves the sharp
   repair on `‖z‖ ≤ β` under injectivity of `harmonicCoanalyticPart f` on
   `Metric.closedBall 0 ‖z‖` via holomorphic radial ray-lifting (`ODE.globalSolution`).
3. **Lower growth estimate (Eq. (2.18), line 395)**:
   `exists_isHarmonicRestrictedAnalytic_not_Veq10bar` constructs an explicit extremal mapping in
   $\mathcal{S}_H^\delta[\alpha, \beta]$ (globally univalent for `δ ≥ 1`) whose modulus along
   `(0, 1)` equals the repaired `-` integral and violates the literal `+` lower bound.
4. **Covering theorem (Theorem 2.6, lines 451--454)**:
   `exists_isHarmonicRestrictedAnalytic_not_Vthem6` gives an explicit univalent mapping in
   $\mathcal{S}_H^1[0, 0]$ omitting `1 / 2` despite the literal `+` covering radius
   evaluating to `7 / 12`.

## Main declarations

* `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_not_Veq7bar_lower`
* `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_not_Vthem3_lower`
* `IsHarmonicRestrictedAnalytic.abs_coanalyticLowerF_le_norm_coanalyticPart`
* `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_not_Veq10bar`
* `Papers.arxiv_1809_05251.exists_isHarmonicRestrictedAnalytic_not_Vthem6`

## Source correspondence

* Theorem 2.2, Eq. (2.7) (lines 241, 265, 314):
  `exists_isHarmonicRestrictedAnalytic_not_Veq7bar_lower`.
* Theorem 2.3 (lines 327, 336):
  `exists_isHarmonicRestrictedAnalytic_not_Vthem3_lower`,
  `IsHarmonicRestrictedAnalytic.abs_coanalyticLowerF_le_norm_coanalyticPart`.
* Theorem 2.5, Eq. (2.18) (line 395):
  `exists_isHarmonicRestrictedAnalytic_not_Veq10bar`.
* Theorem 2.6 (lines 451--454):
  `exists_isHarmonicRestrictedAnalytic_not_Vthem6`.
-/

public section

namespace Papers.arxiv_1809_05251

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate NNReal RealInnerProductSpace Topology

/-! ### 1. Literal lower-bound disproof for Eq. (2.7) -/

section CoanalyticDistortionDisproof

/-- **Literal Eq. (2.7) disproof (lines 241, 265, 314):** for all `δ ≥ 0`, `α ∈ [0, 1)`,
and `0 ≤ β < r < 1`, there exists `f ∈ IsHarmonicRestrictedAnalytic δ α β` violating the literal
co-analytic derivative lower bound at `r`. -/
theorem exists_isHarmonicRestrictedAnalytic_not_Veq7bar_lower {δ α β r : ℝ} (hδ : 0 ≤ δ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβr : β < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsHarmonicRestrictedAnalytic δ α β f ∧
      ‖deriv (harmonicCoanalyticPart f) (r : ℂ)‖ <
        (|β - ‖(r : ℂ)‖| / (1 - β * ‖(r : ℂ)‖)) *
          (1 - (1 - α) * ‖(r : ℂ)‖ / ((2 - α) * (2 : ℝ) ^ (δ - 1))) := by
  obtain ⟨f, hf, _, hdg, _⟩ :=
    exists_isHarmonicRestrictedAnalytic_secondDilatation_eq_zero hα0 hα1 hβ0 hβr hr1
  have hnorm_r : ‖(r : ℂ)‖ = r := by
    rw [norm_real, Real.norm_of_nonneg (hβ0.trans_lt hβr).le]
  have hfac1 : 0 < |β - ‖(r : ℂ)‖| / (1 - β * ‖(r : ℂ)‖) := by
    rw [hnorm_r, abs_of_neg (sub_neg.mpr hβr)]
    exact div_pos (by linarith) (by nlinarith)
  have hfac2 := one_sub_kumarDistort_pos hδ hα0 hα1 (show ‖(r : ℂ)‖ < 1 by rwa [hnorm_r])
  refine ⟨f, hf, ?_⟩
  rw [hdg, norm_zero]
  exact mul_pos hfac1 hfac2

end CoanalyticDistortionDisproof

/-! ### 2. Co-analytic lower-bound disproof and sharp repair (Theorem 2.3) -/

section CoanalyticLowerBound

private noncomputable def coanalyticLowerIntegrand (δ α β ξ : ℝ) : ℝ :=
  ((β - ξ) / (1 - β * ξ)) * (1 - (1 - α) * ξ / ((2 - α) * (2 : ℝ) ^ (δ - 1)))

private lemma continuousOn_coanalyticLowerIntegrand {δ α β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (coanalyticLowerIntegrand δ α β) (Icc 0 r) := by
  refine ((continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_).mul
    (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div_const _))
  intro ξ hξ
  have hlt : β * ξ < 1 := by nlinarith [hξ.1, hξ.2]
  dsimp; linarith

private lemma coanalyticLowerIntegrand_pos {δ α β ξ : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξβ : ξ < β) :
    0 < coanalyticLowerIntegrand δ α β ξ :=
  mul_pos (div_pos (sub_pos.mpr hξβ) (by nlinarith))
    (one_sub_kumarDistort_pos hδ hα0 hα1 (hξβ.trans hβ1))

private lemma coanalyticLowerIntegrand_nonneg {δ α β ξ : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hβ1 : β < 1) (hξ0 : 0 ≤ ξ) (hξβ : ξ ≤ β) :
    0 ≤ coanalyticLowerIntegrand δ α β ξ := by
  rcases eq_or_lt_of_le hξβ with rfl | hlt
  · simp [coanalyticLowerIntegrand]
  · exact (coanalyticLowerIntegrand_pos hδ hα0 hα1 hβ1 hξ0 hlt).le

/-- **Literal Theorem 2.3 disproof (lines 327, 336):** for `β = 1 / 4` and all `δ ≥ 0`,
`α ∈ [0, 1)`, there exist `f ∈ IsHarmonicRestrictedAnalytic δ α (1 / 4)` and `z ∈ ball 0 1`
violating the literal co-analytic lower bound of Theorem 2.3. -/
theorem exists_isHarmonicRestrictedAnalytic_not_Vthem3_lower {δ α : ℝ} (hδ : 0 ≤ δ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ f : ℂ → ℂ, ∃ z ∈ Metric.ball (0 : ℂ) 1,
      IsHarmonicRestrictedAnalytic δ α (1 / 4) f ∧
      ‖harmonicCoanalyticPart f z‖ <
        |coanalyticLowerF δ α (1 / 4) ‖z‖ / ((2 : ℝ) ^ δ * (2 - α) * (1 / 4) ^ 3)| := by
  let I : ℝ → ℝ := fun r ↦ ∫ ξ in (0 : ℝ)..r, coanalyticLowerIntegrand δ α (1 / 4) ξ
  have hI_eq : ∀ r : ℝ, 0 ≤ r → r < 1 →
      I r = -coanalyticLowerF δ α (1 / 4) r / ((2 : ℝ) ^ δ * (2 - α) * (1 / 4) ^ 3) :=
    fun r hr0 hr1 ↦
      integral_coanalyticLowerIntegrand_eq_neg_F (by linarith) (by norm_num) (by norm_num) hr0 hr1
  have hint : IntervalIntegrable (coanalyticLowerIntegrand δ α (1 / 4)) volume 0 (5 / 7) :=
    (continuousOn_coanalyticLowerIntegrand (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).intervalIntegrable_of_Icc (by norm_num)
  have hmem23 : (2 / 3 : ℝ) ∈ uIcc 0 (5 / 7) := by rw [uIcc_of_le (by norm_num)]; norm_num
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hmem23))
    (hint.mono_set (uIcc_subset_uIcc_right hmem23))
  have hdiff_neg : I (5 / 7) - I (2 / 3) < 0 := by
    have hsub : I (5 / 7) - I (2 / 3) =
        -(∫ ξ in (2 / 3 : ℝ)..(5 / 7), -coanalyticLowerIntegrand δ α (1 / 4) ξ) := by
      rw [intervalIntegral.integral_neg]; dsimp only [I]; linarith [hsplit]
    rw [hsub, neg_lt_zero]
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨2 / 3, by norm_num, ?_⟩
    · exact ((continuousOn_coanalyticLowerIntegrand (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).mono (Icc_subset_Icc (by norm_num) le_rfl)).neg
    · intro ξ hξ
      have hkum := (one_sub_kumarDistort_pos hδ hα0 hα1 (show ξ < 1 by linarith [hξ.2])).le
      rw [neg_nonneg, coanalyticLowerIntegrand]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hξ.1]) (by linarith [hξ.1, hξ.2])) hkum
    · have hkum := one_sub_kumarDistort_pos hδ hα0 hα1 (r := 2 / 3) (by norm_num)
      rw [neg_pos, coanalyticLowerIntegrand]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by norm_num)) hkum
  have hwit : ∀ c r : ℝ, 2 * |c| ≤ 3 / 4 → 0 ≤ r → r < 1 → 1 / 4 + c * r = 0 → I r ≠ 0 →
      ∃ f : ℂ → ℂ, ∃ z ∈ ball (0 : ℂ) 1, IsHarmonicRestrictedAnalytic δ α (1 / 4) f ∧
        ‖harmonicCoanalyticPart f z‖ <
          |coanalyticLowerF δ α (1 / 4) ‖z‖ / ((2 : ℝ) ^ δ * (2 - α) * (1 / 4) ^ 3)| := by
    intro c r hc hr0 hr1 hroot hIr
    let g : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) * z + (c : ℂ) * z ^ 2
    let f : ℂ → ℂ := fun z ↦ z + conj (g z)
    have hg_deriv : ∀ z : ℂ, HasDerivAt g (1 / 4 + 2 * (c : ℂ) * z) z := fun z ↦
      (((hasDerivAt_id' z).const_mul (1 / 4 : ℂ)).fun_add
        ((hasDerivAt_pow 2 z).const_mul (c : ℂ))).congr_deriv (by ring)
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
      fun z _ ↦ (hg_deriv z).differentiableAt.differentiableWithinAt
    have hsense : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv (id : ℂ → ℂ) z‖ := fun z hz ↦ by
      rw [deriv_id, norm_one, (hg_deriv z).deriv]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have htri : ‖(1 / 4 : ℂ) + 2 * (c : ℂ) * z‖ ≤ 1 / 4 + 2 * |c| * ‖z‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      have hmul : 2 * |c| * ‖z‖ ≤ (3 / 4 : ℝ) * ‖z‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg z)
      linarith
    have hf : IsHarmonicRestrictedAnalytic δ α (1 / 4) f :=
      isHarmonicRestrictedAnalytic_of_add_conj (β := 1 / 4) (by norm_num) (by norm_num)
        (isKumarStarlike_id δ hα0 hα1) hg_diff (by simp [g])
        (by rw [(hg_deriv 0).deriv]; norm_num) hsense (fun _ _ ↦ rfl)
    have hrmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]
    have hnormr : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg hr0]
    have hco_eq := (harmonicAnalyticPart_eqOn_of_add_conj differentiableOn_id hg_diff
      (by simp [g]) (f := f) (fun _ _ ↦ rfl)).2 hrmem
    have hco0 : harmonicCoanalyticPart f (r : ℂ) = 0 := by
      rw [hco_eq]; dsimp only [g]
      have hid : (1 / 4 : ℂ) * (r : ℂ) + (c : ℂ) * (r : ℂ) ^ 2 =
          ((r * (1 / 4 + c * r) : ℝ) : ℂ) := by push_cast; ring
      rw [hid, hroot, mul_zero, Complex.ofReal_zero]
    refine ⟨f, (r : ℂ), hrmem, hf, ?_⟩
    rw [hco0, norm_zero, hnormr, ← abs_neg, ← neg_div, ← hI_eq r hr0 hr1]
    exact abs_pos.mpr hIr
  by_cases hzero : I (2 / 3) = 0
  · exact hwit (-7 / 20) (5 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
  · exact hwit (-3 / 8) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hzero

private lemma exists_lipschitzOnWith_bound_ball {V₀ : ℂ → ℂ} {R r' : ℝ}
    (hV₀ : ContDiffOn ℝ 1 V₀ (ball (0 : ℂ) R)) (hr'0 : 0 ≤ r') (hr'R : r' < R) :
    ∃ K₀ M₀ : ℝ≥0, LipschitzOnWith K₀ V₀ (closedBall (0 : ℂ) r') ∧
      ∀ z ∈ closedBall (0 : ℂ) r', ‖V₀ z‖ ≤ M₀ := by
  have hsub : closedBall (0 : ℂ) r' ⊆ ball (0 : ℂ) R := closedBall_subset_ball hr'R
  have hcpt : IsCompact (closedBall (0 : ℂ) r') := isCompact_closedBall 0 r'
  have hne : (closedBall (0 : ℂ) r').Nonempty := nonempty_closedBall.mpr hr'0
  obtain ⟨z₁, _, hz₁⟩ := hcpt.exists_isMaxOn hne
    (((hV₀.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm).mono hsub)
  obtain ⟨z₂, _, hz₂⟩ := hcpt.exists_isMaxOn hne ((hV₀.continuousOn.norm).mono hsub)
  refine ⟨Real.toNNReal ‖fderiv ℝ V₀ z₁‖, Real.toNNReal ‖V₀ z₂‖, ?_,
    fun z hz ↦ (hz₂ hz).trans (Real.le_coe_toNNReal _)⟩
  refine (convex_closedBall (0 : ℂ) r').lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun z hz ↦ (hV₀.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (hsub hz)))
    fun z hz ↦ NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal, norm_nonneg] using hz₁ hz)

private noncomputable def radialCutoffLocal (r r' : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 ((r' - ‖z‖) / (r' - r)))

private lemma radialCutoffLocal_eq_one {r r' : ℝ} (hrr' : r < r') {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) r) : radialCutoffLocal r r' z = 1 := by
  have hle : 1 ≤ (r' - ‖z‖) / (r' - r) :=
    (one_le_div (sub_pos.mpr hrr')).mpr (by linarith [mem_closedBall_zero_iff.mp hz])
  simp [radialCutoffLocal, min_eq_left hle]

private lemma radialCutoffLocal_eq_zero {r r' : ℝ} (hrr' : r < r') {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) r') : radialCutoffLocal r r' z = 0 := by
  have hr'z : r' ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
  have hle : (r' - ‖z‖) / (r' - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr'z) (sub_pos.mpr hrr').le
  dsimp only [radialCutoffLocal]
  rw [max_eq_left ((min_le_right 1 _).trans hle)]

private lemma exists_lipschitzWith_cutoff_mul_ball {V₀ : ℂ → ℂ} {r r' : ℝ} (hrr' : r < r')
    {K₀ M₀ : ℝ≥0} (hLip : LipschitzOnWith K₀ V₀ (closedBall (0 : ℂ) r'))
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r', ‖V₀ z‖ ≤ M₀) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z ↦ (radialCutoffLocal r r' z : ℂ) * V₀ z) := by
  let Kχ : ℝ≥0 := ⟨(r' - r)⁻¹, inv_nonneg.mpr (sub_pos.mpr hrr').le⟩
  have hcut_le : ∀ u v : ℂ,
      |radialCutoffLocal r r' u - radialCutoffLocal r r' v| ≤ (Kχ : ℝ) * ‖u - v‖ := fun u v ↦ by
    have h1 : ∀ a b : ℝ, |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦ by
      have hm1 : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
        rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
          simp only [min_eq_left, min_eq_right, ha, hb, abs_sub_le_iff] <;>
          constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      have hm2 : |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
        rcases le_total 0 (min 1 a) with ha | ha <;>
          rcases le_total 0 (min 1 b) with hb | hb <;>
          simp only [max_eq_left, max_eq_right, ha, hb, abs_sub_le_iff] <;>
          constructor <;>
          linarith [le_abs_self (min 1 a - min 1 b), neg_le_abs (min 1 a - min 1 b)]
      exact hm2.trans hm1
    refine (h1 _ _).trans ?_
    have hdiff : (r' - ‖u‖) / (r' - r) - (r' - ‖v‖) / (r' - r) = (‖v‖ - ‖u‖) / (r' - r) := by
      ring
    rw [hdiff, abs_div, abs_of_pos (sub_pos.mpr hrr'), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using abs_norm_sub_norm_le v u)
      Kχ.coe_nonneg
  refine ⟨K₀ + Kχ * M₀, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hcase : ∀ u ∈ closedBall (0 : ℂ) r', ∀ v ∉ closedBall (0 : ℂ) r',
      ‖(radialCutoffLocal r r' u : ℂ) * V₀ u - (radialCutoffLocal r r' v : ℂ) * V₀ v‖ ≤
        ((K₀ + Kχ * M₀ : ℝ≥0) : ℝ) * ‖u - v‖ := fun u hu v hv ↦ by
    have hvb : v ∉ ball (0 : ℂ) r' := fun h ↦ hv (ball_subset_closedBall h)
    rw [radialCutoffLocal_eq_zero hrr' hvb, Complex.ofReal_zero, zero_mul, sub_zero]
    calc ‖(radialCutoffLocal r r' u : ℂ) * V₀ u‖
        = |radialCutoffLocal r r' u - radialCutoffLocal r r' v| * ‖V₀ u‖ := by
          rw [radialCutoffLocal_eq_zero hrr' hvb, sub_zero, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
      _ ≤ ((Kχ : ℝ) * ‖u - v‖) * (M₀ : ℝ) :=
          mul_le_mul (hcut_le u v) (hbound u hu) (norm_nonneg _)
            (mul_nonneg Kχ.coe_nonneg (norm_nonneg _))
      _ = ((Kχ * M₀ : ℝ≥0) : ℝ) * ‖u - v‖ := by push_cast; ring
      _ ≤ ((K₀ + Kχ * M₀ : ℝ≥0) : ℝ) * ‖u - v‖ := by
          gcongr; exact le_add_of_nonneg_left K₀.coe_nonneg
  by_cases hx : x ∈ closedBall (0 : ℂ) r' <;> by_cases hy : y ∈ closedBall (0 : ℂ) r'
  · have hsplit : (radialCutoffLocal r r' x : ℂ) * V₀ x - (radialCutoffLocal r r' y : ℂ) * V₀ y =
        (radialCutoffLocal r r' x : ℂ) * (V₀ x - V₀ y) +
          ((radialCutoffLocal r r' x - radialCutoffLocal r r' y : ℝ) : ℂ) * V₀ y := by
      push_cast; ring
    rw [hsplit]
    have ht1 : ‖(radialCutoffLocal r r' x : ℂ) * (V₀ x - V₀ y)‖ ≤ (K₀ : ℝ) * ‖x - y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ radialCutoffLocal r r' x from
        le_max_left _ _)]
      calc radialCutoffLocal r r' x * ‖V₀ x - V₀ y‖
          ≤ 1 * ‖V₀ x - V₀ y‖ :=
            mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _)) (norm_nonneg _)
        _ ≤ (K₀ : ℝ) * ‖x - y‖ := by
            simpa [one_mul, dist_eq_norm] using hLip.dist_le_mul x hx y hy
    have ht2 : ‖((radialCutoffLocal r r' x - radialCutoffLocal r r' y : ℝ) : ℂ) * V₀ y‖ ≤
        ((Kχ * M₀ : ℝ≥0) : ℝ) * ‖x - y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |radialCutoffLocal r r' x - radialCutoffLocal r r' y| * ‖V₀ y‖
          ≤ ((Kχ : ℝ) * ‖x - y‖) * (M₀ : ℝ) :=
            mul_le_mul (hcut_le x y) (hbound y hy) (norm_nonneg _)
              (mul_nonneg Kχ.coe_nonneg (norm_nonneg _))
        _ = ((Kχ * M₀ : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
    exact (norm_add_le _ _).trans (by
      calc _ ≤ (K₀ : ℝ) * ‖x - y‖ + ((Kχ * M₀ : ℝ≥0) : ℝ) * ‖x - y‖ := add_le_add ht1 ht2
        _ = ((K₀ + Kχ * M₀ : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring)
  · exact hcase x hx y hy
  · rw [norm_sub_rev]; simpa [norm_sub_rev] using hcase y hy x hx
  · have hxb : x ∉ ball (0 : ℂ) r' := fun h ↦ hx (ball_subset_closedBall h)
    have hyb : y ∉ ball (0 : ℂ) r' := fun h ↦ hy (ball_subset_closedBall h)
    simp only [radialCutoffLocal_eq_zero hrr' hxb, radialCutoffLocal_eq_zero hrr' hyb,
      Complex.ofReal_zero, zero_mul, sub_self, norm_zero]
    positivity

private lemma ball_coanalyticLower_subset_image_ball {δ α β s : ℝ} (hδ : 0 ≤ δ) (hβ0 : 0 < β)
    (hs0 : 0 < s) (hsβ : s < β) {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f) :
    ball (0 : ℂ) (∫ ξ in (0 : ℝ)..s, coanalyticLowerIntegrand δ α β ξ) ⊆
      harmonicCoanalyticPart f '' ball (0 : ℂ) s := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  let g := harmonicCoanalyticPart f
  obtain ⟨_, _, _, hg0, _, _, _, _, _, _⟩ := hf.canonical_parts
  by_cases hw0 : w = 0
  · exact ⟨0, mem_ball_self hs0, by rw [hw0, hg0]⟩
  · have hβ1 : β < 1 := hf.2.2.2.1
    obtain ⟨_, hg_an, _, _⟩ := harmonicAnalyticPart_spec hf.2.2.2.2.1.1
    let r' : ℝ := (s + β) / 2
    have hsr' : s < r' := by dsimp [r']; linarith
    have hr'β : r' < β := by dsimp [r']; linarith
    have hr'1 : r' < 1 := hr'β.trans hβ1
    have hdg_ne : ∀ ζ ∈ ball (0 : ℂ) β, deriv g ζ ≠ 0 := fun ζ hζ ↦ by
      have hpos := coanalyticLowerIntegrand_pos hδ hf.1 hf.2.1 hβ1 (norm_nonneg ζ)
        (mem_ball_zero_iff.mp hζ)
      exact norm_pos_iff.mp (hpos.trans_le (hf.le_norm_deriv_coanalyticPart hδ
        (ball_subset_ball hβ1.le hζ)))
    let V₀ : ℂ → ℂ := fun ζ ↦ w * (deriv g ζ)⁻¹
    have hV₀_diff : ContDiffOn ℝ 1 V₀ (ball (0 : ℂ) β) :=
      contDiffOn_const.mul ((((hg_an.deriv.mono (ball_subset_ball hβ1.le)).contDiffOn
        isOpen_ball.uniqueDiffOn (n := 1)).restrict_scalars ℝ).inv hdg_ne)
    obtain ⟨K₀, M₀, hV₀_lip, hV₀_bound⟩ :=
      exists_lipschitzOnWith_bound_ball hV₀_diff (hs0.le.trans hsr'.le) hr'β
    let V : ℂ → ℂ := fun ζ ↦ (radialCutoffLocal s r' ζ : ℂ) * V₀ ζ
    obtain ⟨_, hV_lip⟩ := exists_lipschitzWith_cutoff_mul_ball hsr' hV₀_lip hV₀_bound
    let γ : ℝ → ℂ := ODE.globalSolution V hV_lip 0
    have hγ0 : γ 0 = 0 := ODE.globalSolution_zero V hV_lip 0
    have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hV_lip 0
    have hγ_der : ∀ {t : ℝ}, ‖γ t‖ ≤ s → HasDerivAt γ (V₀ (γ t)) t := fun {t} ht ↦ by
      have hd := ODE.hasDerivAt_globalSolution V hV_lip 0 t
      simpa [γ, V, radialCutoffLocal_eq_one hsr' (mem_closedBall_zero_iff.mpr ht)] using hd
    have hg_gamma_eq : ∀ {T : ℝ}, (∀ t ∈ Icc (0 : ℝ) T, ‖γ t‖ ≤ s) →
        ∀ t ∈ Icc (0 : ℝ) T, g (γ t) = (t : ℂ) * w := by
      intro T hγ_le t ht
      have hder : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt (g ∘ γ) w τ := fun τ hτ ↦ by
        have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans ht.2⟩
        have hmem_β : γ τ ∈ ball (0 : ℂ) β :=
          closedBall_subset_ball hsβ (mem_closedBall_zero_iff.mpr (hγ_le τ hτT))
        have hg_at := (hg_an (γ τ) (ball_subset_ball hβ1.le hmem_β)).differentiableAt.hasDerivAt
        have hcomp := hg_at.comp τ (hγ_der (hγ_le τ hτT))
        rwa [show deriv g (γ τ) * V₀ (γ τ) = w by
          dsimp [V₀]; rw [mul_left_comm, mul_inv_cancel₀ (hdg_ne (γ τ) hmem_β), mul_one]] at hcomp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hder τ (by rwa [uIcc_of_le ht.1] at hτ))
        (continuousOn_const.intervalIntegrable_of_Icc ht.1)
      have hg0' : g 0 = 0 := hg0
      rw [Function.comp_apply, Function.comp_apply, hγ0, hg0', sub_zero,
        intervalIntegral.integral_const, Complex.real_smul] at hftc
      simpa only [sub_zero] using hftc.symm
    by_cases hreach : ∃ t ∈ Icc (0 : ℝ) 1, s ≤ ‖γ t‖
    · exfalso
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | s ≤ ‖γ t‖}
      have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
      let T : ℝ := sInf S
      have hT_mem : T ∈ S := (isClosed_Icc.inter (isClosed_Ici.preimage hγ_cont.norm)).csInf_mem
        hreach hS_bdd
      have hT0 : 0 ≤ T := hT_mem.1.1
      have hT1 : T ≤ 1 := hT_mem.1.2
      have hT_pos : 0 < T := lt_of_le_of_ne hT0 fun h0 ↦ by
        have : s ≤ ‖γ 0‖ := h0 ▸ hT_mem.2
        rw [hγ0, norm_zero] at this; linarith
      have hγT_norm : ‖γ T‖ = s := by
        refine le_antisymm ?_ hT_mem.2
        by_contra hgt; push Not at hgt
        have hlt_ev : ∀ᶠ t in 𝓝[<] T, s < ‖γ t‖ :=
          ((hγ_cont.norm.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hgt)
        obtain ⟨t, ht_lt, ht_mem⟩ := (hlt_ev.and (Ico_mem_nhdsLT hT_pos)).exists
        exact (csInf_le hS_bdd ⟨⟨ht_mem.1, ht_mem.2.le.trans hT1⟩, ht_lt.le⟩).not_gt ht_mem.2
      have hγ_le_T : ∀ t ∈ Icc (0 : ℝ) T, ‖γ t‖ ≤ s := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt_T
        · exact hγT_norm.le
        · have ht_not : t ∉ S := fun htS ↦ (csInf_le hS_bdd htS).not_gt hlt_T
          exact (not_le.mp fun hle ↦ ht_not ⟨⟨ht.1, ht.2.trans hT1⟩, hle⟩).le
      let Ψ : ℝ → ℝ := fun u ↦ ∫ ξ in (0 : ℝ)..u, coanalyticLowerIntegrand δ α β ξ
      let Φ : ℝ → ℝ := fun t ↦ Ψ ‖γ t‖
      have hint_r' : IntervalIntegrable (coanalyticLowerIntegrand δ α β) volume 0 r' :=
        (continuousOn_coanalyticLowerIntegrand hβ0.le hβ1 (hs0.le.trans hsr'.le)
          hr'1).intervalIntegrable_of_Icc (hs0.le.trans hsr'.le)
      have hΨ_cont : ContinuousOn Ψ (Icc 0 r') := by
        rw [← uIcc_of_le (hs0.le.trans hsr'.le)]
        exact intervalIntegral.continuousOn_primitive_interval' hint_r' left_mem_uIcc
      have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
        hΨ_cont.comp hγ_cont.norm.continuousOn fun t ht ↦
          ⟨norm_nonneg _, (hγ_le_T t ht).trans hsr'.le⟩
      have hΦ_deriv : ∀ t ∈ Ioc (0 : ℝ) T, ∃ Φ't : ℝ, HasDerivAt Φ Φ't t ∧ Φ't ≤ ‖w‖ :=
        fun t ht ↦ by
          have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
          have hmem_β : γ t ∈ ball (0 : ℂ) β :=
            closedBall_subset_ball hsβ (mem_closedBall_zero_iff.mpr (hγ_le_T t ht_mem))
          have hγt_ne : γ t ≠ 0 := fun hzero ↦ by
            have h1 : g (γ t) = 0 := hzero ▸ hg0
            have h2 : g (γ t) = (t : ℂ) * w := hg_gamma_eq hγ_le_T t ht_mem
            rw [h1] at h2
            rcases mul_eq_zero.mp h2.symm with ht0 | hwz
            · exact ht.1.ne' (Complex.ofReal_eq_zero.mp ht0)
            · exact hw0 hwz
          have hnorm_deriv : HasDerivAt (fun τ ↦ ‖γ τ‖) (⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖) t := by
            have hsq := (hγ_der (hγ_le_T t ht_mem)).norm_sq.sqrt (by positivity : ‖γ t‖ ^ 2 ≠ 0)
            have hfun : (fun y ↦ √(‖γ y‖ ^ 2)) = fun y ↦ ‖γ y‖ :=
              funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
            have hval : (2 * ⟪γ t, V₀ (γ t)⟫_ℝ) / (2 * √(‖γ t‖ ^ 2)) =
                ⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖ := by
              rw [Real.sqrt_sq (norm_nonneg _)]; field_simp
            rwa [hfun, hval] at hsq
          have hnorm_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr hγt_ne
          have hnorm_lt : ‖γ t‖ < r' := (hγ_le_T t ht_mem).trans_lt hsr'
          have hΨ_open : ∀ u ∈ Ioo (0 : ℝ) r',
              ContinuousAt (coanalyticLowerIntegrand δ α β) u := fun u hu ↦
            (continuousOn_coanalyticLowerIntegrand hβ0.le hβ1 (hs0.le.trans hsr'.le)
              hr'1).continuousAt (Icc_mem_nhds hu.1 hu.2)
          have hΨ_deriv : HasDerivAt Ψ (coanalyticLowerIntegrand δ α β ‖γ t‖) ‖γ t‖ :=
            intervalIntegral.integral_hasDerivAt_right
              (hint_r'.mono_set (uIcc_subset_uIcc_left
                (by rw [uIcc_of_le (hs0.le.trans hsr'.le)]; exact ⟨hnorm_pos.le, hnorm_lt.le⟩)))
              (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hΨ_open ‖γ t‖
                ⟨hnorm_pos, hnorm_lt⟩)
              (hΨ_open ‖γ t‖ ⟨hnorm_pos, hnorm_lt⟩)
          have hcomp : HasDerivAt (Ψ ∘ fun τ ↦ ‖γ τ‖)
              (coanalyticLowerIntegrand δ α β ‖γ t‖ * (⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖)) t :=
            hΨ_deriv.comp t hnorm_deriv
          refine ⟨coanalyticLowerIntegrand δ α β ‖γ t‖ * (⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖),
            hcomp, ?_⟩
          have hli_nn : 0 ≤ coanalyticLowerIntegrand δ α β ‖γ t‖ :=
            coanalyticLowerIntegrand_nonneg hδ hf.1 hf.2.1 hβ1 (norm_nonneg _)
              ((hγ_le_T t ht_mem).trans hsβ.le)
          have hcs : ⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖ ≤ ‖V₀ (γ t)‖ := by
            rw [div_le_iff₀ hnorm_pos, mul_comm]; exact real_inner_le_norm (γ t) (V₀ (γ t))
          have hdg_pos : 0 < ‖deriv g (γ t)‖ := norm_pos_iff.mpr (hdg_ne (γ t) hmem_β)
          have hV₀_norm : ‖V₀ (γ t)‖ = ‖w‖ / ‖deriv g (γ t)‖ := by
            dsimp [V₀]; rw [norm_mul, norm_inv, div_eq_mul_inv]
          have hder_le := hf.le_norm_deriv_coanalyticPart hδ (ball_subset_ball hβ1.le hmem_β)
          calc coanalyticLowerIntegrand δ α β ‖γ t‖ * (⟪γ t, V₀ (γ t)⟫_ℝ / ‖γ t‖)
              ≤ coanalyticLowerIntegrand δ α β ‖γ t‖ * (‖w‖ / ‖deriv g (γ t)‖) := by
                rw [← hV₀_norm]; exact mul_le_mul_of_nonneg_left hcs hli_nn
            _ ≤ ‖deriv g (γ t)‖ * (‖w‖ / ‖deriv g (γ t)‖) :=
                mul_le_mul_of_nonneg_right hder_le (div_nonneg (norm_nonneg _) hdg_pos.le)
            _ = ‖w‖ := mul_div_cancel₀ ‖w‖ hdg_pos.ne'
      have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) T, Φ T ≤ Φ ε + ‖w‖ := fun ε hε ↦ by
        let Φ' : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioc (0 : ℝ) T then (hΦ_deriv t ht).choose else 0
        have hle := image_le_of_deriv_right_le_deriv_boundary
          (f := Φ) (f' := Φ') (a := ε) (b := T) (hΦ_cont.mono (Icc_subset_Icc hε.1.le le_rfl))
          (fun t ht ↦ by
            have ht' : t ∈ Ioc (0 : ℝ) T := ⟨hε.1.trans_le ht.1, ht.2.le⟩
            dsimp only [Φ']; rw [dite_eq_left ht']
            exact (hΦ_deriv t ht').choose_spec.1.hasDerivWithinAt)
          (B := fun t ↦ Φ ε + ‖w‖ * (t - ε)) (B' := fun _ ↦ ‖w‖)
          (by simp) (by fun_prop)
          (fun t _ ↦ by
            simpa using ((((hasDerivAt_id' t).sub_const ε).const_mul ‖w‖).const_add
              (Φ ε)).hasDerivWithinAt)
          (fun t ht ↦ by
            have ht' : t ∈ Ioc (0 : ℝ) T := ⟨hε.1.trans_le ht.1, ht.2.le⟩
            dsimp only [Φ']; rw [dite_eq_left ht']; exact (hΦ_deriv t ht').choose_spec.2)
          (right_mem_Icc.mpr hε.2.le)
        nlinarith [norm_nonneg w, show T - ε ≤ 1 by linarith [hε.1, hT1]]
      have hne_bot : (𝓝[Ioo (0 : ℝ) T] 0).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT_pos.ne]
        exact left_mem_Icc.mpr hT0
      have htend : Tendsto (fun ε ↦ Φ ε + ‖w‖) (𝓝[Ioo (0 : ℝ) T] 0) (𝓝 (0 + ‖w‖)) := by
        have h0 : Φ 0 = 0 := by simp [Φ, Ψ, hγ0]
        simpa [h0] using ((hΦ_cont 0 (left_mem_Icc.mpr hT0)).tendsto.mono_left
          (nhdsWithin_mono 0 Ioo_subset_Icc_self)).add_const ‖w‖
      have hΨs_le : Ψ s ≤ ‖w‖ := by
        simpa [Φ, hγT_norm] using ge_of_tendsto htend
          (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)
      exact hw.not_ge hΨs_le
    · push Not at hreach
      have hγ_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ s := fun t ht ↦ (hreach t ht).le
      exact ⟨γ 1, mem_ball_zero_iff.mpr (hreach 1 (right_mem_Icc.mpr zero_le_one)),
        by simpa using hg_gamma_eq hγ_le 1 (right_mem_Icc.mpr zero_le_one)⟩

/-- **Sharp repair of Theorem 2.3 (lines 327, 336):** for `δ ≥ 0`, `0 < β`, `f ∈
IsHarmonicRestrictedAnalytic δ α β`, and `z ∈ ball 0 1` with `‖z‖ ≤ β`, if
`harmonicCoanalyticPart f` is injective on `closedBall 0 ‖z‖`, then
`|coanalyticLowerF δ α β ‖z‖ / (2^δ (2 - α) β^3)| ≤ ‖harmonicCoanalyticPart f z‖`. -/
theorem IsHarmonicRestrictedAnalytic.abs_coanalyticLowerF_le_norm_coanalyticPart {δ α β : ℝ}
    (hδ : 0 ≤ δ) (hβ : 0 < β) {f : ℂ → ℂ} (hf : IsHarmonicRestrictedAnalytic δ α β f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzβ : ‖z‖ ≤ β)
    (hinj : Set.InjOn (harmonicCoanalyticPart f) (Metric.closedBall (0 : ℂ) ‖z‖)) :
    |coanalyticLowerF δ α β ‖z‖ / ((2 : ℝ) ^ δ * (2 - α) * β ^ 3)| ≤
      ‖harmonicCoanalyticPart f z‖ := by
  obtain ⟨_, _, _, hg0, _, _, _, _, _, _⟩ := hf.canonical_parts
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hg0]
  · have hβ1 : β < 1 := hf.2.2.2.1
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let Ψ : ℝ → ℝ := fun s ↦ ∫ ξ in (0 : ℝ)..s, coanalyticLowerIntegrand δ α β ξ
    have hs_le : ∀ s ∈ Ioo (0 : ℝ) ‖z‖, Ψ s ≤ ‖harmonicCoanalyticPart f z‖ := fun s hs ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨w, hw_ball, hw_eq⟩ := ball_coanalyticLower_subset_image_ball hδ hβ hs.1
        (hs.2.trans_le hzβ) hf (mem_ball_zero_iff.mpr hlt)
      have hwz : w = z := hinj (ball_subset_closedBall (ball_subset_ball hs.2.le hw_ball))
        (mem_closedBall_zero_iff.mpr le_rfl) hw_eq
      rw [hwz, mem_ball_zero_iff] at hw_ball
      exact hw_ball.not_ge hs.2.le
    have hcont := continuousOn_coanalyticLowerIntegrand (δ := δ) (α := α) hβ.le hβ1
      (norm_nonneg z) hz1
    have hint : IntervalIntegrable (coanalyticLowerIntegrand δ α β) volume 0 ‖z‖ :=
      hcont.intervalIntegrable_of_Icc (norm_nonneg z)
    have hΨ_cont : ContinuousOn Ψ (Icc 0 ‖z‖) := by
      rw [← uIcc_of_le (norm_nonneg z)]
      exact intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    have hne_bot : (𝓝[Ioo (0 : ℝ) ‖z‖] ‖z‖).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hz_pos.ne]
      exact right_mem_Icc.mpr (norm_nonneg z)
    have hΨz_le : Ψ ‖z‖ ≤ ‖harmonicCoanalyticPart f z‖ :=
      le_of_tendsto ((hΨ_cont ‖z‖ (right_mem_Icc.mpr (norm_nonneg z))).mono_left
        (nhdsWithin_mono ‖z‖ Ioo_subset_Icc_self)) (eventually_nhdsWithin_of_forall hs_le)
    have hΨz_nn : 0 ≤ Ψ ‖z‖ :=
      intervalIntegral.integral_nonneg (norm_nonneg z) fun ξ hξ ↦
        coanalyticLowerIntegrand_nonneg hδ hf.1 hf.2.1 hβ1 hξ.1 (hξ.2.trans hzβ)
    have hF_eq : Ψ ‖z‖ = -coanalyticLowerF δ α β ‖z‖ / ((2 : ℝ) ^ δ * (2 - α) * β ^ 3) :=
      integral_coanalyticLowerIntegrand_eq_neg_F (by linarith [hf.2.1]) hβ hβ1
        (norm_nonneg z) hz1
    rwa [← abs_neg, ← neg_div, ← hF_eq, abs_of_nonneg hΨz_nn]

end CoanalyticLowerBound

/-! ### 3. Literal lower-growth disproof (Eq. (2.18)) -/

section LowerGrowthDisproof

private lemma exists_extremal_coanalytic {δ α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g
        (-(((z + (β : ℂ)) / (1 + (β : ℂ) * z)) *
          (1 - (((1 - α) / ((2 - α) * (2 : ℝ) ^ (δ - 1)) : ℝ) : ℂ) * z))) z := by
  let k : ℝ := (1 - α) / ((2 - α) * (2 : ℝ) ^ (δ - 1))
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · let g : ℂ → ℂ := fun z ↦ -(z ^ 2 / 2 - (k : ℂ) * z ^ 3 / 3)
    have hder : ∀ z : ℂ, HasDerivAt g (-(((z + 0) / (1 + 0 * z)) * (1 - (k : ℂ) * z))) z :=
      fun z ↦ by
        have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
          simpa using (hasDerivAt_pow 2 z).div_const (2 : ℂ)
        have h2 : HasDerivAt (fun w : ℂ ↦ (k : ℂ) * w ^ 3 / 3) ((k : ℂ) * z ^ 2) z :=
          (((hasDerivAt_pow 3 z).const_mul (k : ℂ)).div_const (3 : ℂ)).congr_deriv
            (by push_cast; ring)
        refine (h1.fun_sub h2).fun_neg.congr_deriv ?_
        simp [k]; ring
    exact ⟨g, fun z _ ↦ (hder z).differentiableAt.differentiableWithinAt, by simp [g],
      fun z _ ↦ hder z⟩
  · let a₂ : ℝ := k / (2 * β)
    let a₁ : ℝ := k - 1 / β - k / β ^ 2
    let aL : ℝ := (1 - β ^ 2) * (β + k) / β ^ 3
    let g : ℂ → ℂ := fun z ↦
      (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (aL : ℂ) * Complex.log (1 + (β : ℂ) * z)
    have hder : ∀ z ∈ ball (0 : ℂ) 1,
        HasDerivAt g (-(((z + (β : ℂ)) / (1 + (β : ℂ) * z)) * (1 - (k : ℂ) * z))) z :=
      fun z hz ↦ by
        have hslit : 1 + (β : ℂ) * z ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          have hnorm : ‖(β : ℂ) * z‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le]
            exact (mul_le_of_le_one_left (norm_nonneg z) hβ1.le).trans_lt
              (mem_ball_zero_iff.mp hz)
          have hre_neg : -((β : ℂ) * z).re ≤ ‖(β : ℂ) * z‖ := by
            simpa using Complex.re_le_norm (-((β : ℂ) * z))
          simp only [add_re, one_re]; linarith
        have h1 := (hasDerivAt_pow 2 z).const_mul (a₂ : ℂ)
        have h2 : HasDerivAt (fun w : ℂ ↦ (a₁ : ℂ) * w) (a₁ : ℂ) z := by
          simpa using (hasDerivAt_id' z).const_mul (a₁ : ℂ)
        have hlin : HasDerivAt (fun w : ℂ ↦ 1 + (β : ℂ) * w) (β : ℂ) z := by
          simpa using ((hasDerivAt_id' z).const_mul (β : ℂ)).const_add (1 : ℂ)
        have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + (β : ℂ) * w))
            ((1 + (β : ℂ) * z)⁻¹ * (β : ℂ)) z := by
          simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp z hlin
        refine ((h1.fun_add h2).fun_add (hlog.const_mul (aL : ℂ))).congr_deriv ?_
        have hden_ne := Complex.slitPlane_ne_zero hslit
        have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
        dsimp only [a₂, a₁, aL]; push_cast; field_simp [hden_ne, hβ_ne]; ring
    exact ⟨g, fun z hz ↦ (hder z hz).differentiableAt.differentiableWithinAt, by simp [g], hder⟩

/-- **Literal Eq. (2.18) disproof (line 395):** for all `δ ≥ 0`, `α ∈ [0, 1)`, and
`β ∈ [0, 1)`, there exists `f ∈ IsHarmonicRestrictedAnalytic δ α β` (globally univalent on
`ball 0 1` when `1 ≤ δ`) whose modulus at every `r ∈ (0, 1)` is strictly smaller than the
paper's literal `+` lower-growth integral. -/
theorem exists_isHarmonicRestrictedAnalytic_not_Veq10bar {δ α β : ℝ} (hδ : 0 ≤ δ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ f : ℂ → ℂ, IsHarmonicRestrictedAnalytic δ α β f ∧
      (1 ≤ δ → Set.InjOn f (Metric.ball (0 : ℂ) 1)) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ‖f (r : ℂ)‖ < ∫ ξ in (0 : ℝ)..r,
          (((2 - α) * (2 : ℝ) ^ (δ - 1) + (1 - α) * ξ) * (1 - β) * (1 - ξ)) /
            ((2 - α) * (2 : ℝ) ^ (δ - 1) * (1 + β * ξ)) := by
  let c : ℝ := (1 - α) / ((2 : ℝ) ^ δ * (2 - α))
  let k : ℝ := (1 - α) / ((2 - α) * (2 : ℝ) ^ (δ - 1))
  have h2c_eq : 2 * c = k := by
    have h2δ : (2 : ℝ) ^ δ ≠ 0 := (rpow_pos_of_pos two_pos δ).ne'
    have h2α : 2 - α ≠ 0 := by linarith
    dsimp only [c, k]; rw [rpow_sub two_pos δ 1, rpow_one]; field_simp [h2δ, h2α]
  have hk_pos : 0 < k := div_pos (sub_pos.mpr hα1)
    (mul_pos (by linarith) (rpow_pos_of_pos two_pos _))
  have hk_le : k ≤ 1 := by
    have hden_pos : 0 < (2 - α) * (2 : ℝ) ^ (δ - 1) :=
      mul_pos (by linarith) (rpow_pos_of_pos two_pos _)
    have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (δ - 1) := by
      have hp := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : (-1 : ℝ) ≤ δ - 1)
      rw [rpow_neg two_pos.le, rpow_one] at hp; linarith
    exact (div_le_one hden_pos).mpr ((show 1 - α ≤ (2 - α) * (1 / 2 : ℝ) by linarith).trans
      (mul_le_mul_of_nonneg_left hhalf (by linarith)))
  let h : ℂ → ℂ := fun z ↦ z - (c : ℂ) * z ^ 2
  have hh_kumar : IsKumarStarlike δ α h := by
    have heq : EqOn (kumarExtremal δ α 2 Real.pi) h (ball 0 1) := fun z _ ↦ by
      rw [kumarExtremal_apply]; dsimp only [h, c]
      rw [mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]; push_cast; ring
    exact (isKumarStarlike_kumarExtremal δ hα0 hα1 le_rfl Real.pi).congr heq
  have hh_deriv : ∀ z : ℂ, HasDerivAt h (1 - (k : ℂ) * z) z := fun z ↦
    ((hasDerivAt_id' z).fun_sub ((hasDerivAt_pow 2 z).const_mul (c : ℂ))).congr_deriv
      (by rw [← h2c_eq]; push_cast; ring)
  obtain ⟨g, hg_diff, hg0, hg_deriv⟩ := exists_extremal_coanalytic hβ0 hβ1
  have hb1 : ‖deriv g 0‖ = β := by
    rw [(hg_deriv 0 (mem_ball_self one_pos)).deriv]; simp [norm_real, Real.norm_of_nonneg hβ0]
  have hsense : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hdh_pos : 0 < ‖deriv h z‖ := by
      rw [(hh_deriv z).deriv]
      have hkz : ‖(k : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
        exact (mul_le_of_le_one_left (norm_nonneg z) hk_le).trans_lt hz1
      have htri := norm_sub_norm_le (1 : ℂ) ((k : ℂ) * z); rw [norm_one] at htri; linarith
    have hmoeb_lt : ‖(z + (β : ℂ)) / (1 + (β : ℂ) * z)‖ < 1 := by
      have hdiff_sq : ‖1 + (β : ℂ) * z‖ ^ 2 - ‖z + (β : ℂ)‖ ^ 2 =
          (1 - β ^ 2) * (1 - ‖z‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, mul_re,
          mul_im, ofReal_re, ofReal_im, one_re, one_im, zero_mul, sub_zero, add_zero]; ring
      have hsq_lt : ‖z + (β : ℂ)‖ ^ 2 < ‖1 + (β : ℂ) * z‖ ^ 2 := by
        have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
        have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        nlinarith
      have hlt := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt
      rwa [norm_div, div_lt_one ((norm_nonneg _).trans_lt hlt)]
    rw [(hg_deriv z hz).deriv, (hh_deriv z).deriv, norm_neg, norm_mul]
    calc ‖(z + (β : ℂ)) / (1 + (β : ℂ) * z)‖ * ‖1 - (k : ℂ) * z‖
        < 1 * ‖1 - (k : ℂ) * z‖ := by
          rw [← (hh_deriv z).deriv]; exact mul_lt_mul_of_pos_right hmoeb_lt hdh_pos
      _ = ‖1 - (k : ℂ) * z‖ := one_mul _
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  have hf : IsHarmonicRestrictedAnalytic δ α β f := isHarmonicRestrictedAnalytic_of_add_conj
    hβ0 hβ1 hh_kumar hg_diff hg0 hb1 hsense (fun _ _ ↦ rfl)
  refine ⟨f, hf, fun hδ1 ↦ hf.injOn_ball hδ1, fun r hr ↦ ?_⟩
  have hre_deriv : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun τ : ℝ ↦ (f (τ : ℂ)).re) (harmonicLowerIntegrand δ α β t) t ∧
        HasDerivAt (fun τ : ℝ ↦ (f (τ : ℂ)).im) 0 t := fun t ht ↦ by
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2.trans_lt hr.2
    have hh_t : HasDerivAt (fun τ : ℝ ↦ h (τ : ℂ)) (((1 - k * t : ℝ) : ℂ)) t := by
      simpa using (hh_deriv (t : ℂ)).comp_ofReal
    have hg_t : HasDerivAt (fun τ : ℝ ↦ g (τ : ℂ))
        (((-(((t + β) / (1 + β * t)) * (1 - k * t)) : ℝ) : ℂ)) t := by
      simpa [k] using (hg_deriv (t : ℂ) ht_ball).comp_ofReal
    have hf_t : HasDerivAt (fun τ : ℝ ↦ f (τ : ℂ))
        ((((1 - k * t : ℝ) : ℂ)) +
          conj (((-((t + β) / (1 + β * t)) * (1 - k * t) : ℝ) : ℂ))) t := by
      simpa [f, Complex.conjCLE_apply] using
        hh_t.fun_add (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hg_t)
    have hre_eq : Complex.reCLM ((((1 - k * t : ℝ) : ℂ)) +
          conj (((-((t + β) / (1 + β * t)) * (1 - k * t) : ℝ) : ℂ))) =
        harmonicLowerIntegrand δ α β t := by
      rw [Complex.reCLM_apply, Complex.conj_ofReal, ← Complex.ofReal_add, Complex.ofReal_re,
        harmonicLowerIntegrand_eq_mul (by linarith) hβ0 ht.1]
      dsimp only [k]; ring
    have him_eq : Complex.imCLM ((((1 - k * t : ℝ) : ℂ)) +
          conj (((-((t + β) / (1 + β * t)) * (1 - k * t) : ℝ) : ℂ))) = 0 := by
      rw [Complex.imCLM_apply, Complex.conj_ofReal, ← Complex.ofReal_add, Complex.ofReal_im]
    exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf_t).congr_deriv hre_eq,
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf_t).congr_deriv him_eq⟩
  have hf_im_r : (f (r : ℂ)).im = 0 := by
    have him := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hre_deriv t (by rwa [uIcc_of_le hr.1.le] at ht)).2)
      (continuousOn_const.intervalIntegrable_of_Icc hr.1.le)
    rw [intervalIntegral.integral_zero] at him
    have hf0 : f 0 = 0 := hf.map_zero
    simp only [Complex.ofReal_zero, hf0, Complex.zero_im, sub_zero] at him
    exact him.symm
  have hf_re_r : (f (r : ℂ)).re = ∫ ξ in (0 : ℝ)..r, harmonicLowerIntegrand δ α β ξ := by
    have hre := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hre_deriv t (by rwa [uIcc_of_le hr.1.le] at ht)).1)
      ((continuousOn_harmonicLowerIntegrand hβ0 hr.1.le).intervalIntegrable_of_Icc hr.1.le)
    have hf0 : f 0 = 0 := hf.map_zero
    simp only [Complex.ofReal_zero, hf0, Complex.zero_re, sub_zero] at hre
    exact hre.symm
  have hnorm_fr : ‖f (r : ℂ)‖ = ∫ ξ in (0 : ℝ)..r, harmonicLowerIntegrand δ α β ξ := by
    have hfr_eq : f (r : ℂ) = ((f (r : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hf_im_r])
    have hpos := integral_harmonicLowerIntegrand_pos hδ hα0 hα1 hβ0 hβ1 hr.1 hr.2.le
    rw [hfr_eq, norm_real, Real.norm_of_nonneg (hf_re_r ▸ hpos.le), hf_re_r]
  rw [hnorm_fr]
  let lit : ℝ → ℝ := fun ξ ↦
    (((2 - α) * (2 : ℝ) ^ (δ - 1) + (1 - α) * ξ) * (1 - β) * (1 - ξ)) /
      ((2 - α) * (2 : ℝ) ^ (δ - 1) * (1 + β * ξ))
  have hlit_cont : ContinuousOn lit (Icc 0 r) := by
    refine ContinuousOn.div
      (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
        continuousOn_const).mul (continuousOn_const.sub continuousOn_id))
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
      fun ξ hξ ↦ (mul_pos (mul_pos (by linarith) (rpow_pos_of_pos two_pos _))
        (by nlinarith [hξ.1])).ne'
  have hsub_eq : ∀ ξ : ℝ, lit ξ - harmonicLowerIntegrand δ α β ξ =
      (2 * (1 - α) * ξ * (1 - β) * (1 - ξ)) /
        ((2 - α) * (2 : ℝ) ^ (δ - 1) * (1 + β * ξ)) := fun ξ ↦ by
    dsimp only [lit]; rw [harmonicLowerIntegrand_apply, ← sub_div]; congr 1; ring
  have hdiff_pos : 0 < ∫ ξ in (0 : ℝ)..r, (lit ξ - harmonicLowerIntegrand δ α β ξ) := by
    refine intervalIntegral.integral_pos hr.1
      (hlit_cont.sub (continuousOn_harmonicLowerIntegrand hβ0 hr.1.le)) ?_
      ⟨r / 2, ⟨by linarith [hr.1], by linarith [hr.1]⟩, ?_⟩
    · intro ξ hξ
      have hden : 0 < (2 - α) * (2 : ℝ) ^ (δ - 1) * (1 + β * ξ) :=
        mul_pos (mul_pos (by linarith) (rpow_pos_of_pos two_pos _)) (by nlinarith [hξ.1])
      rw [hsub_eq ξ]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr hα1.le)) hξ.1.le) (sub_nonneg.mpr hβ1.le))
        (sub_nonneg.mpr (hξ.2.trans hr.2.le))) hden.le
    · have hden : 0 < (2 - α) * (2 : ℝ) ^ (δ - 1) * (1 + β * (r / 2)) :=
        mul_pos (mul_pos (by linarith) (rpow_pos_of_pos two_pos _)) (by nlinarith [hr.1])
      rw [hsub_eq (r / 2)]
      exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hα1))
        (by linarith [hr.1])) (sub_pos.mpr hβ1)) (by linarith [hr.2])) hden
  rw [intervalIntegral.integral_sub (hlit_cont.intervalIntegrable_of_Icc hr.1.le)
    ((continuousOn_harmonicLowerIntegrand hβ0 hr.1.le).intervalIntegrable_of_Icc
      hr.1.le)] at hdiff_pos
  linarith

end LowerGrowthDisproof

/-! ### 4. Literal covering-theorem disproof (Theorem 2.6) -/

section CoveringDisproof

/-- **Literal Theorem 2.6 disproof (lines 451--454):** the explicit univalent mapping
`f z = (z - z^2 / 4) + conj (-z^2 / 2 + z^3 / 6)` belongs to `IsHarmonicRestrictedAnalytic 1 0 0`
and omits `1 / 2` on `ball 0 1`, whereas the literal `+` covering integral is `7 / 12`. -/
theorem exists_isHarmonicRestrictedAnalytic_not_Vthem6 :
    ∃ f : ℂ → ℂ, IsHarmonicRestrictedAnalytic 1 0 0 f ∧
      ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ)
        (∫ ξ in (0 : ℝ)..1,
          (((2 - (0 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) - 1) + (1 - 0) * ξ) * (1 - 0) * (1 - ξ)) /
            ((2 - 0) * (2 : ℝ) ^ ((1 : ℝ) - 1) * (1 + 0 * ξ))) ∧
      ((1 / 2 : ℝ) : ℂ) ∉ f '' Metric.ball (0 : ℂ) 1 := by
  let h : ℂ → ℂ := fun z ↦ z - z ^ 2 / 4
  let g : ℂ → ℂ := fun z ↦ -(z ^ 2 / 2) + z ^ 3 / 6
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  have hh_kumar : IsKumarStarlike 1 0 h := by
    have heq : EqOn (kumarExtremal 1 0 2 Real.pi) h (ball 0 1) := fun z _ ↦ by
      rw [kumarExtremal_apply]; dsimp only [h]
      rw [mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]; norm_num; ring
    exact (isKumarStarlike_kumarExtremal 1 le_rfl zero_lt_one le_rfl Real.pi).congr heq
  have hh_deriv : ∀ z : ℂ, HasDerivAt h (1 - z / 2) z := fun z ↦
    (hasDerivAt_id' z).fun_sub (((hasDerivAt_pow 2 z).div_const (4 : ℂ)).congr_deriv (by ring))
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (-z * (1 - z / 2)) z := fun z ↦ by
    have h1 := ((hasDerivAt_pow 2 z).div_const (2 : ℂ)).fun_neg.congr_deriv
      (by push_cast; ring : -(((2 : ℕ) : ℂ) * z ^ (2 - 1) / 2) = -z)
    have h2 := ((hasDerivAt_pow 3 z).div_const (6 : ℂ)).congr_deriv
      (by push_cast; ring : ((3 : ℕ) : ℂ) * z ^ (3 - 1) / 6 = z ^ 2 / 2)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hsense : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ := fun z hz ↦ by
    rw [(hg_deriv z).deriv, (hh_deriv z).deriv, norm_mul, norm_neg]
    have hdh_pos : 0 < ‖1 - z / 2‖ := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have htri := norm_sub_norm_le (1 : ℂ) (z / 2)
      rw [norm_one, norm_div, Complex.norm_ofNat] at htri; linarith
    exact mul_lt_of_lt_one_left hdh_pos (mem_ball_zero_iff.mp hz)
  have hf : IsHarmonicRestrictedAnalytic 1 0 0 f :=
    isHarmonicRestrictedAnalytic_of_add_conj le_rfl zero_lt_one hh_kumar
      (fun z _ ↦ (hg_deriv z).differentiableAt.differentiableWithinAt) (by simp [g])
      (by rw [(hg_deriv 0).deriv]; simp) hsense (fun _ _ ↦ rfl)
  have hint_eq : (∫ ξ in (0 : ℝ)..1,
      (((2 - (0 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) - 1) + (1 - 0) * ξ) * (1 - 0) * (1 - ξ)) /
        ((2 - 0) * (2 : ℝ) ^ ((1 : ℝ) - 1) * (1 + 0 * ξ))) = 7 / 12 := by
    let P : ℝ → ℝ := fun x ↦ x - x ^ 2 / 4 - x ^ 3 / 6
    have hP_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt P
        ((((2 - (0 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) - 1) + (1 - 0) * x) * (1 - 0) * (1 - x)) /
          ((2 - 0) * (2 : ℝ) ^ ((1 : ℝ) - 1) * (1 + 0 * x))) x := fun x _ ↦ by
      refine (((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 4)).fun_sub
        ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv ?_
      norm_num; ring
    have hint_integrand : IntervalIntegrable (fun ξ : ℝ ↦
        (((2 - (0 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) - 1) + (1 - 0) * ξ) * (1 - 0) * (1 - ξ)) /
          ((2 - 0) * (2 : ℝ) ^ ((1 : ℝ) - 1) * (1 + 0 * ξ))) volume 0 1 := by
      have heq : (fun ξ : ℝ ↦
          (((2 - (0 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) - 1) + (1 - 0) * ξ) * (1 - 0) * (1 - ξ)) /
            ((2 - 0) * (2 : ℝ) ^ ((1 : ℝ) - 1) * (1 + 0 * ξ))) =
          fun ξ : ℝ ↦ (2 + ξ) * (1 - ξ) / 2 := by ext ξ; norm_num
      rw [heq]
      exact ((((continuous_const.add continuous_id).mul
        (continuous_const.sub continuous_id)).div_const 2).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hint_integrand]
    norm_num [P]
  have hball : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ)
      (∫ ξ in (0 : ℝ)..1,
        (((2 - (0 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) - 1) + (1 - 0) * ξ) * (1 - 0) * (1 - ξ)) /
          ((2 - 0) * (2 : ℝ) ^ ((1 : ℝ) - 1) * (1 + 0 * ξ))) := by
    rw [hint_eq, mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hnot : ((1 / 2 : ℝ) : ℂ) ∉ f '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hfz⟩
    have hf_conj : f (conj z) = conj (f z) := by
      dsimp only [f, h, g]
      simp only [map_add, map_sub, map_neg, map_div₀, map_pow, Complex.conj_conj, map_ofNat]
    have hconj_z : conj z = z := (hf.injOn_ball le_rfl)
      (by simpa [mem_ball_zero_iff, Complex.norm_conj] using hz) hz
      (by rw [hf_conj, hfz, Complex.conj_ofReal])
    let x : ℝ := z.re
    have hzx : z = (x : ℂ) := Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj_z])
    have hx_lt1 : x < 1 := (abs_lt.mp (by
      simpa [mem_ball_zero_iff, hzx, norm_real, Real.norm_eq_abs] using hz)).2
    have hfx_eq : f (x : ℂ) = ((x - 3 / 4 * x ^ 2 + 1 / 6 * x ^ 3 : ℝ) : ℂ) := by
      dsimp only [f, h, g]
      simp only [map_add, map_neg, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal]
      push_cast; ring
    rw [hzx, hfx_eq] at hfz
    have hreal : x - 3 / 4 * x ^ 2 + 1 / 6 * x ^ 3 = 1 / 2 := Complex.ofReal_injective hfz
    have hid : 5 / 12 - (x - 3 / 4 * x ^ 2 + 1 / 6 * x ^ 3) =
        (1 - x) ^ 2 * (5 / 12 - x / 6) := by ring
    have hpos : 0 < (1 - x) ^ 2 * (5 / 12 - x / 6) :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr hx_lt1)) (by linarith)
    linarith
  exact ⟨f, hf, hball, hnot⟩

end CoveringDisproof

end Papers.arxiv_1809_05251
