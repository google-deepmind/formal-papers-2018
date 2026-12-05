module

public import PaperLib.Analysis.HarmonicMapping.Normal
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Definitions and Analytic/Harmonic Classes for `arXiv:1809.05251v1`

Formalizes the foundational classes and canonical decompositions from Section 1
(lines 62--74) of B. K. Chinhara, P. Gochhayat, and S. Maharana, *"A subclass of harmonic univalent
mappings with a restricted analytic part"*, `arXiv:1809.05251v1`:

1. **Kumar's analytic subclass $\mathcal{S}^\delta[\alpha]$ (`IsKumarStarlike`)**:
   normalized analytic functions $h(z) = z + \sum_{n=2}^\infty a_n z^n$ on $\mathbb{D}$ with
   $0 \le \alpha < 1$, $\delta \in \mathbb{R}$, and convergent coefficient series satisfying
   $\sum_{n=2}^\infty n^\delta \frac{n - \alpha}{1 - \alpha} |a_n| \le 1$, together with
   antitonicity in $\delta$, inclusion into `Complex.IsStarlikeOfOrder α` and `Complex.IsSchlicht`
   for $\delta \ge 0$, and inclusion into `Complex.IsConvexOfOrder α` for $\delta \ge 1$.
2. **Locally univalent sense-preserving harmonic mappings $\mathcal{H}$ and univalent classes
   $\mathcal{S}_{\mathcal{H}}, \mathcal{S}_{\mathcal{H}}^0$**: canonical representation
   $f = h + \overline{g}$ on $\mathbb{D}$ with $g(0) = 0$ (`IsSensePreservingHarmonic`,
   `harmonicAnalyticPart`, `harmonicCoanalyticPart`, `secondDilatation`, `IsHarmonicSchlicht`,
   `IsHarmonicSchlichtZero`).

## Main declarations

* `Papers.arxiv_1809_05251.kumarStarlikeWeight`, `Papers.arxiv_1809_05251.IsKumarStarlike`,
  `Papers.arxiv_1809_05251.IsKumarStarlike.anti_delta`,
  `Papers.arxiv_1809_05251.IsKumarStarlike.isStarlikeOfOrder`,
  `Papers.arxiv_1809_05251.IsKumarStarlike.isSchlicht`,
  `Papers.arxiv_1809_05251.IsKumarStarlike.isConvexOfOrder`: Kumar's analytic subclass
  $\mathcal{S}^\delta[\alpha]$ and its geometric inclusions.
* `Papers.arxiv_1809_05251.IsSensePreservingHarmonic`,
  `Papers.arxiv_1809_05251.harmonicAnalyticPart`,
  `Papers.arxiv_1809_05251.harmonicCoanalyticPart`,
  `Papers.arxiv_1809_05251.secondDilatation`,
  `Papers.arxiv_1809_05251.IsHarmonicSchlicht`,
  `Papers.arxiv_1809_05251.IsHarmonicSchlichtZero`: canonical representation Eq. (1.1),
  second complex dilatation $w = g' / h'$, and Clunie--Sheil-Small harmonic schlicht classes.

## Source correspondence

* Section 1 (lines 62--64): `kumarStarlikeWeight`, `IsKumarStarlike`,
  `IsKumarStarlike.anti_delta`, `IsKumarStarlike.isStarlikeOfOrder`, `IsKumarStarlike.isSchlicht`,
  `IsKumarStarlike.isConvexOfOrder`.
* Eq. (1.1) (lines 65--74): `IsSensePreservingHarmonic`, `harmonicAnalyticPart`,
  `harmonicCoanalyticPart`, `secondDilatation`, `IsHarmonicSchlicht`, `IsHarmonicSchlichtZero`.

## Formalization Notes

* Line 73 contains a minor typographical slip writing `a_1 = 0` instead of `a_1 = 1` when restating
  the coefficients of $f \in \mathcal{S}_{\mathcal{H}}^0 \subset \mathcal{S}_{\mathcal{H}}$; the
  defining sentence on line 72 (`the subclass of \mathcal{S}_{\mathcal{H}} for which g'(0) = 0`)
  fixes $h'(0) = a_1 = 1$, which `IsHarmonicSchlichtZero` follows directly.
-/

@[expose] public section

namespace Papers.arxiv_1809_05251

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### 1. Kumar's analytic subclass $\mathcal{S}^\delta[\alpha]$ -/

section KumarStarlike

/-- Coefficient weight $n^\delta \frac{n - \alpha}{1 - \alpha}$ appearing in Kumar's analytic class
$\mathcal{S}^\delta[\alpha]$. -/
noncomputable def kumarStarlikeWeight (δ α : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ δ * ((n : ℝ) - α) / (1 - α)

/-- Unfolding lemma for `kumarStarlikeWeight`. -/
lemma kumarStarlikeWeight_def (δ α : ℝ) (n : ℕ) :
    kumarStarlikeWeight δ α n = (n : ℝ) ^ δ * ((n : ℝ) - α) / (1 - α) := rfl

/-- Pointwise evaluation of `kumarStarlikeWeight`. -/
@[simp, grind =]
lemma kumarStarlikeWeight_apply (δ α : ℝ) (n : ℕ) :
    kumarStarlikeWeight δ α n = (n : ℝ) ^ δ * ((n : ℝ) - α) / (1 - α) := rfl

/-- For `α < 1` and `n ≥ 2`, `kumarStarlikeWeight δ α n` is strictly positive. -/
lemma kumarStarlikeWeight_pos {δ α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n) :
    0 < kumarStarlikeWeight δ α n := by
  rw [kumarStarlikeWeight_apply]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hnum : 0 < (n : ℝ) - α := by linarith
  have hden : 0 < 1 - α := by linarith
  exact div_pos (mul_pos (rpow_pos_of_pos hn_pos δ) hnum) hden

/-- Monotonicity of `kumarStarlikeWeight δ α n` in `δ` for `α < 1` and `n ≥ 2`. -/
lemma kumarStarlikeWeight_mono_delta {δ₁ δ₂ α : ℝ} (hδ : δ₁ ≤ δ₂) (hα1 : α < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    kumarStarlikeWeight δ₁ α n ≤ kumarStarlikeWeight δ₂ α n := by
  rw [kumarStarlikeWeight_apply, kumarStarlikeWeight_apply]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnum : 0 ≤ (n : ℝ) - α := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : 0 ≤ 1 - α := by linarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn1 hδ) hnum) hden

/-- **Kumar's analytic subclass $\mathcal{S}^\delta[\alpha]$ (1987):** a function `h : ℂ → ℂ`
belongs to $\mathcal{S}^\delta[\alpha]$ if $0 \le \alpha < 1$, `h ∈ IsNormalizedAnalytic`
($h(0) = 0$, $h'(0) = 1$, holomorphic on $\mathbb{D}$), the weighted Taylor coefficient series
$\sum_{m=0}^\infty (m+2)^\delta \frac{m+2-\alpha}{1-\alpha} |a_{m+2}|$ is summable (guarding
Mathlib's totalized `tsum` default), and its sum is at most `1`. -/
def IsKumarStarlike (δ α : ℝ) (h : ℂ → ℂ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ IsNormalizedAnalytic h ∧
    Summable (fun m : ℕ ↦ kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) ∧
    (∑' m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) ≤ 1

/-- Definitional unfolding of `IsKumarStarlike`. -/
lemma isKumarStarlike_def {δ α : ℝ} {h : ℂ → ℂ} :
    IsKumarStarlike δ α h ↔
      0 ≤ α ∧ α < 1 ∧ IsNormalizedAnalytic h ∧
        Summable (fun m : ℕ ↦ kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) ∧
        (∑' m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) ≤ 1 := Iff.rfl

/-- Characterization of `IsKumarStarlike`. -/
@[simp, grind =]
lemma isKumarStarlike_iff {δ α : ℝ} {h : ℂ → ℂ} :
    IsKumarStarlike δ α h ↔
      0 ≤ α ∧ α < 1 ∧ IsNormalizedAnalytic h ∧
        Summable (fun m : ℕ ↦ kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) ∧
        (∑' m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) ≤ 1 := Iff.rfl

/-- Projection `0 ≤ α` from `IsKumarStarlike δ α h`. -/
lemma IsKumarStarlike.alpha_nonneg {δ α : ℝ} {h : ℂ → ℂ} (hh : IsKumarStarlike δ α h) :
    0 ≤ α := hh.1

/-- Projection `α < 1` from `IsKumarStarlike δ α h`. -/
lemma IsKumarStarlike.alpha_lt_one {δ α : ℝ} {h : ℂ → ℂ} (hh : IsKumarStarlike δ α h) :
    α < 1 := hh.2.1

/-- Projection `IsNormalizedAnalytic h` from `IsKumarStarlike δ α h`. -/
lemma IsKumarStarlike.isNormalizedAnalytic {δ α : ℝ} {h : ℂ → ℂ} (hh : IsKumarStarlike δ α h) :
    IsNormalizedAnalytic h := hh.2.2.1

/-- Projection of series summability from `IsKumarStarlike δ α h`. -/
lemma IsKumarStarlike.summable {δ α : ℝ} {h : ℂ → ℂ} (hh : IsKumarStarlike δ α h) :
    Summable (fun m : ℕ ↦ kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) :=
  hh.2.2.2.1

/-- Projection of the coefficient-sum bound `≤ 1` from `IsKumarStarlike δ α h`. -/
lemma IsKumarStarlike.tsum_le_one {δ α : ℝ} {h : ℂ → ℂ} (hh : IsKumarStarlike δ α h) :
    (∑' m : ℕ, kumarStarlikeWeight δ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) ≤ 1 :=
  hh.2.2.2.2

/-- Congruence of `IsKumarStarlike` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem IsKumarStarlike.congr {δ α : ℝ} {h₁ h₂ : ℂ → ℂ} (hh : IsKumarStarlike δ α h₁)
    (heq : EqOn h₁ h₂ (ball 0 1)) : IsKumarStarlike δ α h₂ := by
  have hev : h₁ =ᶠ[𝓝 (0 : ℂ)] h₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have htc : ∀ n : ℕ, taylorCoeffZero h₁ n = taylorCoeffZero h₂ n := fun n ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
  refine ⟨hh.1, hh.2.1, hh.isNormalizedAnalytic.congr heq, ?_, ?_⟩
  · simpa only [← htc] using hh.summable
  · simpa only [← htc] using hh.tsum_le_one

/-- Positive witness: the identity map belongs to `IsKumarStarlike δ α` for every `δ ∈ ℝ` and
`α ∈ [0, 1)`. -/
theorem isKumarStarlike_id (δ : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsKumarStarlike δ α id := by
  have htc : ∀ m : ℕ, taylorCoeffZero (id : ℂ → ℂ) (m + 2) = 0 := fun m ↦ by
    rw [taylorCoeffZero_def, iteratedDeriv_id]
    simp
  refine ⟨hα0, hα1, isNormalizedAnalytic_id, ?_, ?_⟩
  · simp [htc]
  · simp [htc]

/-- **Antitonicity of $\mathcal{S}^\delta[\alpha]$ in $\delta$:** if `δ₁ ≤ δ₂`, then
`IsKumarStarlike δ₂ α h` implies `IsKumarStarlike δ₁ α h`. -/
theorem IsKumarStarlike.anti_delta {δ₁ δ₂ α : ℝ} (hδ : δ₁ ≤ δ₂) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ₂ α h) : IsKumarStarlike δ₁ α h := by
  have hle : ∀ m : ℕ,
      kumarStarlikeWeight δ₁ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ ≤
        kumarStarlikeWeight δ₂ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ := fun m ↦
    mul_le_mul_of_nonneg_right
      (kumarStarlikeWeight_mono_delta hδ hh.alpha_lt_one (by omega)) (norm_nonneg _)
  have hnn : ∀ m : ℕ, 0 ≤ kumarStarlikeWeight δ₁ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ :=
    fun m ↦ mul_nonneg (kumarStarlikeWeight_pos hh.alpha_lt_one (by omega)).le (norm_nonneg _)
  have hsum₁ : Summable (fun m : ℕ ↦
      kumarStarlikeWeight δ₁ α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) :=
    Summable.of_nonneg_of_le hnn hle hh.summable
  exact ⟨hh.alpha_nonneg, hh.alpha_lt_one, hh.isNormalizedAnalytic, hsum₁,
    (Summable.tsum_le_tsum hle hsum₁ hh.summable).trans hh.tsum_le_one⟩

/-- Shifted Taylor expansion of `h` and `z * deriv h z` on `Metric.ball (0 : ℂ) 1` for any
`h ∈ IsNormalizedAnalytic`. -/
lemma hasSum_sub_id_and_mul_deriv_of_isNormalizedAnalytic {h : ℂ → ℂ}
    (hh : IsNormalizedAnalytic h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦ taylorCoeffZero h (m + 2) * z ^ (m + 2)) (h z - z) ∧
      HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℂ) * taylorCoeffZero h (m + 2) * z ^ (m + 2))
        (z * deriv h z - z) := by
  have htc0 : taylorCoeffZero h 0 = 0 := by rw [taylorCoeffZero_zero, hh.map_zero]
  have htc1 : taylorCoeffZero h 1 = 1 := by rw [taylorCoeffZero_one, hh.deriv_zero]
  have hsum_h := hasSum_taylorCoeffZero_mul_pow hh.differentiableOn hz
  have h1 : HasSum (fun m : ℕ ↦ taylorCoeffZero h (m + 2) * z ^ (m + 2)) (h z - z) := by
    rw [← hasSum_nat_add_iff' 2] at hsum_h
    simpa [Finset.sum_range_succ, htc0, htc1] using hsum_h
  have hderiv_diff : DifferentiableOn ℂ (deriv h) (ball 0 1) :=
    hh.differentiableOn.deriv isOpen_ball
  have htc_deriv : ∀ n : ℕ, taylorCoeffZero (deriv h) n =
      ((n + 1 : ℕ) : ℂ) * taylorCoeffZero h (n + 1) := fun n ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hfac_ne, hn1_ne]
  have hsum_d := (hasSum_taylorCoeffZero_mul_pow hderiv_diff hz).mul_left z
  have hsum_zd : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero h (n + 1) * z ^ (n + 1))
      (z * deriv h z) := by
    refine hsum_d.congr_fun fun n ↦ ?_
    rw [htc_deriv n, pow_succ]
    ring
  have h2 : HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℂ) * taylorCoeffZero h (m + 2) * z ^ (m + 2))
      (z * deriv h z - z) := by
    rw [← hasSum_nat_add_iff' 1] at hsum_zd
    have hsum_zd' : HasSum
        (fun m : ℕ ↦ ((m + 1 + 1 : ℕ) : ℂ) * taylorCoeffZero h (m + 1 + 1) * z ^ (m + 1 + 1))
        (z * deriv h z - z) := by
      simpa [Finset.sum_range_one, htc1] using hsum_zd
    exact hsum_zd'
  exact ⟨h1, h2⟩

/-- Core starlike-of-order-`α` criterion from $\sum_{m=0}^\infty \frac{m + 2 - \alpha}{1 - \alpha}
|a_{m+2}| \le 1$ (`IsKumarStarlike 0 α h`). -/
private lemma isStarlikeOfOrder_of_isKumarStarlike_zero {α : ℝ} {h : ℂ → ℂ}
    (hh : IsKumarStarlike 0 α h) : IsStarlikeOfOrder α h := by
  have hα1 : α < 1 := hh.alpha_lt_one
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hwt0 : ∀ m : ℕ,
      (1 - α) * (kumarStarlikeWeight 0 α (m + 2) * ‖taylorCoeffZero h (m + 2)‖) =
        (((m + 2 : ℕ) : ℝ) - α) * ‖taylorCoeffZero h (m + 2)‖ := fun m ↦ by
    rw [kumarStarlikeWeight_apply, rpow_zero, one_mul]
    field_simp [h1α.ne']
  have hsum_wt : Summable (fun m : ℕ ↦ (((m + 2 : ℕ) : ℝ) - α) * ‖taylorCoeffZero h (m + 2)‖) :=
    (hh.summable.mul_left (1 - α)).congr hwt0
  have htsum_wt : (∑' m : ℕ, (((m + 2 : ℕ) : ℝ) - α) * ‖taylorCoeffZero h (m + 2)‖) ≤ 1 - α := by
    have hmul := mul_le_mul_of_nonneg_left hh.tsum_le_one h1α.le
    rw [← tsum_mul_left, mul_one] at hmul
    exact (tsum_congr fun m ↦ (hwt0 m).symm).trans_le hmul
  have hsum_a : Summable (fun m : ℕ ↦ ‖taylorCoeffZero h (m + 2)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hsum_wt.mul_left (1 - α)⁻¹)
    have hm : 1 - α ≤ ((m + 2 : ℕ) : ℝ) - α := by
      have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
      linarith
    have hmul := mul_le_mul_of_nonneg_right hm (norm_nonneg (taylorCoeffZero h (m + 2)))
    exact (le_inv_mul_iff₀ h1α).mpr hmul
  have hsum_na : Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) := by
    have hs := hsum_wt.add (hsum_a.mul_left α)
    refine hs.congr fun m ↦ by ring
  refine hh.isNormalizedAnalytic.isStarlikeOfOrder_of_re_mul_deriv_div_gt hα1 ?_
  intro z hz hz0 hhz0
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨hsum_hz, hsum_zhd⟩ :=
    hasSum_sub_id_and_mul_deriv_of_isNormalizedAnalytic hh.isNormalizedAnalytic hz
  have hdiff_sum :
      HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * taylorCoeffZero h (m + 2) * z ^ (m + 2))
        (z * deriv h z - h z) := by
    have hsub := hsum_zhd.sub hsum_hz
    rw [show z * deriv h z - z - (h z - z) = z * deriv h z - h z by ring] at hsub
    refine hsub.congr_fun fun m ↦ ?_
    push_cast
    ring
  have hnorm_num : ‖z * deriv h z - h z‖ ≤
      ‖z‖ * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖ := by
    have hsum_norm : Summable (fun m : ℕ ↦
        ‖((m + 1 : ℕ) : ℂ) * taylorCoeffZero h (m + 2) * z ^ (m + 2)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hsum_na.mul_left ‖z‖)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, pow_succ']
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      have hz_pow : ‖z‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
      calc ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖ * (‖z‖ * ‖z‖ ^ (m + 1))
          ≤ ((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖ * (‖z‖ * 1) := by
            gcongr
        _ = ‖z‖ * (((m + 2 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) := by ring
    have h1 := norm_tsum_le_tsum_norm hsum_norm
    rw [hdiff_sum.tsum_eq] at h1
    have hsum_rhs : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun m ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + 1)) (norm_nonneg _))
        hsum_na
    refine h1.trans ?_
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hsum_norm (hsum_rhs.mul_left ‖z‖)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, pow_succ']
    have hz_pow : ‖z‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
    calc ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖ * (‖z‖ * ‖z‖ ^ (m + 1))
        ≤ ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖ * (‖z‖ * 1) := by gcongr
      _ = ‖z‖ * (((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) := by ring
  have hnorm_sub : ‖h z - z‖ < ‖z‖ * ∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖ ∨
      (∀ m : ℕ, taylorCoeffZero h (m + 2) = 0) := by
    by_cases hall : ∀ m : ℕ, taylorCoeffZero h (m + 2) = 0
    · exact Or.inr hall
    · left
      push Not at hall
      obtain ⟨m₀, hm₀⟩ := hall
      have hsum_norm : Summable (fun m : ℕ ↦ ‖taylorCoeffZero h (m + 2) * z ^ (m + 2)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (hsum_a.mul_left ‖z‖)
        rw [norm_mul, norm_pow, pow_succ']
        have hz_pow : ‖z‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
        calc ‖taylorCoeffZero h (m + 2)‖ * (‖z‖ * ‖z‖ ^ (m + 1))
            ≤ ‖taylorCoeffZero h (m + 2)‖ * (‖z‖ * 1) := by gcongr
          _ = ‖z‖ * ‖taylorCoeffZero h (m + 2)‖ := by ring
      have h1 := norm_tsum_le_tsum_norm hsum_norm
      rw [hsum_hz.tsum_eq] at h1
      refine h1.trans_lt ?_
      rw [← tsum_mul_left]
      refine Summable.tsum_lt_tsum (i := m₀) (fun m ↦ ?_) ?_ hsum_norm (hsum_a.mul_left ‖z‖)
      · rw [norm_mul, norm_pow, pow_succ']
        have hz_pow : ‖z‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
        calc ‖taylorCoeffZero h (m + 2)‖ * (‖z‖ * ‖z‖ ^ (m + 1))
            ≤ ‖taylorCoeffZero h (m + 2)‖ * (‖z‖ * 1) := by gcongr
          _ = ‖z‖ * ‖taylorCoeffZero h (m + 2)‖ := by ring
      · rw [norm_mul, norm_pow, pow_succ']
        have hz_pow : ‖z‖ ^ (m₀ + 1) < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero m₀)
        have ha_pos : 0 < ‖taylorCoeffZero h (m₀ + 2)‖ := norm_pos_iff.mpr hm₀
        calc ‖taylorCoeffZero h (m₀ + 2)‖ * (‖z‖ * ‖z‖ ^ (m₀ + 1))
            < ‖taylorCoeffZero h (m₀ + 2)‖ * (‖z‖ * 1) := by gcongr
          _ = ‖z‖ * ‖taylorCoeffZero h (m₀ + 2)‖ := by ring
  rcases hnorm_sub with hlt_sub | hall0
  · have hhz_lb : ‖z‖ * (1 - ∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖) < ‖h z‖ := by
      have htri : ‖z‖ - ‖h z - z‖ ≤ ‖h z‖ := by
        have := norm_sub_norm_le z (z - h z)
        simpa [norm_sub_rev] using this
      linarith
    have hcomb : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) +
        (1 - α) * (∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖) ≤ 1 - α := by
      have hsum_m1 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun m ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + 1))
            (norm_nonneg _))
          hsum_na
      rw [← tsum_mul_left, ← hsum_m1.tsum_add (hsum_a.mul_left (1 - α))]
      refine (le_of_eq ?_).trans htsum_wt
      refine tsum_congr fun m ↦ ?_
      push_cast
      ring
    have hquot_lt : ‖z * deriv h z / h z - 1‖ < 1 - α := by
      have hdiv_eq : z * deriv h z / h z - 1 = (z * deriv h z - h z) / h z := by
        field_simp [hhz0]
      rw [hdiv_eq, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hhz0)]
      have hmul_z : ‖z‖ * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (m + 2)‖) ≤
          ‖z‖ * ((1 - α) * (1 - ∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hz_pos.le
        linarith
      have hstrict : ‖z‖ * ((1 - α) * (1 - ∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖)) <
          (1 - α) * ‖h z‖ := by
        calc ‖z‖ * ((1 - α) * (1 - ∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖))
            = (1 - α) * (‖z‖ * (1 - ∑' m : ℕ, ‖taylorCoeffZero h (m + 2)‖)) := by ring
          _ < (1 - α) * ‖h z‖ := mul_lt_mul_of_pos_left hhz_lb h1α
      exact (hnorm_num.trans hmul_z).trans_lt hstrict
    have hre := Complex.re_le_norm (1 - z * deriv h z / h z)
    rw [norm_sub_rev, sub_re, one_re] at hre
    linarith
  · have hhz_eq : h z = z := sub_eq_zero.mp (by
      have := hsum_hz.tsum_eq
      simp [hall0] at this
      exact this.symm)
    have hzhd_eq : z * deriv h z = z := sub_eq_zero.mp (by
      have := hsum_zhd.tsum_eq
      simp [hall0] at this
      exact this.symm)
    rw [hhz_eq, hzhd_eq, div_self hz0, one_re]
    exact hα1

/-- **Starlikeness of order $\alpha$ for $\delta \ge 0$ (Kumar 1987 / Fact (iii)):** every
`h ∈ IsKumarStarlike δ α` with `0 ≤ δ` belongs to `Complex.IsStarlikeOfOrder α`. -/
theorem IsKumarStarlike.isStarlikeOfOrder {δ α : ℝ} (hδ : 0 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) : IsStarlikeOfOrder α h :=
  isStarlikeOfOrder_of_isKumarStarlike_zero (hh.anti_delta hδ)

/-- **Univalence (`IsSchlicht`) for $\delta \ge 0$:** every `h ∈ IsKumarStarlike δ α` with `0 ≤ δ`
is univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem IsKumarStarlike.isSchlicht {δ α : ℝ} (hδ : 0 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) : IsSchlicht h :=
  (hh.isStarlikeOfOrder hδ).isSchlicht hh.alpha_nonneg

/-- **Convexity of order $\alpha$ for $\delta \ge 1$ (Kumar 1987 / Fact (i)):** every
`h ∈ IsKumarStarlike δ α` with `1 ≤ δ` belongs to `Complex.IsConvexOfOrder α`. -/
theorem IsKumarStarlike.isConvexOfOrder {δ α : ℝ} (hδ : 1 ≤ δ) {h : ℂ → ℂ}
    (hh : IsKumarStarlike δ α h) : IsConvexOfOrder α h := by
  have hh1 : IsKumarStarlike 1 α h := hh.anti_delta hδ
  rw [isConvexOfOrder_iff_isStarlikeOfOrder]
  refine ⟨hh1.isNormalizedAnalytic, ?_⟩
  let G : ℂ → ℂ := fun z ↦ z * deriv h z
  have hG_norm : IsNormalizedAnalytic G := by
    rw [← isNormalizedHolomorphicOn_ball_iff]
    have hf1 : DifferentiableOn ℂ (deriv h) (ball 0 1) :=
      hh1.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hG_at0 : HasDerivAt G (deriv h 0) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul
        (hf1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    exact ⟨differentiableOn_id.mul hf1, by simp [G],
      hG_at0.deriv.trans hh1.isNormalizedAnalytic.deriv_zero⟩
  have hG_tc : ∀ m : ℕ, taylorCoeffZero G (m + 2) =
      ((m + 2 : ℕ) : ℂ) * taylorCoeffZero h (m + 2) := fun m ↦ by
    let b : ℕ → ℂ := fun n ↦ match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => ((k + 2 : ℕ) : ℂ) * taylorCoeffZero h (k + 2)
    have hsumG : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b n * z ^ n) (G z) := fun z hz ↦ by
      have h2 := (hasSum_sub_id_and_mul_deriv_of_isNormalizedAnalytic hh1.isNormalizedAnalytic hz).2
      rw [← hasSum_nat_add_iff' (f := fun n : ℕ ↦ b n * z ^ n) 2]
      simpa [Finset.sum_range_succ, b, G] using h2
    exact taylorCoeffZero_eq_of_hasSum_on_ball hsumG (m + 2)
  have hwt_eq : ∀ m : ℕ,
      kumarStarlikeWeight 0 α (m + 2) * ‖taylorCoeffZero G (m + 2)‖ =
        kumarStarlikeWeight 1 α (m + 2) * ‖taylorCoeffZero h (m + 2)‖ := fun m ↦ by
    rw [hG_tc m, norm_mul, Complex.norm_natCast, kumarStarlikeWeight_apply,
      kumarStarlikeWeight_apply, rpow_zero, rpow_one]
    ring
  have hG_kumar : IsKumarStarlike 0 α G :=
    ⟨hh1.alpha_nonneg, hh1.alpha_lt_one, hG_norm,
      hh1.summable.congr fun m ↦ (hwt_eq m).symm,
      (tsum_congr hwt_eq).trans_le hh1.tsum_le_one⟩
  exact hG_kumar.isStarlikeOfOrder le_rfl

end KumarStarlike

/-! ### 2. Sense-preserving harmonic mappings $\mathcal{H}$, canonical parts, and dilatation -/

section CanonicalHarmonicClass

/-- **Locally univalent sense-preserving planar harmonic mappings $\mathcal{H}$ on $\mathbb{D}$:**
`f : ℂ → ℂ` is harmonic on neighborhoods of `Metric.ball (0 : ℂ) 1` and sense-preserving
(`0 < complexJacobian f z`, equivalently `‖∂_{\bar z} f(z)‖ < ‖∂_z f(z)‖`) throughout
`Metric.ball (0 : ℂ) 1`. By Lewy's theorem
(`Complex.exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero`), sense-preservation on
$\mathbb{D}$ implies local univalence everywhere on $\mathbb{D}$. -/
def IsSensePreservingHarmonic (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ IsSensePreservingOn f (ball (0 : ℂ) 1)

/-- Unfolding lemma for `IsSensePreservingHarmonic`. -/
lemma isSensePreservingHarmonic_def {f : ℂ → ℂ} :
    IsSensePreservingHarmonic f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ IsSensePreservingOn f (ball (0 : ℂ) 1) := Iff.rfl

/-- Characterization of `IsSensePreservingHarmonic`. -/
@[simp, grind =]
lemma isSensePreservingHarmonic_iff {f : ℂ → ℂ} :
    IsSensePreservingHarmonic f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ IsSensePreservingOn f (ball (0 : ℂ) 1) := Iff.rfl

/-- Local univalence of every mapping in `IsSensePreservingHarmonic` at each point of
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSensePreservingHarmonic.locally_injOn {f : ℂ → ℂ} (hf : IsSensePreservingHarmonic f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ U ∈ 𝓝 z, IsOpen U ∧ Set.InjOn f U :=
  exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero (hf.1 z hz)
    ((isSensePreservingOn_iff_complexJacobian_pos.mp hf.2 z hz).ne')

/-- Canonical analytic part `h` of a harmonic mapping `f` on `Metric.ball (0 : ℂ) 1` with the
normalization `g 0 = 0` (Eq. (1.1)), returning `0` if `f` is not harmonic on `ball 0 1`. -/
noncomputable def harmonicAnalyticPart (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : HarmonicOnNhd f (ball (0 : ℂ) 1) then
    (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose
  else 0

/-- Canonical co-analytic part `g` of a harmonic mapping `f` on `Metric.ball (0 : ℂ) 1` normalized
by `g 0 = 0` (Eq. (1.1)), returning `0` if `f` is not harmonic on `ball 0 1`. -/
noncomputable def harmonicCoanalyticPart (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : HarmonicOnNhd f (ball (0 : ℂ) 1) then
    (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose_spec.choose
  else 0

/-- Specification of `harmonicAnalyticPart` and `harmonicCoanalyticPart` for any harmonic mapping
on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicAnalyticPart_spec {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (harmonicAnalyticPart f) (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (harmonicCoanalyticPart f) (ball (0 : ℂ) 1) ∧
      harmonicCoanalyticPart f 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        f z = harmonicAnalyticPart f z + conj (harmonicCoanalyticPart f z) := by
  classical
  dsimp only [harmonicAnalyticPart, harmonicCoanalyticPart]
  rw [dite_eq_left hf, dite_eq_left hf]
  exact (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose_spec.choose_spec

/-- Uniqueness of `harmonicAnalyticPart` and `harmonicCoanalyticPart` on `Metric.ball (0 : ℂ) 1`:
if `h` and `g` are holomorphic on `Metric.ball (0 : ℂ) 1` with `g 0 = 0` and
`f z = h z + conj (g z)` on `Metric.ball (0 : ℂ) 1`, then `harmonicAnalyticPart f` agrees with `h`
and `harmonicCoanalyticPart f` agrees with `g` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicAnalyticPart_eqOn_of_add_conj {f h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) (hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    EqOn (harmonicAnalyticPart f) h (ball 0 1) ∧
      EqOn (harmonicCoanalyticPart f) g (ball 0 1) := by
  have hh_an : AnalyticOnNhd ℂ h (ball 0 1) := hh.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := fun z hz ↦
    (harmonicAt_congr_nhds (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ hf_eq w hw)).mpr (harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an z hz)
  obtain ⟨hA, gA, hgA0, hdecomp⟩ := harmonicAnalyticPart_spec hf_harm
  exact eqOn_of_add_conj_eqOn_ball one_pos hA gA hh_an hg_an (hgA0.trans hg0.symm)
    fun z hz ↦ (hdecomp z hz).symm.trans (hf_eq z hz)

/-- The **second complex dilatation** $w_f(z) = g'(z) / h'(z)$ of a harmonic mapping on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def secondDilatation (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (harmonicCoanalyticPart f) z / deriv (harmonicAnalyticPart f) z

/-- Unfolding lemma for `secondDilatation`. -/
lemma secondDilatation_def (f : ℂ → ℂ) :
    secondDilatation f =
      fun z ↦ deriv (harmonicCoanalyticPart f) z / deriv (harmonicAnalyticPart f) z := rfl

/-- Pointwise evaluation of `secondDilatation`. -/
@[simp, grind =]
lemma secondDilatation_apply (f : ℂ → ℂ) (z : ℂ) :
    secondDilatation f z =
      deriv (harmonicCoanalyticPart f) z / deriv (harmonicAnalyticPart f) z := rfl

/-- For `f ∈ IsSensePreservingHarmonic`, the analytic part has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`, and the second complex dilatation `secondDilatation f` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖secondDilatation f z‖ < 1` and
`deriv (harmonicCoanalyticPart f) z = secondDilatation f z * deriv (harmonicAnalyticPart f) z`. -/
theorem IsSensePreservingHarmonic.secondDilatation_spec {f : ℂ → ℂ}
    (hf : IsSensePreservingHarmonic f) :
    DifferentiableOn ℂ (secondDilatation f) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv (harmonicAnalyticPart f) z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖secondDilatation f z‖ < 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (harmonicCoanalyticPart f) z =
          secondDilatation f z * deriv (harmonicAnalyticPart f) z) := by
  obtain ⟨hh_an, hg_an, _, hdecomp⟩ := harmonicAnalyticPart_spec hf.1
  have hsense_sum : IsSensePreservingOn
      (fun z ↦ harmonicAnalyticPart f z + conj (harmonicCoanalyticPart f z)) (ball 0 1) := by
    intro z hz
    have hev : f =ᶠ[𝓝 z] fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoanalyticPart f w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hdecomp w hw
    rw [← hev.planarWirtingerDeriv, ← hev.planarWirtingerDerivBar]
    exact hf.2 z hz
  have hlt : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv (harmonicCoanalyticPart f) z‖ < ‖deriv (harmonicAnalyticPart f) z‖ :=
    (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh_an z hz).differentiableAt)
      (fun z hz ↦ (hg_an z hz).differentiableAt)).mp hsense_sum
  have hh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv (harmonicAnalyticPart f) z ≠ 0 := fun z hz h0 ↦ by
    have := hlt z hz
    rw [h0, norm_zero] at this
    exact (norm_nonneg _).not_gt this
  have hdiff_h' : DifferentiableOn ℂ (deriv (harmonicAnalyticPart f)) (ball 0 1) :=
    hh_an.differentiableOn.deriv isOpen_ball
  have hdiff_g' : DifferentiableOn ℂ (deriv (harmonicCoanalyticPart f)) (ball 0 1) :=
    hg_an.differentiableOn.deriv isOpen_ball
  refine ⟨hdiff_g'.div hdiff_h' hh_ne, hh_ne, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [secondDilatation_apply, norm_div, div_lt_one (norm_pos_iff.mpr (hh_ne z hz))]
    exact hlt z hz
  · rw [secondDilatation_apply, div_mul_cancel₀ _ (hh_ne z hz)]

/-- **Clunie--Sheil-Small's harmonic schlicht class $\mathcal{S}_{\mathcal{H}}$:** sense-preserving
univalent harmonic mappings on `Metric.ball (0 : ℂ) 1` normalized by `h(0) = g(0) = 0` and
`h'(0) = 1`. -/
def IsHarmonicSchlicht (f : ℂ → ℂ) : Prop :=
  IsSensePreservingHarmonic f ∧ Set.InjOn f (ball (0 : ℂ) 1) ∧
    harmonicAnalyticPart f 0 = 0 ∧ deriv (harmonicAnalyticPart f) 0 = 1

/-- Characterization of `IsHarmonicSchlicht`. -/
@[simp, grind =]
lemma isHarmonicSchlicht_iff {f : ℂ → ℂ} :
    IsHarmonicSchlicht f ↔
      IsSensePreservingHarmonic f ∧ Set.InjOn f (ball (0 : ℂ) 1) ∧
        harmonicAnalyticPart f 0 = 0 ∧ deriv (harmonicAnalyticPart f) 0 = 1 := Iff.rfl

/-- **Normalized harmonic schlicht subclass $\mathcal{S}_{\mathcal{H}}^0$:** mappings in
$\mathcal{S}_{\mathcal{H}}$ additionally satisfying $g'(0) = 0$. -/
def IsHarmonicSchlichtZero (f : ℂ → ℂ) : Prop :=
  IsHarmonicSchlicht f ∧ deriv (harmonicCoanalyticPart f) 0 = 0

/-- Characterization of `IsHarmonicSchlichtZero`. -/
@[simp, grind =]
lemma isHarmonicSchlichtZero_iff {f : ℂ → ℂ} :
    IsHarmonicSchlichtZero f ↔
      IsHarmonicSchlicht f ∧ deriv (harmonicCoanalyticPart f) 0 = 0 := Iff.rfl

end CanonicalHarmonicClass

end Papers.arxiv_1809_05251
