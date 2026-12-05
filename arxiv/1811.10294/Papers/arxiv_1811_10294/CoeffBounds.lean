module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: R. Kargar and J. Sokół, "On starlike functions related
with the convex conic domain", arXiv:1811.10294 (v1),
https://arxiv.org/abs/1811.10294. Original paper copyright (c) 2018 the
authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_10294.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Coefficient Inequalities and Sufficiency Criteria for Conic Starlike Classes

This module formalizes Section 2 of R. Kargar and J. Sokół, *On starlike functions related with
the convex conic domain* (`arXiv:1811.10294v1`, dated 2018-11-26):

* Logarithmic-derivative representation for functions admitting the principal-power expansion
  $(z^p / f(z))^\mu = 1 - \sum_{k=p}^\infty b_k z^k$ on the open unit disc $\Delta = B(0, 1)$
  (`Papers.arxiv_1811_10294.divPowNormalized_ne_zero_of_inv_cpow_eq`,
  `Papers.arxiv_1811_10294.logDerivOrder_eq_of_inv_cpow_eq`).
* Necessary weighted coefficient inequality for functions in the conic starlike classes with
  nonnegative power-series coefficients $b_k \ge 0$
  (`Papers.arxiv_1811_10294.IsConicStarlikeHol.coeff_ineq`,
  `Papers.arxiv_1811_10294.IsConicStarlike.coeff_ineq`) together with its sharpness witness
  (`Papers.arxiv_1811_10294.coeff_ineq_sharp_witness`).
* Sufficient weighted coefficient criteria for the representation $(z^p / f(z))^\mu$ and its
  $p = 1$ specialization (`Papers.arxiv_1811_10294.isConicStarlikeHol_of_coeff_ineq`,
  `Papers.arxiv_1811_10294.isConicStarlike_of_coeff_ineq`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_of_coeff_ineq`).
* Sufficient Taylor-coefficient criteria for $f(z) = z^p + \sum_{k=p+1}^\infty a_k z^k$
  (`Papers.arxiv_1811_10294.isConicStarlikeHol_of_taylor_coeff_ineq_sharp`,
  `Papers.arxiv_1811_10294.isConicStarlikeHol_of_taylor_coeff_ineq`,
  `Papers.arxiv_1811_10294.isConicStarlike_of_taylor_coeff_ineq`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_of_taylor_coeff_ineq_of_sum_mul_lt_one`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_of_taylor_coeff_ineq`) and the Section 2
  power-series family `Papers.arxiv_1811_10294.exampleFun`
  (`Papers.arxiv_1811_10294.isNormalizedAnalyticOfOrder_exampleFun`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_exampleFun`,
  `Papers.arxiv_1811_10294.tsum_exampleFun_weighted`,
  `Papers.arxiv_1811_10294.isConicStarlikeHol_exampleFun`,
  `Papers.arxiv_1811_10294.isConicStarlike_exampleFun_one`), accompanied by explicit
  counterexamples illustrating that Taylor-coefficient bounds alone do not imply $p$-valence
  (`Papers.arxiv_1811_10294.not_t23_pvalent`,
  `Papers.arxiv_1811_10294.not_isPValent_exampleFun_witness`).

## Main declarations

* `Papers.arxiv_1811_10294.divPowNormalized_ne_zero_of_inv_cpow_eq`,
  `Papers.arxiv_1811_10294.logDerivOrder_eq_of_inv_cpow_eq`: nonvanishing of `divPowNormalized p f`
  and exact series formula for `logDerivOrder p f` under
  $(z^p / f(z))^\mu = 1 - \sum_{k=p}^\infty b_k z^k$.
* `Papers.arxiv_1811_10294.IsConicStarlikeHol.coeff_ineq`,
  `Papers.arxiv_1811_10294.IsConicStarlike.coeff_ineq`,
  `Papers.arxiv_1811_10294.coeff_ineq_sharp_witness`: necessary weighted inequality on nonnegative
  $b_k$ and extremal witness achieving equality.
* `Papers.arxiv_1811_10294.isConicStarlikeHol_of_coeff_ineq`,
  `Papers.arxiv_1811_10294.isConicStarlike_of_coeff_ineq`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_of_coeff_ineq`: sufficient weighted inequality on
  $|b_k|$ for conic starlikeness and its $p = 1$ corollary.
* `Papers.arxiv_1811_10294.isConicStarlikeHol_of_taylor_coeff_ineq_sharp`,
  `Papers.arxiv_1811_10294.isConicStarlikeHol_of_taylor_coeff_ineq`,
  `Papers.arxiv_1811_10294.isConicStarlike_of_taylor_coeff_ineq`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_of_taylor_coeff_ineq_of_sum_mul_lt_one`,
  `Papers.arxiv_1811_10294.not_t23_pvalent`,
  `Papers.arxiv_1811_10294.isConicStarlike_one_of_taylor_coeff_ineq`: sufficient
  Taylor-coefficient inequalities and univalence boundary analysis.
* `Papers.arxiv_1811_10294.exampleFun`,
  `Papers.arxiv_1811_10294.isNormalizedAnalyticOfOrder_exampleFun`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_exampleFun`,
  `Papers.arxiv_1811_10294.summable_exampleFun_weighted`,
  `Papers.arxiv_1811_10294.tsum_exampleFun_weighted`,
  `Papers.arxiv_1811_10294.isConicStarlikeHol_exampleFun`,
  `Papers.arxiv_1811_10294.isConicStarlike_exampleFun_one`,
  `Papers.arxiv_1811_10294.not_isPValent_exampleFun_witness`,
  `Papers.arxiv_1811_10294.not_isConicStarlike_exampleFun_witness`: the explicit Section 2 series
  family, its telescoping weighted sum, holomorphic conic starlikeness, and $p = 2$ valence
  counterexample.

## Source correspondence

In `main.tex` (`arXiv:1811.10294v1`, Section 1 lines 94–102 and Section 2 lines 106–319):

* Eqs. (1.3), (2.2), and (2.3) (lines 96–101, 127–151): `divPowNormalized_ne_zero_of_inv_cpow_eq`,
  `logDerivOrder_eq_of_inv_cpow_eq`.
* Theorem 2.1, Eq. (2.1) (lines 110–166): `IsConicStarlikeHol.coeff_ineq`,
  `IsConicStarlike.coeff_ineq`, `coeff_ineq_sharp_witness`.
* Theorem 2.2, Eq. (2.4) (lines 176–224): `isConicStarlikeHol_of_coeff_ineq`,
  `isConicStarlike_of_coeff_ineq`.
* Corollary 2.1 (lines 226–235): `isConicStarlike_one_of_coeff_ineq`.
* Theorem 2.3, Eq. (2.8) (lines 242–292): `isConicStarlikeHol_of_taylor_coeff_ineq_sharp`,
  `isConicStarlikeHol_of_taylor_coeff_ineq`, `isConicStarlike_of_taylor_coeff_ineq`,
  `isConicStarlike_one_of_taylor_coeff_ineq_of_sum_mul_lt_one`, `not_t23_pvalent`.
* Corollary 2.2 (lines 295–301): `isConicStarlike_one_of_taylor_coeff_ineq`.
* Example 2.1 (lines 304–318): `exampleFun`, `isNormalizedAnalyticOfOrder_exampleFun`,
  `taylorCoeffZero_exampleFun`, `summable_exampleFun_weighted`, `tsum_exampleFun_weighted`,
  `isConicStarlikeHol_exampleFun`, `isConicStarlike_exampleFun_one`,
  `not_isPValent_exampleFun_witness`, `not_isConicStarlike_exampleFun_witness`.

## Formalization notes

* In `main.tex` (`arXiv:1811.10294v1`), Theorem 2.3 (lines 242–292) is refined in two respects
  (see `README.md`, `## Formalization Notes`):
  1. In line 260, $|z f'(z) / f(z) - p|$ is expanded with numerator coefficients $(k - 1) a_k$
     rather than $(k - p) a_k$. Because $\beta \le 0$ and $p \ge 1$, $(k - p) \le (k - 1)$ makes
     the stated weight $p\alpha + \beta + k(1 - \beta)$ at least as large as the exact weight
     $p(\alpha + \beta) + k(1 - \beta)$, so the holomorphic conic inequality remains valid under
     both weights (`isConicStarlikeHol_of_taylor_coeff_ineq_sharp`,
     `isConicStarlikeHol_of_taylor_coeff_ineq`).
  2. The statement of Theorem 2.3 omits the $p$-valence hypothesis $f \in \mathcal{A}_p$ that is
     assumed at the start of its proof (line 251). The coefficient bound Eq. (2.8) alone implies
     `IsConicStarlikeHol` but does not force $p$-valence on $B(0, 1)$, as shown at $p = 1$,
     $\alpha = 10$, $\beta = 0$ by $f(z) = z + \frac{7}{10} z^2$ (`not_t23_pvalent`); adding
     `IsPValentOn p f (Metric.ball 0 1)` (or $\sum_{k=2}^\infty k |a_k| < 1$ when $p = 1$) yields
     `IsConicStarlike` (`isConicStarlike_of_taylor_coeff_ineq`,
     `isConicStarlike_one_of_taylor_coeff_ineq_of_sum_mul_lt_one`).
* In Example 2.1 (lines 304–318), the series `exampleFun` satisfies `IsConicStarlikeHol` for all
  $p \ge 1$, $\alpha > 1$, $\beta \le 0$ and `IsConicStarlike` when $p = 1$, whereas for $p = 2$,
  $\alpha = 10000$, $\beta = 0$, $\theta = \pi$ it attains the value $54 / 100$ at three distinct
  points in $(-1, 1)$ and is therefore not $2$-valent (`not_isPValent_exampleFun_witness`).
-/

public section
noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_1811_10294

/-! ### Power-series helpers for absolutely summable coefficient sequences -/

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma summable_norm_mul_pow_of_norm_le_one {a : ℕ → ℂ} (ha : Summable (fun n : ℕ ↦ ‖a n‖))
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ha
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

private lemma norm_tsum_mul_pow_le_of_le {c : ℕ → ℂ} {B : ℕ → ℝ} (hB : Summable B)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ B k) {q : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑' k : ℕ, c k * z ^ (q + k)‖ ≤ ∑' k : ℕ, B k := by
  have hle : ∀ k : ℕ, ‖c k * z ^ (q + k)‖ ≤ B k := fun k ↦ by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans (hc k)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hB
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hB)

private lemma hasFPowerSeriesOnBall_of_summable_norm {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖)) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1 where
  r_le := by
    have hlim : Tendsto (fun n : ℕ ↦ ‖a n‖) atTop (𝓝 0) := ha.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    have hrad := FormalMultilinearSeries.le_radius_of_bound (r := 1)
      (FormalMultilinearSeries.ofScalars ℂ a) C fun n ↦ by
        simpa [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (norm_nonneg _)] using
          mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
    simpa using hrad
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [eball_zero_one_eq_ball] at hy
    rw [zero_add]
    have hs := (summable_norm_mul_pow_of_norm_le_one ha (mem_ball_zero_iff.mp hy).le).of_norm
    exact hs.hasSum.congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma analyticOnNhd_tsum_of_summable_norm {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n) (Metric.ball 0 1) := by
  rw [← eball_zero_one_eq_ball]
  exact (hasFPowerSeriesOnBall_of_summable_norm ha).analyticOnNhd

private lemma mul_deriv_tsum_of_summable_norm {a : ℕ → ℂ} (ha : Summable (fun n : ℕ ↦ ‖a n‖))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n) z =
      ∑' n : ℕ, (n : ℂ) * a n * z ^ n := by
  have hz_enorm : ‖z‖ₑ < 1 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [eNorm_eq_nnNorm]
    exact_mod_cast hz1
  have hfp := hasFPowerSeriesOnBall_of_summable_norm ha
  have hderiv := hfp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_enorm 1
  rw [iteratedDeriv_one] at hderiv
  rw [hderiv, ← tsum_mul_left]
  congr 1 with n
  rcases n with _ | m
  · simp
  · simp only [Nat.descFactorial_one, pow_succ', Nat.add_sub_cancel]
    ring

private def shiftSeq (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if q ≤ n then c (n - q) else 0

private lemma shiftSeq_lt {q : ℕ} {c : ℕ → ℂ} {n : ℕ} (hn : n < q) :
    shiftSeq q c n = 0 := by
  simp [shiftSeq, Nat.not_le.mpr hn]

private lemma shiftSeq_add (q : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    shiftSeq q c (q + k) = c k := by
  simp [shiftSeq]

private lemma summable_norm_shiftSeq {q : ℕ} {c : ℕ → ℂ} (hc : Summable (fun k : ℕ ↦ ‖c k‖)) :
    Summable (fun n : ℕ ↦ ‖shiftSeq q c n‖) := by
  rw [← summable_nat_add_iff q]
  exact hc.congr fun k ↦ by rw [Nat.add_comm k q, shiftSeq_add]

private lemma tsum_shiftSeq_mul_pow (q : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    (∑' n : ℕ, shiftSeq q c n * z ^ n) = ∑' k : ℕ, c k * z ^ (q + k) := by
  by_cases hs : Summable (fun n : ℕ ↦ shiftSeq q c n * z ^ n)
  · rw [← hs.sum_add_tsum_nat_add q,
      Finset.sum_eq_zero fun i hi ↦ by rw [shiftSeq_lt (Finset.mem_range.mp hi), zero_mul],
      zero_add]
    exact tsum_congr fun k ↦ by rw [Nat.add_comm k q, shiftSeq_add]
  · have hs' : ¬ Summable (fun k : ℕ ↦ c k * z ^ (q + k)) := by
      intro hck
      refine hs ((summable_nat_add_iff q).mp (hck.congr fun k ↦ ?_))
      rw [Nat.add_comm k q, shiftSeq_add]
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

private lemma tsum_natCast_mul_shiftSeq_mul_pow (q : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    (∑' n : ℕ, (n : ℂ) * shiftSeq q c n * z ^ n) =
      ∑' k : ℕ, ((q + k : ℕ) : ℂ) * c k * z ^ (q + k) := by
  have heq : (fun n : ℕ ↦ (n : ℂ) * shiftSeq q c n * z ^ n) =
      fun n : ℕ ↦ shiftSeq q (fun k ↦ ((q + k : ℕ) : ℂ) * c k) n * z ^ n := by
    ext n
    by_cases hqn : q ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hqn
      rw [shiftSeq_add, shiftSeq_add]
    · rw [shiftSeq_lt (Nat.lt_of_not_ge hqn), shiftSeq_lt (Nat.lt_of_not_ge hqn)]
      simp
  rw [heq, tsum_shiftSeq_mul_pow]

private lemma weighted_summable_and_lt (u v : ℕ → ℝ) {w : ℕ → ℝ} {C₀ c₁ : ℝ}
    (hC₀ : 0 < C₀) (hc₁ : 0 < c₁) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hle : ∀ k, C₀ * u k + c₁ * v k ≤ w k) (hw : Summable w) (hlt : (∑' k, w k) < C₀) :
    Summable u ∧ Summable v ∧ (∑' k, u k) < 1 ∧
      c₁ * (∑' k, v k) < C₀ * (1 - ∑' k, u k) := by
  have hu_sum : Summable u := by
    refine Summable.of_nonneg_of_le hu (fun k ↦ ?_) (hw.mul_left C₀⁻¹)
    have h1 : C₀ * u k ≤ w k :=
      (le_add_of_nonneg_right (mul_nonneg hc₁.le (hv k))).trans (hle k)
    calc u k = C₀⁻¹ * (C₀ * u k) := by rw [inv_mul_cancel_left₀ hC₀.ne']
      _ ≤ C₀⁻¹ * w k := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC₀.le)
  have hv_sum : Summable v := by
    refine Summable.of_nonneg_of_le hv (fun k ↦ ?_) (hw.mul_left c₁⁻¹)
    have h1 : c₁ * v k ≤ w k :=
      (le_add_of_nonneg_left (mul_nonneg hC₀.le (hu k))).trans (hle k)
    calc v k = c₁⁻¹ * (c₁ * v k) := by rw [inv_mul_cancel_left₀ hc₁.ne']
      _ ≤ c₁⁻¹ * w k := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)
  have hcomb := (hu_sum.hasSum.mul_left C₀).add (hv_sum.hasSum.mul_left c₁)
  have htsum_le : C₀ * (∑' k, u k) + c₁ * (∑' k, v k) ≤ ∑' k, w k := by
    rw [← hcomb.tsum_eq]; exact hcomb.summable.tsum_le_tsum hle hw
  have hv_nn : 0 ≤ c₁ * (∑' k, v k) := mul_nonneg hc₁.le (tsum_nonneg hv)
  have hu_lt : (∑' k, u k) < 1 :=
    lt_of_mul_lt_mul_left (by linarith : C₀ * (∑' k, u k) < C₀ * 1) hC₀.le
  exact ⟨hu_sum, hv_sum, hu_lt, by linarith⟩

/-! ### Principal-power representation `(z^p / f(z))^μ = 1 - ∑ b_k z^k` -/

/-- Under the principal-power representation
`((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)` on
`Metric.ball (0 : ℂ) 1` with `0 < μ` and `∑' k : ℕ, ‖b (p + k)‖ < 1`, the divided-power quotient
`divPowNormalized p f` vanishes nowhere on `Metric.ball (0 : ℂ) 1`. -/
theorem divPowNormalized_ne_zero_of_inv_cpow_eq {p : ℕ} {μ : ℝ} {f : ℂ → ℂ} {b : ℕ → ℂ}
    (hμ : 0 < μ) (hb_sum : Summable (fun k : ℕ ↦ ‖b (p + k)‖))
    (hb_lt : (∑' k : ℕ, ‖b (p + k)‖) < 1)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    divPowNormalized p f z ≠ 0 := by
  intro hzero
  have hnorm_lt : ‖∑' k : ℕ, b (p + k) * z ^ (p + k)‖ < 1 :=
    (norm_tsum_mul_pow_le_of_le hb_sum (fun _ ↦ le_rfl) (mem_ball_zero_iff.mp hz).le).trans_lt hb_lt
  have hrhs_ne : (1 : ℂ) - ∑' k : ℕ, b (p + k) * z ^ (p + k) ≠ 0 :=
    sub_ne_zero.mpr fun h1 ↦ hnorm_lt.ne' (by rw [← h1, norm_one])
  have hlhs_zero : ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 0 := by
    rw [hzero, inv_zero, zero_cpow (ofReal_ne_zero.mpr hμ.ne')]
  exact hrhs_ne (hlhs_zero ▸ hrep z hz).symm

/-- Exact logarithmic-derivative formula on `Metric.ball (0 : ℂ) 1` for a normalized analytic
function of order `p` admitting the principal-power representation
`((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)` with `0 < μ`
and `∑' k : ℕ, ‖b (p + k)‖ < 1`, proved via `slitPlane` differentiation near `0` and analytic
continuation across `Metric.ball (0 : ℂ) 1`. -/
theorem logDerivOrder_eq_of_inv_cpow_eq {p : ℕ} {μ : ℝ} {f : ℂ → ℂ} {b : ℕ → ℂ}
    (hf : IsNormalizedAnalyticOfOrder p f) (hμ : 0 < μ)
    (hb_sum : Summable (fun k : ℕ ↦ ‖b (p + k)‖))
    (hb_lt : (∑' k : ℕ, ‖b (p + k)‖) < 1)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivOrder p f z =
      (p : ℂ) + (μ : ℂ)⁻¹ * (∑' k : ℕ, ((p + k : ℕ) : ℂ) * b (p + k) * z ^ (p + k)) /
        (1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)) := by
  let c : ℕ → ℂ := fun k ↦ b (p + k)
  let d : ℕ → ℂ := shiftSeq p c
  have hd_sum : Summable (fun n : ℕ ↦ ‖d n‖) := summable_norm_shiftSeq hb_sum
  let S : ℂ → ℂ := fun w ↦ ∑' n : ℕ, d n * w ^ n
  let G : ℂ → ℂ := fun w ↦ 1 - S w
  let H : ℂ → ℂ := fun w ↦ -w * deriv G w
  have hS_an : AnalyticOnNhd ℂ S (Metric.ball 0 1) := analyticOnNhd_tsum_of_summable_norm hd_sum
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 1) := analyticOnNhd_const.sub hS_an
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 1) :=
    analyticOnNhd_id.neg.mul hG_an.deriv
  have hG_eq : ∀ w : ℂ, G w = 1 - ∑' k : ℕ, b (p + k) * w ^ (p + k) := fun w ↦ by
    simp only [G, S, d, c, tsum_shiftSeq_mul_pow]
  have hG_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, G w ≠ 0 := fun w hw ↦ by
    rw [hG_eq w]
    have hnorm_lt : ‖∑' k : ℕ, b (p + k) * w ^ (p + k)‖ < 1 :=
      (norm_tsum_mul_pow_le_of_le hb_sum (fun _ ↦ le_rfl)
        (mem_ball_zero_iff.mp hw).le).trans_lt hb_lt
    exact sub_ne_zero.mpr fun h1 ↦ hnorm_lt.ne' (by rw [← h1, norm_one])
  have hH_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      H w = ∑' k : ℕ, ((p + k : ℕ) : ℂ) * b (p + k) * w ^ (p + k) := fun w hw ↦ by
    have hderivG : deriv G w = -deriv S w :=
      ((hS_an w hw).differentiableAt.hasDerivAt.const_sub (1 : ℂ)).deriv
    calc H w
        = w * deriv S w := by simp [H, hderivG]
      _ = ∑' n : ℕ, (n : ℂ) * d n * w ^ n := mul_deriv_tsum_of_summable_norm hd_sum hw
      _ = ∑' k : ℕ, ((p + k : ℕ) : ℂ) * b (p + k) * w ^ (p + k) :=
          tsum_natCast_mul_shiftSeq_mul_pow p c w
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let g := divPowNormalized p f
  have hg_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0 := fun w hw ↦
    divPowNormalized_ne_zero_of_inv_cpow_eq hμ hb_sum hb_lt hrep hw
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_divPowNormalized isOpen_ball h0_mem p hf.differentiableOn
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg_diff.analyticOnNhd isOpen_ball
  have hlhs_an : AnalyticOnNhd ℂ (logDerivOrder p f) (Metric.ball 0 1) :=
    (differentiableOn_logDerivOrder isOpen_ball h0_mem p hf.differentiableOn hg_ne).analyticOnNhd
      isOpen_ball
  let R : ℂ → ℂ := fun w ↦ (p : ℂ) + (μ : ℂ)⁻¹ * H w / G w
  have hrhs_an : AnalyticOnNhd ℂ R (Metric.ball 0 1) :=
    analyticOnNhd_const.add ((analyticOnNhd_const.mul hH_an).div hG_an hG_ne)
  have hg0 : g 0 = 1 := divPowNormalized_at_zero hf
  have hinv_cont : ContinuousAt (fun w : ℂ ↦ (g w)⁻¹) 0 :=
    (hg_an 0 h0_mem).continuousAt.inv₀ (hg_ne 0 h0_mem)
  have hinv0_slit : (g 0)⁻¹ ∈ slitPlane := by
    rw [hg0, inv_one]
    exact Or.inl zero_lt_one
  have hslit_ev : ∀ᶠ w in 𝓝 (0 : ℂ), (g w)⁻¹ ∈ slitPlane :=
    hinv_cont.eventually (isOpen_slitPlane.mem_nhds hinv0_slit)
  have hrep_ev : (fun w : ℂ ↦ ((g w)⁻¹) ^ (μ : ℂ)) =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
    rw [hrep w hw, hG_eq]
  have hμ_ne : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
  have hev : logDerivOrder p f =ᶠ[𝓝 (0 : ℂ)] R := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hslit_ev, hrep_ev.deriv] with w hw hslit hd_eq
    have hg_w : DifferentiableAt ℂ g w := (hg_an w hw).differentiableAt
    have hgw_ne : g w ≠ 0 := hg_ne w hw
    have hinv_ne : (g w)⁻¹ ≠ 0 := inv_ne_zero hgw_ne
    have hcpow_hd : HasDerivAt (fun ζ : ℂ ↦ ((g ζ)⁻¹) ^ (μ : ℂ))
        ((μ : ℂ) * ((g w)⁻¹) ^ ((μ : ℂ) - 1) * (-deriv g w / g w ^ 2)) w :=
      (hg_w.hasDerivAt.inv hgw_ne).cpow_const hslit
    have hderiv_G : deriv G w = -(μ : ℂ) * (deriv g w / g w) * G w := by
      rw [← hd_eq, hcpow_hd.deriv, cpow_sub _ _ hinv_ne, cpow_one, hrep w hw, ← hG_eq w]
      field_simp [hgw_ne]
    have hGw_ne : G w ≠ 0 := hG_ne w hw
    have hHw : H w = (μ : ℂ) * (w * deriv g w / g w) * G w := by simp only [H, hderiv_G]; ring
    rw [logDerivOrder_def]
    change (p : ℂ) + w * deriv g w / g w = (p : ℂ) + (μ : ℂ)⁻¹ * H w / G w
    rw [hHw]
    congr 1
    field_simp [hμ_ne, hGw_ne]
  have heq_on := hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an
    (convex_ball (0 : ℂ) 1).isPreconnected h0_mem hev hz
  rw [heq_on]
  simp only [R, hH_eq z hz, hG_eq z]

/-! ### Necessary weighted coefficient inequality for nonnegative `b_k` -/

/-- Necessary weighted coefficient inequality for `f ∈ IsConicStarlikeHol p α β` admitting the
principal-power representation
`((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)` on
`Metric.ball (0 : ℂ) 1` with `0 < μ`, real nonnegative `b (p + k)`, and `∑' k, (b (p + k)).re < 1`.
-/
theorem IsConicStarlikeHol.coeff_ineq {p : ℕ} {α β μ : ℝ} {f : ℂ → ℂ} {b : ℕ → ℂ}
    (hf : IsConicStarlikeHol p α β f) (hμ : 0 < μ)
    (hb_nonneg : ∀ k : ℕ, (b (p + k)).im = 0 ∧ 0 ≤ (b (p + k)).re)
    (hb_sum : Summable (fun k : ℕ ↦ (b (p + k)).re))
    (hb_lt : (∑' k : ℕ, (b (p + k)).re) < 1)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)) :
    Summable (fun k : ℕ ↦ ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * (b (p + k)).re) ∧
      (∑' k : ℕ, ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * (b (p + k)).re) ≤
        (p : ℝ) * μ * (α - 1) := by
  have hα := hf.one_lt_alpha
  have hβ := hf.beta_nonpos
  have hb_eq : ∀ k : ℕ, b (p + k) = ((b (p + k)).re : ℂ) := fun k ↦ by
    have h := (re_add_im (b (p + k))).symm
    rw [(hb_nonneg k).1] at h
    simpa using h
  have hb_norm : ∀ k : ℕ, ‖b (p + k)‖ = (b (p + k)).re := fun k ↦ by
    calc ‖b (p + k)‖ = ‖((b (p + k)).re : ℂ)‖ := congrArg norm (hb_eq k)
      _ = (b (p + k)).re := by rw [norm_real, Real.norm_of_nonneg (hb_nonneg k).2]
  have hb_norm_sum : Summable (fun k : ℕ ↦ ‖b (p + k)‖) := hb_sum.congr fun k ↦ (hb_norm k).symm
  have hb_norm_lt : (∑' k : ℕ, ‖b (p + k)‖) < 1 := by simpa only [hb_norm] using hb_lt
  let W : ℕ → ℝ := fun k ↦ ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * (b (p + k)).re
  have hW_nonneg : ∀ k : ℕ, 0 ≤ W k := fun k ↦ by
    have h1 : 0 ≤ (p : ℝ) * μ * (α - 1) := by positivity
    have h2 : 0 ≤ (p + k : ℝ) * (1 - β) := mul_nonneg (by positivity) (by linarith)
    exact mul_nonneg (add_nonneg h1 h2) (hb_nonneg k).2
  have hfin_le : ∀ F : Finset ℕ, ∑ k ∈ F, W k ≤ (p : ℝ) * μ * (α - 1) := by
    intro F
    have hrad : ∀ r : ℝ, 0 < r → r < 1 →
        ∑ k ∈ F, W k * r ^ (p + k) ≤ (p : ℝ) * μ * (α - 1) := by
      intro r hr0 hr1
      have hzr : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
      have hsr_sum : Summable (fun k : ℕ ↦ (b (p + k)).re * r ^ (p + k)) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hb_nonneg k).2 (pow_nonneg hr0.le _))
          (fun k ↦ mul_le_of_le_one_right (hb_nonneg k).2 (pow_le_one₀ hr0.le hr1.le)) hb_sum
      have hsr_lt : (∑' k : ℕ, (b (p + k)).re * r ^ (p + k)) < 1 :=
        (hsr_sum.tsum_le_tsum (fun k ↦
          mul_le_of_le_one_right (hb_nonneg k).2 (pow_le_one₀ hr0.le hr1.le)) hb_sum).trans_lt hb_lt
      have hb_le_one : ∀ k : ℕ, (b (p + k)).re ≤ 1 := fun k ↦
        (hb_sum.le_tsum k fun j _ ↦ (hb_nonneg j).2).trans hb_lt.le
      have htr_sum : Summable (fun k : ℕ ↦ (p + k : ℝ) * (b (p + k)).re * r ^ (p + k)) := by
        have hgeom : Summable (fun k : ℕ ↦ ((p : ℝ) + (k : ℝ)) * r ^ k) :=
          (((summable_geometric_of_lt_one hr0.le hr1).mul_left (p : ℝ)).add
            (hasSum_coe_mul_geometric_of_norm_lt_one
              (by rwa [Real.norm_of_nonneg hr0.le])).summable).congr fun k ↦ (add_mul _ _ _).symm
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg (by positivity) (hb_nonneg k).2) (pow_nonneg hr0.le _))
          (fun k ↦ ?_) (hgeom.mul_right (r ^ p))
        rw [show r ^ (p + k) = r ^ k * r ^ p by rw [Nat.add_comm, pow_add], ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le p)
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (hb_le_one k)) (pow_nonneg hr0.le k)
      let sr : ℝ := ∑' k : ℕ, (b (p + k)).re * r ^ (p + k)
      let tr : ℝ := ∑' k : ℕ, (p + k : ℝ) * (b (p + k)).re * r ^ (p + k)
      have htr_nonneg : 0 ≤ tr := tsum_nonneg fun k ↦
        mul_nonneg (mul_nonneg (by positivity) (hb_nonneg k).2) (pow_nonneg hr0.le _)
      have hden_pos : 0 < 1 - sr := sub_pos.mpr hsr_lt
      have hcs_s : (∑' k : ℕ, b (p + k) * (r : ℂ) ^ (p + k)) = (sr : ℂ) := by
        rw [ofReal_tsum]; exact tsum_congr fun k ↦ by rw [hb_eq k]; push_cast; rfl
      have hcs_t : (∑' k : ℕ, ((p + k : ℕ) : ℂ) * b (p + k) * (r : ℂ) ^ (p + k)) = (tr : ℂ) := by
        rw [ofReal_tsum]; exact tsum_congr fun k ↦ by rw [hb_eq k]; push_cast; rfl
      have hld := logDerivOrder_eq_of_inv_cpow_eq hf.isNormalizedAnalyticOfOrder hμ
        hb_norm_sum hb_norm_lt hrep hzr
      rw [hcs_t, hcs_s] at hld
      let qr : ℝ := μ⁻¹ * tr / (1 - sr)
      have hqr_nonneg : 0 ≤ qr :=
        div_nonneg (mul_nonneg (inv_nonneg.mpr hμ.le) htr_nonneg) hden_pos.le
      have hld_real : logDerivOrder p f (r : ℂ) = (((p : ℝ) + qr : ℝ) : ℂ) := by
        rw [hld]; simp only [qr]; push_cast; rfl
      have hcb := hf.conic_bound hzr
      rw [hld_real] at hcb
      have hsub_qr : ((((p : ℝ) + qr : ℝ) : ℂ) - (p : ℂ)) = (qr : ℂ) := by push_cast; ring
      rw [hsub_qr, ofReal_re, norm_real, Real.norm_of_nonneg hqr_nonneg] at hcb
      have hqr_lt : (1 - β) * qr < (p : ℝ) * (α - 1) := by linarith
      have htr_lt : (1 - β) * tr < (p : ℝ) * μ * (α - 1) * (1 - sr) := by
        have h1 : μ * (1 - sr) * ((1 - β) * qr) < μ * (1 - sr) * ((p : ℝ) * (α - 1)) :=
          mul_lt_mul_of_pos_left hqr_lt (mul_pos hμ hden_pos)
        have h2 : μ * (1 - sr) * ((1 - β) * qr) = (1 - β) * tr := by
          simp only [qr]; field_simp [hμ.ne', hden_pos.ne']
        have h3 : μ * (1 - sr) * ((p : ℝ) * (α - 1)) = (p : ℝ) * μ * (α - 1) * (1 - sr) := by ring
        linarith
      have hWr_hs : HasSum (fun k : ℕ ↦ W k * r ^ (p + k))
          ((p : ℝ) * μ * (α - 1) * sr + (1 - β) * tr) := by
        have h1 := (hsr_sum.hasSum.mul_left ((p : ℝ) * μ * (α - 1))).add
          (htr_sum.hasSum.mul_left (1 - β))
        exact h1.congr_fun fun k ↦ by simp only [W]; ring
      calc ∑ k ∈ F, W k * r ^ (p + k)
          ≤ ∑' k : ℕ, W k * r ^ (p + k) :=
            hWr_hs.summable.sum_le_tsum F fun k _ ↦ mul_nonneg (hW_nonneg k) (pow_nonneg hr0.le _)
        _ = (p : ℝ) * μ * (α - 1) * sr + (1 - β) * tr := hWr_hs.tsum_eq
        _ ≤ (p : ℝ) * μ * (α - 1) := by linarith
    have hcont : Continuous (fun r : ℝ ↦ ∑ k ∈ F, W k * r ^ (p + k)) := by fun_prop
    have htend : Tendsto (fun r : ℝ ↦ ∑ k ∈ F, W k * r ^ (p + k)) (𝓝[<] (1 : ℝ))
        (𝓝 (∑ k ∈ F, W k)) := by
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∑ k ∈ F, W k * r ^ (p + k) ≤ (p : ℝ) * μ * (α - 1) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hrad r hr.1 hr.2
    exact le_of_tendsto htend hev
  exact ⟨summable_of_sum_le hW_nonneg hfin_le, Real.tsum_le_of_sum_le hW_nonneg hfin_le⟩

/-- Necessary weighted coefficient inequality for $p$-valent conic starlike functions
`f ∈ IsConicStarlike p α β` admitting the principal-power representation
`((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)` on
`Metric.ball (0 : ℂ) 1` with `0 < μ`, real nonnegative `b (p + k)`, and `∑' k, (b (p + k)).re < 1`.
-/
theorem IsConicStarlike.coeff_ineq {p : ℕ} {α β μ : ℝ} {f : ℂ → ℂ} {b : ℕ → ℂ}
    (hf : IsConicStarlike p α β f) (hμ : 0 < μ)
    (hb_nonneg : ∀ k : ℕ, (b (p + k)).im = 0 ∧ 0 ≤ (b (p + k)).re)
    (hb_sum : Summable (fun k : ℕ ↦ (b (p + k)).re))
    (hb_lt : (∑' k : ℕ, (b (p + k)).re) < 1)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)) :
    Summable (fun k : ℕ ↦ ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * (b (p + k)).re) ∧
      (∑' k : ℕ, ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * (b (p + k)).re) ≤
        (p : ℝ) * μ * (α - 1) :=
  hf.toHol.coeff_ineq hμ hb_nonneg hb_sum hb_lt hrep

private lemma sharpWitness_hol_and_div {p : ℕ} {α β μ : ℝ} (hp : 1 ≤ p) (hμ : 0 < μ)
    (hα : 1 < α) (hβ : β ≤ 0) :
    let c : ℝ := μ * (α - 1) / (μ * (α - 1) + (1 - β))
    let g₀ : ℂ → ℂ := fun z ↦ (1 - (c : ℂ) * z ^ p) ^ (-(μ⁻¹ : ℂ))
    let f : ℂ → ℂ := fun z ↦ z ^ p * g₀ z
    0 < c ∧ c < 1 ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 - (c : ℂ) * z ^ p).re) ∧
      (∀ z : ℂ, divPowNormalized p f z = g₀ z) ∧ IsConicStarlikeHol p α β f := by
  intro c g₀ f
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < 1 - β := by linarith
  have hden_c : 0 < μ * (α - 1) + (1 - β) := add_pos (mul_pos hμ hα1) hβ1
  have hc_pos : 0 < c := div_pos (mul_pos hμ hα1) hden_c
  have hc_lt_one : c < 1 := (div_lt_one hden_c).mpr (lt_add_of_pos_right _ hβ1)
  have hc_div : c / (1 - c) = μ * (α - 1) / (1 - β) := by
    have h1mc : 1 - c = (1 - β) / (μ * (α - 1) + (1 - β)) := by
      simp only [c]; field_simp [hden_c.ne']; ring
    rw [h1mc]; simp only [c]; field_simp [hden_c.ne', hβ1.ne']
  have hw_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 - (c : ℂ) * z ^ p).re := fun z hz ↦ by
    have hnorm : ‖(c : ℂ) * z ^ p‖ ≤ c := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le, norm_pow]
      exact mul_le_of_le_one_right hc_pos.le
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
    have hre : ((c : ℂ) * z ^ p).re ≤ ‖(c : ℂ) * z ^ p‖ := re_le_norm _
    simp only [sub_re, one_re]; linarith
  have hw_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (c : ℂ) * z ^ p ≠ 0 :=
    fun z hz h0 ↦ (hw_re z hz).ne' (by simp [h0])
  have hg₀_hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g₀
      ((-(μ⁻¹ : ℂ)) * (1 - (c : ℂ) * z ^ p) ^ (-(μ⁻¹ : ℂ) - 1) *
        (-(c : ℂ) * ((p : ℂ) * z ^ (p - 1)))) z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - (c : ℂ) * w ^ p)
        (-(c : ℂ) * ((p : ℂ) * z ^ (p - 1))) z := by
      simpa using ((hasDerivAt_pow p z).const_mul (c : ℂ)).const_sub (1 : ℂ)
    exact hsub.cpow_const (Or.inl (hw_re z hz))
  have hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball 0 1) :=
    fun z hz ↦ (hg₀_hd z hz).differentiableAt.differentiableWithinAt
  have hg₀_zero : g₀ 0 = 1 := by simp [g₀, zero_pow (Nat.ne_of_gt hp)]
  have hg₀_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g₀ z ≠ 0 := fun z hz ↦ by
    rw [show g₀ z = (1 - (c : ℂ) * z ^ p) ^ (-(μ⁻¹ : ℂ)) from rfl, cpow_def_of_ne_zero (hw_ne z hz)]
    exact exp_ne_zero _
  have hf_norm : IsNormalizedAnalyticOfOrder p f := by
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ shiftSeq p (taylorCoeffZero g₀) n * z ^ n) (f z) := fun z hz ↦ by
      have hshift : HasSum (fun k : ℕ ↦ taylorCoeffZero g₀ k * z ^ (p + k)) (f z) :=
        ((hasSum_taylorCoeffZero_mul_pow hg₀_diff hz).mul_left (z ^ p)).congr_fun
          fun k ↦ by rw [pow_add]; ring
      refine (hasSum_nat_add_iff'
        (f := fun n : ℕ ↦ shiftSeq p (taylorCoeffZero g₀) n * z ^ n) p).mp ?_
      rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [shiftSeq_lt (Finset.mem_range.mp hi), zero_mul], sub_zero]
      exact hshift.congr_fun fun k ↦ by rw [Nat.add_comm k p, shiftSeq_add]
    have htc := taylorCoeffZero_eq_of_hasSum_on_ball hsum
    refine isNormalizedAnalyticOfOrder_iff.mpr ⟨(differentiableOn_id.pow p).mul hg₀_diff,
      fun k hk ↦ by rw [htc k, shiftSeq_lt hk], ?_⟩
    rw [htc p]; simpa [shiftSeq, taylorCoeffZero_zero] using hg₀_zero
  have hdiv_eq : ∀ z : ℂ, divPowNormalized p f z = g₀ z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [divPowNormalized_at_zero hf_norm, hg₀_zero]
    · rw [divPowNormalized_eq_div hf_norm hz0]
      exact mul_div_cancel_left₀ (g₀ z) (pow_ne_zero p hz0)
  refine ⟨hc_pos, hc_lt_one, hw_re, hdiv_eq, isConicStarlikeHol_iff.mpr
    ⟨hp, hα, hβ, hf_norm, fun z hz ↦ by rw [hdiv_eq z]; exact hg₀_ne z hz, fun z hz ↦ ?_⟩⟩
  have hev_div : divPowNormalized p f =ᶠ[𝓝 z] g₀ := Eventually.of_forall hdiv_eq
  have hzp : z * z ^ (p - 1) = z ^ p := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_comm 1 m, Nat.add_sub_cancel, ← pow_succ']
  have hderiv_g₀ : deriv g₀ z =
      (((p : ℝ) * μ⁻¹ * c : ℝ) : ℂ) * z ^ (p - 1) * g₀ z / (1 - (c : ℂ) * z ^ p) := by
    rw [(hg₀_hd z hz).deriv, cpow_sub _ _ (hw_ne z hz), cpow_one]
    change (-(μ⁻¹ : ℂ)) * (g₀ z / (1 - (c : ℂ) * z ^ p)) *
      (-(c : ℂ) * ((p : ℂ) * z ^ (p - 1))) = _
    push_cast; ring
  let Q : ℂ := (((p : ℝ) * μ⁻¹ * c : ℝ) : ℂ) * z ^ p / (1 - (c : ℂ) * z ^ p)
  have hld : logDerivOrder p f z = (p : ℂ) + Q := by
    rw [logDerivOrder_def, hev_div.deriv_eq, hdiv_eq z, hderiv_g₀]; simp only [Q]
    have hgne := hg₀_ne z hz; have hwne := hw_ne z hz
    congr 1; field_simp [hgne, hwne]; rw [← hzp]; ring
  rw [hld, add_sub_cancel_left]
  have hre_le : ((p : ℂ) + Q).re - β * ‖Q‖ ≤ (p : ℝ) + (1 - β) * ‖Q‖ := by
    have h1 : Q.re ≤ ‖Q‖ := re_le_norm Q; simp only [add_re, natCast_re]; linarith
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hzp_lt : ‖z‖ ^ p < 1 :=
    pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (Nat.ne_of_gt hp)
  have hden_ge : 1 - c * ‖z‖ ^ p ≤ ‖1 - (c : ℂ) * z ^ p‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 - (c : ℂ) * z ^ p‖ + ‖(c : ℂ) * z ^ p‖ := by
      simpa using norm_add_le (1 - (c : ℂ) * z ^ p) ((c : ℂ) * z ^ p)
    rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg hc_pos.le, norm_pow] at htri; linarith
  have hden_pos : 0 < 1 - c * ‖z‖ ^ p := by nlinarith
  have hQ_norm : ‖Q‖ ≤ (p : ℝ) * μ⁻¹ * (c * ‖z‖ ^ p / (1 - c * ‖z‖ ^ p)) := by
    simp only [Q, norm_div, norm_mul, norm_real,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp_pos.le (inv_nonneg.mpr hμ.le)) hc_pos.le),
      norm_pow]
    exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge).trans_eq (by ring)
  have hfrac_lt : c * ‖z‖ ^ p / (1 - c * ‖z‖ ^ p) < c / (1 - c) := by
    rw [div_lt_div_iff₀ hden_pos (sub_pos.mpr hc_lt_one)]; nlinarith
  have hQ_lt : (1 - β) * ‖Q‖ < (p : ℝ) * (α - 1) := by
    calc (1 - β) * ‖Q‖
        ≤ (1 - β) * ((p : ℝ) * μ⁻¹ * (c * ‖z‖ ^ p / (1 - c * ‖z‖ ^ p))) :=
          mul_le_mul_of_nonneg_left hQ_norm hβ1.le
      _ < (1 - β) * ((p : ℝ) * μ⁻¹ * (c / (1 - c))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hfrac_lt (by positivity)) hβ1
      _ = (p : ℝ) * (α - 1) := by rw [hc_div]; field_simp [hμ.ne', hβ1.ne']
  linarith

/-- Sharpness witness for the necessary weighted coefficient inequality: for `1 ≤ p`, `0 < μ`,
`1 < α`, and `β ≤ 0`, setting `c = μ * (α - 1) / (μ * (α - 1) + (1 - β))` and
`f z = z ^ p * (1 - c * z ^ p) ^ (-(μ⁻¹ : ℂ))` yields `IsConicStarlikeHol p α β f` (and
`IsConicStarlike p α β f` when `μ = 1`), satisfies the principal-power representation on
`Metric.ball (0 : ℂ) 1` whenever `1 / 2 ≤ μ`, and attains exact equality `= p * μ * (α - 1)` in
the weighted coefficient series. -/
theorem coeff_ineq_sharp_witness {p : ℕ} {α β μ : ℝ} (hp : 1 ≤ p) (hμ : 0 < μ) (hα : 1 < α)
    (hβ : β ≤ 0) :
    let c : ℝ := μ * (α - 1) / (μ * (α - 1) + (1 - β))
    let f : ℂ → ℂ := fun z ↦ z ^ p * (1 - (c : ℂ) * z ^ p) ^ (-(μ⁻¹ : ℂ))
    let b : ℕ → ℂ := fun n ↦ if n = p then (c : ℂ) else 0
    IsConicStarlikeHol p α β f ∧
      (∀ k : ℕ, (b (p + k)).im = 0 ∧ 0 ≤ (b (p + k)).re) ∧
      (Summable (fun k : ℕ ↦ (b (p + k)).re) ∧ (∑' k : ℕ, (b (p + k)).re) < 1) ∧
      (1 / 2 ≤ μ → ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)) ∧
      (μ = 1 → IsConicStarlike p α β f) ∧
      (∑' k : ℕ, ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * (b (p + k)).re) =
        (p : ℝ) * μ * (α - 1) := by
  intro c f b
  obtain ⟨hc_pos, hc_lt_one, hw_re, hdiv_eq, hhol⟩ := sharpWitness_hol_and_div hp hμ hα hβ
  change 0 < c at hc_pos
  change c < 1 at hc_lt_one
  change ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 - (c : ℂ) * z ^ p).re at hw_re
  change ∀ z : ℂ, divPowNormalized p f z = (1 - (c : ℂ) * z ^ p) ^ (-(μ⁻¹ : ℂ)) at hdiv_eq
  change IsConicStarlikeHol p α β f at hhol
  have hden_c : 0 < μ * (α - 1) + (1 - β) :=
    add_pos (mul_pos hμ (sub_pos.mpr hα)) (by linarith)
  have hw_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (c : ℂ) * z ^ p ≠ 0 :=
    fun z hz h0 ↦ (hw_re z hz).ne' (by rw [h0, zero_re])
  have hb_k : ∀ k : ℕ, b (p + k) = if k = 0 then (c : ℂ) else 0 := fun k ↦ by simp [b]
  have hb_nonneg : ∀ k : ℕ, (b (p + k)).im = 0 ∧ 0 ≤ (b (p + k)).re := fun k ↦ by
    rw [hb_k k]; by_cases hk : k = 0 <;> simp [hk, hc_pos.le]
  have hb_hasSum : HasSum (fun k : ℕ ↦ (b (p + k)).re) c := by
    refine (hasSum_ite_eq (0 : ℕ) c).congr_fun fun k ↦ ?_
    rw [hb_k k]; by_cases hk : k = 0 <;> simp [hk]
  have hrep_half : 1 / 2 ≤ μ → ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k) := by
    intro hμ_half z hz
    have hb_z : HasSum (fun k : ℕ ↦ b (p + k) * z ^ (p + k)) ((c : ℂ) * z ^ p) := by
      refine (hasSum_ite_eq (0 : ℕ) ((c : ℂ) * z ^ p)).congr_fun fun k ↦ ?_
      rw [hb_k k]; by_cases hk : k = 0 <;> simp [hk]
    rw [hb_z.tsum_eq, hdiv_eq z, cpow_neg, inv_inv]
    let w : ℂ := 1 - (c : ℂ) * z ^ p
    have hw_pos : 0 < w.re := hw_re z hz
    have harg_gt : -(Real.pi / 2) < w.arg := neg_pi_div_two_lt_arg_iff.mpr (Or.inl hw_pos)
    have harg_lt : w.arg < Real.pi / 2 := arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)
    have hμ_inv_le : μ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hμ (by norm_num)]; linarith
    have him : (log w * (μ⁻¹ : ℂ)).im = w.arg * μ⁻¹ := by
      rw [← ofReal_inv, mul_im, log_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    have hμ_inv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ
    have h1 : -Real.pi < (log w * (μ⁻¹ : ℂ)).im := by rw [him]; nlinarith [Real.pi_pos]
    have h2 : (log w * (μ⁻¹ : ℂ)).im ≤ Real.pi := by rw [him]; nlinarith [Real.pi_pos]
    rw [← cpow_mul (μ : ℂ) h1 h2, ← ofReal_inv, ← ofReal_mul, inv_mul_cancel₀ hμ.ne',
      ofReal_one, cpow_one]
  have hpval_one : μ = 1 → IsConicStarlike p α β f := by
    intro hμ1
    rw [isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn]
    refine ⟨hhol, isPValentOn_iff.mpr fun y ↦ ?_⟩
    have hf_one : ∀ z : ℂ, f z = z ^ p / (1 - (c : ℂ) * z ^ p) := fun z ↦ by
      simp only [f, hμ1]
      norm_num
      rw [cpow_neg_one, div_eq_mul_inv]
    by_cases hcy : 1 + (c : ℂ) * y = 0
    · have hempty : Metric.ball (0 : ℂ) 1 ∩ f ⁻¹' {y} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hz, hfz⟩
        rw [hf_one z, div_eq_iff (hw_ne z hz)] at hfz
        have hlin : (1 + (c : ℂ) * y) * z ^ p = y := by linear_combination hfz
        rw [hcy, zero_mul] at hlin
        rw [← hlin, mul_zero, add_zero] at hcy
        exact one_ne_zero hcy
      simp [hempty]
    · have hsub : Metric.ball (0 : ℂ) 1 ∩ f ⁻¹' {y} ⊆
          Metric.ball (0 : ℂ) 1 ∩ (fun z : ℂ ↦ z ^ p) ⁻¹' {y / (1 + (c : ℂ) * y)} := by
        rintro z ⟨hz, hfz⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hfz ⊢
        refine ⟨hz, ?_⟩
        rw [hf_one z, div_eq_iff (hw_ne z hz)] at hfz
        rw [eq_div_iff hcy]
        linear_combination hfz
      exact (Set.encard_le_encard hsub).trans (isPValentOn_pow hp _ _)
  have htsum_eq :
      (∑' k : ℕ, ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * (b (p + k)).re) =
        (p : ℝ) * μ * (α - 1) := by
    have hs : HasSum (fun k : ℕ ↦
        ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * (b (p + k)).re)
        (((p : ℝ) * μ * (α - 1) + (p + (0 : ℕ) : ℝ) * (1 - β)) * c) := by
      refine (hasSum_ite_eq (0 : ℕ)
        (((p : ℝ) * μ * (α - 1) + (p + (0 : ℕ) : ℝ) * (1 - β)) * c)).congr_fun fun k ↦ ?_
      rw [hb_k k]; by_cases hk : k = 0 <;> simp [hk]
    rw [hs.tsum_eq]
    simp only [c, Nat.cast_zero, add_zero]
    field_simp [hden_c.ne']
  exact ⟨hhol, hb_nonneg, ⟨hb_hasSum.summable, hb_hasSum.tsum_eq ▸ hc_lt_one⟩,
    hrep_half, hpval_one, htsum_eq⟩

/-! ### Sufficient weighted coefficient inequalities for `(z^p / f(z))^μ` -/

/-- Sufficient weighted coefficient criterion for `IsConicStarlikeHol p α β f` (without assuming
$p$-valence): if `f` is normalized analytic of order `p ≥ 1`, admits
`((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)` on
`Metric.ball (0 : ℂ) 1` with `0 < μ`, `1 < α`, `β ≤ 0`, and satisfies
`∑' k : ℕ, ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * ‖b (p + k)‖ < (p : ℝ) * μ * (α - 1)`,
then `IsConicStarlikeHol p α β f` holds. -/
theorem isConicStarlikeHol_of_coeff_ineq {p : ℕ} {α β μ : ℝ} {f : ℂ → ℂ} {b : ℕ → ℂ}
    (hp : 1 ≤ p) (hμ : 0 < μ) (hα : 1 < α) (hβ : β ≤ 0)
    (hf : IsNormalizedAnalyticOfOrder p f)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k))
    (hsum : Summable (fun k : ℕ ↦
      ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * ‖b (p + k)‖))
    (hlt : (∑' k : ℕ, ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * ‖b (p + k)‖) <
      (p : ℝ) * μ * (α - 1)) :
    IsConicStarlikeHol p α β f := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < 1 - β := by linarith
  let C₀ : ℝ := (p : ℝ) * μ * (α - 1)
  have hC₀_pos : 0 < C₀ := mul_pos (mul_pos hp_pos hμ) hα1
  obtain ⟨hb_sum, hpk_sum, hb_lt, hnum_lt⟩ := weighted_summable_and_lt
    (fun k ↦ ‖b (p + k)‖) (fun k ↦ (p + k : ℝ) * ‖b (p + k)‖) hC₀_pos hβ1
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
    (fun k ↦ by simp only [C₀]; linarith) hsum hlt
  refine isConicStarlikeHol_iff.mpr ⟨hp, hα, hβ, hf,
    fun _ hz ↦ divPowNormalized_ne_zero_of_inv_cpow_eq hμ hb_sum hb_lt hrep hz, fun z hz ↦ ?_⟩
  rw [logDerivOrder_eq_of_inv_cpow_eq hf hμ hb_sum hb_lt hrep hz]
  let N : ℂ := ∑' k : ℕ, ((p + k : ℕ) : ℂ) * b (p + k) * z ^ (p + k)
  let D : ℂ := 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)
  let Q : ℂ := (μ : ℂ)⁻¹ * N / D
  change ((p : ℂ) + Q).re < β * ‖(p : ℂ) + Q - (p : ℂ)‖ + (p : ℝ) * α
  rw [add_sub_cancel_left]
  have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hN_norm : ‖N‖ ≤ ∑' k : ℕ, (p + k : ℝ) * ‖b (p + k)‖ :=
    norm_tsum_mul_pow_le_of_le hpk_sum (fun k ↦ by rw [norm_mul, norm_natCast, Nat.cast_add]) hz_le
  have hD_ge : 1 - (∑' k : ℕ, ‖b (p + k)‖) ≤ ‖D‖ := by
    have hbz_le := norm_tsum_mul_pow_le_of_le hb_sum (fun _ ↦ le_rfl) (q := p) hz_le
    have htri : ‖(1 : ℂ)‖ ≤ ‖D‖ + ‖∑' k : ℕ, b (p + k) * z ^ (p + k)‖ := by
      simpa [D] using norm_add_le D (∑' k : ℕ, b (p + k) * z ^ (p + k))
    rw [norm_one] at htri; linarith
  have hden_pos : 0 < 1 - ∑' k : ℕ, ‖b (p + k)‖ := sub_pos.mpr hb_lt
  have hQ_norm : ‖Q‖ ≤ μ⁻¹ * ((∑' k : ℕ, (p + k : ℝ) * ‖b (p + k)‖) /
      (1 - ∑' k : ℕ, ‖b (p + k)‖)) := by
    simp only [Q, norm_div, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hμ.le, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (norm_nonneg N) hden_pos hD_ge).trans
        (div_le_div_of_nonneg_right hN_norm hden_pos.le)) (inv_nonneg.mpr hμ.le)
  have hdiv_lt : (1 - β) * ((∑' k : ℕ, (p + k : ℝ) * ‖b (p + k)‖) /
      (1 - ∑' k : ℕ, ‖b (p + k)‖)) < C₀ := by
    rw [mul_div_assoc', div_lt_iff₀ hden_pos]; exact hnum_lt
  have hQ_lt : (1 - β) * ‖Q‖ < (p : ℝ) * (α - 1) := by
    calc (1 - β) * ‖Q‖
        ≤ (1 - β) * (μ⁻¹ * ((∑' k : ℕ, (p + k : ℝ) * ‖b (p + k)‖) /
            (1 - ∑' k : ℕ, ‖b (p + k)‖))) := mul_le_mul_of_nonneg_left hQ_norm hβ1.le
      _ = μ⁻¹ * ((1 - β) * ((∑' k : ℕ, (p + k : ℝ) * ‖b (p + k)‖) /
            (1 - ∑' k : ℕ, ‖b (p + k)‖))) := by ring
      _ < μ⁻¹ * C₀ := mul_lt_mul_of_pos_left hdiv_lt (inv_pos.mpr hμ)
      _ = (p : ℝ) * (α - 1) := by simp only [C₀]; field_simp [hμ.ne']
  have hre_le : ((p : ℂ) + Q).re - β * ‖Q‖ ≤ (p : ℝ) + (1 - β) * ‖Q‖ := by
    have h1 : Q.re ≤ ‖Q‖ := re_le_norm Q
    simp only [add_re, natCast_re]
    linarith
  linarith

/-- Sufficient weighted coefficient criterion for $p$-valent conic starlikeness
`IsConicStarlike p α β f` under the principal-power representation
`((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem isConicStarlike_of_coeff_ineq {p : ℕ} {α β μ : ℝ} {f : ℂ → ℂ} {b : ℕ → ℂ}
    (hf : IsPValentNormalizedAnalytic p f) (hμ : 0 < μ) (hα : 1 < α) (hβ : β ≤ 0)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((divPowNormalized p f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (p + k) * z ^ (p + k))
    (hsum : Summable (fun k : ℕ ↦
      ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * ‖b (p + k)‖))
    (hlt : (∑' k : ℕ, ((p : ℝ) * μ * (α - 1) + (p + k : ℝ) * (1 - β)) * ‖b (p + k)‖) <
      (p : ℝ) * μ * (α - 1)) :
    IsConicStarlike p α β f :=
  isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mpr
    ⟨isConicStarlikeHol_of_coeff_ineq hf.one_le hμ hα hβ hf.isNormalizedAnalyticOfOrder
      hrep hsum hlt, hf.isPValentOn⟩

/-- Order-`1` specialization of the weighted coefficient criterion for conic starlikeness under
`((divPowNormalized 1 f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (1 + k) * z ^ (1 + k)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem isConicStarlike_one_of_coeff_ineq {α β μ : ℝ} {f : ℂ → ℂ} {b : ℕ → ℂ}
    (hf : IsPValentNormalizedAnalytic 1 f) (hμ : 0 < μ) (hα : 1 < α) (hβ : β ≤ 0)
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((divPowNormalized 1 f z)⁻¹) ^ (μ : ℂ) = 1 - ∑' k : ℕ, b (1 + k) * z ^ (1 + k))
    (hsum : Summable (fun k : ℕ ↦ (μ * (α - 1) + (1 + k : ℝ) * (1 - β)) * ‖b (1 + k)‖))
    (hlt : (∑' k : ℕ, (μ * (α - 1) + (1 + k : ℝ) * (1 - β)) * ‖b (1 + k)‖) < μ * (α - 1)) :
    IsConicStarlike 1 α β f := by
  refine isConicStarlike_of_coeff_ineq hf hμ hα hβ hrep ?_ ?_
  · simpa [one_mul] using hsum
  · simpa [one_mul] using hlt

/-! ### Sufficient Taylor-coefficient criteria and $p$-valence boundary analysis -/

/-- Sufficient Taylor-coefficient criterion for `IsConicStarlikeHol p α β f` using the exact
$(k - p)$ weight `(p : ℝ) * (α + β) + (p + 1 + k : ℝ) * (1 - β)`. -/
theorem isConicStarlikeHol_of_taylor_coeff_ineq_sharp {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0) (hf : IsNormalizedAnalyticOfOrder p f)
    (hsum : Summable (fun k : ℕ ↦
      ((p : ℝ) * (α + β) + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖))
    (hlt : (∑' k : ℕ,
      ((p : ℝ) * (α + β) + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖) <
        (p : ℝ) * (α - 1)) :
    IsConicStarlikeHol p α β f := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < 1 - β := by linarith
  let C₀ : ℝ := (p : ℝ) * (α - 1)
  have hC₀_pos : 0 < C₀ := mul_pos hp_pos hα1
  let a : ℕ → ℂ := fun k ↦ taylorCoeffZero f (p + 1 + k)
  obtain ⟨ha_sum, h1k_sum, ha_lt, hnum_lt⟩ := weighted_summable_and_lt
    (fun k ↦ ‖a k‖) (fun k ↦ (1 + k : ℝ) * ‖a k‖) hC₀_pos hβ1
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
    (fun k ↦ by
      change C₀ * ‖a k‖ + (1 - β) * ((1 + k : ℝ) * ‖a k‖) ≤
        ((p : ℝ) * (α + β) + (p + 1 + k : ℝ) * (1 - β)) * ‖a k‖
      have hw : (p : ℝ) * (α + β) + (p + 1 + k : ℝ) * (1 - β) =
          C₀ + 2 * (p : ℝ) + (1 + k : ℝ) * (1 - β) := by simp only [C₀]; ring
      rw [hw]
      have h2p : 0 ≤ 2 * (p : ℝ) * ‖a k‖ := by positivity
      linarith) hsum hlt
  let g := divPowNormalized p f
  let S : ℂ → ℂ := fun w ↦ ∑' n : ℕ, shiftSeq 1 a n * w ^ n
  have hd_sum : Summable (fun n : ℕ ↦ ‖shiftSeq 1 a n‖) := summable_norm_shiftSeq ha_sum
  have hS_an : AnalyticOnNhd ℂ S (Metric.ball 0 1) := analyticOnNhd_tsum_of_summable_norm hd_sum
  have hg_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = 1 + ∑' k : ℕ, a k * z ^ (1 + k) := by
    intro z hz
    have hshift := (hasSum_nat_add_iff'
      (f := fun m : ℕ ↦ taylorCoeffZero f (p + m) * z ^ m) 1).mpr
        (hasSum_divPowNormalized p hf.differentiableOn hz)
    simp only [Finset.sum_range_one, add_zero, hf.taylorCoeffZero_self, pow_zero, mul_one] at hshift
    have hshift' : HasSum (fun k : ℕ ↦ a k * z ^ (1 + k)) (g z - 1) :=
      hshift.congr_fun fun k ↦ by simp only [a, Nat.add_comm k 1, Nat.add_assoc]
    linear_combination -hshift'.tsum_eq
  have hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 := by
    intro z hz hzero
    have haz_lt : ‖∑' k : ℕ, a k * z ^ (1 + k)‖ < 1 :=
      (norm_tsum_mul_pow_le_of_le ha_sum (fun _ ↦ le_rfl)
        (mem_ball_zero_iff.mp hz).le).trans_lt ha_lt
    have h1 : ∑' k : ℕ, a k * z ^ (1 + k) = -1 := by
      have hg_z := hg_eq z hz; rw [hzero] at hg_z; linear_combination -hg_z
    rw [h1, norm_neg, norm_one] at haz_lt
    exact lt_irrefl 1 haz_lt
  refine isConicStarlikeHol_iff.mpr ⟨hp, hα, hβ, hf, hg_ne, fun z hz ↦ ?_⟩
  have hev_g : g =ᶠ[𝓝 z] fun w ↦ 1 + S w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hg_eq w hw, ← tsum_shiftSeq_mul_pow 1 a w]
  have hderiv_tail : z * deriv g z = ∑' k : ℕ, ((1 + k : ℕ) : ℂ) * a k * z ^ (1 + k) := by
    have hd1 : deriv (fun w : ℂ ↦ 1 + S w) z = deriv S z :=
      ((hS_an z hz).differentiableAt.hasDerivAt.const_add (1 : ℂ)).deriv
    rw [hev_g.deriv_eq, hd1, mul_deriv_tsum_of_summable_norm hd_sum hz,
      tsum_natCast_mul_shiftSeq_mul_pow 1 a z]
  rw [logDerivOrder_def]
  let Q : ℂ := (z * deriv g z) / g z
  change ((p : ℂ) + Q).re < β * ‖(p : ℂ) + Q - (p : ℂ)‖ + (p : ℝ) * α
  rw [add_sub_cancel_left]
  have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hN_le : ‖z * deriv g z‖ ≤ ∑' k : ℕ, (1 + k : ℝ) * ‖a k‖ := by
    rw [hderiv_tail]
    exact norm_tsum_mul_pow_le_of_le h1k_sum
      (fun k ↦ by rw [norm_mul, norm_natCast, Nat.cast_add, Nat.cast_one]) hz_le
  have hD_ge : 1 - (∑' k : ℕ, ‖a k‖) ≤ ‖g z‖ := by
    have haz_le := norm_tsum_mul_pow_le_of_le ha_sum (fun _ ↦ le_rfl) (q := 1) hz_le
    have htri : ‖(1 : ℂ)‖ ≤ ‖g z‖ + ‖∑' k : ℕ, a k * z ^ (1 + k)‖ := by
      rw [hg_eq z hz]
      simpa using norm_sub_le (1 + ∑' k : ℕ, a k * z ^ (1 + k)) (∑' k : ℕ, a k * z ^ (1 + k))
    rw [norm_one] at htri; linarith
  have hden_pos : 0 < 1 - ∑' k : ℕ, ‖a k‖ := sub_pos.mpr ha_lt
  have hQ_le : ‖Q‖ ≤ (∑' k : ℕ, (1 + k : ℝ) * ‖a k‖) / (1 - ∑' k : ℕ, ‖a k‖) := by
    simp only [Q, norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hD_ge).trans
      (div_le_div_of_nonneg_right hN_le hden_pos.le)
  have hQ_lt : (1 - β) * ‖Q‖ < C₀ := by
    calc (1 - β) * ‖Q‖
        ≤ (1 - β) * ((∑' k : ℕ, (1 + k : ℝ) * ‖a k‖) / (1 - ∑' k : ℕ, ‖a k‖)) :=
          mul_le_mul_of_nonneg_left hQ_le hβ1.le
      _ < C₀ := by rw [mul_div_assoc', div_lt_iff₀ hden_pos]; exact hnum_lt
  have hre_le : ((p : ℂ) + Q).re - β * ‖Q‖ ≤ (p : ℝ) + (1 - β) * ‖Q‖ := by
    have h1 : Q.re ≤ ‖Q‖ := re_le_norm Q
    simp only [add_re, natCast_re]
    linarith
  simp only [C₀] at hQ_lt
  linarith

/-- Sufficient Taylor-coefficient criterion for `IsConicStarlikeHol p α β f` under the weight
`(p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)` (without assuming $p$-valence). -/
theorem isConicStarlikeHol_of_taylor_coeff_ineq {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0) (hf : IsNormalizedAnalyticOfOrder p f)
    (hsum : Summable (fun k : ℕ ↦
      ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖))
    (hlt : (∑' k : ℕ,
      ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖) <
        (p : ℝ) * (α - 1)) :
    IsConicStarlikeHol p α β f := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hle : ∀ k : ℕ,
      ((p : ℝ) * (α + β) + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖ ≤
        ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖ :=
    fun _ ↦ mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have hnonneg : ∀ k : ℕ,
      0 ≤ ((p : ℝ) * (α + β) + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖ := by
    intro k
    refine mul_nonneg ?_ (norm_nonneg _)
    have h1 : (p : ℝ) * (α + β) + (p + 1 + k : ℝ) * (1 - β) =
        (p : ℝ) * (α + 1) + (1 + k : ℝ) * (1 - β) := by ring
    rw [h1]
    have : 0 < 1 - β := by linarith
    positivity
  have hsum_sharp := Summable.of_nonneg_of_le hnonneg hle hsum
  exact isConicStarlikeHol_of_taylor_coeff_ineq_sharp hp hα hβ hf hsum_sharp
    ((hsum_sharp.tsum_le_tsum hle hsum).trans_lt hlt)

/-- Sufficient Taylor-coefficient criterion for $p$-valent conic starlikeness
`IsConicStarlike p α β f` for a $p$-valent normalized analytic function of order `p`. -/
theorem isConicStarlike_of_taylor_coeff_ineq {p : ℕ} {α β : ℝ} {f : ℂ → ℂ}
    (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0) (hf : IsNormalizedAnalyticOfOrder p f)
    (hpval : IsPValentOn p f (Metric.ball 0 1))
    (hsum : Summable (fun k : ℕ ↦
      ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖))
    (hlt : (∑' k : ℕ,
      ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (p + 1 + k)‖) <
        (p : ℝ) * (α - 1)) :
    IsConicStarlike p α β f :=
  isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mpr
    ⟨isConicStarlikeHol_of_taylor_coeff_ineq hp hα hβ hf hsum hlt, hpval⟩

/-- At order `p = 1`, if `f` is normalized analytic, satisfies the weighted Taylor-coefficient
inequality, and satisfies the Noshiro–Warschawski univalence bound
`∑' k : ℕ, (2 + k : ℝ) * ‖taylorCoeffZero f (2 + k)‖ < 1`, then `IsConicStarlike 1 α β f` holds. -/
theorem isConicStarlike_one_of_taylor_coeff_ineq_of_sum_mul_lt_one {α β : ℝ} {f : ℂ → ℂ}
    (hα : 1 < α) (hβ : β ≤ 0) (hf : IsNormalizedAnalyticOfOrder 1 f)
    (hsum : Summable (fun k : ℕ ↦
      (α + β + (2 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (2 + k)‖))
    (hlt : (∑' k : ℕ, (α + β + (2 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (2 + k)‖) < α - 1)
    (hmul_lt : (∑' k : ℕ, (2 + k : ℝ) * ‖taylorCoeffZero f (2 + k)‖) < 1) :
    IsConicStarlike 1 α β f := by
  have hmul_le : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖ ≤
      (α + β + (2 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (2 + k)‖ := by
    intro k
    rw [Nat.add_comm k 2]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hk2 : ((2 + k : ℕ) : ℝ) = (2 + k : ℝ) := by push_cast; ring
    rw [hk2]
    nlinarith
  have hmul_sum : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hmul_le hsum
  have hmul_lt' : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖) < 1 := by
    refine (tsum_congr fun k ↦ ?_).trans_lt hmul_lt
    rw [Nat.add_comm k 2]; push_cast; ring
  have hpval := (isPValentNormalizedAnalytic_one_of_sum_mul_norm_lt_one hf hmul_sum
    hmul_lt').isPValentOn
  refine isConicStarlike_of_taylor_coeff_ineq le_rfl hα hβ hf hpval ?_ ?_
  · refine hsum.congr fun k ↦ ?_
    congr 1; push_cast; ring
  · rw [show ((1 : ℕ) : ℝ) * (α - 1) = α - 1 by norm_num]
    refine (tsum_congr fun k ↦ ?_).trans_lt hlt
    congr 1; push_cast; ring

/-- Counterexample showing that the Taylor-coefficient inequality alone does not imply $p$-valence:
`f z = z + (7 / 10) * z ^ 2` satisfies `IsNormalizedAnalyticOfOrder 1 f`, satisfies the weighted
Taylor-coefficient inequality for `p = 1, α = 10, β = 0` (`42 / 5 < 9`), and belongs to
`IsConicStarlikeHol 1 10 0`, yet fails `IsPValentOn 1 f (Metric.ball 0 1)` and therefore fails
`IsConicStarlike 1 10 0 f`. -/
theorem not_t23_pvalent :
    let f : ℂ → ℂ := fun z ↦ z + (7 / 10 : ℂ) * z ^ 2
    IsNormalizedAnalyticOfOrder 1 f ∧
      Summable (fun k : ℕ ↦
        ((1 : ℝ) * 10 + 0 + (1 + 1 + k : ℝ) * (1 - 0)) * ‖taylorCoeffZero f (1 + 1 + k)‖) ∧
      (∑' k : ℕ,
        ((1 : ℝ) * 10 + 0 + (1 + 1 + k : ℝ) * (1 - 0)) * ‖taylorCoeffZero f (1 + 1 + k)‖) <
          (1 : ℝ) * (10 - 1) ∧
      IsConicStarlikeHol 1 10 0 f ∧
      ¬ IsPValentOn 1 f (Metric.ball 0 1) ∧
      ¬ IsConicStarlike 1 10 0 f := by
  intro f
  let a : ℕ → ℂ := fun n ↦ (if n = 1 then 1 else 0) + (if n = 2 then 7 / 10 else 0)
  have hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := by
    intro z _
    have h1 : HasSum (fun n : ℕ ↦ (if n = 1 then (1 : ℂ) else 0) * z ^ n) z :=
      (hasSum_ite_eq 1 z).congr_fun fun n ↦ by by_cases hn : n = 1 <;> simp [hn]
    have h2 : HasSum (fun n : ℕ ↦ (if n = 2 then (7 / 10 : ℂ) else 0) * z ^ n)
        ((7 / 10 : ℂ) * z ^ 2) :=
      (hasSum_ite_eq 2 ((7 / 10 : ℂ) * z ^ 2)).congr_fun fun n ↦ by
        by_cases hn : n = 2 <;> simp [hn]
    exact (h1.add h2).congr_fun fun n ↦ by simp only [a, add_mul]
  have htc := taylorCoeffZero_eq_of_hasSum_on_ball hsum_f
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_id.pow 2).const_mul (7 / 10 : ℂ))
  have hf_norm : IsNormalizedAnalyticOfOrder 1 f := by
    refine isNormalizedAnalyticOfOrder_iff.mpr ⟨hf_diff, fun k hk ↦ ?_, ?_⟩
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rw [htc 0]; simp [a]
    · rw [htc 1]; simp [a]
  have hW_hasSum : HasSum (fun k : ℕ ↦
      ((1 : ℝ) * 10 + 0 + (1 + 1 + k : ℝ) * (1 - 0)) * ‖taylorCoeffZero f (1 + 1 + k)‖)
      (42 / 5 : ℝ) := by
    refine (hasSum_ite_eq (0 : ℕ) (42 / 5 : ℝ)).congr_fun fun k ↦ ?_
    rcases k with _ | k
    · rw [htc 2]; norm_num [a]
    · rw [htc (1 + 1 + (k + 1))]
      have hne1 : 1 + 1 + (k + 1) ≠ 1 := by omega
      simp [a, hne1]
  have hlt : (∑' k : ℕ,
      ((1 : ℝ) * 10 + 0 + (1 + 1 + k : ℝ) * (1 - 0)) * ‖taylorCoeffZero f (1 + 1 + k)‖) <
        (1 : ℝ) * (10 - 1) := by rw [hW_hasSum.tsum_eq]; norm_num
  have hhol : IsConicStarlikeHol 1 10 0 f := by
    refine isConicStarlikeHol_of_taylor_coeff_ineq le_rfl (by norm_num) le_rfl hf_norm ?_ ?_
    · simpa using hW_hasSum.summable
    · simpa using hlt
  have hnot_pval : ¬ IsPValentOn 1 f (Metric.ball 0 1) := by
    rw [isPValentOn_one_iff_injOn]
    intro hinj
    have hz1 : (-3 / 5 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hz2 : (-29 / 35 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have heq := hinj hz1 hz2 (by norm_num [f])
    norm_num at heq
  have hnot_cs : ¬ IsConicStarlike 1 10 0 f := fun hcs ↦
    hnot_pval (isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mp hcs).2
  exact ⟨hf_norm, hW_hasSum.summable, hlt, hhol, hnot_pval, hnot_cs⟩

/-- Sufficient Taylor-coefficient criterion for order-`1` conic starlikeness
`IsConicStarlike 1 α β f` when `f ∈ IsPValentNormalizedAnalytic 1`. -/
theorem isConicStarlike_one_of_taylor_coeff_ineq {α β : ℝ} {f : ℂ → ℂ}
    (hα : 1 < α) (hβ : β ≤ 0) (hf : IsPValentNormalizedAnalytic 1 f)
    (hsum : Summable (fun k : ℕ ↦
      (α + β + (2 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (2 + k)‖))
    (hlt : (∑' k : ℕ, (α + β + (2 + k : ℝ) * (1 - β)) * ‖taylorCoeffZero f (2 + k)‖) < α - 1) :
    IsConicStarlike 1 α β f := by
  refine isConicStarlike_of_taylor_coeff_ineq le_rfl hα hβ hf.isNormalizedAnalyticOfOrder
    hf.isPValentOn ?_ ?_
  · refine hsum.congr fun k ↦ ?_
    congr 1; push_cast; ring
  · rw [show ((1 : ℕ) : ℝ) * (α - 1) = α - 1 by norm_num]
    refine (tsum_congr fun k ↦ ?_).trans_lt hlt
    congr 1; push_cast; ring

/-! ### Explicit telescoping series family and $p = 2$ valence counterexample -/

/-- Explicit normalized analytic series family
$$f(z) = z^p + \sum_{k=p+1}^\infty
  \frac{p(p-1)(\alpha-1)e^{i\theta}}{[p\alpha + \beta + k(1-\beta)] k (k-1)} z^k$$
whose weighted Taylor-coefficient sum telescopes to `(p - 1) * (α - 1)`. -/
@[expose] def exampleFun (p : ℕ) (α β θ : ℝ) (z : ℂ) : ℂ :=
  z ^ p + ∑' k : ℕ,
    ((((p : ℝ) * ((p : ℝ) - 1) * (α - 1)) /
      (((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) *
        (p + 1 + k : ℝ) * (p + k : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I) * z ^ (p + 1 + k)

theorem exampleFun_def (p : ℕ) (α β θ : ℝ) :
    exampleFun p α β θ = fun z ↦
      z ^ p + ∑' k : ℕ,
        ((((p : ℝ) * ((p : ℝ) - 1) * (α - 1)) /
          (((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) *
            (p + 1 + k : ℝ) * (p + k : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) * z ^ (p + 1 + k) := rfl

@[simp, grind =] theorem exampleFun_apply (p : ℕ) (α β θ : ℝ) (z : ℂ) :
    exampleFun p α β θ z =
      z ^ p + ∑' k : ℕ,
        ((((p : ℝ) * ((p : ℝ) - 1) * (α - 1)) /
          (((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) *
            (p + 1 + k : ℝ) * (p + k : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) * z ^ (p + 1 + k) := rfl

private def exampleRealCoeff (p : ℕ) (α β : ℝ) (k : ℕ) : ℝ :=
  ((p : ℝ) * ((p : ℝ) - 1) * (α - 1)) /
    (((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) * (p + 1 + k : ℝ) * (p + k : ℝ))

private lemma hasSum_inv_mul_succ {p : ℕ} (hp : 1 ≤ p) :
    HasSum (fun k : ℕ ↦ 1 / ((p + 1 + k : ℝ) * (p + k : ℝ))) (1 / (p : ℝ)) := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hnonneg : ∀ k : ℕ, 0 ≤ 1 / ((p + 1 + k : ℝ) * (p + k : ℝ)) := fun _ ↦ by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ k : ℕ, 1 / ((p + 1 + k : ℝ) * (p + k : ℝ)) =
      1 / (p + k : ℝ) - 1 / (p + (k + 1 : ℕ) : ℝ) := fun k ↦ by
    have h1 : 0 < (p + k : ℝ) := by positivity
    have h2 : 0 < (p + 1 + k : ℝ) := by positivity
    have h3 : (p + (k + 1 : ℕ) : ℝ) = (p + 1 + k : ℝ) := by push_cast; ring
    rw [h3]; field_simp [h1.ne', h2.ne']; ring
  have hsum_eq : ∀ n : ℕ, (∑ k ∈ Finset.range n, 1 / ((p + 1 + k : ℝ) * (p + k : ℝ))) =
      1 / (p : ℝ) - 1 / ((p : ℝ) + (n : ℝ)) := fun n ↦ by
    have ht := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((p : ℝ) + (k : ℝ))) n
    simpa only [Nat.cast_zero, add_zero, hpart] using ht
  simp_rw [hsum_eq]
  have htend0 : Tendsto (fun n : ℕ ↦ 1 / ((p : ℝ) + (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := 1 / (p : ℝ))).sub htend0

private lemma exampleWeight_pos {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0)
    (k : ℕ) : 0 < (p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β) := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hrew : (p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β) =
      (p : ℝ) * α + (p + 1 + k : ℝ) + (p + k : ℝ) * (-β) := by ring
  rw [hrew]
  have h1 : 0 ≤ (p + k : ℝ) * (-β) := mul_nonneg (by positivity) (by linarith)
  positivity

private lemma exampleRealCoeff_nonneg {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0)
    (k : ℕ) : 0 ≤ exampleRealCoeff p α β k := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hw := exampleWeight_pos hp hα hβ k
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    (mul_nonneg (mul_nonneg hw.le (by positivity)) (by positivity))

private lemma hasSum_weighted_exampleRealCoeff {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α)
    (hβ : β ≤ 0) :
    HasSum (fun k : ℕ ↦ ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) * exampleRealCoeff p α β k)
      ((p - 1 : ℝ) * (α - 1)) := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hmul := (hasSum_inv_mul_succ hp).mul_left ((p : ℝ) * ((p : ℝ) - 1) * (α - 1))
  have hval : ((p : ℝ) * ((p : ℝ) - 1) * (α - 1)) * (1 / (p : ℝ)) = (p - 1 : ℝ) * (α - 1) := by
    field_simp [hp_pos.ne']
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hw := (exampleWeight_pos hp hα hβ k).ne'
  have hk1 : (p + 1 + k : ℝ) ≠ 0 := by positivity
  have hk0 : (p + k : ℝ) ≠ 0 := by positivity
  simp only [exampleRealCoeff]
  field_simp [hw, hk1, hk0]

private lemma summable_exampleRealCoeff {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0) :
    Summable (exampleRealCoeff p α β) := by
  refine Summable.of_nonneg_of_le (exampleRealCoeff_nonneg hp hα hβ) (fun k ↦ ?_)
    (hasSum_weighted_exampleRealCoeff hp hα hβ).summable
  have hw : 1 ≤ (p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hrew : (p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β) =
        (p : ℝ) * α + (p + 1 + k : ℝ) + (p + k : ℝ) * (-β) := by ring
    rw [hrew]
    have h1 : 0 ≤ (p + k : ℝ) * (-β) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  exact le_mul_of_one_le_left (exampleRealCoeff_nonneg hp hα hβ k) hw

private lemma hasSum_exampleFun_powerSeries {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α)
    (hβ : β ≤ 0) (θ : ℝ) :
    let c : ℕ → ℂ := fun k ↦
      ((exampleRealCoeff p α β k : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let a : ℕ → ℂ := fun n ↦ (if n = p then 1 else 0) + shiftSeq (p + 1) c n
    Summable (fun k : ℕ ↦ ‖c k‖) ∧
      DifferentiableOn ℂ (exampleFun p α β θ) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (exampleFun p α β θ z) := by
  intro c a
  have hc_norm : ∀ k : ℕ, ‖c k‖ = exampleRealCoeff p α β k := fun k ↦ by
    simp only [c, norm_mul, norm_real, Real.norm_of_nonneg (exampleRealCoeff_nonneg hp hα hβ k),
      norm_exp_ofReal_mul_I, mul_one]
  have hc_sum : Summable (fun k : ℕ ↦ ‖c k‖) :=
    (summable_exampleRealCoeff hp hα hβ).congr fun k ↦ (hc_norm k).symm
  have hd_sum : Summable (fun n : ℕ ↦ ‖shiftSeq (p + 1) c n‖) := summable_norm_shiftSeq hc_sum
  have htail_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, shiftSeq (p + 1) c n * z ^ n)
      (Metric.ball 0 1) := analyticOnNhd_tsum_of_summable_norm hd_sum
  have hex_eq : ∀ z : ℂ, exampleFun p α β θ z =
      z ^ p + ∑' n : ℕ, shiftSeq (p + 1) c n * z ^ n := fun z ↦ by
    rw [exampleFun_apply, tsum_shiftSeq_mul_pow]; rfl
  have hf_diff : DifferentiableOn ℂ (exampleFun p α β θ) (Metric.ball 0 1) :=
    ((differentiableOn_id.pow p).add htail_an.differentiableOn).congr fun z _ ↦ hex_eq z
  refine ⟨hc_sum, hf_diff, fun z hz ↦ ?_⟩
  have h1 : HasSum (fun n : ℕ ↦ (if n = p then (1 : ℂ) else 0) * z ^ n) (z ^ p) := by
    refine (hasSum_ite_eq p (z ^ p)).congr_fun fun n ↦ ?_
    by_cases hnp : n = p <;> simp [hnp]
  have h2 : HasSum (fun n : ℕ ↦ shiftSeq (p + 1) c n * z ^ n)
      (∑' n : ℕ, shiftSeq (p + 1) c n * z ^ n) :=
    (summable_norm_mul_pow_of_norm_le_one hd_sum (mem_ball_zero_iff.mp hz).le).of_norm.hasSum
  rw [hex_eq z]
  exact (h1.add h2).congr_fun fun n ↦ by simp only [a, add_mul]

/-- For `1 ≤ p`, `1 < α`, `β ≤ 0`, and `θ : ℝ`, `exampleFun p α β θ` belongs to
`IsNormalizedAnalyticOfOrder p`. -/
theorem isNormalizedAnalyticOfOrder_exampleFun {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α)
    (hβ : β ≤ 0) (θ : ℝ) :
    IsNormalizedAnalyticOfOrder p (exampleFun p α β θ) := by
  obtain ⟨-, hf_diff, hsum⟩ := hasSum_exampleFun_powerSeries hp hα hβ θ
  have htc := taylorCoeffZero_eq_of_hasSum_on_ball hsum
  refine isNormalizedAnalyticOfOrder_iff.mpr ⟨hf_diff, fun k hk ↦ ?_, ?_⟩
  · rw [htc k]; simp [hk.ne, shiftSeq_lt (Nat.lt_succ_of_lt hk)]
  · rw [htc p]; simp [shiftSeq_lt (Nat.lt_succ_self p)]

/-- Explicit `(p + 1 + k)`-th Taylor coefficient at `0` of `exampleFun p α β θ` for `1 ≤ p`,
`1 < α`, and `β ≤ 0`. -/
theorem taylorCoeffZero_exampleFun {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0)
    (θ : ℝ) (k : ℕ) :
    taylorCoeffZero (exampleFun p α β θ) (p + 1 + k) =
      ((((p : ℝ) * ((p : ℝ) - 1) * (α - 1)) /
        (((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) *
          (p + 1 + k : ℝ) * (p + k : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I) := by
  obtain ⟨-, -, hsum⟩ := hasSum_exampleFun_powerSeries hp hα hβ θ
  have htc := taylorCoeffZero_eq_of_hasSum_on_ball hsum (p + 1 + k)
  have hne : p + 1 + k ≠ p := by omega
  simpa [hne, shiftSeq_add, exampleRealCoeff] using htc

private lemma hasSum_exampleFun_weighted {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α)
    (hβ : β ≤ 0) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) *
      ‖taylorCoeffZero (exampleFun p α β θ) (p + 1 + k)‖) ((p - 1 : ℝ) * (α - 1)) := by
  refine (hasSum_weighted_exampleRealCoeff hp hα hβ).congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_exampleFun hp hα hβ θ k]
  change _ * ‖((exampleRealCoeff p α β k : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = _
  rw [norm_mul, norm_real, Real.norm_of_nonneg (exampleRealCoeff_nonneg hp hα hβ k),
    norm_exp_ofReal_mul_I, mul_one]

/-- Summability of the weighted Taylor-coefficient series for `exampleFun p α β θ` when `1 ≤ p`,
`1 < α`, and `β ≤ 0`. -/
theorem summable_exampleFun_weighted {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0)
    (θ : ℝ) :
    Summable (fun k : ℕ ↦ ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) *
      ‖taylorCoeffZero (exampleFun p α β θ) (p + 1 + k)‖) :=
  (hasSum_exampleFun_weighted hp hα hβ θ).summable

/-- Exact telescoping identity for the weighted Taylor-coefficient sum of `exampleFun p α β θ`. -/
theorem tsum_exampleFun_weighted {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0)
    (θ : ℝ) :
    (∑' k : ℕ, ((p : ℝ) * α + β + (p + 1 + k : ℝ) * (1 - β)) *
      ‖taylorCoeffZero (exampleFun p α β θ) (p + 1 + k)‖) =
        (p - 1 : ℝ) * (α - 1) :=
  (hasSum_exampleFun_weighted hp hα hβ θ).tsum_eq

/-- For all `1 ≤ p`, `1 < α`, `β ≤ 0`, and `θ : ℝ`, `exampleFun p α β θ` belongs to
`IsConicStarlikeHol p α β`. -/
theorem isConicStarlikeHol_exampleFun {p : ℕ} {α β : ℝ} (hp : 1 ≤ p) (hα : 1 < α) (hβ : β ≤ 0)
    (θ : ℝ) :
    IsConicStarlikeHol p α β (exampleFun p α β θ) := by
  refine isConicStarlikeHol_of_taylor_coeff_ineq hp hα hβ
    (isNormalizedAnalyticOfOrder_exampleFun hp hα hβ θ)
    (summable_exampleFun_weighted hp hα hβ θ) ?_
  rw [tsum_exampleFun_weighted hp hα hβ θ]
  nlinarith

/-- At order `p = 1`, `exampleFun 1 α β θ` reduces to the identity map and therefore belongs to
`IsConicStarlike 1 α β` for all `1 < α`, `β ≤ 0`, and `θ : ℝ`. -/
theorem isConicStarlike_exampleFun_one {α β : ℝ} (hα : 1 < α) (hβ : β ≤ 0) (θ : ℝ) :
    IsConicStarlike 1 α β (exampleFun 1 α β θ) := by
  have heq : exampleFun 1 α β θ = fun z : ℂ ↦ z ^ 1 := by
    ext z; simp [exampleFun_apply]
  rw [heq]
  exact isConicStarlike_pow le_rfl hα hβ

private lemma hasSum_pow_div_succ_mul {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ t ^ (3 + k) / ((3 + k : ℝ) * (2 + k : ℝ)))
      ((1 - t) * Real.log (1 - t) + t - t ^ 2 / 2) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one ht
  have hs1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ t ^ (n + 1) / (n + 1 : ℝ)) 1).mpr hlog
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hs1
  have hs2 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ t ^ (n + 1) / (n + 1 : ℝ)) 2).mpr hlog
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hs2
  simp only [zero_add, pow_one, Nat.cast_zero, div_one, Nat.cast_one] at hs2
  have hcomb := (hs1.mul_left t).sub hs2
  have hval : t * (-Real.log (1 - t) - t) - (-Real.log (1 - t) - (t + t ^ (1 + 1) / (1 + 1 : ℝ))) =
      (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2 := by ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hk2 : (2 + k : ℝ) ≠ 0 := by positivity
  have hk3 : (3 + k : ℝ) ≠ 0 := by positivity
  have hp1 : t ^ (k + 1 + 1) = t ^ (2 + k) := by rw [show k + 1 + 1 = 2 + k by omega]
  have hp2 : t ^ (k + 2 + 1) = t ^ (3 + k) := by rw [show k + 2 + 1 = 3 + k by omega]
  have hp3 : t * t ^ (2 + k) = t ^ (3 + k) := by
    rw [show 3 + k = (2 + k) + 1 by omega, pow_succ']
  push_cast
  rw [hp1, hp2]
  have hd1 : (k : ℝ) + 1 + 1 = 2 + (k : ℝ) := by ring
  have hd2 : (k : ℝ) + 2 + 1 = 3 + (k : ℝ) := by ring
  rw [hd1, hd2]
  field_simp [hk2, hk3]
  rw [mul_assoc (3 + (k : ℝ)) t, hp3]
  ring

private def exampleTwoPiReal (x : ℝ) : ℝ :=
  x ^ 2 - ∑' k : ℕ, exampleRealCoeff 2 10000 0 k * x ^ (3 + k)

private lemma exampleTwoPiReal_eq_and_cont :
    (∀ x : ℝ, |x| ≤ 1 → exampleFun 2 10000 0 Real.pi (x : ℂ) = (exampleTwoPiReal x : ℂ)) ∧
      ContinuousOn exampleTwoPiReal (Set.Ioo (-1 : ℝ) 1) := by
  have hp : (1 : ℕ) ≤ 2 := by decide
  have hα : (1 : ℝ) < 10000 := by norm_num
  have hβ : (0 : ℝ) ≤ 0 := le_rfl
  have hex_real : ∀ x : ℝ, |x| ≤ 1 →
      exampleFun 2 10000 0 Real.pi (x : ℂ) = (exampleTwoPiReal x : ℂ) := by
    intro x _
    rw [exampleFun_apply, exp_pi_mul_I, exampleTwoPiReal, ofReal_sub, ofReal_pow, ofReal_tsum,
      sub_eq_add_neg (a := (x : ℂ) ^ 2), ← tsum_neg]
    congr 1
    refine tsum_congr fun k ↦ ?_
    change (((exampleRealCoeff 2 10000 0 k : ℝ) : ℂ) * (-1) * (x : ℂ) ^ (2 + 1 + k)) = _
    rw [show 2 + 1 + k = 3 + k by omega]; push_cast; ring
  refine ⟨hex_real, ?_⟩
  have hf_cont : ContinuousOn (exampleFun 2 10000 0 Real.pi) (Metric.ball 0 1) :=
    (isNormalizedAnalyticOfOrder_exampleFun hp hα hβ Real.pi).differentiableOn.continuousOn
  have hcomp : ContinuousOn (fun x : ℝ ↦ (exampleFun 2 10000 0 Real.pi (x : ℂ)).re)
      (Set.Ioo (-1 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn (hf_cont.comp continuous_ofReal.continuousOn
      fun x hx ↦ ?_)
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hx
  refine hcomp.congr fun x hx ↦ ?_
  dsimp only; rw [hex_real x (abs_lt.mpr hx).le, ofReal_re]

private lemma exampleTwoPiReal_sign_changes :
    54 / 100 < exampleTwoPiReal (-9 / 10) ∧
      exampleTwoPiReal 0 = 0 ∧
      54 / 100 < exampleTwoPiReal (19 / 20) ∧
      exampleTwoPiReal (999 / 1000) < 54 / 100 := by
  have hp : (1 : ℕ) ≤ 2 := by decide
  have hα : (1 : ℝ) < 10000 := by norm_num
  have hβ : (0 : ℝ) ≤ 0 := le_rfl
  let d : ℕ → ℝ := exampleRealCoeff 2 10000 0
  have hd_eq : ∀ k : ℕ, d k = 19998 / ((20003 + k : ℝ) * (3 + k : ℝ) * (2 + k : ℝ)) := fun k ↦ by
    simp only [d, exampleRealCoeff]; push_cast; ring
  have hd_nonneg : ∀ k : ℕ, 0 ≤ d k := exampleRealCoeff_nonneg hp hα hβ
  have hd_le_tel : ∀ k : ℕ, d k ≤ 1 / ((3 + k : ℝ) * (2 + k : ℝ)) := fun k ↦ by
    rw [hd_eq k]
    have h1 : 0 < (20003 + k : ℝ) := by positivity
    have h2 : 0 < (3 + k : ℝ) * (2 + k : ℝ) := by positivity
    rw [div_le_div_iff₀ (mul_pos (mul_pos h1 (by positivity)) (by positivity)) h2]; nlinarith
  have hd_sum : Summable d := summable_exampleRealCoeff hp hα hβ
  have hgx_sum : ∀ x : ℝ, |x| ≤ 1 → Summable (fun k : ℕ ↦ d k * x ^ (3 + k)) := fun x hx ↦
    Summable.of_norm_bounded hd_sum fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd_nonneg k), abs_pow]
      exact mul_le_of_le_one_right (hd_nonneg k) (pow_le_one₀ (abs_nonneg x) hx)
  have hg_neg : 54 / 100 < exampleTwoPiReal (-9 / 10) := by
    have hs := hgx_sum (-9 / 10) (by norm_num)
    have hsplit := hs.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hsplit
    have h0_nonpos : d 0 * (-9 / 10 : ℝ) ^ 3 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hd_nonneg 0) (by norm_num)
    have htail_tel : HasSum (fun k : ℕ ↦ (9 / 10 : ℝ) ^ 4 *
        (1 / ((3 + (k + 1 : ℕ) : ℝ) * (2 + (k + 1 : ℕ) : ℝ)))) ((9 / 10 : ℝ) ^ 4 * (1 / 3)) := by
      have ht := (hasSum_inv_mul_succ (p := 3) (by decide)).mul_left ((9 / 10 : ℝ) ^ 4)
      refine ht.congr_fun fun k ↦ ?_
      congr 1; congr 1; push_cast; ring
    have htail_le : ∑' k : ℕ, d (k + 1) * (-9 / 10 : ℝ) ^ (3 + (k + 1)) ≤
        (9 / 10 : ℝ) ^ 4 * (1 / 3) := by
      refine ((hs.comp_injective (add_left_injective 1)).tsum_le_tsum (fun k ↦ ?_)
        htail_tel.summable).trans_eq htail_tel.tsum_eq
      have hpow_k : (9 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc d (k + 1) * (-9 / 10 : ℝ) ^ (3 + (k + 1))
          ≤ |d (k + 1) * (-9 / 10 : ℝ) ^ (3 + (k + 1))| := le_abs_self _
        _ = d (k + 1) * ((9 / 10 : ℝ) ^ 4 * (9 / 10 : ℝ) ^ k) := by
            rw [abs_mul, abs_of_nonneg (hd_nonneg _), abs_pow,
              show |(-9 / 10 : ℝ)| = 9 / 10 by norm_num,
              show 3 + (k + 1) = 4 + k by omega, pow_add]
        _ ≤ d (k + 1) * (9 / 10 : ℝ) ^ 4 := by
            rw [← mul_assoc]
            exact mul_le_of_le_one_right (mul_nonneg (hd_nonneg _) (by positivity)) hpow_k
        _ ≤ (9 / 10 : ℝ) ^ 4 * (1 / ((3 + (k + 1 : ℕ) : ℝ) * (2 + (k + 1 : ℕ) : ℝ))) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (hd_le_tel (k + 1)) (by positivity)
    simp only [exampleTwoPiReal]
    change 54 / 100 < (-9 / 10 : ℝ) ^ 2 - ∑' k : ℕ, d k * (-9 / 10 : ℝ) ^ (3 + k)
    linarith [show (54 / 100 : ℝ) < (-9 / 10 : ℝ) ^ 2 - (9 / 10 : ℝ) ^ 4 * (1 / 3) by norm_num]
  have hg_mid : 54 / 100 < exampleTwoPiReal (19 / 20) := by
    have hs := hgx_sum (19 / 20) (by norm_num)
    have hclosed := hasSum_pow_div_succ_mul (t := (19 / 20 : ℝ)) (by norm_num)
    have hsum_le : (∑' k : ℕ, d k * (19 / 20 : ℝ) ^ (3 + k)) ≤
        (1 - 19 / 20) * Real.log (1 - 19 / 20) + 19 / 20 - (19 / 20 : ℝ) ^ 2 / 2 := by
      refine (hs.tsum_le_tsum (fun k ↦ ?_) hclosed.summable).trans_eq hclosed.tsum_eq
      calc d k * (19 / 20 : ℝ) ^ (3 + k)
          ≤ (1 / ((3 + k : ℝ) * (2 + k : ℝ))) * (19 / 20 : ℝ) ^ (3 + k) :=
            mul_le_mul_of_nonneg_right (hd_le_tel k) (by positivity)
        _ = (19 / 20 : ℝ) ^ (3 + k) / ((3 + k : ℝ) * (2 + k : ℝ)) := one_div_mul_eq_div _ _
    have hlog20 : 4 * Real.log 2 < Real.log 20 := by
      have h16 := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 4 < 20 by norm_num)
      rwa [Real.log_pow, Nat.cast_ofNat] at h16
    have hlog_inv20 : Real.log (1 - 19 / 20 : ℝ) < -4 * Real.log 2 := by
      rw [show (1 - 19 / 20 : ℝ) = (20 : ℝ)⁻¹ by norm_num, Real.log_inv]; linarith
    simp only [exampleTwoPiReal]
    change 54 / 100 < (19 / 20 : ℝ) ^ 2 - ∑' k : ℕ, d k * (19 / 20 : ℝ) ^ (3 + k)
    nlinarith [Real.log_two_gt_d9]
  have hg_near1 : exampleTwoPiReal (999 / 1000) < 54 / 100 := by
    let x₃ : ℝ := 999 / 1000
    have hs := hgx_sum x₃ (by simp only [x₃]; norm_num)
    have hfin_le_tsum : ∑ k ∈ Finset.range 1000, d k * x₃ ^ (3 + k) ≤
        ∑' k : ℕ, d k * x₃ ^ (3 + k) :=
      hs.sum_le_tsum (Finset.range 1000) fun k _ ↦
        mul_nonneg (hd_nonneg k) (pow_nonneg (by simp only [x₃]; norm_num) _)
    have hclosed := hasSum_pow_div_succ_mul (t := x₃) (by simp only [x₃]; norm_num)
    have hsplit_closed := hclosed.summable.sum_add_tsum_nat_add 1000
    rw [hclosed.tsum_eq] at hsplit_closed
    have htail_1000_le : (∑' k : ℕ, x₃ ^ (3 + (k + 1000)) /
        ((3 + (k + 1000 : ℕ) : ℝ) * (2 + (k + 1000 : ℕ) : ℝ))) ≤ 1 / 1002 := by
      have htel1002 := hasSum_inv_mul_succ (p := 1002) (by decide)
      refine ((hclosed.summable.comp_injective (add_left_injective 1000)).tsum_le_tsum
        (fun k ↦ ?_) htel1002.summable).trans_eq htel1002.tsum_eq
      dsimp only [Function.comp_apply]
      have hx₃_pow : x₃ ^ (3 + (k + 1000)) ≤ 1 :=
        pow_le_one₀ (by simp only [x₃]; norm_num) (by simp only [x₃]; norm_num)
      have hden_eq : (3 + (k + 1000 : ℕ) : ℝ) * (2 + (k + 1000 : ℕ) : ℝ) =
          ((1002 : ℕ) + 1 + k : ℝ) * ((1002 : ℕ) + k : ℝ) := by push_cast; ring
      rw [hden_eq]
      exact div_le_div_of_nonneg_right hx₃_pow (by positivity)
    have hfin_ge : (19998 / 21002 : ℝ) *
        (((1 - x₃) * Real.log (1 - x₃) + x₃ - x₃ ^ 2 / 2) - 1 / 1002) ≤
        ∑ k ∈ Finset.range 1000, d k * x₃ ^ (3 + k) := by
      have h1 : (((1 - x₃) * Real.log (1 - x₃) + x₃ - x₃ ^ 2 / 2) - 1 / 1002) ≤
          ∑ k ∈ Finset.range 1000, x₃ ^ (3 + k) / ((3 + k : ℝ) * (2 + k : ℝ)) := by linarith
      calc (19998 / 21002 : ℝ) * (((1 - x₃) * Real.log (1 - x₃) + x₃ - x₃ ^ 2 / 2) - 1 / 1002)
          ≤ (19998 / 21002 : ℝ) * ∑ k ∈ Finset.range 1000,
              x₃ ^ (3 + k) / ((3 + k : ℝ) * (2 + k : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = ∑ k ∈ Finset.range 1000,
              (19998 / 21002 : ℝ) * (x₃ ^ (3 + k) / ((3 + k : ℝ) * (2 + k : ℝ))) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range 1000, d k * x₃ ^ (3 + k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : (k : ℝ) ≤ 999 := by
              exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            rw [hd_eq k, div_mul_div_comm, div_mul_eq_mul_div]
            have hden1 : 0 < (21002 : ℝ) * ((3 + k : ℝ) * (2 + k : ℝ)) := by positivity
            have hden2 : 0 < (20003 + k : ℝ) * (3 + k : ℝ) * (2 + k : ℝ) := by positivity
            rw [div_le_div_iff₀ hden1 hden2]
            have hx_nn : 0 ≤ x₃ ^ (3 + k) * ((3 + k : ℝ) * (2 + k : ℝ)) :=
              mul_nonneg (pow_nonneg (by simp only [x₃]; norm_num) _) (by positivity)
            nlinarith
    have hlog1000 : -10 * Real.log 2 < Real.log (1 - x₃) := by
      have h1024 : Real.log ((2⁻¹ : ℝ) ^ 10) < Real.log (1 - x₃) :=
        Real.log_lt_log (by norm_num) (by simp only [x₃]; norm_num)
      rw [Real.log_pow, Real.log_inv, Nat.cast_ofNat] at h1024; linarith
    simp only [exampleTwoPiReal]
    change x₃ ^ 2 - ∑' k : ℕ, d k * x₃ ^ (3 + k) < 54 / 100
    simp only [x₃] at hfin_ge hfin_le_tsum hlog1000 ⊢
    nlinarith [Real.log_two_lt_d9]
  exact ⟨hg_neg, by simp [exampleTwoPiReal], hg_mid, hg_near1⟩

/-- Counterexample at `p = 2, α = 10000, β = 0, θ = π`: `exampleFun 2 10000 0 Real.pi` attains the
value `54 / 100` at three distinct real points in `(-9 / 10, 0)`, `(0, 19 / 20)`, and
`(19 / 20, 999 / 1000)`, hence is not `2`-valent on `Metric.ball (0 : ℂ) 1`. -/
theorem not_isPValent_exampleFun_witness :
    ¬ IsPValentOn 2 (exampleFun 2 10000 0 Real.pi) (Metric.ball 0 1) := by
  obtain ⟨hex_real, hg_cont⟩ := exampleTwoPiReal_eq_and_cont
  obtain ⟨hg_neg, hg_zero, hg_mid, hg_near1⟩ := exampleTwoPiReal_sign_changes
  have hsub : ∀ {a b : ℝ}, -1 < a → b < 1 → Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1 :=
    fun ha hb x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub1 := hsub (a := -9 / 10) (b := 0) (by norm_num) (by norm_num)
  have hsub2 := hsub (a := 0) (b := 19 / 20) (by norm_num) (by norm_num)
  have hsub3 := hsub (a := 19 / 20) (b := 999 / 1000) (by norm_num) (by norm_num)
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' (by norm_num) (hg_cont.mono hsub1)
    ⟨by linarith [hg_zero], hg_neg.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc (by norm_num) (hg_cont.mono hsub2)
    ⟨by linarith [hg_zero], hg_mid.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Icc' (by norm_num) (hg_cont.mono hsub3)
    ⟨hg_near1.le, hg_mid.le⟩
  have hr₁_lt_zero : r₁ < 0 := lt_of_le_of_ne hr₁_mem.2 fun h0 ↦ by linarith [h0 ▸ hr₁_eq]
  have hzero_lt_r₂ : 0 < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h0 ↦ by linarith [h0.symm ▸ hr₂_eq]
  have hr₂_lt_mid : r₂ < 19 / 20 := lt_of_le_of_ne hr₂_mem.2 fun hm ↦ by linarith [hm ▸ hr₂_eq]
  have hmid_lt_r₃ : 19 / 20 < r₃ := lt_of_le_of_ne hr₃_mem.1 fun hm ↦ by linarith [hm.symm ▸ hr₃_eq]
  intro hpval
  let S : Set ℂ := {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)}
  have hmem_fiber : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, exampleTwoPiReal r = 54 / 100 →
      (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∩
        (exampleFun 2 10000 0 Real.pi) ⁻¹' {(54 / 100 : ℂ)} := fun r hr hreq ↦ by
    refine ⟨by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hr, ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hex_real r (abs_lt.mpr hr).le, hreq]; norm_num
  have hS_sub : S ⊆ Metric.ball (0 : ℂ) 1 ∩
      (exampleFun 2 10000 0 Real.pi) ⁻¹' {(54 / 100 : ℂ)} := by
    rintro z (rfl | rfl | rfl)
    · exact hmem_fiber r₁ (hsub1 hr₁_mem) hr₁_eq
    · exact hmem_fiber r₂ (hsub2 hr₂_mem) hr₂_eq
    · exact hmem_fiber r₃ (hsub3 hr₃_mem) hr₃_eq
  have hne12 : (r₁ : ℂ) ≠ (r₂ : ℂ) := fun h ↦ (by linarith : r₁ ≠ r₂) (ofReal_inj.mp h)
  have hne13 : (r₁ : ℂ) ≠ (r₃ : ℂ) := fun h ↦ (by linarith : r₁ ≠ r₃) (ofReal_inj.mp h)
  have hne23 : (r₂ : ℂ) ≠ (r₃ : ℂ) := fun h ↦ (by linarith : r₂ ≠ r₃) (ofReal_inj.mp h)
  have hS_card : S.encard = 3 := by
    simp only [S]
    rw [Set.encard_insert_of_notMem (by simp [hne12, hne13]),
      Set.encard_insert_of_notMem (by simp [hne23]), Set.encard_singleton]; norm_num
  have hle : (3 : ℕ∞) ≤ (2 : ℕ) := hS_card ▸ (Set.encard_le_encard hS_sub).trans
    (isPValentOn_iff.mp hpval (54 / 100 : ℂ))
  norm_cast at hle

/-- Consequently, `exampleFun 2 10000 0 Real.pi` belongs to `IsConicStarlikeHol 2 10000 0` yet
does not belong to `IsConicStarlike 2 10000 0`. -/
theorem not_isConicStarlike_exampleFun_witness :
    ¬ IsConicStarlike 2 10000 0 (exampleFun 2 10000 0 Real.pi) := fun hcs ↦
  not_isPValent_exampleFun_witness
    (isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn.mp hcs).2

end Papers.arxiv_1811_10294
