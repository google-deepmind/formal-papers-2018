module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany, "An identity for the
   infinite sum $\sum_{n=0}^\infty\frac{1}{(n!)^3}$", arXiv:1809.10607 (v1),
   https://arxiv.org/abs/1809.10607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Combinatorics.Enumerative.Stirling
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# The Alpha Power Series, Stirling Differential Equation, and Hypergeometric Identity

This module formalizes the abstract and introductory series properties from Hassan Jolany,
*An identity for the infinite sum $\sum_{n=0}^\infty \frac{1}{(n!)^3}$* (`arXiv:1809.10607v1`):
the real and complex alpha functions $\alpha(x, s) = \sum_{n=0}^\infty \frac{x^n}{(n!)^s}$,
entire convergence for $s \ge 1$, the exponential specialization $\alpha(x, 1) = e^x$, the
linear differential equation of order $s$ with Stirling-second-kind coefficients, the exponential
generating function of Stirling numbers of the second kind, and the generalized hypergeometric
representation $\sum_{n=0}^\infty \frac{1}{(n!)^3} = {}_0F_2(; 1, 1; 1)$ together with sharp
rational enclosures.

## Main declarations

* `Papers.arxiv_1809_10607.alpha`, `Papers.arxiv_1809_10607.complexAlpha`:
  real and complex alpha series $\sum_{n=0}^\infty \frac{x^n}{(n!)^s}$.
* `Papers.arxiv_1809_10607.alphaSeries`, `Papers.arxiv_1809_10607.complexAlphaSeries`:
  formal scalar power series carriers with infinite convergence radius for $s \ge 1$.
* `Papers.arxiv_1809_10607.alpha_one`, `Papers.arxiv_1809_10607.complexAlpha_one`:
  exponential specialization $\alpha(x, 1) = e^x$.
* `Papers.arxiv_1809_10607.alpha_stirling_ode`:
  $\sum_{k=1}^s \sigma_s^k x^{k-1} y^{(k)}(x) - y(x) = 0$ for $y(x) = \alpha(x, s)$ ($s \ge 1$).
* `Papers.arxiv_1809_10607.hasSum_stirlingSecond_egf`,
  `Papers.arxiv_1809_10607.one_div_factorial_mul_exp_sub_one_pow`:
  exponential generating function
  $\frac{1}{k!}(e^x - 1)^k = \sum_{s=k}^\infty \sigma_s^k \frac{x^s}{s!}$.
* `Papers.arxiv_1809_10607.tsum_inv_factorial_cube_eq_regularizedHGFun`,
  `Papers.arxiv_1809_10607.tsum_inv_factorial_cube_bounds`:
  hypergeometric identity $\sum_{n=0}^\infty \frac{1}{(n!)^3} = {}_0F_2(; 1, 1; 1)$ and enclosure
  $2.1297 < \sum_{n=0}^\infty \frac{1}{(n!)^3} < 2.1298$.

## Source correspondence

* `main.tex` (`arXiv:1809.10607v1`):
  - Abstract (`main.tex:21`): `alpha`, `complexAlpha`, `hasSum_alpha`, `hasSum_complexAlpha`,
    `hasFPowerSeriesOnBall_alpha`, `hasFPowerSeriesOnBall_complexAlpha`.
  - Section 1 (`main.tex:27`): `alpha_one`, `complexAlpha_one`.
  - Section 1 (`main.tex:29`): `alpha_stirling_ode`,
    `sum_stirlingSecond_mul_pow_iteratedDeriv_alpha`.
  - Section 1 (`main.tex:32`): `hasSum_stirlingSecond_egf`,
    `one_div_factorial_mul_exp_sub_one_pow`, `not_summable_stirlingSecond_const_term`,
    `one_div_factorial_exp_sub_one_ne_tsum_const_term`.
  - Section 1 (`main.tex:36`): `complexAlpha_three_eq_regularizedHGFun`,
    `alpha_three_eq_regularizedHGFun_re`, `tsum_inv_factorial_cube_eq_regularizedHGFun`,
    `tsum_inv_factorial_cube_bounds`, `tsum_succ_inv_factorial_cube_bounds`,
    `tsum_inv_factorial_cube_not_approx_one_point_one_two_nine_seven`.

## Formalization notes

1. `main.tex:32` (`arXiv:1809.10607v1`): writes the Stirling exponential generating function with
   mismatched summation index $\sum_{s=k}^\infty \sigma_s^k \frac{x^n}{n!}$ in place of
   $\sum_{s=k}^\infty \sigma_s^k \frac{x^s}{s!}$. Proved with the intended index in
   `one_div_factorial_mul_exp_sub_one_pow`, with literal fixed-$n$ divergence and inequality
   verified in `not_summable_stirlingSecond_const_term` and
   `one_div_factorial_exp_sub_one_ne_tsum_const_term`.
2. `main.tex:36` (`arXiv:1809.10607v1`): states the numerical approximation
   $\sum_{n=0}^\infty \frac{1}{(n!)^3} = {}_0F_2(; 1, 1; 1) \approx 1.1297$, omitting the $n = 0$
   term $\frac{1}{(0!)^3} = 1$ (since $\sum_{n=1}^\infty \frac{1}{(n!)^3} \approx 1.12970$,
   whereas $\sum_{n=0}^\infty \frac{1}{(n!)^3} \approx 2.12970$). Proved in
   `tsum_inv_factorial_cube_bounds`, `tsum_succ_inv_factorial_cube_bounds`, and
   `tsum_inv_factorial_cube_not_approx_one_point_one_two_nine_seven`.
-/

public section

noncomputable section

namespace Papers.arxiv_1809_10607

open Filter Topology
open scoped ENNReal Nat

/-! ### Definition and entire convergence of the alpha function -/

/-- The real alpha function $\alpha(x, s) = \sum_{n=0}^\infty \frac{x^n}{(n!)^s}$. -/
def alpha (x : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, x ^ n / ((n ! : ℝ) ^ s)

/-- Unfolding identity for `alpha`. -/
theorem alpha_def (x : ℝ) (s : ℕ) :
    alpha x s = ∑' n : ℕ, x ^ n / ((n ! : ℝ) ^ s) := by
  rfl

/-- The complex alpha function
$\alpha_{\mathbb{C}}(z, s) = \sum_{n=0}^\infty \frac{z^n}{(n!)^s}$. -/
def complexAlpha (z : ℂ) (s : ℕ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((n ! : ℂ) ^ s)

/-- Unfolding identity for `complexAlpha`. -/
theorem complexAlpha_def (z : ℂ) (s : ℕ) :
    complexAlpha z s = ∑' n : ℕ, z ^ n / ((n ! : ℂ) ^ s) := by
  rfl

/-- Formal scalar power series $\sum_{n=0}^\infty \frac{1}{(n!)^s} x^n$ over $\mathbb{R}$. -/
def alphaSeries (s : ℕ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ (1 : ℝ) / ((n ! : ℝ) ^ s))

/-- Unfolding identity for `alphaSeries`. -/
theorem alphaSeries_def (s : ℕ) :
    alphaSeries s =
      FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ (1 : ℝ) / ((n ! : ℝ) ^ s)) := by
  rfl

/-- Formal scalar power series $\sum_{n=0}^\infty \frac{1}{(n!)^s} z^n$ over $\mathbb{C}$. -/
def complexAlphaSeries (s : ℕ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ (1 : ℂ) / ((n ! : ℂ) ^ s))

/-- Unfolding identity for `complexAlphaSeries`. -/
theorem complexAlphaSeries_def (s : ℕ) :
    complexAlphaSeries s =
      FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ (1 : ℂ) / ((n ! : ℂ) ^ s)) := by
  rfl

@[simp]
theorem alpha_zero_left (s : ℕ) : alpha 0 s = 1 := by
  rw [alpha_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

@[simp]
theorem complexAlpha_zero_left (s : ℕ) : complexAlpha 0 s = 1 := by
  rw [complexAlpha_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private lemma tendsto_inv_succ_pow_zero {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹) ^ s)) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) ^ s = 0 := zero_pow (by omega)
  rw [← h0]
  exact (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).pow
    s

/-- For $s \ge 1$, the real formal power series `alphaSeries s` has infinite radius of
convergence. -/
theorem radius_alphaSeries_eq_top {s : ℕ} (hs : 1 ≤ s) :
    (alphaSeries s).radius = ⊤ := by
  rw [alphaSeries_def]
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ _ ?_ ?_
  · exact Eventually.of_forall fun n ↦ by positivity
  · refine (tendsto_inv_succ_pow_zero hs).congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hn1 : (0 : ℝ) < ((n + 1)! : ℝ) := Nat.cast_pos.mpr (n + 1).factorial_pos
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, inv_pow]
    field_simp

/-- For $s \ge 1$, the complex formal power series `complexAlphaSeries s` has infinite radius of
convergence. -/
theorem radius_complexAlphaSeries_eq_top {s : ℕ} (hs : 1 ≤ s) :
    (complexAlphaSeries s).radius = ⊤ := by
  rw [complexAlphaSeries_def]
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ _ ?_ ?_
  · exact Eventually.of_forall fun n ↦ one_div_ne_zero (pow_ne_zero s (Nat.cast_ne_zero.mpr
      n.factorial_ne_zero))
  · refine (tendsto_inv_succ_pow_zero hs).congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    simp only [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, inv_pow]
    field_simp

/-- For $s \ge 1$, `alpha · s` is represented by `alphaSeries s` on the entire real line. -/
theorem hasFPowerSeriesOnBall_alpha {s : ℕ} (hs : 1 ≤ s) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ alpha x s) (alphaSeries s) 0 ⊤ := by
  have hrad := radius_alphaSeries_eq_top hs
  have hp := (alphaSeries s).hasFPowerSeriesOnBall (hrad ▸ ENNReal.zero_lt_top)
  rw [hrad] at hp
  refine hp.congr ?_
  intro x _
  simp only [alpha_def, alphaSeries_def, FormalMultilinearSeries.sum, smul_eq_mul,
    FormalMultilinearSeries.ofScalars_apply_eq, one_div_mul_eq_div]

/-- For $s \ge 1$, `complexAlpha · s` is represented by `complexAlphaSeries s` on all of
$\mathbb{C}$. -/
theorem hasFPowerSeriesOnBall_complexAlpha {s : ℕ} (hs : 1 ≤ s) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ complexAlpha z s) (complexAlphaSeries s) 0 ⊤ := by
  have hrad := radius_complexAlphaSeries_eq_top hs
  have hp := (complexAlphaSeries s).hasFPowerSeriesOnBall (hrad ▸ ENNReal.zero_lt_top)
  rw [hrad] at hp
  refine hp.congr ?_
  intro z _
  simp only [complexAlpha_def, complexAlphaSeries_def, FormalMultilinearSeries.sum, smul_eq_mul,
    FormalMultilinearSeries.ofScalars_apply_eq, one_div_mul_eq_div]

/-- For $s \ge 1$ and every $x \in \mathbb{R}$, the power series
$\sum_{n=0}^\infty \frac{x^n}{(n!)^s}$ sums to `alpha x s`. -/
theorem hasSum_alpha {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / ((n ! : ℝ) ^ s)) (alpha x s) := by
  have h := (hasFPowerSeriesOnBall_alpha hs).hasSum (y := x) (Metric.mem_eball.mpr (by simp))
  simpa only [zero_add, alphaSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    one_div_mul_eq_div] using h

/-- For $s \ge 1$ and every $x \in \mathbb{R}$, $\sum_{n=0}^\infty \frac{x^n}{(n!)^s}$ is
summable. -/
theorem summable_alpha {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ n / ((n ! : ℝ) ^ s)) :=
  (hasSum_alpha hs x).summable

/-- For $s \ge 1$ and every $z \in \mathbb{C}$, the power series
$\sum_{n=0}^\infty \frac{z^n}{(n!)^s}$ sums to `complexAlpha z s`. -/
theorem hasSum_complexAlpha {s : ℕ} (hs : 1 ≤ s) (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n ! : ℂ) ^ s)) (complexAlpha z s) := by
  have h := (hasFPowerSeriesOnBall_complexAlpha hs).hasSum (y := z)
    (Metric.mem_eball.mpr (by simp))
  simpa only [zero_add, complexAlphaSeries_def, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, one_div_mul_eq_div] using h

/-- For $s \ge 1$ and every $z \in \mathbb{C}$, $\sum_{n=0}^\infty \frac{z^n}{(n!)^s}$ is
summable. -/
theorem summable_complexAlpha {s : ℕ} (hs : 1 ≤ s) (z : ℂ) :
    Summable (fun n : ℕ ↦ z ^ n / ((n ! : ℂ) ^ s)) :=
  (hasSum_complexAlpha hs z).summable

/-- Compatibility between the real and complex alpha functions along $\mathbb{R} \hookrightarrow
\mathbb{C}$ for $s \ge 1$. -/
@[simp]
theorem complexAlpha_ofReal {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    complexAlpha (x : ℂ) s = (alpha x s : ℂ) := by
  refine (hasSum_complexAlpha hs (x : ℂ)).unique ?_
  simpa using (Complex.hasSum_ofReal.mpr (hasSum_alpha hs x))

/-- Real part of `complexAlpha (x : ℂ) s` equals `alpha x s` for $s \ge 1$. -/
theorem complexAlpha_ofReal_re {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    (complexAlpha (x : ℂ) s).re = alpha x s := by
  rw [complexAlpha_ofReal hs x, Complex.ofReal_re]

/-! ### Exponential specialization at $s = 1$ -/

/-- At $s = 1$, the real alpha function reduces to the exponential function:
$\alpha(x, 1) = e^x$. -/
@[simp]
theorem alpha_one (x : ℝ) : alpha x 1 = Real.exp x := by
  refine (hasSum_alpha le_rfl x).unique ?_
  simpa [pow_one, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

/-- At $s = 1$, the complex alpha function reduces to the complex exponential function:
$\alpha_{\mathbb{C}}(z, 1) = e^z$. -/
@[simp]
theorem complexAlpha_one (z : ℂ) : complexAlpha z 1 = Complex.exp z := by
  refine (hasSum_complexAlpha le_rfl z).unique ?_
  simpa [pow_one, Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z

/-! ### Stirling differential equation for $\alpha(x, s)$ -/

private lemma summable_descFactorial_alpha {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (x : ℝ) :
    Summable (fun n : ℕ ↦ (n.descFactorial k : ℝ) * ((1 : ℝ) / ((n ! : ℝ) ^ s)) * x ^ (n - k)) := by
  have hf := hasFPowerSeriesOnBall_alpha hs
  set p := alphaSeries s
  have hy : ‖x‖ₑ < (⊤ : ℝ≥0∞) := by simp
  have hsum := ContinuousMultilinearMap.hasSum_eval
    ((p.hasFPowerSeriesOnBall_changeOrigin k (hf.r_pos.trans_le hf.r_le)).hasSum
      (Metric.mem_eball.mpr (by simpa using hy.trans_le hf.r_le))) fun _ ↦ (1 : ℝ)
  rw [zero_add] at hsum
  refine (((add_left_injective k).hasSum_iff fun n hn ↦ ?_).mp
    ((hsum.mul_left (k ! : ℝ)).congr_fun fun l ↦ ?_)).summable
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp fun h ↦ hn ⟨n - k, Nat.sub_add_cancel h⟩)]
  · simp only [Function.comp_apply, p, alphaSeries_def,
      FormalMultilinearSeries.changeOriginSeries_ofScalars_apply, add_comm l k,
      Nat.add_sub_cancel_left, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, smul_eq_mul,
      nsmul_eq_mul]
    rw [Nat.choose_symm_add]
    ring

private lemma stirling_term_succ_sum {s : ℕ} (hs : 1 ≤ s) (m : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 s,
        (Nat.stirlingSecond s k : ℝ) * x ^ (k - 1) *
          (((m + 1).descFactorial k : ℝ) * ((1 : ℝ) / (((m + 1)! : ℝ) ^ s)) *
            x ^ (m + 1 - k))) =
      x ^ m / ((m ! : ℝ) ^ s) := by
  have hterm : ∀ k ∈ Finset.Icc 1 s,
      (Nat.stirlingSecond s k : ℝ) * x ^ (k - 1) *
          (((m + 1).descFactorial k : ℝ) * ((1 : ℝ) / (((m + 1)! : ℝ) ^ s)) *
            x ^ (m + 1 - k)) =
        ((Nat.stirlingSecond s k * (m + 1).descFactorial k : ℕ) : ℝ) *
          (x ^ m / (((m + 1)! : ℝ) ^ s)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hkm : k ≤ m + 1
    · have hexp : (k - 1) + (m + 1 - k) = m := by omega
      have hpow : x ^ (k - 1) * x ^ (m + 1 - k) = x ^ m := by rw [← pow_add, hexp]
      push_cast
      calc (Nat.stirlingSecond s k : ℝ) * x ^ (k - 1) *
              (((m + 1).descFactorial k : ℝ) * (1 / (((m + 1)! : ℝ) ^ s)) * x ^ (m + 1 - k))
          = (Nat.stirlingSecond s k : ℝ) * ((m + 1).descFactorial k : ℝ) *
              ((x ^ (k - 1) * x ^ (m + 1 - k)) / (((m + 1)! : ℝ) ^ s)) := by ring
        _ = (Nat.stirlingSecond s k : ℝ) * ((m + 1).descFactorial k : ℝ) *
              (x ^ m / (((m + 1)! : ℝ) ^ s)) := by rw [hpow]
    · have hdesc : (m + 1).descFactorial k = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hdesc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum]
  have hsum_nat :
      (∑ k ∈ Finset.Icc 1 s, Nat.stirlingSecond s k * (m + 1).descFactorial k) =
        (m + 1) ^ s := by
    rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (m + 1) s]
    have hs0 : s ≠ 0 := by omega
    have hzero : Nat.stirlingSecond s 0 = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      exact Nat.stirlingSecond_succ_zero r
    have hrange : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), hzero, zero_mul, zero_add]
  rw [hsum_nat]
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hm_pow : ((m + 1 : ℝ) ^ s) ≠ 0 := pow_ne_zero s hm1
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_pow]
  field_simp

/-- **Stirling-number linear differential equation (sum form).** For every integer $s \ge 1$ and
every $x \in \mathbb{R}$,
$\sum_{k=1}^s \sigma_s^k x^{k-1} \frac{d^k}{dx^k} \alpha(x, s) = \alpha(x, s)$, where
$\sigma_s^k = S(s, k)$ denotes the Stirling number of the second kind. -/
theorem sum_stirlingSecond_mul_pow_iteratedDeriv_alpha {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 s,
        (Nat.stirlingSecond s k : ℝ) * x ^ (k - 1) *
          iteratedDeriv k (fun t : ℝ ↦ alpha t s) x) =
      alpha x s := by
  have hf := hasFPowerSeriesOnBall_alpha hs
  have hx : ‖x‖ₑ < (⊤ : ℝ≥0∞) := by simp
  have hderiv : ∀ k : ℕ,
      iteratedDeriv k (fun t : ℝ ↦ alpha t s) x =
        ∑' n : ℕ, (n.descFactorial k : ℝ) * ((1 : ℝ) / ((n ! : ℝ) ^ s)) * x ^ (n - k) :=
    fun k ↦ hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow hx k
  simp_rw [hderiv, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun k _ ↦ (summable_descFactorial_alpha hs k x).mul_left _]
  set F : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.Icc 1 s,
      (Nat.stirlingSecond s k : ℝ) * x ^ (k - 1) *
        ((n.descFactorial k : ℝ) * ((1 : ℝ) / ((n ! : ℝ) ^ s)) * x ^ (n - k))
  have hF_sum : Summable F :=
    summable_sum fun k _ ↦ (summable_descFactorial_alpha hs k x).mul_left _
  have hF0 : F 0 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hd : (0 : ℕ).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [hd]
  rw [hF_sum.tsum_eq_zero_add, hF0, zero_add]
  simp_rw [F, stirling_term_succ_sum hs _ x]
  exact (alpha_def x s).symm

/-- **Stirling-number linear differential equation for the alpha function.** For every integer
$s \ge 1$ and every $x \in \mathbb{R}$, $y(x) = \alpha(x, s)$ satisfies
$\sum_{k=1}^s \sigma_s^k x^{k-1} y^{(k)}(x) - y(x) = 0$. -/
theorem alpha_stirling_ode {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 s,
        (Nat.stirlingSecond s k : ℝ) * x ^ (k - 1) *
          iteratedDeriv k (fun t : ℝ ↦ alpha t s) x) -
      alpha x s = 0 :=
  sub_eq_zero.mpr (sum_stirlingSecond_mul_pow_iteratedDeriv_alpha hs x)

/-! ### Exponential generating function of Stirling numbers of the second kind -/

/-- **Exponential generating function of Stirling numbers of the second kind.** For all $k \in
\mathbb{N}$ and $x \in \mathbb{R}$,
$\sum_{s=0}^\infty \sigma_s^k \frac{x^s}{s!} = \frac{1}{k!}(e^x - 1)^k$. -/
theorem hasSum_stirlingSecond_egf (k : ℕ) (x : ℝ) :
    HasSum (fun s : ℕ ↦ (Nat.stirlingSecond s k : ℝ) * (x ^ s / (s ! : ℝ)))
      ((1 / (k ! : ℝ)) * (Real.exp x - 1) ^ k) := by
  have h := Real.hasSum_stirlingSecond_div_factorial k x
  rw [one_div_mul_eq_div]
  exact h.congr_fun fun s ↦ by ring

/-- **Lower-truncated exponential generating function of Stirling numbers of the second kind.**
Since $\sigma_s^k = 0$ for $s < k$, reindexing $s = j + k$ gives
$\frac{1}{k!}(e^x - 1)^k = \sum_{j=0}^\infty \sigma_{j+k}^k \frac{x^{j+k}}{(j+k)!}$. -/
theorem one_div_factorial_mul_exp_sub_one_pow (k : ℕ) (x : ℝ) :
    (1 / (k ! : ℝ)) * (Real.exp x - 1) ^ k =
      ∑' j : ℕ, (Nat.stirlingSecond (j + k) k : ℝ) * (x ^ (j + k) / ((j + k)! : ℝ)) := by
  let g : ℕ → ℝ := fun s ↦ (Nat.stirlingSecond s k : ℝ) * (x ^ s / (s ! : ℝ))
  have h : HasSum g ((1 / (k ! : ℝ)) * (Real.exp x - 1) ^ k) := hasSum_stirlingSecond_egf k x
  have hzero : (∑ i ∈ Finset.range k, g i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [g, Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hi)]
  have hshift : HasSum (fun j : ℕ ↦ g (j + k)) ((1 / (k ! : ℝ)) * (Real.exp x - 1) ^ k) := by
    refine (hasSum_nat_add_iff k).mpr ?_
    rw [hzero, add_zero]
    exact h
  exact hshift.tsum_eq.symm

/-- Counterexample to the literal mismatched-index series $\sum_{s=k}^\infty \sigma_s^k
\frac{x^n}{n!}$ with fixed $n \in \mathbb{N}$: at $k = 1$ and any $x \neq 0$, the summand equals
the nonzero constant $\frac{x^n}{n!}$ for all $s \ge 1$ and therefore fails to be summable. -/
theorem not_summable_stirlingSecond_const_term {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ¬ Summable (fun j : ℕ ↦ (Nat.stirlingSecond (j + 1) 1 : ℝ) * (x ^ n / (n ! : ℝ))) := by
  have hconst : (fun j : ℕ ↦ (Nat.stirlingSecond (j + 1) 1 : ℝ) * (x ^ n / (n ! : ℝ))) =
      fun _ : ℕ ↦ x ^ n / (n ! : ℝ) := by
    ext j
    rw [Nat.stirlingSecond_one_right]
    simp
  rw [hconst]
  intro hsum
  have hlim := hsum.tendsto_atTop_zero
  rw [tendsto_const_nhds_iff] at hlim
  exact div_ne_zero (pow_ne_zero n hx) (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hlim

/-- Concrete inequality refuting literal equality in $\frac{1}{k!}(e^x - 1)^k =
\sum_{s=k}^\infty \sigma_s^k \frac{x^n}{n!}$ at $k = 1$, $x = 1$, $n = 0$: the left-hand side is
$e - 1 > 0$ while the non-summable right-hand side defaults to $0$. -/
theorem one_div_factorial_exp_sub_one_ne_tsum_const_term :
    (1 / ((1 : ℕ)! : ℝ)) * (Real.exp 1 - 1) ^ 1 ≠
      ∑' j : ℕ, (Nat.stirlingSecond (j + 1) 1 : ℝ) * ((1 : ℝ) ^ 0 / ((0 : ℕ)! : ℝ)) := by
  rw [tsum_eq_zero_of_not_summable (not_summable_stirlingSecond_const_term one_ne_zero 0)]
  have hexp : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one, one_mul]
  linarith

/-! ### Generalized hypergeometric representation ${}_0F_2(; 1, 1; 1)$ and numerical bounds -/

private lemma regularizedHGFunCoeff_zero_pair_one (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {(1 : ℂ), (1 : ℂ)} n = 1 / ((n ! : ℂ) ^ 3) := by
  rw [Complex.regularizedHGFunCoeff]
  have hgamma : Complex.Gamma (1 + (n : ℂ)) = (n ! : ℂ) := by
    rw [add_comm]
    exact Complex.Gamma_nat_eq_factorial n
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, hgamma]
  ring

/-- For every $z \in \mathbb{C}$, the order-$3$ complex alpha function equals the generalized
hypergeometric function ${}_0F_2(; 1, 1; z)$ (`Complex.regularizedHGFun 0 {1, 1} z`, where
$\Gamma(1)\Gamma(1) = 1$ identifies ${}_0\tilde{F}_2(; 1, 1; z)$ with ${}_0F_2(; 1, 1; z)$). -/
theorem complexAlpha_three_eq_regularizedHGFun (z : ℂ) :
    complexAlpha z 3 = Complex.regularizedHGFun 0 {(1 : ℂ), (1 : ℂ)} z := by
  have hhg := Complex.hasSum_regularizedHGFun (a := 0) (b := {(1 : ℂ), (1 : ℂ)}) (by simp) z
  refine (hasSum_complexAlpha (by decide) z).unique (hhg.congr_fun fun n ↦ ?_)
  rw [regularizedHGFunCoeff_zero_pair_one, one_div_mul_eq_div]

/-- For every $x \in \mathbb{R}$, $\alpha(x, 3)$ equals the real part of the generalized
hypergeometric function ${}_0F_2(; 1, 1; x)$. -/
theorem alpha_three_eq_regularizedHGFun_re (x : ℝ) :
    alpha x 3 = (Complex.regularizedHGFun 0 {(1 : ℂ), (1 : ℂ)} (x : ℂ)).re := by
  rw [← complexAlpha_three_eq_regularizedHGFun, complexAlpha_ofReal_re (by decide)]

/-- Generalized hypergeometric identity
$\sum_{n=0}^\infty \frac{1}{(n!)^3} = {}_0F_2(; 1, 1; 1)$. -/
theorem tsum_inv_factorial_cube_eq_regularizedHGFun :
    (∑' n : ℕ, (1 : ℝ) / ((n ! : ℝ) ^ 3)) =
      (Complex.regularizedHGFun 0 {(1 : ℂ), (1 : ℂ)} 1).re := by
  simpa [alpha_def] using alpha_three_eq_regularizedHGFun_re 1

private lemma factorial_add_five_ge (k : ℕ) : 120 * 5 ^ k ≤ (k + 5)! := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hsucc : (k + 1 + 5)! = (k + 6) * (k + 5)! := by
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, Nat.factorial_succ]
    rw [hsucc]
    calc 120 * 5 ^ (k + 1) = 5 * (120 * 5 ^ k) := by ring
      _ ≤ (k + 6) * (k + 5)! := Nat.mul_le_mul (by omega) ih

/-- Sharp four-decimal rational enclosure
$2.1297 < \sum_{n=0}^\infty \frac{1}{(n!)^3} < 2.1298$. -/
theorem tsum_inv_factorial_cube_bounds :
    (21297 : ℝ) / 10000 < (∑' n : ℕ, (1 : ℝ) / ((n ! : ℝ) ^ 3)) ∧
      (∑' n : ℕ, (1 : ℝ) / ((n ! : ℝ) ^ 3)) < (21298 : ℝ) / 10000 := by
  have hsum := hasSum_alpha (s := 3) (by decide) 1
  simp only [one_pow] at hsum
  have hpart : (∑ n ∈ Finset.range 5, (1 : ℝ) / ((n ! : ℝ) ^ 3)) = 29441 / 13824 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  constructor
  · have hle := sum_le_hasSum (Finset.range 5) (fun n _ ↦ by positivity) hsum
    rw [← hsum.tsum_eq] at hle
    rw [hpart] at hle
    linarith
  · have hsplit := hsum.summable.sum_add_tsum_nat_add 5
    rw [hpart] at hsplit
    have hgeom : HasSum (fun k : ℕ ↦ ((1 : ℝ) / 1728000) * ((1 : ℝ) / 125) ^ k)
        ((1 : ℝ) / 1728000 * (1 - 1 / 125)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htail_summable : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 5)! : ℝ) ^ 3)) :=
      hsum.summable.comp_injective (add_left_injective 5)
    have htail_le : (∑' k : ℕ, (1 : ℝ) / (((k + 5)! : ℝ) ^ 3)) ≤
        ∑' k : ℕ, ((1 : ℝ) / 1728000) * ((1 : ℝ) / 125) ^ k := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_summable hgeom.summable
      have hfk : (120 * 5 ^ k : ℝ) ≤ ((k + 5)! : ℝ) := by
        exact_mod_cast factorial_add_five_ge k
      have hcube : (1728000 : ℝ) * (125 : ℝ) ^ k ≤ (((k + 5)! : ℝ) ^ 3) := by
        calc (1728000 : ℝ) * (125 : ℝ) ^ k = (120 * (5 : ℝ) ^ k) ^ 3 := by
              rw [mul_pow, ← pow_mul, mul_comm k 3, pow_mul]
              norm_num
          _ ≤ (((k + 5)! : ℝ) ^ 3) := by gcongr
      rw [show ((1 : ℝ) / 125) ^ k = 1 / (125 : ℝ) ^ k by rw [one_div_pow],
        one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hcube
    have htail_val : (1 : ℝ) / 1728000 * (1 - 1 / 125)⁻¹ = 1 / 1714176 := by norm_num
    linarith [hsplit, hsum.tsum_eq, hgeom.tsum_eq, htail_le, htail_val]

/-- Subtracting the $n = 0$ term $1 / (0!)^3 = 1$ yields the positive-index enclosure
$1.1297 < \sum_{n=1}^\infty \frac{1}{(n!)^3} < 1.1298$. -/
theorem tsum_succ_inv_factorial_cube_bounds :
    (11297 : ℝ) / 10000 < (∑' n : ℕ, (1 : ℝ) / (((n + 1)! : ℝ) ^ 3)) ∧
      (∑' n : ℕ, (1 : ℝ) / (((n + 1)! : ℝ) ^ 3)) < (11298 : ℝ) / 10000 := by
  have hsum := (hasSum_alpha (s := 3) (by decide) 1).summable
  simp only [one_pow] at hsum
  have h0 := hsum.tsum_eq_zero_add
  simp only [Nat.factorial_zero, Nat.cast_one, one_pow, div_one] at h0
  obtain ⟨hlo, hhi⟩ := tsum_inv_factorial_cube_bounds
  exact ⟨by linarith, by linarith⟩

/-- Counterexample to the omitted-$n=0$ numerical figure $\sum_{n=0}^\infty \frac{1}{(n!)^3}
\approx 1.1297$: the series starting at $n = 0$ differs from $1.1297$ by more than $1$. -/
theorem tsum_inv_factorial_cube_not_approx_one_point_one_two_nine_seven :
    ¬ |(∑' n : ℕ, (1 : ℝ) / ((n ! : ℝ) ^ 3)) - (11297 : ℝ) / 10000| < 1 := by
  obtain ⟨hlo, _⟩ := tsum_inv_factorial_cube_bounds
  rw [not_lt]
  have hpos : 1 ≤ (∑' n : ℕ, (1 : ℝ) / ((n ! : ℝ) ^ 3)) - (11297 : ℝ) / 10000 := by linarith
  exact hpos.trans (le_abs_self _)

end Papers.arxiv_1809_10607
