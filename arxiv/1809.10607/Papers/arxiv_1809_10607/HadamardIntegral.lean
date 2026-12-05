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

public import PaperLib.Analysis.SpecialFunctions.BesselPhase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1809_10607.AlphaSeries
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard-Product Bessel–Parseval Circle Integral and Order-2 Alpha Identities

This module formalizes the Bessel–Parseval circle integral for the Hadamard product of two power
series and its order-$2$ specializations from Hassan Jolany, *An identity for the infinite sum
$\sum_{n=0}^\infty \frac{1}{(n!)^3}$* (`arXiv:1809.10607v1`):
1. For power series $f(z) = \sum_{n=0}^\infty a_n z^n$ and $g(z) = \sum_{n=0}^\infty b_n z^n$
   with positive convergence radii $R$ and $R'$, the Hadamard product
   $h(z) = \sum_{n=0}^\infty a_n b_n z^n$ satisfies
   $h(uv) = \frac{1}{2\pi} \int_0^{2\pi} f(u e^{it}) g(v e^{-it})\,dt$ whenever $|u| < R$ and
   $|v| < R'$.
2. Specializing to $f(z) = g(z) = e^z$ yields
   $\sum_{n=0}^\infty \frac{x^n}{(n!)^2} = \frac{1}{2\pi} \int_0^{2\pi} e^{(x+1)\cos t}
   \cos((x-1)\sin t)\,dt$, its $x = 1$ specialization
   $\sum_{n=0}^\infty \frac{1}{(n!)^2} = \frac{1}{2\pi} \int_0^{2\pi} e^{2\cos t}\,dt$, and its
   connection to the modified Bessel function $I_0(\sqrt{a^2 + b^2})$.

## Main declarations

* `Papers.arxiv_1809_10607.hasSum_hadamard_circle_integral_complex`,
  `Papers.arxiv_1809_10607.hadamard_circle_integral_complex`:
  complex Hadamard-product Bessel–Parseval circle integral on `FormalMultilinearSeries.ofScalars`.
* `Papers.arxiv_1809_10607.hadamard_circle_integral_real`,
  `Papers.arxiv_1809_10607.hadamard_circle_integral_real_tsum`,
  `Papers.arxiv_1809_10607.hadamard_circle_integral_radius`:
  real-coefficient Hadamard-product circle integral for $-R < u < R$ and $-R' < v < R'$.
* `Papers.arxiv_1809_10607.hadamard_circle_integral_geometric_witness`:
  non-entire finite-radius witness ($R = R' = 1$, $u = 1/2$, $v = 1/3$).
* `Papers.arxiv_1809_10607.complexAlpha_two_eq_integral`,
  `Papers.arxiv_1809_10607.alpha_two_eq_integral`,
  `Papers.arxiv_1809_10607.tsum_pow_div_factorial_sq_eq_integral`:
  integral representation of $\alpha(x, 2) = \sum_{n=0}^\infty \frac{x^n}{(n!)^2}$.
* `Papers.arxiv_1809_10607.tsum_inv_factorial_sq_eq_integral`,
  `Papers.arxiv_1809_10607.one_div_two_pi_integral_exp_cos_add_sin_eq_besselI`,
  `Papers.arxiv_1809_10607.tsum_inv_factorial_sq_eq_besselI`:
  $x = 1$ cosine-exponential integral and $I_0$ evaluation.

## Source correspondence

* `main.tex` (`arXiv:1809.10607v1`):
  - Section 1, Theorem 1 (`main.tex:44-47`): `hasSum_hadamard_circle_integral_complex`,
    `hadamard_circle_integral_complex`, `hadamard_circle_integral_real`,
    `hadamard_circle_integral_real_tsum`, `hadamard_circle_integral_radius`,
    `hadamard_circle_integral_geometric_witness`.
  - Section 1 (`main.tex:49-50`): `complexAlpha_two_eq_integral`, `alpha_two_eq_integral`,
    `tsum_pow_div_factorial_sq_eq_integral`.
  - Section 1 (`main.tex:52-54`): `tsum_inv_factorial_sq_eq_integral`.
  - Section 1, Eq. (1) (`main.tex:59-62`):
    `one_div_two_pi_integral_exp_cos_add_sin_eq_besselI`, `tsum_inv_factorial_sq_eq_besselI`.
-/

public section

noncomputable section

namespace Papers.arxiv_1809_10607

open Filter MeasureTheory Topology
open scoped ENNReal Nat Real

/-! ### Orthogonality of complex exponentials on $[0, 2\pi]$ -/

private lemma enorm_cexp_real_mul_I (c t : ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))‖ₑ = 1 := by
  have heq : (c : ℂ) * Complex.I * (t : ℂ) = Complex.I * ((c * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq]
  exact Complex.eNorm_exp_I_mul_ofReal (c * t)

private lemma norm_cexp_real_mul_I (c t : ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))‖ = 1 := by
  have heq : (c : ℂ) * Complex.I * (t : ℂ) = Complex.I * ((c * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_I_mul_ofReal (c * t)

private lemma integral_cexp_nat_sub (n m : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (t : ℂ)) ^ n * Complex.exp (-Complex.I * (t : ℂ)) ^ m =
      if n = m then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hnm
  · subst hnm
    have h1 : ∀ t : ℝ,
        Complex.exp (Complex.I * (t : ℂ)) ^ n * Complex.exp (-Complex.I * (t : ℂ)) ^ n = 1 := by
      intro t
      rw [← mul_pow, ← Complex.exp_add]
      ring_nf
      simp
    simp_rw [h1]
    simp
  · let k : ℤ := (n : ℤ) - (m : ℤ)
    have hk0 : (k : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Nat.cast_injective.ne hnm)
    have hIk : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hk0
    have hrew : ∀ t : ℝ,
        Complex.exp (Complex.I * (t : ℂ)) ^ n * Complex.exp (-Complex.I * (t : ℂ)) ^ m =
          Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
      intro t
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [k, Int.cast_sub, Int.cast_natCast]
      ring
    simp_rw [hrew]
    let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ))
          (Complex.I * (k : ℂ)) t := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (Complex.I * (k : ℂ))
      exact ((hd1.cexp).div_const (Complex.I * (k : ℂ))).congr_deriv
        (mul_div_cancel_right₀ _ hIk)
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have heq : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I k
    dsimp only [F]
    rw [hper]
    simp

/-! ### Complex Hadamard-product Bessel–Parseval circle integral -/

private lemma summable_norm_mul_pow_of_enorm_lt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a : ℕ → 𝕜) {R : ℝ≥0∞} (hR : R ≤ (FormalMultilinearSeries.ofScalars 𝕜 a).radius)
    {u : 𝕜} (hu : ‖u‖ₑ < R) :
    Summable (fun n : ℕ ↦ ‖a n‖ * ‖u‖ ^ n) := by
  have hur : (‖u‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars 𝕜 a).radius := by
    simpa [eNorm_eq_nnNorm] using hu.trans_le hR
  have hs := (FormalMultilinearSeries.ofScalars 𝕜 a).summable_norm_mul_pow hur
  simpa [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm] using hs

private lemma continuous_circle_eval {f : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 R)
    {u : ℂ} (hu : ‖u‖ₑ < R) (c : ℝ) :
    Continuous (fun t : ℝ ↦ f (u * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)))) := by
  have hcont_ball : ContinuousOn f (Metric.eball 0 R) := hf.analyticOnNhd.continuousOn
  have hpath : Continuous (fun t : ℝ ↦ u * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  refine hcont_ball.comp_continuous hpath fun t ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, eNorm_mul, enorm_cexp_real_mul_I, mul_one]
  exact hu

private lemma hasSum_circle_eval {f : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 R)
    {u : ℂ} (hu : ‖u‖ₑ < R) (c t : ℝ) :
    HasSum (fun n : ℕ ↦ a n * u ^ n * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)) ^ n)
      (f (u * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)))) := by
  have hmem : u * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)) ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_mul, enorm_cexp_real_mul_I, mul_one]
    exact hu
  have hs := hf.hasSum hmem
  rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]
  ring

private lemma norm_circle_eval_le_tsum {g : ℂ → ℂ} {b : ℕ → ℂ} {R' : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) 0 R')
    {v : ℂ} (hv : ‖v‖ₑ < R') (c t : ℝ) :
    ‖g (v * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)))‖ ≤ ∑' m : ℕ, ‖b m‖ * ‖v‖ ^ m := by
  have hs := hasSum_circle_eval hg hv c t
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖b m‖ * ‖v‖ ^ m) :=
    summable_norm_mul_pow_of_enorm_lt b hg.r_le hv
  rw [← hs.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun m ↦ ?_))
  · refine hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_cexp_real_mul_I, one_pow, mul_one]
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_cexp_real_mul_I, one_pow, mul_one]

private lemma integral_cexp_pow_mul_circle_neg {g : ℂ → ℂ} {b : ℕ → ℂ} {R' : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) 0 R')
    {v : ℂ} (hv : ‖v‖ₑ < R') (n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (t : ℂ)) ^ n * g (v * Complex.exp (-Complex.I * (t : ℂ))) =
      (2 * Real.pi : ℂ) * (b n * v ^ n) := by
  have hsum_b : Summable (fun m : ℕ ↦ ‖b m‖ * ‖v‖ ^ m) :=
    summable_norm_mul_pow_of_enorm_lt b hg.r_le hv
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (b m * v ^ m) * (Complex.exp (Complex.I * (t : ℂ)) ^ n *
      Complex.exp (-Complex.I * (t : ℂ)) ^ m)
  have hdom : HasSum (fun m : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), F m t)
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (t : ℂ)) ^ n * g (v * Complex.exp (-Complex.I * (t : ℂ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ ‖b m‖ * ‖v‖ ^ m) ?_ ?_ ?_ intervalIntegrable_const ?_
    · intro m
      exact (continuous_const.mul
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).pow n).mul
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).pow m))).aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun t _ ↦ le_of_eq ?_
      have h1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal t
      have h2 : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
        have hneg : -(Complex.I * (t : ℂ)) = ((-1 : ℝ) : ℂ) * Complex.I * (t : ℂ) := by
          push_cast; ring
        rw [hneg]
        exact norm_cexp_real_mul_I (-1) t
      simp [F, norm_pow, h1, h2]
    · exact ae_of_all _ fun _ _ ↦ hsum_b
    · refine ae_of_all _ fun t _ ↦ ?_
      have hs := (hasSum_circle_eval hg hv (-1) t).mul_left
        (Complex.exp (Complex.I * (t : ℂ)) ^ n)
      have heq_neg : ((-1 : ℝ) : ℂ) * Complex.I * (t : ℂ) = -Complex.I * (t : ℂ) := by
        push_cast; ring
      rw [heq_neg] at hs
      exact hs.congr_fun fun m ↦ by simp only [F]; ring
  have hterm : ∀ m : ℕ, ∫ t in (0 : ℝ)..(2 * Real.pi), F m t =
      if m = n then (2 * Real.pi : ℂ) * (b n * v ^ n) else 0 := by
    intro m
    simp only [F, intervalIntegral.integral_const_mul]
    by_cases hmn : m = n
    · subst hmn
      simp only [integral_cexp_nat_sub, ↓reduceIte]
      ring
    · simp only [integral_cexp_nat_sub, Ne.symm hmn, hmn, ↓reduceIte, mul_zero]
  simp_rw [hterm] at hdom
  exact hdom.unique (hasSum_ite_eq n ((2 * Real.pi : ℂ) * (b n * v ^ n)))

/-- **Complex Hadamard-product Bessel–Parseval circle integral (`HasSum` form).** If
$f(z) = \sum_{n=0}^\infty a_n z^n$ on $B(0, R)$ and $g(z) = \sum_{n=0}^\infty b_n z^n$ on
$B(0, R')$, then for all $u, v \in \mathbb{C}$ with $\|u\| < R$ and $\|v\| < R'$, the Hadamard
product series $\sum_{n=0}^\infty a_n b_n (uv)^n$ sums to
$\frac{1}{2\pi} \int_0^{2\pi} f(u e^{it}) g(v e^{-it})\,dt$. -/
theorem hasSum_hadamard_circle_integral_complex {a b : ℕ → ℂ} {f g : ℂ → ℂ} {R R' : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 R)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) 0 R')
    {u v : ℂ} (hu : ‖u‖ₑ < R) (hv : ‖v‖ₑ < R') :
    HasSum (fun n : ℕ ↦ a n * b n * (u * v) ^ n)
      ((1 / (2 * Real.pi) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          f (u * Complex.exp (Complex.I * (t : ℂ))) *
            g (v * Complex.exp (-Complex.I * (t : ℂ)))) := by
  have hsum_a : Summable (fun n : ℕ ↦ ‖a n‖ * ‖u‖ ^ n) :=
    summable_norm_mul_pow_of_enorm_lt a hf.r_le hu
  let Mg : ℝ := ∑' m : ℕ, ‖b m‖ * ‖v‖ ^ m
  have hg_cont : Continuous (fun t : ℝ ↦ g (v * Complex.exp (-Complex.I * (t : ℂ)))) := by
    simpa [neg_mul] using continuous_circle_eval hg hv (-1)
  let G : ℕ → ℝ → ℂ := fun n t ↦
    (a n * u ^ n) * (Complex.exp (Complex.I * (t : ℂ)) ^ n *
      g (v * Complex.exp (-Complex.I * (t : ℂ))))
  have hdom : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), G n t)
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        f (u * Complex.exp (Complex.I * (t : ℂ))) *
          g (v * Complex.exp (-Complex.I * (t : ℂ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (‖a n‖ * ‖u‖ ^ n) * Mg) ?_ ?_ ?_ intervalIntegrable_const ?_
    · intro n
      exact (continuous_const.mul
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).pow n).mul
          hg_cont)).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun t _ ↦ ?_
      have h1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal t
      have hgb : ‖g (v * Complex.exp (-Complex.I * (t : ℂ)))‖ ≤ Mg := by
        simpa [Mg, neg_mul] using norm_circle_eval_le_tsum hg hv (-1) t
      calc ‖G n t‖
          = (‖a n‖ * ‖u‖ ^ n) * ‖g (v * Complex.exp (-Complex.I * (t : ℂ)))‖ := by
            simp [G, norm_pow, h1]
        _ ≤ (‖a n‖ * ‖u‖ ^ n) * Mg :=
            mul_le_mul_of_nonneg_left hgb (by positivity)
    · exact ae_of_all _ fun _ _ ↦ hsum_a.mul_right Mg
    · refine ae_of_all _ fun t _ ↦ ?_
      have hs := (hasSum_circle_eval hf hu 1 t).mul_right
        (g (v * Complex.exp (-Complex.I * (t : ℂ))))
      have heq1 : ((1 : ℝ) : ℂ) * Complex.I * (t : ℂ) = Complex.I * (t : ℂ) := by
        push_cast; ring
      rw [heq1] at hs
      exact hs.congr_fun fun n ↦ by simp only [G]; ring
  have hmul := hdom.mul_left ((1 / (2 * Real.pi) : ℂ))
  refine hmul.congr_fun fun n ↦ ?_
  have hn_int : ∫ t in (0 : ℝ)..(2 * Real.pi), G n t =
      (a n * u ^ n) * ((2 * Real.pi : ℂ) * (b n * v ^ n)) := by
    simp only [G, intervalIntegral.integral_const_mul,
      integral_cexp_pow_mul_circle_neg hg hv n]
  rw [hn_int]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  rw [mul_pow]
  field_simp [h2pi]

/-- **Complex Hadamard-product Bessel–Parseval circle integral.** If $f$, $g$, and $h$ are given
by $\sum_{n=0}^\infty a_n z^n$, $\sum_{n=0}^\infty b_n z^n$, and
$\sum_{n=0}^\infty a_n b_n z^n$, then $h(uv) = \frac{1}{2\pi} \int_0^{2\pi} f(u e^{it})
g(v e^{-it})\,dt$ whenever $\|u\| < R$ and $\|v\| < R'$. -/
theorem hadamard_circle_integral_complex {a b : ℕ → ℂ} {f g : ℂ → ℂ} {R R' : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 R)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) 0 R')
    {u v : ℂ} (hu : ‖u‖ₑ < R) (hv : ‖v‖ₑ < R') :
    (∑' n : ℕ, a n * b n * (u * v) ^ n) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          f (u * Complex.exp (Complex.I * (t : ℂ))) *
            g (v * Complex.exp (-Complex.I * (t : ℂ))) :=
  (hasSum_hadamard_circle_integral_complex hf hg hu hv).tsum_eq

/-! ### Real-coefficient Hadamard-product Bessel–Parseval circle integral -/

private lemma enorm_complex_ofReal (u : ℝ) : ‖(u : ℂ)‖ₑ = ‖u‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
  congr 1
  ext
  exact Complex.norm_real u

/-- Complexification preserves the convergence radius of a real scalar formal power series. -/
theorem radius_ofScalars_complex_ofReal (a : ℕ → ℝ) :
    (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (a n : ℂ))).radius =
      (FormalMultilinearSeries.ofScalars ℝ a).radius := by
  simp only [FormalMultilinearSeries.radius, FormalMultilinearSeries.ofScalars_norm,
    Complex.norm_real]

/-- Absolute summability of the real Hadamard product $\sum_{n=0}^\infty a_n b_n (uv)^n$ whenever
$|u| < R$ and $|v| < R'$. -/
theorem summable_hadamard_real (a b : ℕ → ℝ) {R R' : ℝ≥0∞}
    (ha : R ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (hb : R' ≤ (FormalMultilinearSeries.ofScalars ℝ b).radius)
    {u v : ℝ} (hu : ‖u‖ₑ < R) (hv : ‖v‖ₑ < R') :
    Summable (fun n : ℕ ↦ a n * b n * (u * v) ^ n) := by
  have haC : R ≤ (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (a n : ℂ))).radius := by
    rwa [radius_ofScalars_complex_ofReal]
  have hbC : R' ≤ (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (b n : ℂ))).radius := by
    rwa [radius_ofScalars_complex_ofReal]
  have hRp : 0 < R := zero_le.trans_lt hu
  have hR'p : 0 < R' := zero_le.trans_lt hv
  let pA := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (a n : ℂ))
  let pB := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (b n : ℂ))
  have hf := (pA.hasFPowerSeriesOnBall (hRp.trans_le haC)).mono hRp haC
  have hg := (pB.hasFPowerSeriesOnBall (hR'p.trans_le hbC)).mono hR'p hbC
  have huC : ‖(u : ℂ)‖ₑ < R := (enorm_complex_ofReal u).trans_lt hu
  have hvC : ‖(v : ℂ)‖ₑ < R' := (enorm_complex_ofReal v).trans_lt hv
  have hsC := (hasSum_hadamard_circle_integral_complex hf hg huC hvC).summable
  exact Complex.summable_ofReal.mp (hsC.congr fun n ↦ by push_cast; rfl)

/-- **Hadamard-product Bessel–Parseval circle integral for real power series (exact radius
form).** Let $f(z) = \sum_{n=0}^\infty a_n z^n$ and $g(z) = \sum_{n=0}^\infty b_n z^n$ have
real coefficients and nonzero convergence radii $R$ and $R'$, and let
$h(x) = \sum_{n=0}^\infty a_n b_n x^n$. For all $u, v \in \mathbb{R}$ with $\|u\|_e < R$ and
$\|v\|_e < R'$,
$h(uv) = \frac{1}{2\pi} \int_0^{2\pi} f(u e^{it}) g(v e^{-it})\,dt$. -/
theorem hadamard_circle_integral_radius (a b : ℕ → ℝ)
    (hR : (FormalMultilinearSeries.ofScalars ℝ a).radius ≠ 0)
    (hR' : (FormalMultilinearSeries.ofScalars ℝ b).radius ≠ 0)
    {u v : ℝ}
    (hu : ‖u‖ₑ < (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (hv : ‖v‖ₑ < (FormalMultilinearSeries.ofScalars ℝ b).radius) :
    ((∑' n : ℕ, a n * b n * (u * v) ^ n : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (∑' n : ℕ, (a n : ℂ) * ((u : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ n) *
            (∑' n : ℕ, (b n : ℂ) * ((v : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) ^ n) := by
  let pA := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (a n : ℂ))
  let pB := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (b n : ℂ))
  have hpA : 0 < pA.radius := by
    rw [radius_ofScalars_complex_ofReal]
    exact pos_iff_ne_zero.mpr hR
  have hpB : 0 < pB.radius := by
    rw [radius_ofScalars_complex_ofReal]
    exact pos_iff_ne_zero.mpr hR'
  have hf := pA.hasFPowerSeriesOnBall hpA
  have hg := pB.hasFPowerSeriesOnBall hpB
  have huC : ‖(u : ℂ)‖ₑ < pA.radius := by
    rw [enorm_complex_ofReal, radius_ofScalars_complex_ofReal]
    exact hu
  have hvC : ‖(v : ℂ)‖ₑ < pB.radius := by
    rw [enorm_complex_ofReal, radius_ofScalars_complex_ofReal]
    exact hv
  have hmain := hadamard_circle_integral_complex hf hg huC hvC
  have hsum_real := summable_hadamard_real a b le_rfl le_rfl hu hv
  have hlhs : ((∑' n : ℕ, a n * b n * (u * v) ^ n : ℝ) : ℂ) =
      ∑' n : ℕ, (a n : ℂ) * (b n : ℂ) * ((u : ℂ) * (v : ℂ)) ^ n := by
    rw [← (Complex.hasSum_ofReal.mpr hsum_real.hasSum).tsum_eq]
    exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hlhs, hmain]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [pA, pB, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]

/-- **Hadamard-product Bessel–Parseval circle integral for real power series (`tsum` form on
$(-R, R) \times (-R', R')$).** If $f(z) = \sum_{n=0}^\infty a_n z^n$ and
$g(z) = \sum_{n=0}^\infty b_n z^n$ have real coefficients and convergence radii at least
$R > 0$ and $R' > 0$, then for all $-R < u < R$ and $-R' < v < R'$,
$\sum_{n=0}^\infty a_n b_n (uv)^n = \frac{1}{2\pi} \int_0^{2\pi} f(u e^{it}) g(v e^{-it})\,dt$. -/
theorem hadamard_circle_integral_real_tsum (a b : ℕ → ℝ) {R R' : ℝ}
    (hR : 0 < R) (hR' : 0 < R')
    (ha : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (hb : ENNReal.ofReal R' ≤ (FormalMultilinearSeries.ofScalars ℝ b).radius)
    {u v : ℝ} (hu₁ : -R < u) (hu₂ : u < R) (hv₁ : -R' < v) (hv₂ : v < R') :
    ((∑' n : ℕ, a n * b n * (u * v) ^ n : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (∑' n : ℕ, (a n : ℂ) * ((u : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ n) *
            (∑' n : ℕ, (b n : ℂ) * ((v : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) ^ n) := by
  have hu_lt : ‖u‖ₑ < ENNReal.ofReal R := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_ofReal_iff hR |>.mpr (abs_lt.mpr ⟨hu₁, hu₂⟩)
  have hv_lt : ‖v‖ₑ < ENNReal.ofReal R' := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_ofReal_iff hR' |>.mpr (abs_lt.mpr ⟨hv₁, hv₂⟩)
  have hRa : (FormalMultilinearSeries.ofScalars ℝ a).radius ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr hR).trans_le ha).ne'
  have hRb : (FormalMultilinearSeries.ofScalars ℝ b).radius ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr hR').trans_le hb).ne'
  exact hadamard_circle_integral_radius a b hRa hRb (hu_lt.trans_le ha) (hv_lt.trans_le hb)

/-- **Hadamard-product Bessel–Parseval circle integral (`HasFPowerSeriesOnBall` form on
$(-R, R) \times (-R', R')$).** Given analytic functions $f, g : \mathbb{C} \to \mathbb{C}$ with
real-coefficient Taylor series $\sum_{n=0}^\infty a_n z^n$ on $B(0, R)$ and
$\sum_{n=0}^\infty b_n z^n$ on $B(0, R')$ ($R, R' > 0$) and $h(x) = \sum_{n=0}^\infty a_n b_n x^n$,
for all $-R < u < R$ and $-R' < v < R'$,
$h(uv) = \frac{1}{2\pi} \int_0^{2\pi} f(u e^{it}) g(v e^{-it})\,dt$. -/
theorem hadamard_circle_integral_real {a b : ℕ → ℝ} {f g : ℂ → ℂ} {R R' : ℝ}
    (hR : 0 < R) (hR' : 0 < R')
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (a n : ℂ))) 0 (ENNReal.ofReal R))
    (hg : HasFPowerSeriesOnBall g
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (b n : ℂ))) 0 (ENNReal.ofReal R'))
    {u v : ℝ} (hu₁ : -R < u) (hu₂ : u < R) (hv₁ : -R' < v) (hv₂ : v < R') :
    ((∑' n : ℕ, a n * b n * (u * v) ^ n : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          f ((u : ℂ) * Complex.exp (Complex.I * (t : ℂ))) *
            g ((v : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) := by
  have huR : ‖u‖ₑ < ENNReal.ofReal R := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (abs_lt.mpr ⟨hu₁, hu₂⟩)
  have hvR : ‖v‖ₑ < ENNReal.ofReal R' := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hR').mpr (abs_lt.mpr ⟨hv₁, hv₂⟩)
  have huC : ‖(u : ℂ)‖ₑ < ENNReal.ofReal R := (enorm_complex_ofReal u).trans_lt huR
  have hvC : ‖(v : ℂ)‖ₑ < ENNReal.ofReal R' := (enorm_complex_ofReal v).trans_lt hvR
  have ha : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    rw [← radius_ofScalars_complex_ofReal]
    exact hf.r_le
  have hb : ENNReal.ofReal R' ≤ (FormalMultilinearSeries.ofScalars ℝ b).radius := by
    rw [← radius_ofScalars_complex_ofReal]
    exact hg.r_le
  have hsum_real := summable_hadamard_real a b ha hb huR hvR
  have hlhs : ((∑' n : ℕ, a n * b n * (u * v) ^ n : ℝ) : ℂ) =
      ∑' n : ℕ, (a n : ℂ) * (b n : ℂ) * ((u : ℂ) * (v : ℂ)) ^ n := by
    rw [← (Complex.hasSum_ofReal.mpr hsum_real.hasSum).tsum_eq]
    exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hlhs]
  exact hadamard_circle_integral_complex hf hg huC hvC

/-- Concrete finite-radius witness for the Hadamard-product circle integral: for the geometric
series $f(z) = g(z) = (1 - z)^{-1} = \sum_{n=0}^\infty z^n$ of finite convergence radius
$R = R' = 1$ evaluated at $u = 1/2 \in (-1, 1)$ and $v = 1/3 \in (-1, 1)$,
$\frac{1}{2\pi} \int_0^{2\pi} (1 - \frac{1}{2} e^{it})^{-1} (1 - \frac{1}{3} e^{-it})^{-1}\,dt =
\frac{6}{5}$. -/
theorem hadamard_circle_integral_geometric_witness :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          (1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))⁻¹ *
            (1 - (1 / 3 : ℂ) * Complex.exp (-Complex.I * (t : ℂ)))⁻¹) =
      (6 / 5 : ℂ) := by
  have hf : HasFPowerSeriesOnBall (fun z : ℂ ↦ (1 - z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ (fun _ : ℕ ↦ ((1 : ℝ) : ℂ))) 0 (ENNReal.ofReal 1) := by
    simpa [formalMultilinearSeries_geometric_eq_ofScalars] using
      (hasFPowerSeriesOnBall_inv_one_sub (𝕜 := ℂ) (𝕝 := ℂ))
  have hmain := (hadamard_circle_integral_real (R := 1) (R' := 1) zero_lt_one zero_lt_one
    hf hf (u := 1 / 2) (v := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  simp only [one_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hmain
  rw [hmain]
  have hgeom : (∑' n : ℕ, ((1 / 2 : ℝ) * (1 / 3 : ℝ)) ^ n) = 6 / 5 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  rw [hgeom]
  norm_num

/-! ### Order-$2$ integral representations and modified Bessel $I_0$ connection -/

private lemma hasFPowerSeriesOnBall_complex_exp :
    HasFPowerSeriesOnBall Complex.exp
      (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ (1 : ℂ) / (n ! : ℂ))) 0 ⊤ := by
  have h := hasFPowerSeriesOnBall_complexAlpha (s := 1) le_rfl
  simp only [complexAlpha_one, complexAlphaSeries_def, pow_one] at h
  exact h

/-- **Complex order-$2$ alpha circle integral.** For every $z \in \mathbb{C}$,
$\alpha_{\mathbb{C}}(z, 2) = \frac{1}{2\pi} \int_0^{2\pi} e^{(z + 1)\cos t}
\cos((z - 1)\sin t)\,dt$. -/
theorem complexAlpha_two_eq_integral (z : ℂ) :
    complexAlpha z 2 =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((z + 1) * (Real.cos t : ℂ)) *
            Complex.cos ((z - 1) * (Real.sin t : ℂ)) := by
  have hhad := hasSum_hadamard_circle_integral_complex
    hasFPowerSeriesOnBall_complex_exp hasFPowerSeriesOnBall_complex_exp
    (u := z) (v := 1) (by simp) (by simp)
  have halpha : HasSum (fun n : ℕ ↦ ((1 : ℂ) / (n ! : ℂ)) * ((1 : ℂ) / (n ! : ℂ)) * (z * 1) ^ n)
      (complexAlpha z 2) := by
    refine (hasSum_complexAlpha (s := 2) (by decide) z).congr_fun fun n ↦ ?_
    ring
  rw [halpha.unique hhad]
  congr 1
  have hexp_split : ∀ t : ℝ,
      Complex.exp (z * Complex.exp (Complex.I * (t : ℂ))) *
          Complex.exp (1 * Complex.exp (-Complex.I * (t : ℂ))) =
        Complex.exp ((z + 1) * (Real.cos t : ℂ)) *
          Complex.cos ((z - 1) * (Real.sin t : ℂ)) +
        Complex.I * (Complex.exp ((z + 1) * (Real.cos t : ℂ)) *
          Complex.sin ((z - 1) * (Real.sin t : ℂ))) := by
    intro t
    have hpos : Complex.exp (Complex.I * (t : ℂ)) =
        (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [mul_comm]
    have hneg : Complex.exp (-Complex.I * (t : ℂ)) =
        (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
      have ht : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ht, Complex.exp_mul_I]
      simp [sub_eq_add_neg, mul_comm]
    rw [← Complex.exp_add, hpos, hneg]
    have harg : z * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) +
        1 * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) =
        (z + 1) * (Real.cos t : ℂ) + ((z - 1) * (Real.sin t : ℂ)) * Complex.I := by
      ring
    rw [harg, Complex.exp_add, Complex.exp_mul_I]
    ring
  simp_rw [hexp_split]
  have hc_int : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp ((z + 1) * (Real.cos t : ℂ)) *
        Complex.cos ((z - 1) * (Real.sin t : ℂ))) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp Real.continuous_cos))).mul
      (Complex.continuous_cos.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp Real.continuous_sin)))).intervalIntegrable 0 (2 * Real.pi)
  have hs_int : IntervalIntegrable
      (fun t : ℝ ↦ Complex.I * (Complex.exp ((z + 1) * (Real.cos t : ℂ)) *
        Complex.sin ((z - 1) * (Real.sin t : ℂ)))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp Real.continuous_cos))).mul
      (Complex.continuous_sin.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp Real.continuous_sin))))).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hc_int hs_int, intervalIntegral.integral_const_mul]
  have hodd : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((z + 1) * (Real.cos t : ℂ)) *
        Complex.sin ((z - 1) * (Real.sin t : ℂ)) = 0 := by
    let ψ : ℝ → ℂ := fun t ↦ Complex.exp ((z + 1) * (Real.cos t : ℂ)) *
      Complex.sin ((z - 1) * (Real.sin t : ℂ))
    have hrefl : ∫ t in (0 : ℝ)..(2 * Real.pi), ψ (2 * Real.pi - t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ψ t := by
      simp [intervalIntegral.integral_comp_sub_left ψ (2 * Real.pi)]
    have hneg_ψ : ∀ t : ℝ, ψ (2 * Real.pi - t) = -ψ t := by
      intro t
      simp only [ψ, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Complex.ofReal_neg, mul_neg,
        Complex.sin_neg]
    simp_rw [hneg_ψ, intervalIntegral.integral_neg] at hrefl
    have hsum_zero :
        (∫ t in (0 : ℝ)..(2 * Real.pi), ψ t) + ∫ t in (0 : ℝ)..(2 * Real.pi), ψ t = 0 := by
      nth_rw 1 [← hrefl]
      exact neg_add_cancel _
    have hzero : (2 : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), ψ t = 0 := by
      rwa [two_mul]
    exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero
  rw [hodd, mul_zero, add_zero]

/-- **Real order-$2$ alpha circle integral.** For every $x \in \mathbb{R}$,
$\alpha(x, 2) = \frac{1}{2\pi} \int_0^{2\pi} e^{(x + 1)\cos t} \cos((x - 1)\sin t)\,dt$. -/
theorem alpha_two_eq_integral (x : ℝ) :
    alpha x 2 =
      (1 / (2 * Real.pi)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.exp ((x + 1) * Real.cos t) * Real.cos ((x - 1) * Real.sin t) := by
  have hc := complexAlpha_two_eq_integral (x : ℂ)
  rw [complexAlpha_ofReal (by decide) x] at hc
  have hcast : ∀ t : ℝ,
      Complex.exp (((x : ℂ) + 1) * (Real.cos t : ℂ)) *
          Complex.cos (((x : ℂ) - 1) * (Real.sin t : ℂ)) =
        ((Real.exp ((x + 1) * Real.cos t) * Real.cos ((x - 1) * Real.sin t) : ℝ) : ℂ) := by
    intro t
    have ha : ((x : ℂ) + 1) * (Real.cos t : ℂ) = (((x + 1) * Real.cos t : ℝ) : ℂ) := by
      push_cast; ring
    have hb : ((x : ℂ) - 1) * (Real.sin t : ℂ) = (((x - 1) * Real.sin t : ℝ) : ℂ) := by
      push_cast; ring
    rw [ha, hb, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
  simp_rw [hcast] at hc
  rw [intervalIntegral.integral_ofReal] at hc
  exact Complex.ofReal_injective (hc.trans (by push_cast; rfl))

/-- **Order-$2$ factorial-square series integral identity.** For every $x \in \mathbb{R}$,
$\sum_{n=0}^\infty \frac{x^n}{(n!)^2} = \frac{1}{2\pi} \int_0^{2\pi} e^{(x + 1)\cos t}
\cos((x - 1)\sin t)\,dt$. -/
theorem tsum_pow_div_factorial_sq_eq_integral (x : ℝ) :
    (∑' n : ℕ, x ^ n / ((n ! : ℝ) ^ 2)) =
      (1 / (2 * Real.pi)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.exp ((x + 1) * Real.cos t) * Real.cos ((x - 1) * Real.sin t) := by
  simpa [alpha_def] using alpha_two_eq_integral x

/-- **Inverse squared-factorial sum integral.** Specializing $x = 1$ gives
$\sum_{n=0}^\infty \frac{1}{(n!)^2} = \frac{1}{2\pi} \int_0^{2\pi} e^{2\cos t}\,dt$. -/
theorem tsum_inv_factorial_sq_eq_integral :
    (∑' n : ℕ, (1 : ℝ) / ((n ! : ℝ) ^ 2)) =
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (2 * Real.cos t) := by
  have h := tsum_pow_div_factorial_sq_eq_integral 1
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- **Linear-phase exponential circle integral for $I_0$.** For all $a, b \in \mathbb{R}$,
$\frac{1}{2\pi} \int_{-\pi}^\pi e^{a\cos x + b\sin x}\,dx = I_0(\sqrt{a^2 + b^2})$. -/
theorem one_div_two_pi_integral_exp_cos_add_sin_eq_besselI (a b : ℝ) :
    (1 / (2 * Real.pi)) *
        (∫ x in -Real.pi..Real.pi, Real.exp (a * Real.cos x + b * Real.sin x)) =
      Real.besselI 0 (Real.sqrt (a ^ 2 + b ^ 2)) :=
  Real.one_div_two_pi_mul_integral_exp_mul_cos_add_mul_sin a b

/-- Combining $\sum_{n=0}^\infty \frac{1}{(n!)^2} = \frac{1}{2\pi} \int_0^{2\pi} e^{2\cos t}\,dt$
with the modified Bessel circle integral gives $\sum_{n=0}^\infty \frac{1}{(n!)^2} = I_0(2)$. -/
theorem tsum_inv_factorial_sq_eq_besselI :
    (∑' n : ℕ, (1 : ℝ) / ((n ! : ℝ) ^ 2)) = Real.besselI 0 2 := by
  rw [tsum_inv_factorial_sq_eq_integral]
  have hb := Real.integral_zero_two_pi_exp_mul_cos_add_mul_sin 2 0
  have hsq : Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [zero_mul, add_zero, hsq] at hb
  rw [hb]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hpi]

end Papers.arxiv_1809_10607
