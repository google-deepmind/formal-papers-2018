module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Analytical Covariance Kernel of the Stationary Fractional Ornstein–Uhlenbeck Process

This module formalizes the analytical covariance kernel $r(t)$ of the one-dimensional stationary
fractional Ornstein–Uhlenbeck process together with its generalized hypergeometric series,
hyperbolic, exponential, double-integral, and spectral cosine representations, and its second-order
differential equation from Section 3.1.1 of Zhongmin Qian and Xingcheng Xu, *"Lévy Area Analysis
and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory"*
(`arXiv:1803.11039v3`), proved under standard Lean axioms. Large-time decay, $2H$-Hölder
continuity, and Lemma 3.1 convexity/concavity regimes are established in
`Papers.arxiv_1803_11039.StationaryKernelAsymptotics`.

## Main declarations

* `Papers.arxiv_1803_11039.pochhammerReal`, `Papers.arxiv_1803_11039.genHypergeom`,
  `summable_genHypergeom`, `continuous_genHypergeom`, `rpow_mul_genHypergeom_one_two_eq_tsum`.
* `Papers.arxiv_1803_11039.fouStationaryCov`, `fouStationaryCov_eq_cosh_integral`,
  `fouStationaryCov_one_half`, `fouStationaryCov_eq_exp_integral`, `deriv_fouStationaryCov`,
  `deriv2_fouStationaryCov`.
* `fouStationaryCov_eq_double_integral_general`, `fouStationaryCov_eq_double_integral`,
  `integrableOn_spectral_fouStationaryCov`, `fouStationaryCov_eq_spectral_integral`.

-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology

/-! ### 1. Rising Pochhammer Symbol and Generalized Hypergeometric Function ${}_p F_q$ -/

/-- Rising Pochhammer symbol $(a)_n = a(a + 1)\cdots(a + n - 1)$ on `ℝ`. -/
noncomputable def pochhammerReal (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

theorem pochhammerReal_def (a : ℝ) (n : ℕ) : pochhammerReal a n = (ascPochhammer ℝ n).eval a := rfl

@[simp, grind =] theorem pochhammerReal_zero (a : ℝ) : pochhammerReal a 0 = 1 := by
  simp [pochhammerReal]

@[simp, grind =] theorem pochhammerReal_succ (a : ℝ) (n : ℕ) :
    pochhammerReal a (n + 1) = pochhammerReal a n * (a + n) := by
  simp [pochhammerReal, ascPochhammer_succ_eval]

@[simp] theorem pochhammerReal_one_left (n : ℕ) : pochhammerReal 1 n = (n.factorial : ℝ) := by
  simp [pochhammerReal]

theorem pochhammerReal_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < pochhammerReal a n :=
  ascPochhammer_pos n a ha

/-- Ratio identity $(a)_n = \Gamma(a + n) / \Gamma(a)$ for $a > 0$. -/
theorem pochhammerReal_eq_Gamma_div_Gamma {a : ℝ} (ha : 0 < a) (n : ℕ) :
    pochhammerReal a n = Real.Gamma (a + n) / Real.Gamma a := by
  induction n with
  | zero => simp [div_self (Real.Gamma_pos_of_pos ha).ne']
  | succ n ih =>
    rw [pochhammerReal_succ, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity)]; ring

/-- Duplication identity $(H + \tfrac{1}{2})_n (H + 1)_n 4^n = \Gamma(2H + 1 + 2n) / \Gamma(2H + 1)$
for $H > 0$. -/
theorem pochhammerReal_half_mul_add_one {H : ℝ} (hH : 0 < H) (n : ℕ) :
    pochhammerReal (H + 1 / 2) n * pochhammerReal (H + 1) n * (4 : ℝ) ^ n =
      Real.Gamma (2 * H + 1 + 2 * (n : ℝ)) / Real.Gamma (2 * H + 1) := by
  induction n with
  | zero => simp [div_self (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * H + 1)).ne']
  | succ n ih =>
    rw [pochhammerReal_succ, pochhammerReal_succ, pow_succ,
      show 2 * H + 1 + 2 * ((n + 1 : ℕ) : ℝ) = (2 * H + 1 + 2 * (n : ℝ) + 1) + 1 by
        push_cast; ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
    linear_combination ((2 * H + 1 + 2 * (n : ℝ)) * (2 * H + 1 + 2 * (n : ℝ) + 1)) * ih

/-- Generalized hypergeometric series ${}_p F_q(a; b; x)$. -/
noncomputable def genHypergeom (a b : List ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((a.map (pochhammerReal · n)).prod / (b.map (pochhammerReal · n)).prod) *
    (x ^ n / (n.factorial : ℝ))

theorem genHypergeom_def (a b : List ℝ) (x : ℝ) :
    genHypergeom a b x = ∑' n : ℕ, ((a.map (pochhammerReal · n)).prod /
      (b.map (pochhammerReal · n)).prod) * (x ^ n / (n.factorial : ℝ)) := rfl

@[grind =] theorem genHypergeom_apply (a b : List ℝ) (x : ℝ) :
    genHypergeom a b x = ∑' n : ℕ, ((a.map (pochhammerReal · n)).prod /
      (b.map (pochhammerReal · n)).prod) * (x ^ n / (n.factorial : ℝ)) := rfl

@[simp] theorem genHypergeom_zero (a b : List ℝ) : genHypergeom a b 0 = 1 := by
  rw [genHypergeom_def, tsum_eq_single 0]; · simp
  intro n hn; simp [zero_pow hn]

private lemma list_map_pochhammer_succ (l : List ℝ) (n : ℕ) :
    (l.map (pochhammerReal · (n + 1))).prod =
      (l.map (pochhammerReal · n)).prod * (l.map (· + (n : ℝ))).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, pochhammerReal_succ] at ih ⊢; rw [ih]; ring

private lemma list_prod_bound (l : List ℝ) {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : ∀ x ∈ l, |f x| ≤ c) : |(l.map f).prod| ≤ c ^ l.length := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', abs_mul]
    exact mul_le_mul (hf hd List.mem_cons_self)
      (ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)) (abs_nonneg _) hc

private lemma list_prod_ge_const (l : List ℝ) {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : ∀ x ∈ l, c ≤ f x) : c ^ l.length ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul (hf hd List.mem_cons_self) (ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))
      (pow_nonneg hc _) (hc.trans (hf hd List.mem_cons_self))

/-- Entire convergence of ${}_p F_q(a; b; x)$ across `ℝ` when $p \le q$. -/
theorem summable_genHypergeom {a b : List ℝ} (hlen : a.length ≤ b.length) (x : ℝ) :
    Summable (fun n : ℕ ↦ ((a.map (pochhammerReal · n)).prod /
      (b.map (pochhammerReal · n)).prod) * (x ^ n / (n.factorial : ℝ))) := by
  let K : ℝ := 1 + ((a.map fun α ↦ ⌈|α|⌉₊).sum : ℝ)
  let N : ℕ := 2 * (b.map fun β ↦ ⌈1 - β⌉₊).sum + ⌈2 * (2 * K) ^ a.length * |x|⌉₊ + 1
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop N] with n (hn : N ≤ n); dsimp [N] at hn
  rw [list_map_pochhammer_succ, list_map_pochhammer_succ, pow_succ, Nat.factorial_succ,
    Nat.cast_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show ((a.map (pochhammerReal · n)).prod * (a.map (· + (n : ℝ))).prod /
        ((b.map (pochhammerReal · n)).prod * (b.map (· + (n : ℝ))).prod)) *
        (x ^ n * x / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))) =
        (((a.map (· + (n : ℝ))).prod / (b.map (· + (n : ℝ))).prod) * (x / ((n + 1 : ℕ) : ℝ))) *
        (((a.map (pochhammerReal · n)).prod / (b.map (pochhammerReal · n)).prod) *
          (x ^ n / (n.factorial : ℝ))) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hnum : |(a.map (· + (n : ℝ))).prod| ≤ K ^ a.length * ((n : ℝ) + 1) ^ a.length := by
    rw [← mul_pow]; refine list_prod_bound a (by positivity) _ fun α hα ↦ ?_
    have hle : ⌈|α|⌉₊ ≤ (a.map fun α ↦ ⌈|α|⌉₊).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨α, hα, rfl⟩)
    have hαK : |α| ≤ K := by dsimp [K]; linarith [Nat.le_ceil |α|, (Nat.cast_le (α := ℝ)).mpr hle]
    have htri : |α + (n : ℝ)| ≤ |α| + (n : ℝ) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using abs_add_le α (n : ℝ)
    nlinarith
  have hden : (((n : ℝ) + 1) / 2) ^ a.length ≤ (b.map (· + (n : ℝ))).prod := by
    refine (pow_le_pow_right₀ (by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith) hlen).trans (list_prod_ge_const b (by positivity) _ fun β hβ ↦ ?_)
    have hle : ⌈1 - β⌉₊ ≤ (b.map fun β ↦ ⌈1 - β⌉₊).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨β, hβ, rfl⟩)
    have h2 : 2 * (⌈1 - β⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 2 * ⌈1 - β⌉₊ + 1 ≤ n)
    linarith [Nat.le_ceil (1 - β)]
  have hN2 : 2 * (2 * K) ^ a.length * |x| ≤ (n : ℝ) + 1 := by
    have hc : (⌈2 * (2 * K) ^ a.length * |x|⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : ⌈2 * (2 * K) ^ a.length * |x|⌉₊ ≤ n)
    linarith [(Nat.le_ceil (2 * (2 * K) ^ a.length * |x|)).trans hc]
  rw [abs_mul, abs_div, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hden),
    abs_of_pos (by positivity : 0 < ((n + 1 : ℕ) : ℝ))]; push_cast
  calc |(a.map (· + (n : ℝ))).prod| / (b.map (· + (n : ℝ))).prod * (|x| / ((n : ℝ) + 1))
      ≤ (K ^ a.length * ((n : ℝ) + 1) ^ a.length) / (((n : ℝ) + 1) / 2) ^ a.length *
          (|x| / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum (by positivity) hden)
          (by positivity)
    _ = (2 * K) ^ a.length * |x| / ((n : ℝ) + 1) := by
        rw [div_pow, mul_pow]; field_simp [(by positivity : ((n : ℝ) + 1) ^ a.length ≠ 0),
          (by positivity : (2 : ℝ) ^ a.length ≠ 0)]
    _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith

/-- Continuity of ${}_p F_q(a; b; \cdot)$ on `ℝ` when $p \le q$. -/
theorem continuous_genHypergeom {a b : List ℝ} (hlen : a.length ≤ b.length) :
    Continuous (genHypergeom a b) := by
  rw [continuous_iff_continuousAt]; intro x₀; let R : ℝ := |x₀| + 1
  have hc : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, ((a.map (pochhammerReal · n)).prod /
      (b.map (pochhammerReal · n)).prod) * (x ^ n / (n.factorial : ℝ))) (Icc (-R) R) :=
    continuousOn_tsum (fun _ ↦ by fun_prop) (summable_genHypergeom hlen R).abs fun n x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_div,
        abs_pow, abs_pow, abs_of_nonneg (by positivity : 0 ≤ R)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) n) (abs_nonneg _)) (by positivity)
  exact hc.continuousAt (Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le x₀])
    (by dsimp [R]; linarith [le_abs_self x₀]))

/-- Entire series identity for the ${}_1 F_2$ kernel in `fouStationaryCov` ($H > 0$, $t \ge 0$). -/
theorem rpow_mul_genHypergeom_one_two_eq_tsum {H : ℝ} (hH : 0 < H) (lam : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    t ^ (2 * H) * genHypergeom [1] [H + 1 / 2, H + 1] ((1 / 4) * lam ^ 2 * t ^ 2) =
      Real.Gamma (2 * H + 1) * ∑' n : ℕ,
        lam ^ (2 * n) * t ^ (2 * H + 2 * (n : ℝ)) / Real.Gamma (2 * H + 1 + 2 * (n : ℝ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow (by positivity : 2 * H ≠ 0),
      fun n : ℕ ↦ Real.zero_rpow (by positivity : 2 * H + 2 * (n : ℝ) ≠ 0)]
  · rw [genHypergeom_def, ← tsum_mul_left, ← tsum_mul_left]; congr 1; ext n
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hΓ : Real.Gamma (2 * H + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hΓn : Real.Gamma (2 * H + 1 + 2 * (n : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hp1 : pochhammerReal (H + 1 / 2) n ≠ 0 := (pochhammerReal_pos (by positivity) n).ne'
    have hp2 : pochhammerReal (H + 1) n ≠ 0 := (pochhammerReal_pos (by positivity) n).ne'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pochhammerReal_one_left]
    rw [show ((1 / 4 : ℝ) * lam ^ 2 * t ^ 2) ^ n = lam ^ (2 * n) * (t ^ 2) ^ n / (4 : ℝ) ^ n by
      rw [mul_pow, mul_pow, div_pow, one_pow, ← pow_mul]; ring,
      show t ^ (2 * H) * ((n.factorial : ℝ) / (pochhammerReal (H + 1 / 2) n *
          pochhammerReal (H + 1) n) * (lam ^ (2 * n) * (t ^ 2) ^ n / (4 : ℝ) ^ n /
          (n.factorial : ℝ))) = (t ^ (2 * H) * (t ^ 2) ^ n) * lam ^ (2 * n) /
          (pochhammerReal (H + 1 / 2) n * pochhammerReal (H + 1) n * (4 : ℝ) ^ n) by
        field_simp [hfac, hp1, hp2],
      show t ^ (2 * H) * (t ^ 2) ^ n = t ^ (2 * H + 2 * (n : ℝ)) by
        rw [← pow_mul, ← Real.rpow_natCast t (2 * n), ← Real.rpow_add ht_pos]; push_cast; rfl,
      pochhammerReal_half_mul_add_one hH n]; field_simp [hΓ, hΓn]

/-! ### 2. Stationary fOU Covariance Kernel, Hyperbolic Convolution, and Exact ODE -/

/-- Analytical covariance kernel $r(t)$ of the stationary 1D fOU process. -/
noncomputable def fouStationaryCov (H σ lam t : ℝ) : ℝ :=
  (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) * Real.cosh (lam * t) -
    (σ ^ 2 / 2) * |t| ^ (2 * H) *
      genHypergeom [1] [H + 1 / 2, H + 1] ((1 / 4) * lam ^ 2 * t ^ 2)

theorem fouStationaryCov_def (H σ lam : ℝ) :
    fouStationaryCov H σ lam = fun t : ℝ ↦
      (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) * Real.cosh (lam * t) -
        (σ ^ 2 / 2) * |t| ^ (2 * H) *
          genHypergeom [1] [H + 1 / 2, H + 1] ((1 / 4) * lam ^ 2 * t ^ 2) := rfl

@[grind =] theorem fouStationaryCov_apply (H σ lam t : ℝ) :
    fouStationaryCov H σ lam t =
      (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) * Real.cosh (lam * t) -
        (σ ^ 2 / 2) * |t| ^ (2 * H) *
          genHypergeom [1] [H + 1 / 2, H + 1] ((1 / 4) * lam ^ 2 * t ^ 2) := rfl

theorem fouStationaryCov_of_nonneg {H σ lam t : ℝ} (ht : 0 ≤ t) :
    fouStationaryCov H σ lam t =
      (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) * Real.cosh (lam * t) -
        (σ ^ 2 / 2) * t ^ (2 * H) *
          genHypergeom [1] [H + 1 / 2, H + 1] ((1 / 4) * lam ^ 2 * t ^ 2) := by
  rw [fouStationaryCov_apply, abs_of_nonneg ht]

@[simp] theorem fouStationaryCov_neg (H σ lam t : ℝ) :
    fouStationaryCov H σ lam (-t) = fouStationaryCov H σ lam t := by
  simp [fouStationaryCov_apply, mul_neg, Real.cosh_neg]

theorem fouStationaryCov_abs (H σ lam t : ℝ) :
    fouStationaryCov H σ lam |t| = fouStationaryCov H σ lam t := by
  rcases le_total 0 t with ht | ht <;> simp [abs_of_nonneg, abs_of_nonpos, ht]

@[simp] theorem fouStationaryCov_zero {H : ℝ} (hH : 0 < H) (σ lam : ℝ) :
    fouStationaryCov H σ lam 0 = (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) := by
  simp [fouStationaryCov_apply, Real.zero_rpow (by positivity : 2 * H ≠ 0)]

/-- Variance identity $r(0) = \sigma^2 \lambda^{-2H} H \Gamma(2H)$ for $H > 0$ and $\lambda > 0$. -/
theorem fouStationaryCov_zero_eq_Gamma_two_mul {H : ℝ} (hH : 0 < H) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    fouStationaryCov H σ lam 0 = σ ^ 2 * lam ^ (-2 * H) * H * Real.Gamma (2 * H) := by
  rw [fouStationaryCov_zero hH, Real.Gamma_add_one (by positivity : 2 * H ≠ 0), neg_mul,
    Real.rpow_neg hlam.le]; field_simp [(Real.rpow_pos_of_pos hlam (2 * H)).ne']

/-- Rescaling identity reducing $(\sigma, \lambda)$ to $(1, 1)$ at lag $\lambda |t|$. -/
theorem fouStationaryCov_scale (H σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    fouStationaryCov H σ lam t = (σ ^ 2 / lam ^ (2 * H)) * fouStationaryCov H 1 1 (lam * |t|) := by
  rw [fouStationaryCov_apply, fouStationaryCov_of_nonneg (mul_nonneg hlam.le (abs_nonneg t)),
    Real.one_rpow, Real.mul_rpow hlam.le (abs_nonneg t),
    show Real.cosh (1 * (lam * |t|)) = Real.cosh (lam * t) by
      rw [one_mul, ← Real.cosh_abs (lam * t), abs_mul, abs_of_pos hlam],
    show (1 / 4 : ℝ) * 1 ^ 2 * (lam * |t|) ^ 2 = (1 / 4) * lam ^ 2 * t ^ 2 by
      rw [mul_pow, sq_abs]; ring]
  field_simp [(Real.rpow_pos_of_pos hlam (2 * H)).ne']

/-- Global continuity of $t \mapsto r(t)$ on `ℝ` for $H > 0$. -/
theorem continuous_fouStationaryCov {H : ℝ} (hH : 0 < H) (σ lam : ℝ) :
    Continuous (fouStationaryCov H σ lam) := by
  rw [fouStationaryCov_def]
  exact (by fun_prop : Continuous fun t : ℝ ↦
      (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) * Real.cosh (lam * t)).sub
    ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity))).mul
      ((continuous_genHypergeom (by simp)).comp (by fun_prop)))

private lemma intervalIntegrable_mul_rpow {H : ℝ} (hH : 0 < H) {f : ℝ → ℝ}
    (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ f u * u ^ (2 * H - 1)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).continuousOn_mul hf.continuousOn

private lemma setIntegral_Ioi_shift_add (a : ℝ) (f : ℝ → ℝ) :
    (∫ u in Ioi a, f u) = ∫ v in Ioi (0 : ℝ), f (a + v) := by
  have himg : (fun v : ℝ ↦ a + id v) '' Ioi (0 : ℝ) = Ioi a := by
    ext u
    exact ⟨fun ⟨_, hv, h⟩ ↦ h ▸ lt_add_of_pos_right a hv, fun hu ↦ ⟨u - a, sub_pos.mpr hu, by simp⟩⟩
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun v _ ↦ ((hasDerivAt_id v).const_add a).hasDerivWithinAt)
    (fun x _ y _ (he : a + x = a + y) ↦ by linarith) f
  rw [himg] at h; rw [h]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp

/-- Hyperbolic-cosine convolution representation of $r(t)$ on $[0, \infty)$ ($H > 0$, $t \ge 0$). -/
theorem fouStationaryCov_eq_cosh_integral {H : ℝ} (hH : 0 < H) (σ lam : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    fouStationaryCov H σ lam t =
      (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) * Real.cosh (lam * t) -
        σ ^ 2 * H * ∫ u in (0 : ℝ)..t, Real.cosh (lam * (t - u)) * u ^ (2 * H - 1) := by
  rw [fouStationaryCov_of_nonneg ht]; rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow (by positivity : 2 * H ≠ 0)]
  · suffices hconv : H * (∫ u in (0 : ℝ)..t, Real.cosh (lam * (t - u)) * u ^ (2 * H - 1)) =
        (1 / 2 : ℝ) * (t ^ (2 * H) *
          genHypergeom [1] [H + 1 / 2, H + 1] ((1 / 4) * lam ^ 2 * t ^ 2)) by
      linarith [congrArg (σ ^ 2 * ·) hconv]
    rw [rpow_mul_genHypergeom_one_two_eq_tsum hH lam ht_pos.le]
    have hscale : (∫ u in (0 : ℝ)..t, Real.cosh (lam * (t - u)) * u ^ (2 * H - 1)) =
        t ^ (2 * H) * ∫ v in Ioc (0 : ℝ) 1, Real.cosh (lam * t * (1 - v)) * v ^ (2 * H - 1) := by
      have hc := intervalIntegral.mul_integral_comp_mul_left (c := t) (a := (0 : ℝ)) (b := 1)
        (f := fun u ↦ Real.cosh (lam * (t - u)) * u ^ (2 * H - 1))
      simp only [mul_zero, mul_one] at hc
      rw [← hc, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      rw [Real.mul_rpow ht_pos.le hv.1.le,
        show t * (Real.cosh (lam * (t - t * v)) * (t ^ (2 * H - 1) * v ^ (2 * H - 1))) =
          (t * t ^ (2 * H - 1)) * (Real.cosh (lam * t * (1 - v)) * v ^ (2 * H - 1)) by
            rw [show lam * (t - t * v) = lam * t * (1 - v) by ring]; ring,
        ← Real.rpow_one_add' ht_pos.le (by linarith : (1 : ℝ) + (2 * H - 1) ≠ 0)]; ring_nf
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    let F : ℕ → ℝ → ℝ := fun n v ↦
      ((lam * t) ^ (2 * n) / ((2 * n).factorial : ℝ)) * (v ^ (2 * H - 1) * (1 - v) ^ (2 * n))
    have hβ (b : ℝ) (hb : 0 < b) : Integrable (fun v : ℝ ↦ v ^ (2 * H - 1) * (1 - v) ^ (b - 1)) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by positivity) hb
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    have hF_eq (n : ℕ) (v : ℝ) : F n v = ((lam * t) ^ (2 * n) / ((2 * n).factorial : ℝ)) *
        (v ^ (2 * H - 1) * (1 - v) ^ ((2 * (n : ℝ) + 1) - 1)) := by
      dsimp [F]; rw [add_sub_cancel_right, ← Real.rpow_natCast (1 - v) (2 * n)]; push_cast; rfl
    have hF_val (n : ℕ) : ∫ v, F n v ∂μ =
        ((lam * t) ^ (2 * n) / ((2 * n).factorial : ℝ)) * beta (2 * H) (2 * (n : ℝ) + 1) := by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity),
        intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ hF_eq n v
    have hF_sum : Summable (fun n : ℕ ↦ ∫ v, ‖F n v‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (((Real.summable_pow_div_factorial (lam * t)).comp_injective
          (mul_right_injective₀ (by norm_num : 2 ≠ 0))).mul_right (beta (2 * H) 1))
      rw [setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by rw [pow_mul]; positivity)
          (Nat.cast_nonneg _)) (mul_nonneg (Real.rpow_nonneg hv.1.le _)
            (pow_nonneg (sub_nonneg.mpr hv.2) _)))], hF_val n]
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity),
        ← TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) zero_lt_one,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_on (hβ _ (by positivity)) (hβ _ zero_lt_one)
        measurableSet_Ioc fun v hv ↦ ?_
      rw [add_sub_cancel_right, sub_self, Real.rpow_zero, mul_one]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hv.1.le _)
        (Real.rpow_le_one (sub_nonneg.mpr hv.2) (by linarith [hv.1]) (by positivity))
    have hpt : ∫ v, (∑' n : ℕ, F n v) ∂μ =
        ∫ v in Ioc (0 : ℝ) 1, Real.cosh (lam * t * (1 - v)) * v ^ (2 * H - 1) :=
      setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by
        rw [show ∑' n : ℕ, F n v = (∑' n : ℕ, (lam * t * (1 - v)) ^ (2 * n) /
            ((2 * n).factorial : ℝ)) * v ^ (2 * H - 1) by
          rw [← tsum_mul_right]; congr 1; ext n; dsimp [F]; rw [mul_pow, mul_pow]; ring,
          ← Real.cosh_eq_tsum]
    rw [hscale, ← hpt, (hasSum_integral_of_summable_integral_norm
      (fun n ↦ ((hβ _ (by positivity)).const_mul _).congr
        (.of_forall fun v ↦ (hF_eq n v).symm)) hF_sum).tsum_eq.symm,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hF_val n, ProbabilityTheory.beta,
      show Real.Gamma (2 * (n : ℝ) + 1) = ((2 * n).factorial : ℝ) by
        simpa [Nat.cast_mul] using Real.Gamma_nat_eq_factorial (2 * n),
      show 2 * H + (2 * (n : ℝ) + 1) = 2 * H + 1 + 2 * (n : ℝ) by ring,
      Real.Gamma_add_one (by positivity : 2 * H ≠ 0),
      show H * (t ^ (2 * H) * ((lam * t) ^ (2 * n) / ((2 * n).factorial : ℝ) *
        (Real.Gamma (2 * H) * ((2 * n).factorial : ℝ) / Real.Gamma (2 * H + 1 + 2 * (n : ℝ))))) =
        (t ^ (2 * H) * (lam * t) ^ (2 * n)) * (H * Real.Gamma (2 * H)) *
          ((2 * n).factorial : ℝ) / (((2 * n).factorial : ℝ) *
            Real.Gamma (2 * H + 1 + 2 * (n : ℝ))) by ring,
      show t ^ (2 * H) * (lam * t) ^ (2 * n) = lam ^ (2 * n) * t ^ (2 * H + 2 * (n : ℝ)) by
        rw [mul_pow, ← Real.rpow_natCast t (2 * n), mul_comm (lam ^ (2 * n)), ← mul_assoc,
          ← Real.rpow_add ht_pos]; push_cast; ring]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))]

/-- Closed-form benchmark at $H = \tfrac{1}{2}$: $r(t) = \frac{\sigma^2}{2\lambda} e^{-\lambda|t|}$
for $\lambda > 0$. -/
theorem fouStationaryCov_one_half (σ : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    fouStationaryCov (1 / 2) σ lam t = (σ ^ 2 / (2 * lam)) * Real.exp (-lam * |t|) := by
  rw [← fouStationaryCov_abs,
    fouStationaryCov_eq_cosh_integral (by norm_num : (0 : ℝ) < 1 / 2) σ lam (abs_nonneg t),
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, show (1 : ℝ) - 1 = 0 by norm_num]
  have hint : (∫ u in (0 : ℝ)..|t|, Real.cosh (lam * (|t| - u)) * u ^ (0 : ℝ)) =
      Real.sinh (lam * |t|) / lam := by
    simp only [Real.rpow_zero, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ -Real.sinh (lam * (|t| - u)) / lam) (fun u _ ↦
        (((((hasDerivAt_id u).const_sub |t|).const_mul lam).sinh.neg.div_const lam)).congr_deriv
          (by dsimp only [id_eq]; field_simp [hlam.ne']))
      ((by fun_prop : Continuous fun u ↦ Real.cosh (lam * (|t| - u))).intervalIntegrable _ _)]
    simp [Real.sinh_zero]; ring
  rw [hint, Real.cosh_eq, Real.sinh_eq]; field_simp [hlam.ne']; ring_nf

private lemma intervalIntegral_sub_refl (f : ℝ → ℝ) (a : ℝ) :
    (∫ u in (0 : ℝ)..a, f u) = ∫ v in (0 : ℝ)..a, f (a - v) := by
  simp [intervalIntegral.integral_comp_sub_left f a (a := 0) (b := a)]

/-- Half-line exponential integral decomposition of $r(t)$ for $H > 0$, $\lambda > 0$, $t \ge 0$. -/
theorem fouStationaryCov_eq_exp_integral {H : ℝ} (hH : 0 < H) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) :
    fouStationaryCov H σ lam t =
      (σ ^ 2 * H / 2) *
        ((∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (2 * H - 1)) +
          lam ^ (-2 * H) * Real.Gamma (2 * H) * Real.exp (-lam * t) -
          ∫ v in (0 : ℝ)..t, Real.exp (-lam * v) * (t - v) ^ (2 * H - 1)) := by
  rw [fouStationaryCov_eq_cosh_integral hH σ lam ht]
  have hΓ_int : ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * u ^ (2 * H - 1) =
      lam ^ (-2 * H) * Real.Gamma (2 * H) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < 2 * H) hlam
    rw [one_div, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, ← neg_mul] at h
    simpa only [mul_comm (Real.exp _), neg_mul] using h
  have hall : IntegrableOn (fun u : ℝ ↦ Real.exp (-lam * u) * u ^ (2 * H - 1)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < 2 * H) hlam).congr_fun
      (fun _ _ ↦ by simp [mul_comm]) measurableSet_Ioi
  have hshift : (∫ u in Ioi t, Real.exp (-lam * u) * u ^ (2 * H - 1)) =
      Real.exp (-lam * t) * ∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (2 * H - 1) := by
    rw [setIntegral_Ioi_shift_add t, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by rw [mul_add, Real.exp_add]; ring
  have hsplit : (∫ u in Ioi (0 : ℝ), Real.exp (-lam * u) * u ^ (2 * H - 1)) =
      (∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * u ^ (2 * H - 1)) +
        ∫ u in Ioi t, Real.exp (-lam * u) * u ^ (2 * H - 1) := by
    rw [intervalIntegral.integral_of_le ht, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hall.mono_set Ioc_subset_Ioi_self) (hall.mono_set (Ioi_subset_Ioi ht)),
      Ioc_union_Ioi_eq_Ioi ht]
  have hrefl : (∫ u in (0 : ℝ)..t, Real.cosh (lam * (t - u)) * u ^ (2 * H - 1)) =
      (1 / 2 : ℝ) * Real.exp (lam * t) *
          (∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * u ^ (2 * H - 1)) +
        (1 / 2 : ℝ) * ∫ v in (0 : ℝ)..t, Real.exp (-lam * v) * (t - v) ^ (2 * H - 1) := by
    have hi1 := intervalIntegrable_mul_rpow hH (f := fun u ↦ Real.exp (lam * (t - u)))
      (by fun_prop) 0 t
    have hi2 := intervalIntegrable_mul_rpow hH (f := fun u ↦ Real.exp (-lam * (t - u)))
      (by fun_prop) 0 t
    rw [intervalIntegral.integral_congr fun u _ ↦ show Real.cosh (lam * (t - u)) * u ^ (2 * H - 1) =
        (1 / 2 : ℝ) * (Real.exp (lam * (t - u)) * u ^ (2 * H - 1)) +
          (1 / 2 : ℝ) * (Real.exp (-lam * (t - u)) * u ^ (2 * H - 1)) by rw [Real.cosh_eq]; ring_nf,
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show (∫ u in (0 : ℝ)..t, Real.exp (lam * (t - u)) * u ^ (2 * H - 1)) =
        Real.exp (lam * t) * ∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * u ^ (2 * H - 1) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by
          rw [mul_sub, sub_eq_add_neg, Real.exp_add]; ring_nf,
      show (∫ u in (0 : ℝ)..t, Real.exp (-lam * (t - u)) * u ^ (2 * H - 1)) =
        ∫ v in (0 : ℝ)..t, Real.exp (-lam * v) * (t - v) ^ (2 * H - 1) by
        rw [intervalIntegral_sub_refl (fun u ↦ Real.exp (-lam * (t - u)) * u ^ (2 * H - 1)) t]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf]; ring
  have hcoef : (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) =
      σ ^ 2 * H * (lam ^ (-2 * H) * Real.Gamma (2 * H)) := by
    rw [Real.Gamma_add_one (by positivity : 2 * H ≠ 0), neg_mul, Real.rpow_neg hlam.le]
    field_simp [(Real.rpow_pos_of_pos hlam (2 * H)).ne']
  have hexp : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by rw [← Real.exp_add]; simp
  have hsub : (∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * u ^ (2 * H - 1)) =
      lam ^ (-2 * H) * Real.Gamma (2 * H) -
        Real.exp (-lam * t) * ∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (2 * H - 1) := by
    linarith [hΓ_int, hsplit, hshift]
  rw [hcoef, Real.cosh_eq, hrefl, hsub, show Real.exp (-(lam * t)) = Real.exp (-lam * t) by ring_nf]
  linear_combination (σ ^ 2 * H / 2 * ∫ v in Ioi (0 : ℝ),
    Real.exp (-lam * v) * (t + v) ^ (2 * H - 1)) * hexp

private noncomputable def coshConv (H lam t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.cosh (lam * (t - u)) * u ^ (2 * H - 1)

private noncomputable def sinhConv (H lam t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.sinh (lam * (t - u)) * u ^ (2 * H - 1)

private lemma hasDerivAt_primitive_mul_rpow {H : ℝ} (hH : 0 < H) {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, f u * u ^ (2 * H - 1)) (f t * t ^ (2 * H - 1)) t :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_mul_rpow hH hf 0 t)
    (hf.measurable.mul (by fun_prop)).aestronglyMeasurable.stronglyMeasurableAtFilter
    (hf.continuousAt.mul (continuousAt_id.rpow_const (Or.inl ht.ne')))

private lemma continuousOn_primitive_mul_rpow {H : ℝ} (hH : 0 < H) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, f u * u ^ (2 * H - 1)) (Ici 0) :=
  fun t₀ (ht₀ : 0 ≤ t₀) ↦ by
    have hi : IntegrableOn (fun u ↦ f u * u ^ (2 * H - 1)) (uIcc 0 (t₀ + 1)) := by
      rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact intervalIntegrable_mul_rpow hH hf 0 (t₀ + 1)
    have hc := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le (by linarith : 0 ≤ t₀ + 1)] at hc
    exact (hc t₀ ⟨ht₀, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one t₀))))

private lemma coshConv_eq_split {H : ℝ} (hH : 0 < H) (lam t : ℝ) :
    coshConv H lam t =
      Real.cosh (lam * t) * (∫ u in (0 : ℝ)..t, Real.cosh (lam * u) * u ^ (2 * H - 1)) -
        Real.sinh (lam * t) * (∫ u in (0 : ℝ)..t, Real.sinh (lam * u) * u ^ (2 * H - 1)) := by
  dsimp [coshConv]
  have hi1 := (intervalIntegrable_mul_rpow hH (f := fun u ↦ Real.cosh (lam * u)) (by fun_prop) 0 t)
  have hi2 := (intervalIntegrable_mul_rpow hH (f := fun u ↦ Real.sinh (lam * u)) (by fun_prop) 0 t)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [mul_sub, Real.cosh_sub]; ring

private lemma sinhConv_eq_split {H : ℝ} (hH : 0 < H) (lam t : ℝ) :
    sinhConv H lam t =
      Real.sinh (lam * t) * (∫ u in (0 : ℝ)..t, Real.cosh (lam * u) * u ^ (2 * H - 1)) -
        Real.cosh (lam * t) * (∫ u in (0 : ℝ)..t, Real.sinh (lam * u) * u ^ (2 * H - 1)) := by
  dsimp [sinhConv]
  have hi1 := (intervalIntegrable_mul_rpow hH (f := fun u ↦ Real.cosh (lam * u)) (by fun_prop) 0 t)
  have hi2 := (intervalIntegrable_mul_rpow hH (f := fun u ↦ Real.sinh (lam * u)) (by fun_prop) 0 t)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [mul_sub, Real.sinh_sub]; ring

private lemma continuousOn_coshConv {H : ℝ} (hH : 0 < H) (lam : ℝ) :
    ContinuousOn (coshConv H lam) (Ici 0) :=
  (((by fun_prop : ContinuousOn (fun t ↦ Real.cosh (lam * t)) (Ici 0)).mul
    (continuousOn_primitive_mul_rpow hH (by fun_prop))).sub
    ((by fun_prop : ContinuousOn (fun t ↦ Real.sinh (lam * t)) (Ici 0)).mul
      (continuousOn_primitive_mul_rpow hH (by fun_prop)))).congr
    fun t _ ↦ coshConv_eq_split hH lam t

private lemma continuousOn_sinhConv {H : ℝ} (hH : 0 < H) (lam : ℝ) :
    ContinuousOn (sinhConv H lam) (Ici 0) :=
  (((by fun_prop : ContinuousOn (fun t ↦ Real.sinh (lam * t)) (Ici 0)).mul
    (continuousOn_primitive_mul_rpow hH (by fun_prop))).sub
    ((by fun_prop : ContinuousOn (fun t ↦ Real.cosh (lam * t)) (Ici 0)).mul
      (continuousOn_primitive_mul_rpow hH (by fun_prop)))).congr
    fun t _ ↦ sinhConv_eq_split hH lam t

private lemma hasDerivAt_coshConv {H : ℝ} (hH : 0 < H) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (coshConv H lam) (t ^ (2 * H - 1) + lam * sinhConv H lam t) t := by
  have hdA := hasDerivAt_primitive_mul_rpow hH (f := fun u ↦ Real.cosh (lam * u)) (by fun_prop) ht
  have hdB := hasDerivAt_primitive_mul_rpow hH (f := fun u ↦ Real.sinh (lam * u)) (by fun_prop) ht
  refine (((((hasDerivAt_id t).const_mul lam).cosh.mul hdA).sub
    (((hasDerivAt_id t).const_mul lam).sinh.mul hdB)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall (coshConv_eq_split hH lam))
  rw [sinhConv_eq_split hH lam t]; dsimp only [id_eq]
  linear_combination t ^ (2 * H - 1) * Real.cosh_sq_sub_sinh_sq (lam * t)

private lemma hasDerivAt_sinhConv {H : ℝ} (hH : 0 < H) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sinhConv H lam) (lam * coshConv H lam t) t := by
  have hdA := hasDerivAt_primitive_mul_rpow hH (f := fun u ↦ Real.cosh (lam * u)) (by fun_prop) ht
  have hdB := hasDerivAt_primitive_mul_rpow hH (f := fun u ↦ Real.sinh (lam * u)) (by fun_prop) ht
  refine (((((hasDerivAt_id t).const_mul lam).sinh.mul hdA).sub
    (((hasDerivAt_id t).const_mul lam).cosh.mul hdB)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall (sinhConv_eq_split hH lam))
  rw [coshConv_eq_split hH lam t]; dsimp only [id_eq]; ring

/-- Exact first derivative of `fouStationaryCov` on $(0, \infty)$ ($H > 0$). -/
theorem hasDerivAt_fouStationaryCov {H : ℝ} (hH : 0 < H) (σ lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fouStationaryCov H σ lam)
      (lam * (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) * Real.sinh (lam * t) -
        σ ^ 2 * H * t ^ (2 * H - 1) -
        σ ^ 2 * H * lam * ∫ u in (0 : ℝ)..t, Real.sinh (lam * (t - u)) * u ^ (2 * H - 1)) t := by
  refine ((((((hasDerivAt_id t).const_mul lam).cosh.const_mul
      ((σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1))).sub
    ((hasDerivAt_coshConv hH lam ht).const_mul (σ ^ 2 * H)))).congr_deriv
    (by dsimp [sinhConv]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  exact fouStationaryCov_eq_cosh_integral hH σ lam hs.le

/-- Evaluation of `deriv (fouStationaryCov H σ lam) t` for $t > 0$ ($H > 0$). -/
theorem deriv_fouStationaryCov {H : ℝ} (hH : 0 < H) (σ lam : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fouStationaryCov H σ lam) t =
      lam * (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1) * Real.sinh (lam * t) -
        σ ^ 2 * H * t ^ (2 * H - 1) -
        σ ^ 2 * H * lam * ∫ u in (0 : ℝ)..t, Real.sinh (lam * (t - u)) * u ^ (2 * H - 1) :=
  (hasDerivAt_fouStationaryCov hH σ lam ht).deriv

/-- Inhomogeneous second-order ODE $r''(t) = \lambda^2 r(t) + \sigma^2 H(1 - 2H) t^{2H - 2}$
on $(0, \infty)$. -/
theorem hasDerivAt_deriv_fouStationaryCov {H : ℝ} (hH : 0 < H) (σ lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (fouStationaryCov H σ lam))
      (lam ^ 2 * fouStationaryCov H σ lam t + σ ^ 2 * H * (1 - 2 * H) * t ^ (2 * H - 2)) t := by
  have hd1 := (((hasDerivAt_id t).const_mul lam).sinh).const_mul
    (lam * (σ ^ 2 / (2 * lam ^ (2 * H))) * Real.Gamma (2 * H + 1))
  have hd2 := (Real.hasDerivAt_rpow_const (p := 2 * H - 1) (Or.inl ht.ne')).const_mul (σ ^ 2 * H)
  have hd3 := (hasDerivAt_sinhConv hH lam ht).const_mul (σ ^ 2 * H * lam)
  refine (((hd1.sub hd2).sub hd3).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [fouStationaryCov_eq_cosh_integral hH σ lam ht.le]
    dsimp [coshConv]; rw [show (2 * H - 1) - 1 = 2 * H - 2 by ring]; ring
  · filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s); exact deriv_fouStationaryCov hH σ lam hs

theorem deriv2_fouStationaryCov {H : ℝ} (hH : 0 < H) (σ lam : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fouStationaryCov H σ lam)) t =
      lam ^ 2 * fouStationaryCov H σ lam t + σ ^ 2 * H * (1 - 2 * H) * t ^ (2 * H - 2) :=
  (hasDerivAt_deriv_fouStationaryCov hH σ lam ht).deriv

theorem continuousOn_deriv2_fouStationaryCov {H : ℝ} (hH : 0 < H) (σ lam : ℝ) :
    ContinuousOn (deriv (deriv (fouStationaryCov H σ lam))) (Ioi 0) :=
  (((continuous_const.mul (continuous_fouStationaryCov hH σ lam)).continuousOn).add
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)))).congr
    fun _ (ht : 0 < _) ↦ deriv2_fouStationaryCov hH σ lam ht

/-! ### 3. Time-Domain Double-Integral and Spectral Cosine Representations -/

private lemma image_sub_Ioi (t₀ : ℝ) : (fun v : ℝ ↦ t₀ - id v) '' Ioi (0 : ℝ) = Iio t₀ := by
  ext s; exact ⟨fun ⟨_, hv, h⟩ ↦ h ▸ sub_lt_self t₀ hv, fun hs ↦ ⟨t₀ - s, sub_pos.mpr hs, by simp⟩⟩

private lemma integrableOn_Iic_iff_Ioi_sub (f : ℝ → ℝ) (t₀ : ℝ) :
    IntegrableOn f (Iic t₀) ↔ IntegrableOn (fun v ↦ f (t₀ - v)) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun v _ ↦ ((hasDerivAt_id v).const_sub t₀).hasDerivWithinAt)
    (fun x _ y _ (he : t₀ - x = t₀ - y) ↦ by linarith) f
  rw [image_sub_Ioi] at h
  exact ⟨fun hf ↦ (h.mp (hf.congr_set_ae Iio_ae_eq_Iic)).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi,
    fun hf ↦ (h.mpr (hf.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)).congr_set_ae
      Iio_ae_eq_Iic.symm⟩

private lemma setIntegral_Iic_eq_Ioi_sub (f : ℝ → ℝ) (t₀ : ℝ) :
    (∫ s in Iic t₀, f s) = ∫ v in Ioi (0 : ℝ), f (t₀ - v) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun v _ ↦ ((hasDerivAt_id v).const_sub t₀).hasDerivWithinAt)
    (fun x _ y _ (he : t₀ - x = t₀ - y) ↦ by linarith) f
  rw [image_sub_Ioi] at h; rw [← setIntegral_congr_set Iio_ae_eq_Iic, h]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp

private lemma abs_sub_rpow_le_two_mul_add {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    |a - b| ^ (2 * H) ≤ (2 : ℝ) ^ (2 * H) * (|a| ^ (2 * H) + |b| ^ (2 * H)) := by
  have hle : |a - b| ≤ 2 * max |a| |b| := by
    have := abs_sub a b; linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  refine ((Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)).trans_eq
    (Real.mul_rpow two_pos.le (by positivity))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases max_choice |a| |b| with hm | hm <;> rw [hm] <;>
    linarith [Real.rpow_nonneg (abs_nonneg a) (2 * H), Real.rpow_nonneg (abs_nonneg b) (2 * H)]

private lemma integrableOn_exp_sub_Iic {lam : ℝ} (hlam : 0 < lam) (t₀ : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * (t₀ - s))) (Iic t₀) :=
  (integrableOn_Iic_iff_Ioi_sub _ t₀).mpr
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).congr_fun
      (fun _ _ ↦ by ring_nf) measurableSet_Ioi)

private lemma integral_exp_sub_Iic {lam : ℝ} (hlam : 0 < lam) (t₀ : ℝ) :
    ∫ s in Iic t₀, Real.exp (-lam * (t₀ - s)) = 1 / lam := by
  rw [setIntegral_Iic_eq_Ioi_sub, setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ show
    Real.exp (-lam * (t₀ - (t₀ - v))) = Real.exp (-lam * v) by ring_nf,
    integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 0]; simp

private lemma integrableOn_exp_abs_rpow_Ioi {H : ℝ} (hH : 0 < H) {lam : ℝ} (hlam : 0 < lam)
    (c : ℝ) : IntegrableOn (fun v : ℝ ↦ Real.exp (-lam * v) * |c - v| ^ (2 * H)) (Ioi 0) := by
  have h2 : IntegrableOn (fun v : ℝ ↦ Real.exp (-lam * v) * v ^ (2 * H)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < 2 * H + 1) hlam).congr_fun
      (fun _ _ ↦ by simp [add_sub_cancel_right, mul_comm]) measurableSet_Ioi
  refine (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul
    ((2 : ℝ) ^ (2 * H) * |c| ^ (2 * H))).add (h2.const_mul ((2 : ℝ) ^ (2 * H)))).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hb := abs_sub_rpow_le_two_mul_add hH c v; rw [abs_of_pos hv] at hb
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by dsimp [Pi.add_apply]; ring)

private lemma integrableOn_exp_mul_abs_rpow_Iic {H : ℝ} (hH : 0 < H) {lam : ℝ} (hlam : 0 < lam)
    (t₀ c : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * (t₀ - s)) * |s - c| ^ (2 * H)) (Iic t₀) :=
  (integrableOn_Iic_iff_Ioi_sub _ t₀).mpr
    ((integrableOn_exp_abs_rpow_Ioi hH hlam (t₀ - c)).congr_fun (fun v _ ↦ by
      rw [show t₀ - (t₀ - v) = v by ring, show t₀ - v - c = (t₀ - c) - v by ring])
      measurableSet_Ioi)

/-- Integrability of the exponentially damped two-sided fBM covariance kernel on
$(-\infty, t_1]$. -/
theorem integrableOn_exp_fbmCov_Iic {H : ℝ} (hH : 0 < H) {lam : ℝ} (hlam : 0 < lam) (t₁ u : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * (t₁ - s)) *
      ((1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H)))) (Iic t₁) := by
  refine ((((integrableOn_exp_mul_abs_rpow_Iic hH hlam t₁ 0).add
    ((integrableOn_exp_sub_Iic hlam t₁).mul_const (|u| ^ (2 * H)))).sub
    (integrableOn_exp_mul_abs_rpow_Iic hH hlam t₁ u)).const_mul (1 / 2 : ℝ)).congr
    (.of_forall fun s ↦ ?_)
  dsimp [Pi.add_apply, Pi.sub_apply]; rw [sub_zero, abs_sub_comm u s]; ring

/-- Product integrability of the doubly damped two-sided fBM covariance kernel on
$(-\infty, t_1] \times (-\infty, t_2]$. -/
theorem integrable_exp_fbmCov_prod_Iic {H : ℝ} (hH : 0 < H) {lam : ℝ} (hlam : 0 < lam)
    (t₁ t₂ : ℝ) :
    Integrable (Function.uncurry fun s u : ℝ ↦
      Real.exp (-lam * (t₁ - s)) * Real.exp (-lam * (t₂ - u)) *
        ((1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H))))
      ((volume.restrict (Iic t₁)).prod (volume.restrict (Iic t₂))) := by
  have hs0 := integrableOn_exp_sub_Iic hlam t₁; have hu0 := integrableOn_exp_sub_Iic hlam t₂
  have hsH : Integrable (fun s ↦ Real.exp (-lam * (t₁ - s)) * |s| ^ (2 * H))
      (volume.restrict (Iic t₁)) :=
    (integrableOn_exp_mul_abs_rpow_Iic hH hlam t₁ 0).congr_fun
      (fun _ _ ↦ by dsimp only; rw [sub_zero]) measurableSet_Iic
  have huH : Integrable (fun u ↦ Real.exp (-lam * (t₂ - u)) * |u| ^ (2 * H))
      (volume.restrict (Iic t₂)) :=
    (integrableOn_exp_mul_abs_rpow_Iic hH hlam t₂ 0).congr_fun
      (fun _ _ ↦ by dsimp only; rw [sub_zero]) measurableSet_Iic
  refine (((hsH.mul_prod hu0).add (hs0.mul_prod huH)).add
    (((hsH.const_mul ((2 : ℝ) ^ (2 * H))).mul_prod hu0).add
      (hs0.mul_prod (huH.const_mul ((2 : ℝ) ^ (2 * H)))))).mono' (by fun_prop) ?_
  filter_upwards with ⟨s, u⟩; dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ Real.exp (-lam * (t₁ - s)) * Real.exp (-lam * (t₂ - u)))]
  have hus := abs_sub_rpow_le_two_mul_add hH u s
  have h1 : 0 ≤ |s| ^ (2 * H) := Real.rpow_nonneg (abs_nonneg s) _
  have h2 : 0 ≤ |u| ^ (2 * H) := Real.rpow_nonneg (abs_nonneg u) _
  have h3 : 0 ≤ |u - s| ^ (2 * H) := Real.rpow_nonneg (abs_nonneg _) _
  have hsub := abs_sub (|s| ^ (2 * H) + |u| ^ (2 * H)) (|u - s| ^ (2 * H))
  rw [abs_of_nonneg (add_nonneg h1 h2), abs_of_nonneg h3] at hsub
  have htri : |(1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H))| ≤
      |s| ^ (2 * H) + |u| ^ (2 * H) +
        (2 : ℝ) ^ (2 * H) * |s| ^ (2 * H) + (2 : ℝ) ^ (2 * H) * |u| ^ (2 * H) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; nlinarith
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by dsimp [Pi.add_apply]; ring)

private lemma ou_resolvent_fbmCov_right {H : ℝ} (hH : 0 < H) {lam : ℝ} (hlam : 0 < lam)
    {s b : ℝ} (hsb : s ≤ b) :
    let k : ℝ → ℝ → ℝ := fun x y ↦
      (1 / 2 : ℝ) * (|x| ^ (2 * H) + |y| ^ (2 * H) - |y - x| ^ (2 * H))
    k s b - lam * (∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u) =
      (1 / 2 : ℝ) * (Real.exp (-lam * (b - s)) * lam ^ (-2 * H) * Real.Gamma (2 * H + 1) -
        2 * H * ∫ z in (0 : ℝ)..(b - s), Real.exp (-lam * ((b - s) - z)) * z ^ (2 * H - 1)) -
        (lam / 2) * (∫ u in Iic b, Real.exp (-lam * (b - u)) * |u| ^ (2 * H)) +
        (1 / 2 : ℝ) * |b| ^ (2 * H) := by
  dsimp only; set a : ℝ := b - s; have ha : 0 ≤ a := sub_nonneg.mpr hsb
  have hbH : IntegrableOn (fun u ↦ Real.exp (-lam * (b - u)) * |u| ^ (2 * H)) (Iic b) :=
    (integrableOn_exp_mul_abs_rpow_Iic hH hlam b 0).congr_fun
      (fun _ _ ↦ by dsimp only; rw [sub_zero]) measurableSet_Iic
  have hs1 : IntegrableOn (fun u ↦ (1 / 2 : ℝ) * |s| ^ (2 * H) * Real.exp (-lam * (b - u)))
      (Iic b) := (integrableOn_exp_sub_Iic hlam b).const_mul _
  have hs2 : IntegrableOn (fun u ↦ (1 / 2 : ℝ) * (Real.exp (-lam * (b - u)) * |u| ^ (2 * H)))
      (Iic b) := hbH.const_mul _
  have hs3 : IntegrableOn (fun u ↦ (1 / 2 : ℝ) * (Real.exp (-lam * (b - u)) * |u - s| ^ (2 * H)))
      (Iic b) := (integrableOn_exp_mul_abs_rpow_Iic hH hlam b s).const_mul _
  have hlin : (∫ u in Iic b, Real.exp (-lam * (b - u)) *
      ((1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H)))) =
      (1 / 2 : ℝ) * |s| ^ (2 * H) * (1 / lam) +
        (1 / 2 : ℝ) * (∫ u in Iic b, Real.exp (-lam * (b - u)) * |u| ^ (2 * H)) -
        (1 / 2 : ℝ) * ∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * |a - w| ^ (2 * H) := by
    have h12 : IntegrableOn (fun u ↦ (1 / 2 : ℝ) * |s| ^ (2 * H) * Real.exp (-lam * (b - u)) +
        (1 / 2 : ℝ) * (Real.exp (-lam * (b - u)) * |u| ^ (2 * H))) (Iic b) := hs1.add hs2
    rw [show (∫ u in Iic b, Real.exp (-lam * (b - u)) *
        ((1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H)))) =
        (∫ u in Iic b, (1 / 2 : ℝ) * |s| ^ (2 * H) * Real.exp (-lam * (b - u))) +
          (∫ u in Iic b, (1 / 2 : ℝ) * (Real.exp (-lam * (b - u)) * |u| ^ (2 * H))) -
          (∫ u in Iic b, (1 / 2 : ℝ) * (Real.exp (-lam * (b - u)) * |u - s| ^ (2 * H))) by
        rw [← integral_add hs1 hs2, ← integral_sub h12 hs3]
        exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_exp_sub_Iic hlam b,
      setIntegral_Iic_eq_Ioi_sub (fun u ↦ Real.exp (-lam * (b - u)) * |u - s| ^ (2 * H)) b]
    congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
      rw [sub_sub_cancel, show b - w - s = a - w by dsimp [a]; ring]
  have hint := integrableOn_exp_abs_rpow_Ioi hH hlam a
  have hsplit : (∫ w in Ioi (0 : ℝ), Real.exp (-lam * w) * |a - w| ^ (2 * H)) =
      (∫ w in (0 : ℝ)..a, Real.exp (-lam * w) * (a - w) ^ (2 * H)) +
        ∫ w in Ioi a, Real.exp (-lam * w) * (w - a) ^ (2 * H) := by
    rw [← Ioc_union_Ioi_eq_Ioi ha, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha)),
      intervalIntegral.integral_of_le ha]
    exact congrArg₂ _
      (setIntegral_congr_fun measurableSet_Ioc fun _ hw ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hw.2)])
      (setIntegral_congr_fun measurableSet_Ioi fun _ (hw : a < _) ↦ by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hw)])
  have htail : lam * (∫ w in Ioi a, Real.exp (-lam * w) * (w - a) ^ (2 * H)) =
      Real.exp (-lam * a) * lam ^ (-2 * H) * Real.Gamma (2 * H + 1) := by
    rw [setIntegral_Ioi_shift_add a, show (∫ v in Ioi (0 : ℝ),
        Real.exp (-lam * (a + v)) * (a + v - a) ^ (2 * H)) = Real.exp (-lam * a) *
        ∫ v in Ioi (0 : ℝ), v ^ ((2 * H + 1) - 1) * Real.exp (-(lam * v)) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          simp only [add_sub_cancel_left, add_sub_cancel_right, mul_add, Real.exp_add, neg_mul]
          ring,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < 2 * H + 1) hlam,
      one_div, Real.inv_rpow hlam.le, Real.rpow_add_one hlam.ne', mul_inv,
      ← Real.rpow_neg hlam.le (2 * H), neg_mul]; field_simp [hlam.ne']
  have hhead : lam * (∫ w in (0 : ℝ)..a, Real.exp (-lam * w) * (a - w) ^ (2 * H)) =
      a ^ (2 * H) - 2 * H * ∫ z in (0 : ℝ)..a, Real.exp (-lam * (a - z)) * z ^ (2 * H - 1) := by
    let G : ℝ → ℝ := fun z ↦ Real.exp (-lam * (a - z)) * z ^ (2 * H)
    have hGc : ContinuousOn G (Icc 0 a) :=
      (by fun_prop : ContinuousOn (fun z : ℝ ↦ Real.exp (-lam * (a - z))) (Icc 0 a)).mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
    have h1 : IntervalIntegrable G volume 0 a := hGc.intervalIntegrable_of_Icc ha
    have h2 := intervalIntegrable_mul_rpow hH (f := fun z ↦ Real.exp (-lam * (a - z)))
      (by fun_prop) 0 a
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hGc
      (fun z hz ↦ ((((hasDerivAt_id z).const_sub a).const_mul (-lam)).exp.mul
        (Real.hasDerivAt_rpow_const (Or.inl hz.1.ne'))).congr_deriv
          (by dsimp only [G, id_eq]; ring))
      ((h1.const_mul lam).add (h2.const_mul (2 * H)))
    rw [intervalIntegral.integral_add (h1.const_mul lam) (h2.const_mul (2 * H)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hrefl : (∫ w in (0 : ℝ)..a, Real.exp (-lam * w) * (a - w) ^ (2 * H)) =
        ∫ z in (0 : ℝ)..a, G z := by
      rw [intervalIntegral_sub_refl (fun w ↦ Real.exp (-lam * w) * (a - w) ^ (2 * H)) a]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [G]; ring_nf
    have hGa : G a = a ^ (2 * H) := by simp [G]
    have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow (by positivity : 2 * H ≠ 0)]
    rw [hrefl]; linarith
  rw [hlin, show |b - s| = a from abs_of_nonneg ha, hsplit]
  have hlc : lam * ((1 / 2 : ℝ) * |s| ^ (2 * H) * (1 / lam)) = (1 / 2 : ℝ) * |s| ^ (2 * H) := by
    field_simp [hlam.ne']
  linarith

/-- General time-domain double-integral covariance identity for `fouStationaryCov`. -/
theorem fouStationaryCov_eq_double_integral_general {H : ℝ} (hH : 0 < H) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t₁ t₂ : ℝ) :
    let k : ℝ → ℝ → ℝ := fun s u ↦
      (1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H))
    σ ^ 2 *
        (k t₁ t₂ -
          lam * (∫ u in Iic t₂, Real.exp (-lam * (t₂ - u)) * k t₁ u) -
          lam * (∫ s in Iic t₁, Real.exp (-lam * (t₁ - s)) * k s t₂) +
          lam ^ 2 * ∫ s in Iic t₁, ∫ u in Iic t₂,
            Real.exp (-lam * (t₁ - s)) * Real.exp (-lam * (t₂ - u)) * k s u) =
      fouStationaryCov H σ lam (t₂ - t₁) := by
  suffices hord : ∀ a b : ℝ, a ≤ b →
      let k : ℝ → ℝ → ℝ := fun s u ↦
        (1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H))
      σ ^ 2 * (k a b - lam * (∫ u in Iic b, Real.exp (-lam * (b - u)) * k a u) -
        lam * (∫ s in Iic a, Real.exp (-lam * (a - s)) * k s b) +
        lam ^ 2 * ∫ s in Iic a, ∫ u in Iic b,
          Real.exp (-lam * (a - s)) * Real.exp (-lam * (b - u)) * k s u) =
        fouStationaryCov H σ lam (b - a) by
    rcases le_total t₁ t₂ with hle | hle; · exact hord t₁ t₂ hle
    · have hsym := hord t₂ t₁ hle; dsimp only at hsym ⊢
      have hk (s u : ℝ) : (1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H)) =
          (1 / 2 : ℝ) * (|u| ^ (2 * H) + |s| ^ (2 * H) - |s - u| ^ (2 * H)) := by
        rw [abs_sub_comm]; ring
      have hi1 : (∫ u in Iic t₂, Real.exp (-lam * (t₂ - u)) *
          (1 / 2 * (|t₁| ^ (2 * H) + |u| ^ (2 * H) - |u - t₁| ^ (2 * H)))) =
          ∫ u in Iic t₂, Real.exp (-lam * (t₂ - u)) *
            (1 / 2 * (|u| ^ (2 * H) + |t₁| ^ (2 * H) - |t₁ - u| ^ (2 * H))) :=
        setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by rw [hk t₁ u]
      have hi2 : (∫ s in Iic t₁, Real.exp (-lam * (t₁ - s)) *
          (1 / 2 * (|s| ^ (2 * H) + |t₂| ^ (2 * H) - |t₂ - s| ^ (2 * H)))) =
          ∫ s in Iic t₁, Real.exp (-lam * (t₁ - s)) *
            (1 / 2 * (|t₂| ^ (2 * H) + |s| ^ (2 * H) - |s - t₂| ^ (2 * H))) :=
        setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by rw [hk s t₂]
      have hsw : (∫ s in Iic t₁, ∫ u in Iic t₂, Real.exp (-lam * (t₁ - s)) *
          Real.exp (-lam * (t₂ - u)) * ((1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) -
            |u - s| ^ (2 * H)))) =
          ∫ u in Iic t₂, ∫ s in Iic t₁, Real.exp (-lam * (t₂ - u)) *
            Real.exp (-lam * (t₁ - s)) * ((1 / 2 : ℝ) * (|u| ^ (2 * H) + |s| ^ (2 * H) -
              |s - u| ^ (2 * H))) := by
        rw [integral_integral_swap (integrable_exp_fbmCov_prod_Iic hH hlam t₁ t₂)]
        exact setIntegral_congr_fun measurableSet_Iic fun u _ ↦
          setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by rw [hk s u]; ring
      rw [hk t₁ t₂, hi1, hi2, hsw, ← fouStationaryCov_neg (t := t₂ - t₁), neg_sub]; linarith [hsym]
  intro a b hab; dsimp only; set τ : ℝ := b - a; have hτ : 0 ≤ τ := sub_nonneg.mpr hab
  let k : ℝ → ℝ → ℝ := fun s u ↦ (1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H))
  let D : ℝ → ℝ := fun r ↦ Real.exp (-lam * r) * lam ^ (-2 * H) * Real.Gamma (2 * H + 1) -
    2 * H * ∫ z in (0 : ℝ)..r, Real.exp (-lam * (r - z)) * z ^ (2 * H - 1)
  have h1_ab := integrableOn_exp_fbmCov_Iic hH hlam a b
  have h2_rew (s : ℝ) : (∫ u in Iic b, Real.exp (-lam * (a - s)) * Real.exp (-lam * (b - u)) *
      k s u) = Real.exp (-lam * (a - s)) * ∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring
  have h2_eq : IntegrableOn (fun s ↦ lam * Real.exp (-lam * (a - s)) *
      ∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u) (Iic a) :=
    ((integrable_exp_fbmCov_prod_Iic hH hlam a b).integral_prod_left.const_mul lam).congr
      (.of_forall fun s ↦ by dsimp only [Function.uncurry] at *; rw [h2_rew s]; ring)
  have hreduce : (k a b - lam * (∫ u in Iic b, Real.exp (-lam * (b - u)) * k a u)) -
      lam * (∫ s in Iic a, Real.exp (-lam * (a - s)) * k s b) +
      lam ^ 2 * (∫ s in Iic a, ∫ u in Iic b,
        Real.exp (-lam * (a - s)) * Real.exp (-lam * (b - u)) * k s u) =
      (1 / 2 : ℝ) * D τ - (lam / 2) * ∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * D (τ + v) := by
    have hfold : (∫ s in Iic a, Real.exp (-lam * (a - s)) * k s b) -
        lam * (∫ s in Iic a, ∫ u in Iic b,
          Real.exp (-lam * (a - s)) * Real.exp (-lam * (b - u)) * k s u) =
        ∫ s in Iic a, Real.exp (-lam * (a - s)) *
          (k s b - lam * ∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u) := by
      rw [show (lam * ∫ s in Iic a, ∫ u in Iic b,
          Real.exp (-lam * (a - s)) * Real.exp (-lam * (b - u)) * k s u) =
          ∫ s in Iic a, lam * Real.exp (-lam * (a - s)) *
            ∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
            rw [h2_rew s]; ring, ← integral_sub h1_ab h2_eq]
      exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by dsimp [k, Pi.sub_apply]; ring
    let C_c : ℝ := -(lam / 2) * (∫ u in Iic b, Real.exp (-lam * (b - u)) * |u| ^ (2 * H)) +
      (1 / 2 : ℝ) * |b| ^ (2 * H)
    have hgs (s : ℝ) (hs : s ≤ a) :
        k s b - lam * (∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u) =
          (1 / 2 : ℝ) * D (b - s) + C_c := by
      have h := ou_resolvent_fbmCov_right hH hlam (hs.trans hab); dsimp [k, D, C_c] at h ⊢; linarith
    have hc_int := (integrableOn_exp_sub_Iic hlam a).mul_const C_c
    have hg_int : IntegrableOn (fun s ↦ Real.exp (-lam * (a - s)) *
        (k s b - lam * ∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u)) (Iic a) :=
      (h1_ab.sub h2_eq).congr_fun (fun _ _ ↦ by dsimp [Pi.sub_apply]; ring) measurableSet_Iic
    have hD_int : IntegrableOn (fun s ↦ Real.exp (-lam * (a - s)) * ((1 / 2 : ℝ) * D (b - s)))
        (Iic a) :=
      (hg_int.sub hc_int).congr_fun (fun s (hs : s ≤ a) ↦ by
        simp only [Pi.sub_apply]; rw [hgs s hs]; ring) measurableSet_Iic
    have hs_eval : (∫ s in Iic a, Real.exp (-lam * (a - s)) *
        (k s b - lam * ∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u)) =
        (1 / 2 : ℝ) * (∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * D (τ + v)) + C_c * (1 / lam) := by
      rw [setIntegral_congr_fun measurableSet_Iic fun s (hs : s ≤ a) ↦ show
          Real.exp (-lam * (a - s)) *
              (k s b - lam * ∫ u in Iic b, Real.exp (-lam * (b - u)) * k s u) =
            Real.exp (-lam * (a - s)) * ((1 / 2 : ℝ) * D (b - s)) +
              Real.exp (-lam * (a - s)) * C_c by rw [hgs s hs]; ring,
        integral_add hD_int hc_int, integral_mul_const, integral_exp_sub_Iic hlam a,
        setIntegral_Iic_eq_Ioi_sub, ← integral_const_mul, mul_comm (1 / lam) C_c]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
        rw [sub_sub_cancel, show b - (a - v) = τ + v by dsimp [τ]; ring]; ring
    rw [show (k a b - lam * (∫ u in Iic b, Real.exp (-lam * (b - u)) * k a u)) -
        lam * (∫ s in Iic a, Real.exp (-lam * (a - s)) * k s b) +
        lam ^ 2 * (∫ s in Iic a, ∫ u in Iic b,
          Real.exp (-lam * (a - s)) * Real.exp (-lam * (b - u)) * k s u) =
        (k a b - lam * (∫ u in Iic b, Real.exp (-lam * (b - u)) * k a u)) -
          lam * ((∫ s in Iic a, Real.exp (-lam * (a - s)) * k s b) -
            lam * (∫ s in Iic a, ∫ u in Iic b,
              Real.exp (-lam * (a - s)) * Real.exp (-lam * (b - u)) * k s u)) by ring,
      hfold, hgs a le_rfl, hs_eval]; field_simp [hlam.ne']; ring
  have hshift_int : IntegrableOn (fun v ↦ Real.exp (-lam * v) * (τ + v) ^ (2 * H - 1)) (Ioi 0) := by
    have himg : (fun v : ℝ ↦ τ + id v) '' Ioi (0 : ℝ) = Ioi τ := by
      ext z
      exact ⟨fun ⟨_, hv, h⟩ ↦ h ▸ lt_add_of_pos_right τ hv,
        fun hz ↦ ⟨z - τ, sub_pos.mpr hz, by simp⟩⟩
    have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
      measurableSet_Ioi (fun v _ ↦ ((hasDerivAt_id v).const_add τ).hasDerivWithinAt)
      (fun x _ y _ (he : τ + x = τ + y) ↦ by linarith)
      (fun z ↦ z ^ (2 * H - 1) * Real.exp (-(lam * z)))).mp (by
        rw [himg]; exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < 2 * H)
          hlam).mono_set (Ioi_subset_Ioi hτ))
    refine (hpull.const_mul (Real.exp (lam * τ))).congr (.of_forall fun v ↦ ?_)
    simp only [id_eq, abs_one, one_smul]
    have he : Real.exp (lam * τ) * Real.exp (-(lam * (τ + v))) = Real.exp (-lam * v) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (τ + v) ^ (2 * H - 1) * he
  let μ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then
    Real.exp (-2 * lam * p.1) * (Real.exp (lam * p.2) * (τ + p.2) ^ (2 * H - 1)) else 0
  have hΦ_y (y : ℝ) (hy : 0 < y) : Integrable (fun v ↦ Φ (v, y)) μ ∧
      (∫ v, Φ (v, y) ∂μ) = (1 / (2 * lam)) * (Real.exp (-lam * y) * (τ + y) ^ (2 * H - 1)) := by
    have hind : EqOn (fun v ↦ Φ (v, y)) (Set.indicator (Ioi y)
        (fun v ↦ Real.exp (-2 * lam * v) * (Real.exp (lam * y) * (τ + y) ^ (2 * H - 1)))) (Ioi 0) :=
      fun _ _ ↦ by simp [Φ, Set.indicator, mem_Ioi]
    have hi : IntegrableOn (Set.indicator (Ioi y) (fun v ↦ Real.exp (-2 * lam * v) *
        (Real.exp (lam * y) * (τ + y) ^ (2 * H - 1)))) (Ioi 0) := by
      rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
        inter_comm, inter_eq_right.mpr (Ioi_subset_Ioi hy.le)]
      exact (integrableOn_exp_mul_Ioi (by linarith : -2 * lam < 0) y).mul_const _
    refine ⟨hi.congr_fun (fun _ hv ↦ (hind hv).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hy.le), integral_mul_const,
      integral_exp_mul_Ioi (by linarith : -2 * lam < 0) y,
      show -Real.exp (-2 * lam * y) / (-2 * lam) * (Real.exp (lam * y) * (τ + y) ^ (2 * H - 1)) =
        (1 / (2 * lam)) * ((Real.exp (-2 * lam * y) * Real.exp (lam * y)) *
          (τ + y) ^ (2 * H - 1)) by field_simp [hlam.ne'],
      ← Real.exp_add, show -2 * lam * y + lam * y = -lam * y by ring]
  have hΦ_int : Integrable Φ (μ.prod μ) := by
    rw [integrable_prod_iff' (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (by fun_prop) measurable_const).aestronglyMeasurable]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact (hΦ_y y hy).1,
      (hshift_int.const_mul (1 / (2 * lam))).congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [← (hΦ_y y hy).2]; exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
      dsimp [Φ]; split_ifs with hvy
      · exact (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)))).symm
      · simp
  have hD_split (v : ℝ) (hv : 0 < v) : Real.exp (-lam * v) * D (τ + v) =
      D τ * Real.exp (-2 * lam * v) - 2 * H * ∫ y, Φ (v, y) ∂μ := by
    have hΦ_v : (∫ y, Φ (v, y) ∂μ) = Real.exp (-2 * lam * v) *
        ∫ y in (0 : ℝ)..v, Real.exp (lam * y) * (τ + y) ^ (2 * H - 1) := by
      have hind : EqOn (fun y ↦ Φ (v, y)) (Set.indicator (Iio v)
          (fun y ↦ Real.exp (-2 * lam * v) *
            (Real.exp (lam * y) * (τ + y) ^ (2 * H - 1)))) (Ioi 0) :=
        fun _ _ ↦ by simp [Φ, Set.indicator, mem_Iio]
      rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Iio,
        show Ioi (0 : ℝ) ∩ Iio v = Ioo 0 v from rfl, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hv.le, intervalIntegral.integral_const_mul]
    rw [hΦ_v]; dsimp [D]
    have hi_1 := intervalIntegrable_mul_rpow hH (f := fun z ↦ Real.exp (-lam * (τ + v - z)))
      (by fun_prop) 0 τ
    have hi_2 := intervalIntegrable_mul_rpow hH (f := fun z ↦ Real.exp (-lam * (τ + v - z)))
      (by fun_prop) τ (τ + v)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2,
      show (∫ z in (0 : ℝ)..τ, Real.exp (-lam * (τ + v - z)) * z ^ (2 * H - 1)) =
        Real.exp (-lam * v) * ∫ z in (0 : ℝ)..τ, Real.exp (-lam * (τ - z)) * z ^ (2 * H - 1) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun z _ ↦ by
          rw [show -lam * (τ + v - z) = -lam * v + -lam * (τ - z) by ring, Real.exp_add, mul_assoc],
      show (∫ z in τ..(τ + v), Real.exp (-lam * (τ + v - z)) * z ^ (2 * H - 1)) =
        Real.exp (-lam * v) * ∫ y in (0 : ℝ)..v, Real.exp (lam * y) * (τ + y) ^ (2 * H - 1) by
        have hsh := intervalIntegral.integral_comp_add_left
          (fun z ↦ Real.exp (-lam * (τ + v - z)) * z ^ (2 * H - 1)) τ (a := 0) (b := v)
        simp only [add_zero] at hsh; rw [← hsh, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by
          rw [show -lam * (τ + v - (τ + y)) = -lam * v + lam * y by ring, Real.exp_add, mul_assoc]]
    have he1 : Real.exp (-lam * v) * Real.exp (-lam * (τ + v)) =
        Real.exp (-lam * τ) * Real.exp (-2 * lam * v) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have he2 : Real.exp (-lam * v) * Real.exp (-lam * v) = Real.exp (-2 * lam * v) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination (lam ^ (-2 * H) * Real.Gamma (2 * H + 1)) * he1 -
      (2 * H * ((∫ z in (0 : ℝ)..τ, Real.exp (-lam * (τ - z)) * z ^ (2 * H - 1)) +
        ∫ y in (0 : ℝ)..v, Real.exp (lam * y) * (τ + y) ^ (2 * H - 1))) * he2
  have hD_eval : (∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * D (τ + v)) = D τ * (1 / (2 * lam)) -
      (H / lam) * ∫ y in Ioi (0 : ℝ), Real.exp (-lam * y) * (τ + y) ^ (2 * H - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hD_split,
      integral_sub ((integrableOn_exp_mul_Ioi (by linarith : -2 * lam < 0) 0).const_mul (D τ))
        (hΦ_int.integral_prod_left.const_mul (2 * H)),
      integral_const_mul, integral_exp_mul_Ioi (by linarith : -2 * lam < 0) 0,
      integral_const_mul, integral_integral_swap hΦ_int,
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ (hΦ_y y hy).2, integral_const_mul]
    simp only [mul_zero, Real.exp_zero]; field_simp [hlam.ne']
  rw [hreduce, hD_eval, fouStationaryCov_eq_exp_integral hH σ hlam hτ]; dsimp [D]
  rw [show (∫ z in (0 : ℝ)..τ, Real.exp (-lam * (τ - z)) * z ^ (2 * H - 1)) =
      ∫ v in (0 : ℝ)..τ, Real.exp (-lam * v) * (τ - v) ^ (2 * H - 1) by
      rw [intervalIntegral_sub_refl]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf,
    Real.Gamma_add_one (by positivity : 2 * H ≠ 0)]; field_simp [hlam.ne']; ring

/-- Specialization of `fouStationaryCov_eq_double_integral_general` to $(0, t)$. -/
theorem fouStationaryCov_eq_double_integral {H : ℝ} (hH : 0 < H) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    let k : ℝ → ℝ → ℝ := fun s u ↦
      (1 / 2 : ℝ) * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H))
    σ ^ 2 *
        (k 0 t -
          lam * (∫ u in Iic t, Real.exp (-lam * (t - u)) * k 0 u) -
          lam * (∫ s in Iic 0, Real.exp (lam * s) * k s t) +
          lam ^ 2 * ∫ s in Iic 0, ∫ u in Iic t,
            Real.exp (lam * s - lam * (t - u)) * k s u) =
      fouStationaryCov H σ lam t := by
  have h := fouStationaryCov_eq_double_integral_general hH σ hlam 0 t
  dsimp only at h ⊢; rw [sub_zero] at h
  have hi1 : (∫ s in Iic (0 : ℝ), Real.exp (lam * s) *
      (1 / 2 * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)))) =
      ∫ s in Iic (0 : ℝ), Real.exp (-lam * (0 - s)) *
        (1 / 2 * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))) :=
    setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring_nf
  have hi2 : (∫ s in Iic (0 : ℝ), ∫ u in Iic t, Real.exp (lam * s - lam * (t - u)) *
      (1 / 2 * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H)))) =
      ∫ s in Iic (0 : ℝ), ∫ u in Iic t, Real.exp (-lam * (0 - s)) * Real.exp (-lam * (t - u)) *
        (1 / 2 * (|s| ^ (2 * H) + |u| ^ (2 * H) - |u - s| ^ (2 * H))) :=
    setIntegral_congr_fun measurableSet_Iic fun s _ ↦
      setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
        rw [show -lam * (0 - s) = lam * s by ring, ← Real.exp_add]; ring_nf
  rw [sub_zero, hi1, hi2]; exact h

/-- Integrability of the spectral cosine representation of `fouStationaryCov` for $0 < H < 1$. -/
theorem integrableOn_spectral_fouStationaryCov {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (s : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.cos (s * x) * (x ^ (1 - 2 * H) / (1 + x ^ 2))) (Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ ↦ x ^ ((2 - 2 * H) - 1) / (1 + x ^ 2)) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [TauCeti.integral_rpow_div_one_add_sq (by linarith) (by linarith),
      show Real.pi * (2 - 2 * H) / 2 = Real.pi - Real.pi * H by ring, Real.sin_pi_sub]
    have hsin : 0 < Real.sin (Real.pi * H) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    positivity
  have hg' : IntegrableOn (fun x : ℝ ↦ x ^ (1 - 2 * H) / (1 + x ^ 2)) (Ioi 0) :=
    hg.congr_fun (fun _ _ ↦ by simp only [show (2 - 2 * H) - 1 = 1 - 2 * H by ring])
      measurableSet_Ioi
  refine hg'.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ (1 - 2 * H) / (1 + x ^ 2))]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

private lemma volterra_gronwall {Δ : ℝ → ℝ} (hΔ_cont : Continuous Δ)
    (hΔ_volt : ∀ s : ℝ, 0 ≤ s → Δ s = ∫ u in (0 : ℝ)..s, (s - u) * Δ u)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀) : Δ s₀ = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 s₀) hΔ_cont.continuousOn
  have hind : ∀ k : ℕ, ∀ s ∈ Icc 0 s₀, |Δ s| ≤ M * (s ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    intro k; induction k with
    | zero => intro s hs; simpa [Real.norm_eq_abs] using hM s hs
    | succ k ih =>
      intro s hs; rw [hΔ_volt s hs.1, intervalIntegral.integral_of_le (μ := volume) hs.1]
      have hmono : (∫ u in Ioc 0 s, ‖(s - u) * Δ u‖) ≤
          ∫ u in Ioc 0 s, (s - u) * (M * (u ^ (2 * k) / ((2 * k).factorial : ℝ))) :=
        setIntegral_mono_on
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp
            (((continuous_const.sub continuous_id).mul hΔ_cont).intervalIntegrable 0 s)).norm)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp
            ((by fun_prop : Continuous fun u : ℝ ↦
              (s - u) * (M * (u ^ (2 * k) / ((2 * k).factorial : ℝ)))).intervalIntegrable 0 s))
          measurableSet_Ioc fun u hu ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
            exact mul_le_mul_of_nonneg_left (ih u ⟨hu.1.le, hu.2.trans hs.2⟩) (sub_nonneg.mpr hu.2)
      have hpoly : (∫ u in (0 : ℝ)..s, (s - u) * u ^ (2 * k)) =
          s ^ (2 * (k + 1)) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) := by
        rw [show (fun u : ℝ ↦ (s - u) * u ^ (2 * k)) = fun u ↦ s * u ^ (2 * k) - u ^ (2 * k + 1)
            from funext fun _ ↦ by rw [pow_succ']; ring,
          intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun u : ℝ ↦ s * u ^ (2 * k)).intervalIntegrable 0 s)
            ((by fun_prop : Continuous fun u : ℝ ↦ u ^ (2 * k + 1)).intervalIntegrable 0 s),
          intervalIntegral.integral_const_mul, integral_pow, integral_pow,
          zero_pow (by omega), zero_pow (by omega), sub_zero, sub_zero,
          show s * (s ^ (2 * k + 1) / (↑(2 * k) + 1)) = s ^ (2 * (k + 1)) / ((2 * k + 1 : ℕ) : ℝ) by
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']; push_cast; ring,
          show s ^ (2 * k + 1 + 1) / (↑(2 * k + 1) + 1) =
            s ^ (2 * (k + 1)) / ((2 * k + 2 : ℕ) : ℝ) by
            rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; push_cast; ring]
        field_simp [(by positivity : ((2 * k + 1 : ℕ) : ℝ) ≠ 0),
          (by positivity : ((2 * k + 2 : ℕ) : ℝ) ≠ 0)]; push_cast; ring
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (hmono.trans_eq ?_)
      rw [← intervalIntegral.integral_of_le (μ := volume) hs.1,
        show (fun u : ℝ ↦ (s - u) * (M * (u ^ (2 * k) / ((2 * k).factorial : ℝ)))) =
          fun u ↦ (M / ((2 * k).factorial : ℝ)) * ((s - u) * u ^ (2 * k)) by ext; ring,
        intervalIntegral.integral_const_mul, hpoly,
        show ((2 * (k + 1)).factorial : ℝ) =
          ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring]; ring
  exact abs_nonpos_iff.mp (ge_of_tendsto' (by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (((Real.summable_pow_div_factorial s₀).tendsto_atTop_zero.comp
        (tendsto_id.const_mul_atTop' two_pos)).const_mul M)) fun k ↦ hind k s₀ ⟨hs₀, le_rfl⟩)

/-- Spectral cosine integral identity for `fouStationaryCov` ($0 < H < 1$, $\lambda > 0$). -/
theorem fouStationaryCov_eq_spectral_integral {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    fouStationaryCov H σ lam t =
      (σ ^ 2 / lam ^ (2 * H)) * (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) / Real.pi) *
        ∫ x in Ioi (0 : ℝ), Real.cos (lam * t * x) * (x ^ (1 - 2 * H) / (1 + x ^ 2)) := by
  have hcos_abs : (∫ x in Ioi (0 : ℝ), Real.cos (lam * t * x) * (x ^ (1 - 2 * H) / (1 + x ^ 2))) =
      ∫ x in Ioi (0 : ℝ), Real.cos ((lam * |t|) * x) * (x ^ (1 - 2 * H) / (1 + x ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rcases le_total 0 t with ht | ht; · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, mul_neg, neg_mul, Real.cos_neg]
  rw [fouStationaryCov_scale H σ hlam t, hcos_abs]
  set s₀ : ℝ := lam * |t|; have hs₀ : 0 ≤ s₀ := mul_nonneg hlam.le (abs_nonneg t)
  have hsin_pos : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ_pos : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by positivity)
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - 2 * H) / (1 + x ^ 2)
  have hg_int : IntegrableOn g (Ioi 0) := by
    simpa [g] using integrableOn_spectral_fouStationaryCov hH0 hH1 0
  let F : ℝ → ℝ := fun s ↦ ∫ x in Ioi (0 : ℝ), Real.cos (s * x) * g x
  let R : ℝ → ℝ := fun s ↦
    (Real.pi / (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H))) * fouStationaryCov H 1 1 s
  suffices hFR : F s₀ = R s₀ by
    dsimp [F, R] at hFR; rw [hFR]; field_simp [Real.pi_ne_zero, hsin_pos.ne', hΓ_pos.ne']
    rw [mul_div_cancel_right₀ _ (by rw [mul_comm]; exact hsin_pos.ne' : Real.sin (H * Real.pi) ≠ 0)]
  have hF_cont : Continuous F :=
    continuous_of_dominated (fun s ↦ (by fun_prop : Measurable fun x ↦
      Real.cos (s * x) * g x).aestronglyMeasurable) (fun _ ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      dsimp [g]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ (1 - 2 * H) / (1 + x ^ 2))]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _))
      hg_int (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _; fun_prop)
  have hF0 : F 0 = Real.pi / (2 * Real.sin (Real.pi * H)) := by
    have hv := TauCeti.integral_rpow_div_one_add_sq (s := 2 - 2 * H) (by linarith) (by linarith)
    rw [show Real.pi * (2 - 2 * H) / 2 = Real.pi - Real.pi * H by ring, Real.sin_pi_sub] at hv
    simpa [F, g, show (2 - 2 * H) - 1 = 1 - 2 * H by ring] using hv
  have hF_volt (s : ℝ) (hs : 0 ≤ s) : F s - (∫ u in (0 : ℝ)..s, (s - u) * F u) =
      F 0 - s ^ (2 * H) * (Real.pi / (2 * Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H))) := by
    let μ₁ := volume.restrict (Ioc (0 : ℝ) s); let μ₂ := volume.restrict (Ioi (0 : ℝ))
    have hprod : Integrable (Function.uncurry fun u x : ℝ ↦ (s - u) * Real.cos (u * x) * g x)
        (μ₁.prod μ₂) := by
      refine ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := s)).mul_prod hg_int).mono'
        (by fun_prop) ?_; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with
        ⟨u, x⟩ ⟨hu, (hx : 0 < x)⟩
      dsimp [Function.uncurry, g]
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2),
        abs_of_nonneg (by positivity : 0 ≤ x ^ (1 - 2 * H) / (1 + x ^ 2))]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sub_nonneg.mpr hu.2) (Real.abs_cos_le_one _))
        (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (by positivity))
    have hcos_int (x : ℝ) (hx : 0 < x) :
        (∫ u in (0 : ℝ)..s, (s - u) * Real.cos (u * x)) = (1 - Real.cos (s * x)) / x ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ (s - u) * Real.sin (u * x) / x - Real.cos (u * x) / x ^ 2) (fun u _ ↦
          ((((((hasDerivAt_id u).const_sub s).mul (((hasDerivAt_id u).mul_const x).sin)).div_const
            x).sub ((((hasDerivAt_id u).mul_const x).cos).div_const (x ^ 2)))).congr_deriv
            (by dsimp only [id_eq]; field_simp [hx.ne']; ring))
        ((by fun_prop : Continuous fun u ↦ (s - u) * Real.cos (u * x)).intervalIntegrable 0 s)]
      simp [Real.sin_zero, Real.cos_zero]; ring
    have hswap : (∫ u in (0 : ℝ)..s, (s - u) * F u) =
        ∫ x in Ioi (0 : ℝ), ((1 - Real.cos (s * x)) / x ^ 2) * g x := by
      rw [intervalIntegral.integral_of_le hs, show (∫ u, (s - u) * F u ∂μ₁) =
          ∫ u, (∫ x, (s - u) * Real.cos (u * x) * g x ∂μ₂) ∂μ₁ from
          setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
            dsimp [F]; rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
        integral_integral_swap hprod]
      exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [integral_mul_const, ← intervalIntegral.integral_of_le hs, hcos_int x hx]
    have hdiff : F 0 - F s = ∫ x in Ioi (0 : ℝ), (1 - Real.cos (s * x)) * g x := by
      dsimp [F]; rw [← integral_sub (integrableOn_spectral_fouStationaryCov hH0 hH1 0)
        (integrableOn_spectral_fouStationaryCov hH0 hH1 s)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [Real.cos_zero]; ring
    have hi_1 : IntegrableOn (fun x ↦ (1 - Real.cos (s * x)) * g x) (Ioi 0) :=
      (hg_int.sub (integrableOn_spectral_fouStationaryCov hH0 hH1 s)).congr_fun
        (fun _ _ ↦ by dsimp [g]; ring) measurableSet_Ioi
    have hpt (x : ℝ) (hx : 0 < x) : ((1 - Real.cos (s * x)) / x ^ 2) * g x =
        x ^ (-(2 * H + 1)) * (1 - Real.cos (s * x)) - (1 - Real.cos (s * x)) * g x := by
      dsimp [g]; rw [show x ^ (-(2 * H + 1)) = x ^ (1 - 2 * H) / x ^ 2 by
        rw [show -(2 * H + 1) = (1 - 2 * H) + (-(2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hx, Real.rpow_neg hx.le, Real.rpow_natCast, div_eq_mul_inv]]
      have : 0 < 1 + x ^ 2 := by positivity
      field_simp [hx.ne', this.ne']; ring
    have hi_2 : IntegrableOn (fun x ↦ ((1 - Real.cos (s * x)) / x ^ 2) * g x) (Ioi 0) :=
      ((TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := 2 * H) (t := s)
        (by positivity) (by linarith)).sub hi_1).congr_fun (fun x hx ↦ (hpt x hx).symm)
        measurableSet_Ioi
    have hsum : (F 0 - F s) + (∫ u in (0 : ℝ)..s, (s - u) * F u) =
        s ^ (2 * H) * (Real.pi / (2 * Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H))) := by
      rw [hdiff, hswap, ← integral_add hi_1 hi_2, setIntegral_congr_fun measurableSet_Ioi
        fun x (hx : 0 < x) ↦ show (1 - Real.cos (s * x)) * g x +
          ((1 - Real.cos (s * x)) / x ^ 2) * g x = x ^ (-(2 * H + 1)) * (1 - Real.cos (s * x)) by
          linarith [hpt x hx],
        TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (by positivity) (by linarith) s,
        abs_of_nonneg hs, show Real.pi * (2 * H) / 2 = Real.pi * H by ring]
    linarith
  have hR_volt (s : ℝ) (hs : 0 ≤ s) : R s - (∫ u in (0 : ℝ)..s, (s - u) * R u) =
      F 0 - s ^ (2 * H) * (Real.pi / (2 * Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H))) := by
    have hc_volt : (∫ u in (0 : ℝ)..s, (s - u) * Real.cosh u) = Real.cosh s - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ (s - u) * Real.sinh u + Real.cosh u) (fun u _ ↦
          ((((hasDerivAt_id u).const_sub s).mul (Real.hasDerivAt_sinh u)).add
            (Real.hasDerivAt_cosh u)).congr_deriv (by simp only [id_eq]; ring))
        ((by fun_prop : Continuous fun u ↦ (s - u) * Real.cosh u).intervalIntegrable 0 s)]; simp
    have hcc_volt : coshConv H 1 s - (∫ u in (0 : ℝ)..s, (s - u) * coshConv H 1 u) =
        s ^ (2 * H) / (2 * H) := by
      rcases hs.eq_or_lt with rfl | hs_pos
      · simp [coshConv, Real.zero_rpow (by positivity : 2 * H ≠ 0)]
      · let Q : ℝ → ℝ := fun v ↦ (∫ u in (0 : ℝ)..v, (s - u) * coshConv H 1 u) -
          (s - v) * sinhConv H 1 v - coshConv H 1 v + v ^ (2 * H) / (2 * H)
        have hfg : ContinuousOn (fun u ↦ (s - u) * coshConv H 1 u) (Ici 0) :=
          (by fun_prop : ContinuousOn (fun u ↦ s - u) (Ici 0)).mul (continuousOn_coshConv hH0 1)
        have hprim : ContinuousOn (fun v ↦ ∫ u in (0 : ℝ)..v, (s - u) * coshConv H 1 u)
            (Icc 0 s) := by
          have hi : IntegrableOn (fun u ↦ (s - u) * coshConv H 1 u) (uIcc 0 s) := by
            rw [uIcc_of_le hs]; exact (hfg.mono Icc_subset_Ici_self).integrableOn_Icc
          simpa only [uIcc_of_le hs] using intervalIntegral.continuousOn_primitive_interval hi
        have hQ_cont : ContinuousOn Q (Icc 0 s) :=
          ((hprim.sub ((by fun_prop : ContinuousOn (fun v ↦ s - v) (Icc 0 s)).mul
            ((continuousOn_sinhConv hH0 1).mono Icc_subset_Ici_self))).sub
            ((continuousOn_coshConv hH0 1).mono Icc_subset_Ici_self)).add
            ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity)).div_const _)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hQ_cont (fun v hv ↦
          ((((intervalIntegral.integral_hasDerivAt_right
              ((hfg.mono (uIcc_of_le hv.1.le ▸ Icc_subset_Ici_self)).intervalIntegrable)
              ⟨Ioi 0, Ioi_mem_nhds hv.1,
                (hfg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
              (hfg.continuousAt (Ici_mem_nhds hv.1))).sub
            (((hasDerivAt_id v).const_sub s).mul (hasDerivAt_sinhConv hH0 1 hv.1))).sub
            (hasDerivAt_coshConv hH0 1 hv.1)).add
            ((Real.hasDerivAt_rpow_const (p := 2 * H) (Or.inl hv.1.ne')).div_const
              (2 * H))).congr_deriv (by dsimp only [id_eq]; field_simp [hH0.ne']; ring))
          (intervalIntegrable_const (c := (0 : ℝ)))
        have hQ0 : Q 0 = 0 := by
          simp [Q, coshConv, sinhConv, Real.zero_rpow (by positivity : 2 * H ≠ 0)]
        have hQs : Q s = (∫ u in (0 : ℝ)..s, (s - u) * coshConv H 1 u) - coshConv H 1 s +
            s ^ (2 * H) / (2 * H) := by dsimp [Q]; ring
        rw [intervalIntegral.integral_zero] at hftc; linarith
    have hr_volt : fouStationaryCov H 1 1 s -
        (∫ u in (0 : ℝ)..s, (s - u) * fouStationaryCov H 1 1 u) =
        (1 / 2 : ℝ) * Real.Gamma (2 * H + 1) - (1 / 2 : ℝ) * s ^ (2 * H) := by
      have heq_on : ∀ u ∈ uIcc 0 s, (s - u) * fouStationaryCov H 1 1 u =
          ((1 / 2 : ℝ) * Real.Gamma (2 * H + 1)) * ((s - u) * Real.cosh u) -
            H * ((s - u) * coshConv H 1 u) := fun u hu ↦ by
        rw [uIcc_of_le hs] at hu
        rw [fouStationaryCov_eq_cosh_integral hH0 1 1 hu.1, Real.one_rpow, one_pow, mul_one,
          one_mul, one_mul]; dsimp [coshConv]; simp only [one_mul]; ring
      have hi_c : IntervalIntegrable (fun u ↦ (s - u) * Real.cosh u) volume 0 s :=
        (by fun_prop : Continuous fun u ↦ (s - u) * Real.cosh u).intervalIntegrable 0 s
      have hi_cc : IntervalIntegrable (fun u ↦ (s - u) * coshConv H 1 u) volume 0 s :=
        (((by fun_prop : ContinuousOn (fun u ↦ s - u) (Ici 0)).mul
          (continuousOn_coshConv hH0 1)).mono
            (uIcc_of_le hs ▸ Icc_subset_Ici_self)).intervalIntegrable
      have hr0 := fouStationaryCov_eq_cosh_integral hH0 1 1 hs
      simp only [one_pow, one_mul, mul_one, Real.one_rpow] at hr0
      rw [hr0, intervalIntegral.integral_congr heq_on,
        intervalIntegral.integral_sub (hi_c.const_mul _) (hi_cc.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc_volt]
      have hcc' : (∫ u in (0 : ℝ)..s, Real.cosh (s - u) * u ^ (2 * H - 1)) -
          ∫ u in (0 : ℝ)..s, (s - u) * coshConv H 1 u = s ^ (2 * H) / (2 * H) := by
        simpa [coshConv, one_mul] using hcc_volt
      have hh : H * (s ^ (2 * H) / (2 * H)) = (1 / 2 : ℝ) * s ^ (2 * H) := by field_simp [hH0.ne']
      linear_combination (congrArg ((1 / 2 : ℝ) * Real.Gamma (2 * H + 1) * Real.cosh s - ·)
        (congrArg (H * ·) hcc')) - hh
    dsimp [R]; rw [show (∫ u in (0 : ℝ)..s, (s - u) * ((Real.pi / (Real.Gamma (2 * H + 1) *
        Real.sin (Real.pi * H))) * fouStationaryCov H 1 1 u)) =
      (Real.pi / (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H))) *
        ∫ u in (0 : ℝ)..s, (s - u) * fouStationaryCov H 1 1 u by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring, ← mul_sub, hr_volt, hF0]
    field_simp [hΓ_pos.ne', hsin_pos.ne']
  refine sub_eq_zero.mp (volterra_gronwall (Δ := fun s ↦ F s - R s)
    (hF_cont.sub (continuous_const.mul (continuous_fouStationaryCov hH0 1 1))) (fun s hs ↦ ?_) hs₀)
  have hiF : IntervalIntegrable (fun u ↦ (s - u) * F u) volume 0 s :=
    ((continuous_const.sub continuous_id).mul hF_cont).intervalIntegrable 0 s
  have hiR : IntervalIntegrable (fun u ↦ (s - u) * R u) volume 0 s :=
    ((continuous_const.sub continuous_id).mul
      (continuous_const.mul (continuous_fouStationaryCov hH0 1 1))).intervalIntegrable 0 s
  have hsub : (∫ u in (0 : ℝ)..s, (s - u) * (F u - R u)) =
      (∫ u in (0 : ℝ)..s, (s - u) * F u) - ∫ u in (0 : ℝ)..s, (s - u) * R u := by
    rw [← intervalIntegral.integral_sub hiF hiR]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith [hF_volt s hs, hR_volt s hs, hsub]

end Papers.arxiv_1803_11039
