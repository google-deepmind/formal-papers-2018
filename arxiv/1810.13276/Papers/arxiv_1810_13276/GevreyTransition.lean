module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Nicole Gehring, Markus
   Schöberl, "On the Calculation of Differential Parametrizations for the Feedforward Control of
   an Euler-Bernoulli Beam", arXiv:1810.13276v1, https://arxiv.org/abs/1810.13276, DOI:
   https://doi.org/10.1007/978-3-030-79325-8_11. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GevreyBump.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.Lemmas

/-!
# Gevrey Transition Trajectories and Non-Analyticity / Series Divergence (Section 4.2)

This module formalizes the Gevrey transition trajectory and the Baire-category non-analyticity /
divergence analysis from Section 4.2 of Kolar, Gehring, and Schöberl (`arXiv:1810.13276v1`) under
standard Lean axioms:

- `phiSigma`: the compactly supported bump function $\phi_\sigma(t) = \exp(-((1 - t)t)^{-\sigma})$
  for $t \in (0, 1)$, proved smooth ($C^\infty$) and of Gevrey class $1 + 1/\sigma$ for every
  $\sigma > 0$ via Cauchy's integral estimate on complex disks (`isGevreyClass_phiSigma`).
- `PhiSigma`: the normalized cumulative transition function $\Phi_\sigma(t)$ transitioning
  monotonically from $0$ on $(-\infty, 0]$ to $1$ on $[1, \infty)$ in Gevrey class $1 + 1/\sigma$
  (`isGevreyClass_PhiSigma`).
- `referenceTrajectory`: the finite-time reference trajectory $y(t) = \Phi_\sigma(t / T)$ from
  Equation (34), proved Gevrey of order $1 + 1/\sigma$ and non-analytic on
  every open interval containing $0$ or $T$ and on $(0, \infty)$
  (`not_analyticOn_referenceTrajectory_Ioo`, `not_analyticOn_referenceTrajectory_Ioi`).
- `exists_subinterval_analyticOn_of_even_deriv_bound` and
  `not_summable_even_deriv_series_of_lower_bound`: Baire-category argument showing that pointwise
  convergence of $\sum_{k \ge 0} \mu_k y^{(2k)}(t)$ with $\mu_k \ge c r^k$ on a nonempty open set
  forces local real-analyticity on a subinterval, so the series diverges on $(0, \infty)$ for
  `referenceTrajectory` (`not_summable_referenceTrajectory`).
-/

@[expose] public section

namespace Papers.arxiv_1810_13276

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval Topology NNReal ENNReal

/-! ### Section 1: Elementary Inequalities for Gevrey Order $1 + 1/\sigma$ -/

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h_half_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h_half_pos : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hinv : (Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h_half_neg
    rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
    linarith
  calc
    Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
    _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul h_half_pos h_half_pos (Real.exp_pos _).le (by norm_num)
    _ = 4 := by norm_num

private lemma nat_pow_le_four_pow_mul_factorial (n : ℕ) :
    (n : ℝ) ^ n ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1_le : (1 + (n : ℝ)⁻¹) ^ n ≤ (4 : ℝ) := by
        calc
          (1 + (n : ℝ)⁻¹) ^ n ≤ (Real.exp (n : ℝ)⁻¹) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (n : ℝ)⁻¹]) n
          _ = Real.exp ((n : ℝ) * (n : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by rw [mul_inv_cancel₀ hn_pos.ne']
          _ ≤ 4 := exp_one_le_four
      have hstep : ((n + 1 : ℕ) : ℝ) ^ n ≤ 4 * (n : ℝ) ^ n := by
        calc
          ((n + 1 : ℕ) : ℝ) ^ n = ((n : ℝ) * (1 + (n : ℝ)⁻¹)) ^ n := by
            congr 1; push_cast; field_simp
          _ = (n : ℝ) ^ n * (1 + (n : ℝ)⁻¹) ^ n := mul_pow _ _ _
          _ ≤ (n : ℝ) ^ n * 4 := mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = 4 * (n : ℝ) ^ n := by ring
      calc
        ((n + 1 : ℕ) : ℝ) ^ (n + 1)
          = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n := pow_succ' _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) * (4 * (n : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((n + 1 : ℕ) : ℝ) * (4 * ((4 : ℝ) ^ n * (n.factorial : ℝ))) := by gcongr
        _ = (4 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) := by
            rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; ring

private lemma ceil_div_factorial_le {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ((Nat.ceil ((n : ℝ) / σ)).factorial : ℝ) ≤
      ((2 * (1 / σ + 1)) * (4 * (1 / σ + 1)) ^ (1 / σ)) ^ n *
        (n.factorial : ℝ) ^ (1 / σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set K : ℝ := 1 / σ + 1
    have hK1 : 1 < K := by dsimp only [K]; linarith [one_div_pos.mpr hσ]
    have hKpos : 0 < K := zero_lt_one.trans hK1
    set N : ℕ := Nat.ceil ((n : ℝ) / σ)
    have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have : (n : ℝ) / σ ≤ 0 := by simpa [N, h0] using Nat.le_ceil ((n : ℝ) / σ)
      linarith [div_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) hσ]
    have hN_lt : (N : ℝ) < (n : ℝ) / σ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hKn_eq : K * (n : ℝ) = (n : ℝ) / σ + (n : ℝ) := by dsimp only [K]; ring
    have hN_le_Kn : (N : ℝ) ≤ K * (n : ℝ) := by linarith
    have hKn_ge1 : (1 : ℝ) ≤ K * (n : ℝ) := by nlinarith
    have hN_pow : ((N : ℝ) ^ N) ≤ (K * (n : ℝ)) ^ ((n : ℝ) / σ + 1) := by
      calc
        ((N : ℝ) ^ N) = (N : ℝ) ^ ((N : ℝ)) := (Real.rpow_natCast (N : ℝ) N).symm
        _ ≤ (K * (n : ℝ)) ^ ((N : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hN_le_Kn (Nat.cast_nonneg N)
        _ ≤ (K * (n : ℝ)) ^ ((n : ℝ) / σ + 1) :=
            Real.rpow_le_rpow_of_exponent_le hKn_ge1 hN_lt.le
    have hsplit : (K * (n : ℝ)) ^ ((n : ℝ) / σ + 1) =
        (K * (n : ℝ)) * (K * (n : ℝ)) ^ ((n : ℝ) / σ) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    have hKn_le_2K : K * (n : ℝ) ≤ (2 * K) ^ n := by
      have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have hK_le : K ≤ K ^ n := by
        simpa only [pow_one] using pow_le_pow_right₀ hK1.le hn
      calc
        K * (n : ℝ) ≤ K ^ n * (2 : ℝ) ^ n :=
          mul_le_mul hK_le hn_le_2n (by positivity) (by positivity)
        _ = (2 : ℝ) ^ n * K ^ n := mul_comm _ _
        _ = (2 * K) ^ n := (mul_pow 2 K n).symm
    have hpow_rpow : (K * (n : ℝ)) ^ ((n : ℝ) / σ) ≤
        ((4 * K) ^ (1 / σ)) ^ n * (n.factorial : ℝ) ^ (1 / σ) := by
      have h1 : (K * (n : ℝ)) ^ ((n : ℝ) / σ) = ((K * (n : ℝ)) ^ n) ^ (1 / σ) := by
        rw [← Real.rpow_natCast (K * (n : ℝ)) n, ← Real.rpow_mul (by positivity)]
        ring_nf
      have h2 : (K * (n : ℝ)) ^ n ≤ (4 * K) ^ n * (n.factorial : ℝ) := by
        calc
          (K * (n : ℝ)) ^ n = K ^ n * (n : ℝ) ^ n := mul_pow _ _ _
          _ ≤ K ^ n * ((4 : ℝ) ^ n * (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (nat_pow_le_four_pow_mul_factorial n) (by positivity)
          _ = (4 * K) ^ n * (n.factorial : ℝ) := by rw [mul_pow]; ring
      rw [h1]
      calc
        ((K * (n : ℝ)) ^ n) ^ (1 / σ)
          ≤ ((4 * K) ^ n * (n.factorial : ℝ)) ^ (1 / σ) :=
              Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ = ((4 * K) ^ n) ^ (1 / σ) * (n.factorial : ℝ) ^ (1 / σ) :=
              Real.mul_rpow (by positivity) (by positivity)
        _ = ((4 * K) ^ (1 / σ)) ^ n * (n.factorial : ℝ) ^ (1 / σ) := by
              rw [← Real.rpow_natCast (4 * K) n, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast ((4 * K) ^ (1 / σ)) n, ← Real.rpow_mul (by positivity),
                mul_comm ((n : ℝ))]
    have hmul_prod : (2 * K) ^ n * ((4 * K) ^ (1 / σ)) ^ n =
        (2 * K * (4 * K) ^ (1 / σ)) ^ n := (mul_pow (2 * K) ((4 * K) ^ (1 / σ)) n).symm
    calc
      (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ (K * (n : ℝ)) * (K * (n : ℝ)) ^ ((n : ℝ) / σ) := hsplit ▸ hN_pow
      _ ≤ (2 * K) ^ n * (((4 * K) ^ (1 / σ)) ^ n * (n.factorial : ℝ) ^ (1 / σ)) :=
          mul_le_mul hKn_le_2K hpow_rpow (by positivity) (by positivity)
      _ = (2 * K * (4 * K) ^ (1 / σ)) ^ n * (n.factorial : ℝ) ^ (1 / σ) := by
          rw [← mul_assoc, hmul_prod]

private lemma pow_mul_exp_neg_le_factorial (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hmul : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
    rw [mul_comm]
    exact (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp u hu k)
  rw [Real.exp_neg]
  calc
    u ^ k * (Real.exp u)⁻¹ ≤ (k.factorial : ℝ) * Real.exp u * (Real.exp u)⁻¹ :=
      mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (Real.exp_pos u).le)
    _ = (k.factorial : ℝ) := by field_simp

private lemma rpow_mul_exp_neg_le_factorial {u α : ℝ} (hu : 0 < u) (hα : 0 ≤ α) :
    u ^ α * Real.exp (-u) ≤ ((Nat.ceil α).factorial : ℝ) := by
  set N : ℕ := Nat.ceil α
  have hαN : α ≤ (N : ℝ) := Nat.le_ceil α
  rcases le_or_gt u 1 with hu1 | hu1
  · calc
      u ^ α * Real.exp (-u) ≤ 1 * 1 :=
        mul_le_mul (Real.rpow_le_one hu.le hu1 hα)
          (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  · have hu_pow : u ^ α ≤ u ^ N := by
      rw [← Real.rpow_natCast u N]
      exact Real.rpow_le_rpow_of_exponent_le hu1.le hαN
    calc
      u ^ α * Real.exp (-u) ≤ u ^ N * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hu_pow (Real.exp_pos _).le
      _ ≤ (N.factorial : ℝ) := pow_mul_exp_neg_le_factorial u hu.le N

private lemma abs_arctan_le_abs (y : ℝ) : |Real.arctan y| ≤ |y| := by
  have h_nonneg : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan
        (fun t ↦ 1 / (1 + t ^ 2)) hx_pos
        Real.continuous_arctan.continuousOn
        (fun t _ ↦ Real.hasDerivAt_arctan t)
      rw [Real.arctan_zero, sub_zero, sub_zero] at hc
      have hc' : Real.arctan x = (1 / (1 + c ^ 2)) * x := (div_eq_iff hx_pos.ne').mp hc.symm
      have hderiv_le : 1 / (1 + c ^ 2) ≤ 1 := by
        rw [one_div]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg c])
      linarith [mul_le_mul_of_nonneg_right hderiv_le hx_pos.le]
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hy), abs_of_nonneg hy]
    exact h_nonneg y hy
  · rw [abs_of_neg (Real.arctan_lt_zero.mpr hy), abs_of_neg hy, ← Real.arctan_neg]
    exact h_nonneg (-y) (by linarith)

/-! ### Section 2: Complex Disk Estimate and Smoothness of $\phi_\sigma$ -/

private noncomputable def complexPhiAux (σ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(((1 - z) * z) ^ (σ : ℂ))⁻¹)

private lemma re_one_sub_mul_self (z : ℂ) :
    ((1 - z) * z).re = z.re * (1 - z.re) + z.im ^ 2 := by
  simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring

private lemma im_one_sub_mul_self (z : ℂ) :
    ((1 - z) * z).im = z.im * (1 - 2 * z.re) := by
  simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring

private lemma complexPhiAux_differentiableAt {σ : ℝ} {z : ℂ} (hz1 : 0 < z.re) (hz2 : z.re < 1) :
    DifferentiableAt ℂ (complexPhiAux σ) z := by
  have hw_re : 0 < ((1 - z) * z).re := by
    rw [re_one_sub_mul_self]; nlinarith [sq_nonneg z.im]
  have hw_slit : (1 - z) * z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  have hw_ne : (1 - z) * z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hw_re; linarith
  have hcpow_ne : ((1 - z) * z) ^ (σ : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hw_ne h.1
  have hpoly : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) * w) z :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).mul differentiableAt_id
  exact ((hpoly.cpow_const hw_slit).inv hcpow_ne).neg.cexp

private lemma complexPhiAux_differentiableOn (σ : ℝ) :
    DifferentiableOn ℂ (complexPhiAux σ) {z : ℂ | 0 < z.re ∧ z.re < 1} :=
  fun _ hz ↦ (complexPhiAux_differentiableAt hz.1 hz.2).differentiableWithinAt

private lemma complexPhiAux_ofReal {σ t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    complexPhiAux σ (t : ℂ) = ((Real.exp (-(((1 - t) * t) ^ σ)⁻¹) : ℝ) : ℂ) := by
  have hpos : 0 < (1 - t) * t := mul_pos (sub_pos.mpr ht.2) ht.1
  dsimp only [complexPhiAux]
  have h1 : ((1 - (t : ℂ)) * (t : ℂ)) = (((1 - t) * t : ℝ) : ℂ) := by push_cast; ring
  rw [h1, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]

private noncomputable def diskRadiusCoeff (σ : ℝ) : ℝ :=
  min (1 / 2) (1 / (16 * σ))

private noncomputable def expDecayCoeff (σ : ℝ) : ℝ :=
  (1 / 2) * (4 / 9 : ℝ) ^ σ

private noncomputable def minDistEndpoint (t : ℝ) : ℝ :=
  min t (1 - t)

private lemma norm_iteratedDeriv_complexPhiAux_le {σ t : ℝ} (hσ : 0 < σ)
    (ht : t ∈ Set.Ioo 0 1) (n : ℕ) :
    ‖iteratedDeriv n (complexPhiAux σ) (t : ℂ)‖ ≤
      (n.factorial : ℝ) * Real.exp (-expDecayCoeff σ * minDistEndpoint t ^ (-σ)) /
        (diskRadiusCoeff σ * minDistEndpoint t) ^ n := by
  set c : ℝ := diskRadiusCoeff σ
  set m : ℝ := minDistEndpoint t
  set R : ℝ := c * m
  have hc_pos : 0 < c := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_sigma : 16 * σ * c ≤ 1 := by
    have : c ≤ 1 / (16 * σ) := min_le_right _ _
    exact (le_div_iff₀' (by positivity)).mp this
  have hm_pos : 0 < m := lt_min ht.1 (sub_pos.mpr ht.2)
  have hm_le_t : m ≤ t := min_le_left _ _
  have hm_le_1t : m ≤ 1 - t := min_le_right _ _
  have hm_le_2prod : m ≤ 2 * (t * (1 - t)) := by
    rcases le_or_gt t (1 / 2) with ht12 | ht12
    · nlinarith [ht.1]
    · nlinarith [sub_pos.mpr ht.2]
  have hprod_le_m : t * (1 - t) ≤ m :=
    le_min (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
  have hR_pos : 0 < R := mul_pos hc_pos hm_pos
  have hball : ∀ z ∈ Metric.closedBall (t : ℂ) R,
      t / 2 ≤ z.re ∧ (1 - t) / 2 ≤ 1 - z.re ∧
        ‖z‖ ≤ (3 / 2) * t ∧ ‖1 - z‖ ≤ (3 / 2) * (1 - t) ∧
        |z.im| ≤ c * m := by
    intro z hz
    have hdist : ‖z - (t : ℂ)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre_abs : |z.re - t| ≤ R := by
      simpa using (Complex.abs_re_le_norm (z - (t : ℂ))).trans hdist
    have him_abs : |z.im| ≤ c * m := by
      simpa [R] using (Complex.abs_im_le_norm (z - (t : ℂ))).trans hdist
    have hR_t : R ≤ t / 2 := by nlinarith
    have hR_1t : R ≤ (1 - t) / 2 := by nlinarith
    have hre1 : t / 2 ≤ z.re := by linarith [(abs_le.mp hre_abs).1]
    have hre2 : (1 - t) / 2 ≤ 1 - z.re := by linarith [(abs_le.mp hre_abs).2]
    have hnorm_z : ‖z‖ ≤ (3 / 2) * t := by
      have htri : ‖z‖ ≤ ‖(t : ℂ)‖ + ‖z - (t : ℂ)‖ := by
        simpa only [add_sub_cancel] using norm_add_le (t : ℂ) (z - (t : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at htri
      linarith
    have hnorm_1z : ‖1 - z‖ ≤ (3 / 2) * (1 - t) := by
      have h1z_eq : (1 - z) = ((1 - t : ℝ) : ℂ) - (z - (t : ℂ)) := by push_cast; ring
      have htri : ‖1 - z‖ ≤ ‖((1 - t : ℝ) : ℂ)‖ + ‖z - (t : ℂ)‖ := by
        rw [h1z_eq]; exact norm_sub_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2)] at htri
      linarith
    exact ⟨hre1, hre2, hnorm_z, hnorm_1z, him_abs⟩
  have hdiff_cl : DiffContOnCl ℂ (complexPhiAux σ) (Metric.ball (t : ℂ) R) := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨h1, h2, _⟩ := hball z (Metric.ball_subset_closedBall hz)
      exact (complexPhiAux_differentiableAt (by linarith [ht.1])
        (by linarith [sub_pos.mpr ht.2])).differentiableWithinAt
    · obtain ⟨h1, h2, _⟩ := hball z (Metric.closure_ball_subset_closedBall hz)
      exact (complexPhiAux_differentiableAt (by linarith [ht.1])
        (by linarith [sub_pos.mpr ht.2])).continuousAt.continuousWithinAt
  have hsphere : ∀ z ∈ Metric.sphere (t : ℂ) R,
      ‖complexPhiAux σ z‖ ≤ Real.exp (-expDecayCoeff σ * m ^ (-σ)) := by
    intro z hz
    obtain ⟨hre1, hre2, hnorm_z, hnorm_1z, him_abs⟩ :=
      hball z (Metric.sphere_subset_closedBall hz)
    set w : ℂ := (1 - z) * z
    have hprod_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have hw_re : (1 / 4) * (t * (1 - t)) ≤ w.re := by
      dsimp only [w]
      rw [re_one_sub_mul_self]
      nlinarith [ht.1, sub_pos.mpr ht.2, sq_nonneg z.im]
    have hw_re_pos : 0 < w.re := lt_of_lt_of_le (by positivity) hw_re
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re_pos; linarith
    have hw_norm : ‖w‖ ≤ (9 / 4) * (t * (1 - t)) := by
      dsimp only [w]
      rw [norm_mul]
      calc
        ‖1 - z‖ * ‖z‖ ≤ ((3 / 2) * (1 - t)) * ((3 / 2) * t) :=
          mul_le_mul hnorm_1z hnorm_z (norm_nonneg _) (by positivity [sub_pos.mpr ht.2])
        _ = (9 / 4) * (t * (1 - t)) := by ring
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_im : |w.im| ≤ 2 * c * (t * (1 - t)) := by
      dsimp only [w]
      rw [im_one_sub_mul_self, abs_mul]
      have h2re : |1 - 2 * z.re| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [ht.1, sub_pos.mpr ht.2]
      calc
        |z.im| * |1 - 2 * z.re| ≤ (c * m) * 1 :=
          mul_le_mul him_abs h2re (abs_nonneg _) (by positivity)
        _ ≤ c * (2 * (t * (1 - t))) := by nlinarith
        _ = 2 * c * (t * (1 - t)) := by ring
    have harg_le : |w.arg| ≤ 8 * c := by
      have harg_lt : |w.arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
      rw [← Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2, Complex.tan_arg]
      have hden_pos : 0 < (1 / 4) * (t * (1 - t)) := by positivity
      calc
        |Real.arctan (w.im / w.re)| ≤ |w.im / w.re| := abs_arctan_le_abs _
        _ = |w.im| / w.re := by rw [abs_div, abs_of_pos hw_re_pos]
        _ ≤ (2 * c * (t * (1 - t))) / ((1 / 4) * (t * (1 - t))) :=
            div_le_div₀ (by positivity) hw_im hden_pos hw_re
        _ = 8 * c := by
            have hden_ne : 1 / 4 * (t * (1 - t)) ≠ 0 := hden_pos.ne'
            rw [div_eq_iff hden_ne]
            ring
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (w.arg * σ) := by
      have habs_ang : |w.arg * σ| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_pos hσ]
        have hpi : (1 / 2 : ℝ) ≤ Real.pi / 3 := by linarith [Real.two_le_pi]
        nlinarith
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (w.arg * σ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) habs_ang
    have hcpow_eq : w ^ (σ : ℂ) = Complex.exp (Complex.log w * (σ : ℂ)) :=
      Complex.cpow_def_of_ne_zero hw_ne _
    have hcpow_re : (w ^ (σ : ℂ)).re = ‖w‖ ^ σ * Real.cos (w.arg * σ) := by
      rw [hcpow_eq, Complex.exp_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.log_re, Complex.mul_im, Complex.log_im, zero_add]
      rw [← Real.rpow_def_of_pos hw_norm_pos]
    have hcpow_normSq : Complex.normSq (w ^ (σ : ℂ)) = (‖w‖ ^ σ) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hcpow_eq, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.log_re]
      rw [← Real.rpow_def_of_pos hw_norm_pos]
    have hinv_re : ((w ^ (σ : ℂ))⁻¹).re = Real.cos (w.arg * σ) / ‖w‖ ^ σ := by
      rw [Complex.inv_re, hcpow_re, hcpow_normSq]
      have hpow_ne : ‖w‖ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hw_norm_pos σ).ne'
      field_simp
    have hnorm_rpow_le : ‖w‖ ^ σ ≤ (9 / 4 : ℝ) ^ σ * (t * (1 - t)) ^ σ := by
      calc
        ‖w‖ ^ σ ≤ ((9 / 4) * (t * (1 - t))) ^ σ :=
          Real.rpow_le_rpow hw_norm_pos.le hw_norm hσ.le
        _ = (9 / 4 : ℝ) ^ σ * (t * (1 - t)) ^ σ :=
          Real.mul_rpow (by norm_num) hprod_pos.le
    have hprod_rpow_le : (t * (1 - t)) ^ σ ≤ m ^ σ :=
      Real.rpow_le_rpow hprod_pos.le hprod_le_m hσ.le
    have h_exp_ge : expDecayCoeff σ * m ^ (-σ) ≤ ((w ^ (σ : ℂ))⁻¹).re := by
      rw [hinv_re, Real.rpow_neg hm_pos.le]
      dsimp only [expDecayCoeff]
      have h49 : (4 / 9 : ℝ) ^ σ = ((9 / 4 : ℝ) ^ σ)⁻¹ := by
        rw [← Real.inv_rpow (by norm_num)]; norm_num
      rw [h49]
      calc
        1 / 2 * ((9 / 4 : ℝ) ^ σ)⁻¹ * (m ^ σ)⁻¹
          = (1 / 2) / ((9 / 4 : ℝ) ^ σ * m ^ σ) := by ring
        _ ≤ Real.cos (w.arg * σ) / ‖w‖ ^ σ := by
            refine div_le_div₀ (by linarith) hcos_ge
              (Real.rpow_pos_of_pos hw_norm_pos σ) ?_
            exact hnorm_rpow_le.trans
              (mul_le_mul_of_nonneg_left hprod_rpow_le (by positivity))
    dsimp only [complexPhiAux]
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hdiff_cl hsphere

private noncomputable def phiIteratedAux (σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then (iteratedDeriv n (complexPhiAux σ) (t : ℂ)).re else 0

private lemma abs_phiIteratedAux_le {σ : ℝ} (hσ : 0 < σ) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    |phiIteratedAux σ n t| ≤
      (diskRadiusCoeff σ)⁻¹ ^ n * (n.factorial : ℝ) *
        (minDistEndpoint t ^ (-n : ℤ) *
          Real.exp (-expDecayCoeff σ * minDistEndpoint t ^ (-σ))) := by
  have ht' : 0 < t ∧ t < 1 := ht
  have hif : phiIteratedAux σ n t = (iteratedDeriv n (complexPhiAux σ) (t : ℂ)).re :=
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ht')
  rw [hif]
  have hc_pos : 0 < diskRadiusCoeff σ :=
    lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have hm_pos : 0 < minDistEndpoint t := lt_min ht.1 (sub_pos.mpr ht.2)
  calc
    |(iteratedDeriv n (complexPhiAux σ) (t : ℂ)).re|
      ≤ ‖iteratedDeriv n (complexPhiAux σ) (t : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ (n.factorial : ℝ) * Real.exp (-expDecayCoeff σ * minDistEndpoint t ^ (-σ)) /
          (diskRadiusCoeff σ * minDistEndpoint t) ^ n :=
        norm_iteratedDeriv_complexPhiAux_le hσ ht n
    _ = (diskRadiusCoeff σ)⁻¹ ^ n * (n.factorial : ℝ) *
          (minDistEndpoint t ^ (-n : ℤ) *
            Real.exp (-expDecayCoeff σ * minDistEndpoint t ^ (-σ))) := by
        rw [div_eq_mul_inv, mul_pow, mul_inv, ← inv_pow, ← inv_pow, zpow_neg, zpow_natCast]
        ring

private lemma tendsto_rpow_pow_exp_neg_zero {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (-m : ℤ) * Real.exp (-a * x ^ (-σ))) (𝓝[>] 0) (𝓝 0) := by
  set N : ℕ := Nat.ceil ((m : ℝ) / σ)
  have hmN : (m : ℝ) ≤ (N : ℝ) * σ := (div_le_iff₀ hσ).mp (Nat.le_ceil _)
  have ha_pow_pos : 0 < a ^ (N + 1) := pow_pos ha (N + 1)
  have h_rpow_tendsto :
      Tendsto (fun x : ℝ ↦ (((N + 1).factorial : ℝ) / a ^ (N + 1)) * x ^ σ) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun x : ℝ ↦ x ^ σ) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ σ)) :=
      (Real.continuous_rpow_const hσ.le).continuousAt.tendsto.mono_left inf_le_left
    rw [Real.zero_rpow hσ.ne'] at ht0
    simpa only [mul_zero] using ht0.const_mul (((N + 1).factorial : ℝ) / a ^ (N + 1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_rpow_tendsto)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (by positivity [hx.1])]
  set u : ℝ := a * x ^ (-σ)
  have hu_pos : 0 < u := mul_pos ha (Real.rpow_pos_of_pos hx.1 _)
  have hx_pow_le : x ^ (-m : ℤ) ≤ (u / a) ^ N := by
    have hu_div : u / a = x ^ (-σ) := by dsimp only [u]; field_simp
    rw [hu_div, zpow_neg, zpow_natCast, Real.rpow_neg hx.1.le, inv_pow]
    refine inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hx.1 σ) N) ?_
    rw [← Real.rpow_natCast (x ^ σ) N, ← Real.rpow_mul hx.1.le, ← Real.rpow_natCast x m]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [hmN])
  have hu_bound : u ^ (N + 1) * Real.exp (-u) ≤ ((N + 1).factorial : ℝ) :=
    pow_mul_exp_neg_le_factorial u hu_pos.le (N + 1)
  have hu_bound' : u ^ N * Real.exp (-u) ≤ ((N + 1).factorial : ℝ) / u := by
    rw [le_div_iff₀ hu_pos]
    calc
      u ^ N * Real.exp (-u) * u = u ^ (N + 1) * Real.exp (-u) := by rw [pow_succ]; ring
      _ ≤ ((N + 1).factorial : ℝ) := hu_bound
  have hexp_eq : Real.exp (-a * x ^ (-σ)) = Real.exp (-u) := by dsimp only [u]; ring_nf
  calc
    x ^ (-m : ℤ) * Real.exp (-a * x ^ (-σ))
      = x ^ (-m : ℤ) * Real.exp (-u) := by rw [hexp_eq]
    _ ≤ (u / a) ^ N * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hx_pow_le (Real.exp_pos (-u)).le
    _ = (u ^ N * Real.exp (-u)) / a ^ N := by rw [div_pow]; ring
    _ ≤ (((N + 1).factorial : ℝ) / u) / a ^ N :=
        div_le_div_of_nonneg_right hu_bound' (pow_pos ha N).le
    _ = (((N + 1).factorial : ℝ) / a ^ (N + 1)) * x ^ σ := by
        dsimp only [u]
        rw [Real.rpow_neg hx.1.le, pow_succ]
        have h1 : a ≠ 0 := ha.ne'
        have h2 : x ^ σ ≠ 0 := (Real.rpow_pos_of_pos hx.1 σ).ne'
        field_simp

private lemma hasDerivAt_phiIteratedAux {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (t : ℝ) :
    HasDerivAt (phiIteratedAux σ n) (phiIteratedAux σ (n + 1) t) t := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hF_smooth : ContDiffOn ℂ ∞ (complexPhiAux σ) {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    ((complexPhiAux_differentiableOn σ).contDiffOn hU_open).of_le le_top
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h0 : phiIteratedAux σ (n + 1) t = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht_neg.le h.1)
    rw [h0]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht_neg] with y hy
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hy.le h.1)
  · have hval : phiIteratedAux σ n 0 = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 0 h.1)
    have hdval : phiIteratedAux σ (n + 1) 0 = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 0 h.1)
    rw [hdval, hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : phiIteratedAux σ n y = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hy.le h.1)
      simp [slope_def_field, hval, hy0]
    · set C₀ : ℝ := (diskRadiusCoeff σ)⁻¹ ^ n * (n.factorial : ℝ)
      have hC₀ : 0 < C₀ := by
        have : 0 < diskRadiusCoeff σ := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
        positivity
      have ha : 0 < expDecayCoeff σ := by dsimp only [expDecayCoeff]; positivity
      have htend : Tendsto (fun y : ℝ ↦ C₀ * (y ^ (-(n + 1 : ℕ) : ℤ) *
          Real.exp (-expDecayCoeff σ * y ^ (-σ)))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_pow_exp_neg_zero ha hσ (n + 1)).const_mul C₀
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend)
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      have hy01 : y ∈ Set.Ioo 0 1 := ⟨hy.1, by linarith [hy.2]⟩
      have hm_eq : minDistEndpoint y = y := min_eq_left (by linarith [hy.2])
      rw [slope_def_field, hval, sub_zero, sub_zero, Real.norm_eq_abs, abs_div,
        abs_of_pos hy.1]
      calc
        |phiIteratedAux σ n y| / y
          ≤ (C₀ * (y ^ (-n : ℤ) * Real.exp (-expDecayCoeff σ * y ^ (-σ)))) / y := by
              have h := abs_phiIteratedAux_le hσ n hy01
              rw [hm_eq] at h
              exact div_le_div_of_nonneg_right h hy.1.le
        _ = C₀ * (y ^ (-(n + 1 : ℕ) : ℤ) * Real.exp (-expDecayCoeff σ * y ^ (-σ))) := by
              rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hy.1.ne', zpow_neg_one]
              ring
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · have ht01 : 0 < t ∧ t < 1 := ⟨ht_pos, ht_lt1⟩
      have htU : (t : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} := by simpa using ht01
      have hdiffAtW : DifferentiableAt ℂ
          (iteratedDerivWithin n (complexPhiAux σ) {z : ℂ | 0 < z.re ∧ z.re < 1}) (t : ℂ) :=
        (hF_smooth.differentiableOn_iteratedDerivWithin
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
          hU_open.uniqueDiffOn).differentiableAt (hU_open.mem_nhds htU)
      have heqW : iteratedDerivWithin n (complexPhiAux σ) {z : ℂ | 0 < z.re ∧ z.re < 1}
          =ᶠ[𝓝 (t : ℂ)] iteratedDeriv n (complexPhiAux σ) := by
        filter_upwards [hU_open.mem_nhds htU] with w hw
        exact iteratedDerivWithin_of_isOpen hU_open hw
      have hF_deriv : HasDerivAt (iteratedDeriv n (complexPhiAux σ))
          (iteratedDeriv (n + 1) (complexPhiAux σ) (t : ℂ)) (t : ℂ) := by
        rw [iteratedDeriv_succ]
        exact (hdiffAtW.congr_of_eventuallyEq heqW.symm).hasDerivAt
      have hreal_deriv : HasDerivAt (fun y : ℝ ↦ (iteratedDeriv n (complexPhiAux σ) (y : ℂ)).re)
          (iteratedDeriv (n + 1) (complexPhiAux σ) (t : ℂ)).re t := by
        simpa [Function.comp_def] using
          (Complex.reCLM.hasFDerivAt.comp t hF_deriv.comp_ofReal.hasFDerivAt).hasDerivAt
      rw [show phiIteratedAux σ (n + 1) t = (iteratedDeriv (n + 1) (complexPhiAux σ) (t : ℂ)).re
        from ite_eq_left_iff.mpr fun h ↦ False.elim (h ht01)]
      refine hreal_deriv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht01] with y hy
      have hy' : 0 < y ∧ y < 1 := hy
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hy')
    · have hval : phiIteratedAux σ n 1 = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 1 h.2)
      have hdval : phiIteratedAux σ (n + 1) 1 = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 1 h.2)
      rw [hdval, hasDerivAt_iff_tendsto_slope_left_right]
      refine ⟨?_, ?_⟩
      · set C₀ : ℝ := (diskRadiusCoeff σ)⁻¹ ^ n * (n.factorial : ℝ)
        have hC₀ : 0 < C₀ := by
          have : 0 < diskRadiusCoeff σ := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
          positivity
        have ha : 0 < expDecayCoeff σ := by dsimp only [expDecayCoeff]; positivity
        have htend0 : Tendsto (fun u : ℝ ↦ C₀ * (u ^ (-(n + 1 : ℕ) : ℤ) *
            Real.exp (-expDecayCoeff σ * u ^ (-σ)))) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_rpow_pow_exp_neg_zero ha hσ (n + 1)).const_mul C₀
        have hmap : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have h1 : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝 1) (𝓝 (1 - 1)) :=
              (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at h1
            exact h1.mono_left inf_le_left
          · filter_upwards [self_mem_nhdsWithin] with y hy
            exact sub_pos.mpr hy
        have htend : Tendsto (fun y : ℝ ↦ C₀ * ((1 - y) ^ (-(n + 1 : ℕ) : ℤ) *
            Real.exp (-expDecayCoeff σ * (1 - y) ^ (-σ)))) (𝓝[<] 1) (𝓝 0) :=
          htend0.comp hmap
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend)
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with y hy
        have hy01 : y ∈ Set.Ioo 0 1 := ⟨by linarith [hy.1], hy.2⟩
        have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
        have hm_eq : minDistEndpoint y = 1 - y := min_eq_right (by linarith [hy.1])
        rw [slope_def_field, hval, sub_zero, Real.norm_eq_abs, abs_div,
          abs_of_neg (sub_neg.mpr hy.2), neg_sub]
        calc
          |phiIteratedAux σ n y| / (1 - y)
            ≤ (C₀ * ((1 - y) ^ (-n : ℤ) *
                Real.exp (-expDecayCoeff σ * (1 - y) ^ (-σ)))) / (1 - y) := by
                have h := abs_phiIteratedAux_le hσ n hy01
                rw [hm_eq] at h
                exact div_le_div_of_nonneg_right h h1y_pos.le
          _ = C₀ * ((1 - y) ^ (-(n + 1 : ℕ) : ℤ) *
                Real.exp (-expDecayCoeff σ * (1 - y) ^ (-σ))) := by
                rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ h1y_pos.ne', zpow_neg_one]
                ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy0 : phiIteratedAux σ n y = 0 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hy.le h.2)
        simp [slope_def_field, hval, hy0]
    · have h0 : phiIteratedAux σ (n + 1) t = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht_gt1.le h.2)
      rw [h0]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht_gt1] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hy.le h.2)

/-! ### Section 3: The Gevrey-$(1 + 1/\sigma)$ Bump $\phi_\sigma$ and Transition $\Phi_\sigma$ -/

/-- Compactly supported Gevrey-$(1 + 1/\sigma)$ bump function on $(0, 1)$ from Section 4.2 of
Kolar–Gehring–Schöberl, defined by $\phi_\sigma(t) = \exp(-((1 - t)t)^{-\sigma})$ for
$t \in (0, 1)$ and $0$ otherwise. -/
noncomputable def phiSigma (σ t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then Real.exp (-(((1 - t) * t) ^ σ)⁻¹) else 0

theorem phiSigma_def (σ t : ℝ) :
    phiSigma σ t = if 0 < t ∧ t < 1 then Real.exp (-(((1 - t) * t) ^ σ)⁻¹) else 0 := rfl

/-- `phiSigma σ` is strictly positive on $(0, 1)$. -/
theorem phiSigma_pos {σ t : ℝ} (ht : t ∈ Set.Ioo 0 1) : 0 < phiSigma σ t := by
  have ht' : 0 < t ∧ t < 1 := ht
  rw [phiSigma_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht')]
  exact Real.exp_pos _

/-- `phiSigma σ` vanishes outside $(0, 1)$. -/
theorem phiSigma_eq_zero_of_notMem_Ioo {σ t : ℝ} (ht : t ∉ Set.Ioo 0 1) : phiSigma σ t = 0 := by
  have ht' : ¬ (0 < t ∧ t < 1) := ht
  rw [phiSigma_def, ite_eq_right_iff.mpr fun h ↦ False.elim (ht' h)]

/-- `phiSigma σ` vanishes for $t \le 0$. -/
theorem phiSigma_eq_zero_of_nonpos {σ t : ℝ} (ht : t ≤ 0) : phiSigma σ t = 0 :=
  phiSigma_eq_zero_of_notMem_Ioo fun h ↦ not_lt.mpr ht h.1

/-- `phiSigma σ` vanishes for $1 \le t$. -/
theorem phiSigma_eq_zero_of_one_le {σ t : ℝ} (ht : 1 ≤ t) : phiSigma σ t = 0 :=
  phiSigma_eq_zero_of_notMem_Ioo fun h ↦ not_lt.mpr ht h.2

/-- `phiSigma σ` vanishes outside $[0, 1]$. -/
theorem phiSigma_eq_zero_of_notMem_Icc {σ t : ℝ} (ht : t ∉ Set.Icc 0 1) : phiSigma σ t = 0 :=
  phiSigma_eq_zero_of_notMem_Ioo fun h ↦ ht ⟨h.1.le, h.2.le⟩

/-- `phiSigma σ` is everywhere nonnegative. -/
theorem phiSigma_nonneg (σ t : ℝ) : 0 ≤ phiSigma σ t := by
  by_cases ht : 0 < t ∧ t < 1
  · exact (phiSigma_pos ht).le
  · rw [phiSigma_eq_zero_of_notMem_Ioo ht]

/-- `phiSigma σ` is symmetric about $1/2$: `phiSigma σ (1 - t) = phiSigma σ t`. -/
theorem phiSigma_symm (σ t : ℝ) : phiSigma σ (1 - t) = phiSigma σ t := by
  by_cases ht : 0 < t ∧ t < 1
  · have ht' : 0 < 1 - t ∧ 1 - t < 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [phiSigma_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht'),
      phiSigma_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    ring_nf
  · have ht' : ¬ (0 < 1 - t ∧ 1 - t < 1) := fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [phiSigma_eq_zero_of_notMem_Ioo ht', phiSigma_eq_zero_of_notMem_Ioo ht]

/-- The topological support of `phiSigma σ` is contained in $[0, 1]$. -/
theorem tsupport_phiSigma_subset (σ : ℝ) : tsupport (phiSigma σ) ⊆ Set.Icc 0 1 :=
  closure_minimal
    (fun _ hx ↦ by_contra fun h ↦ hx (phiSigma_eq_zero_of_notMem_Icc h)) isClosed_Icc

/-- `phiSigma σ` has compact support. -/
theorem hasCompactSupport_phiSigma (σ : ℝ) : HasCompactSupport (phiSigma σ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    by_contra fun h ↦ hx (phiSigma_eq_zero_of_notMem_Icc h)

private lemma phiIteratedAux_zero_eq (σ : ℝ) : phiIteratedAux σ 0 = phiSigma σ := by
  funext t
  by_cases ht : 0 < t ∧ t < 1
  · dsimp only [phiIteratedAux]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht), iteratedDeriv_zero,
      complexPhiAux_ofReal ht, Complex.ofReal_re,
      phiSigma_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
  · rw [phiIteratedAux, ite_eq_right_iff.mpr fun h ↦ False.elim (ht h),
      phiSigma_def, ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]

private lemma iteratedDeriv_phiSigma_eq_aux {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    iteratedDeriv n (phiSigma σ) = phiIteratedAux σ n := by
  induction n with
  | zero => rw [iteratedDeriv_zero, phiIteratedAux_zero_eq]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (hasDerivAt_phiIteratedAux hσ n t).deriv

/-- `phiSigma σ` is smooth ($C^\infty$) for every $\sigma > 0$. -/
theorem contDiff_phiSigma {σ : ℝ} (hσ : 0 < σ) : ContDiff ℝ ∞ (phiSigma σ) := by
  rw [← phiIteratedAux_zero_eq σ]
  refine contDiff_all_iff_nat.mpr (fun m ↦ ?_) (⊤ : ℕ∞)
  suffices hgen : ∀ n : ℕ, ContDiff ℝ m (phiIteratedAux σ n) from hgen 0
  induction m with
  | zero =>
    intro n
    exact contDiff_zero.mpr <|
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phiIteratedAux hσ n t).continuousAt
  | succ m ih =>
    intro n
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun t ↦ (hasDerivAt_phiIteratedAux hσ n t).differentiableAt, by simp, ?_⟩
    have hd : deriv (phiIteratedAux σ n) = phiIteratedAux σ (n + 1) :=
      funext fun t ↦ (hasDerivAt_phiIteratedAux hσ n t).deriv
    rw [hd]
    exact ih (n + 1)

/-- `phiSigma σ` is Lebesgue integrable on $\mathbb{R}$ for every $\sigma > 0$. -/
theorem integrable_phiSigma {σ : ℝ} (hσ : 0 < σ) : Integrable (phiSigma σ) :=
  (contDiff_phiSigma hσ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_phiSigma σ)

/-- The total integral $\int_{\mathbb{R}} \phi_\sigma(\tau)\,\mathrm{d}\tau$ is strictly
positive for every $\sigma > 0$. -/
theorem integral_phiSigma_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ∫ τ, phiSigma σ τ :=
  (contDiff_phiSigma hσ).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_phiSigma σ) (phiSigma_nonneg σ)
    (phiSigma_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).ne'

/-- For every $\sigma > 0$, `phiSigma σ` belongs to Gevrey class $1 + 1/\sigma$
(Section 4.2, line 640). -/
theorem isGevreyClass_phiSigma {σ : ℝ} (hσ : 0 < σ) :
    IsGevreyClass (1 + 1 / σ) (phiSigma σ) := by
  refine ⟨contDiff_phiSigma hσ, ?_⟩
  set c : ℝ := diskRadiusCoeff σ
  set a : ℝ := expDecayCoeff σ
  set K : ℝ := 1 / σ + 1
  have hc_pos : 0 < c := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have ha_pos : 0 < a := by dsimp only [a, expDecayCoeff]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  set B : ℝ := c⁻¹ * a ^ (-(1 / σ)) * (2 * K * (4 * K) ^ (1 / σ))
  set C : ℝ := max 1 B
  have hC1 : 1 ≤ C := le_max_left 1 B
  have hBC : B ≤ C := le_max_right 1 B
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, fun n t ↦ ?_⟩
  rw [iteratedDeriv_phiSigma_eq_aux hσ n]
  by_cases ht : t ∈ Set.Ioo 0 1
  · have hm_pos : 0 < minDistEndpoint t := lt_min ht.1 (sub_pos.mpr ht.2)
    set u : ℝ := a * minDistEndpoint t ^ (-σ)
    have hu_pos : 0 < u := mul_pos ha_pos (Real.rpow_pos_of_pos hm_pos _)
    have hm_pow : minDistEndpoint t ^ (-n : ℤ) =
        a ^ (-(n : ℝ) / σ) * u ^ ((n : ℝ) / σ) := by
      have hm_eq : minDistEndpoint t = (u / a) ^ (-(1 / σ)) := by
        have h1 : u / a = minDistEndpoint t ^ (-σ) := by dsimp only [u]; field_simp
        rw [h1, ← Real.rpow_mul hm_pos.le]
        have hexp : (-σ) * (-(1 / σ)) = 1 := by field_simp
        rw [hexp, Real.rpow_one]
      calc
        minDistEndpoint t ^ (-n : ℤ)
          = minDistEndpoint t ^ (-(n : ℝ)) := by
              rw [zpow_neg, zpow_natCast, Real.rpow_neg hm_pos.le, Real.rpow_natCast]
        _ = ((u / a) ^ (-(1 / σ))) ^ (-(n : ℝ)) := by rw [← hm_eq]
        _ = (u / a) ^ ((n : ℝ) / σ) := by
              rw [← Real.rpow_mul (by positivity)]
              congr 1; ring
        _ = u ^ ((n : ℝ) / σ) / a ^ ((n : ℝ) / σ) :=
              Real.div_rpow hu_pos.le ha_pos.le _
        _ = a ^ (-(n : ℝ) / σ) * u ^ ((n : ℝ) / σ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg ha_pos.le, mul_comm]; ring_nf
    have ha_rpow : a ^ (-(n : ℝ) / σ) = (a ^ (-(1 / σ))) ^ n := by
      rw [← Real.rpow_natCast (a ^ (-(1 / σ))) n, ← Real.rpow_mul ha_pos.le]
      congr 1; ring
    have hfac_split : (n.factorial : ℝ) ^ (1 + 1 / σ) =
        (n.factorial : ℝ) * (n.factorial : ℝ) ^ (1 / σ) := by
      rw [Real.rpow_add (by exact_mod_cast Nat.factorial_pos n), Real.rpow_one]
    have hB_nonneg : 0 ≤ B := by positivity
    calc
      |phiIteratedAux σ n t|
        ≤ c⁻¹ ^ n * (n.factorial : ℝ) *
            (minDistEndpoint t ^ (-n : ℤ) * Real.exp (-a * minDistEndpoint t ^ (-σ))) :=
            abs_phiIteratedAux_le hσ n ht
      _ = c⁻¹ ^ n * (n.factorial : ℝ) * a ^ (-(n : ℝ) / σ) *
            (u ^ ((n : ℝ) / σ) * Real.exp (-u)) := by
            have hexp_u : Real.exp (-a * minDistEndpoint t ^ (-σ)) = Real.exp (-u) := by
              dsimp only [u]; ring_nf
            rw [hm_pow, hexp_u]; ring
      _ ≤ c⁻¹ ^ n * (n.factorial : ℝ) * a ^ (-(n : ℝ) / σ) *
            ((Nat.ceil ((n : ℝ) / σ)).factorial : ℝ) := by
            gcongr
            exact rpow_mul_exp_neg_le_factorial hu_pos (by positivity)
      _ ≤ c⁻¹ ^ n * (n.factorial : ℝ) * (a ^ (-(1 / σ))) ^ n *
            ((2 * K * (4 * K) ^ (1 / σ)) ^ n * (n.factorial : ℝ) ^ (1 / σ)) := by
            rw [ha_rpow]
            gcongr
            exact ceil_div_factorial_le hσ n
      _ = B ^ n * (n.factorial : ℝ) ^ (1 + 1 / σ) := by
            have hB_def : B = c⁻¹ * a ^ (-(1 / σ)) * (2 * K * (4 * K) ^ (1 / σ)) := rfl
            simp only [hB_def, hfac_split, mul_pow]
            ring
      _ ≤ C ^ n * (n.factorial : ℝ) ^ (1 + 1 / σ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB_nonneg hBC n) (by positivity)
      _ ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ (1 + 1 / σ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (Nat.le_succ n)) (by positivity)
  · have h0 : phiIteratedAux σ n t = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)
    rw [h0, abs_zero]
    positivity

/-- Normalized Gevrey-$(1 + 1/\sigma)$ smooth transition function $\Phi_\sigma$ from Section 4.2
(lines 634–638), transitioning smoothly from $0$ for $t \le 0$ to $1$ for $t \ge 1$. -/
noncomputable def PhiSigma (σ t : ℝ) : ℝ :=
  (∫ τ, phiSigma σ τ)⁻¹ * ∫ τ in Set.Iic t, phiSigma σ τ

theorem PhiSigma_def (σ t : ℝ) :
    PhiSigma σ t = (∫ τ, phiSigma σ τ)⁻¹ * ∫ τ in Set.Iic t, phiSigma σ τ := rfl

/-- The total integral of `phiSigma σ` equals its interval integral over $[0, 1]$. -/
theorem integral_phiSigma_eq_intervalIntegral {σ : ℝ} (hσ : 0 < σ) :
    (∫ τ, phiSigma σ τ) = ∫ τ in (0 : ℝ)..1, phiSigma σ τ := by
  have hint := integrable_phiSigma hσ
  have h1 : (∫ τ in Set.Iic (1 : ℝ), phiSigma σ τ) = ∫ τ, phiSigma σ τ := by
    have hcompl : (∫ τ in (Set.Iic (1 : ℝ))ᶜ, phiSigma σ τ) = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦
        phiSigma_eq_zero_of_one_le (not_le.mp hτ).le
    linarith [MeasureTheory.integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) hint]
  have h0 : (∫ τ in Set.Iic (0 : ℝ), phiSigma σ τ) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦ phiSigma_eq_zero_of_nonpos hτ
  rw [intervalIntegral.integral_of_le zero_le_one, ← h1, ← Set.Iic_union_Ioc_eq_Iic zero_le_one,
    MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn, h0, zero_add]

/-- For every $t \ge 0$ (and in particular on $[0, 1]$), `PhiSigma σ t` coincides with the
interval-integral quotient $(\int_0^1 \phi_\sigma(\tau)\,\mathrm{d}\tau)^{-1}
\int_0^t \phi_\sigma(\tau)\,\mathrm{d}\tau$ from Section 4.2 (line 636). -/
theorem PhiSigma_eq_intervalIntegral_div {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    PhiSigma σ t =
      (∫ τ in (0 : ℝ)..1, phiSigma σ τ)⁻¹ * ∫ τ in (0 : ℝ)..t, phiSigma σ τ := by
  have hint := integrable_phiSigma hσ
  have h0 : (∫ τ in Set.Iic (0 : ℝ), phiSigma σ τ) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦ phiSigma_eq_zero_of_nonpos hτ
  have hit : (∫ τ in Set.Iic t, phiSigma σ τ) = ∫ τ in (0 : ℝ)..t, phiSigma σ τ := by
    rw [intervalIntegral.integral_of_le ht, ← Set.Iic_union_Ioc_eq_Iic ht,
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn, h0, zero_add]
  rw [PhiSigma_def, integral_phiSigma_eq_intervalIntegral hσ, hit]

/-- `PhiSigma σ t = 0` for $t \le 0$. -/
theorem PhiSigma_eq_zero_of_nonpos {σ t : ℝ} (ht : t ≤ 0) : PhiSigma σ t = 0 := by
  rw [PhiSigma_def]
  have hzero : ∫ τ in Set.Iic t, phiSigma σ τ = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦
      phiSigma_eq_zero_of_nonpos (hτ.trans ht)
  rw [hzero, mul_zero]

/-- `PhiSigma σ t = 1` for $1 \le t$. -/
theorem PhiSigma_eq_one_of_one_le {σ t : ℝ} (hσ : 0 < σ) (ht : 1 ≤ t) : PhiSigma σ t = 1 := by
  rw [PhiSigma_def]
  have hcompl : ∫ τ in (Set.Iic t)ᶜ, phiSigma σ τ = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦
      phiSigma_eq_zero_of_one_le (ht.trans (not_le.mp hτ).le)
  have hadd :=
    MeasureTheory.integral_add_compl (measurableSet_Iic (a := t)) (integrable_phiSigma hσ)
  rw [show ∫ τ in Set.Iic t, phiSigma σ τ = ∫ τ, phiSigma σ τ by linarith,
    inv_mul_cancel₀ (integral_phiSigma_pos hσ).ne']

/-- `PhiSigma σ` is everywhere nonnegative for $\sigma > 0$. -/
theorem PhiSigma_nonneg {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 ≤ PhiSigma σ t :=
  mul_nonneg (inv_nonneg.mpr (integral_phiSigma_pos hσ).le)
    (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun _ _ ↦ phiSigma_nonneg σ _)

/-- `PhiSigma σ` is bounded above by $1$ for $\sigma > 0$. -/
theorem PhiSigma_le_one {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : PhiSigma σ t ≤ 1 := by
  rw [PhiSigma_def]
  have hle : ∫ τ in Set.Iic t, phiSigma σ τ ≤ ∫ τ, phiSigma σ τ :=
    MeasureTheory.setIntegral_le_integral (integrable_phiSigma hσ)
      (Eventually.of_forall (phiSigma_nonneg σ))
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (integral_phiSigma_pos hσ).le)).trans_eq
    (inv_mul_cancel₀ (integral_phiSigma_pos hσ).ne')

/-- `PhiSigma σ` is strictly increasing on $[0, 1]$ for $\sigma > 0$. -/
theorem strictMonoOn_PhiSigma {σ : ℝ} (hσ : 0 < σ) : StrictMonoOn (PhiSigma σ) (Set.Icc 0 1) := by
  intro a ha b hb hab
  rw [PhiSigma_eq_intervalIntegral_div hσ ha.1, PhiSigma_eq_intervalIntegral_div hσ hb.1]
  have hint := integrable_phiSigma hσ
  have hsplit : (∫ τ in (0 : ℝ)..b, phiSigma σ τ) =
      (∫ τ in (0 : ℝ)..a, phiSigma σ τ) + ∫ τ in a..b, phiSigma σ τ :=
    (intervalIntegral.integral_add_adjacent_intervals
      hint.intervalIntegrable hint.intervalIntegrable).symm
  have hpos_ab : 0 < ∫ τ in a..b, phiSigma σ τ :=
    intervalIntegral.integral_pos hab (contDiff_phiSigma hσ).continuous.continuousOn
      (fun _ _ ↦ phiSigma_nonneg σ _)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
        phiSigma_pos ⟨by linarith [ha.1], by linarith [hb.2]⟩⟩
  have hnorm_pos : 0 < (∫ τ in (0 : ℝ)..1, phiSigma σ τ)⁻¹ := by
    rw [← integral_phiSigma_eq_intervalIntegral hσ]; exact inv_pos.mpr (integral_phiSigma_pos hσ)
  rw [hsplit, mul_add]; linarith [mul_pos hnorm_pos hpos_ab]

/-- `PhiSigma σ t` takes values strictly in $(0, 1)$ for $t \in (0, 1)$ and $\sigma > 0$. -/
theorem PhiSigma_mem_Ioo {σ t : ℝ} (hσ : 0 < σ) (ht : t ∈ Set.Ioo 0 1) :
    PhiSigma σ t ∈ Set.Ioo 0 1 := by
  have hmono := strictMonoOn_PhiSigma hσ
  refine ⟨?_, ?_⟩
  · rw [← PhiSigma_eq_zero_of_nonpos (σ := σ) le_rfl]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  · rw [← PhiSigma_eq_one_of_one_le hσ le_rfl]
    exact hmono ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2

/-- `PhiSigma σ` belongs to Gevrey class $1 + 1/\sigma$ for every $\sigma > 0$. -/
theorem isGevreyClass_PhiSigma {σ : ℝ} (hσ : 0 < σ) :
    IsGevreyClass (1 + 1 / σ) (PhiSigma σ) :=
  ((isGevreyClass_phiSigma hσ).integral_Iic (by positivity) (hasCompactSupport_phiSigma σ)).smul _

/-- `PhiSigma σ` is smooth ($C^\infty$) for every $\sigma > 0$. -/
theorem contDiff_PhiSigma {σ : ℝ} (hσ : 0 < σ) : ContDiff ℝ ∞ (PhiSigma σ) :=
  (isGevreyClass_PhiSigma hσ).contDiff

/-! ### Section 4: Reference Trajectory $y(t) = \Phi_\sigma(t / T)$ and Non-Analyticity -/

/-- Finite-time reference trajectory $y(t) = \Phi_\sigma(t / T)$ from
Equation (34) (Section 4.2, line 650), transitioning smoothly from $0$ at
$t \le 0$ to $1$ at $t \ge T$. -/
noncomputable def referenceTrajectory (σ T t : ℝ) : ℝ :=
  PhiSigma σ (t / T)

theorem referenceTrajectory_def (σ T t : ℝ) :
    referenceTrajectory σ T t = PhiSigma σ (t / T) := rfl

/-- `referenceTrajectory σ T t = 0` for $t \le 0$ when $T > 0$. -/
theorem referenceTrajectory_eq_zero_of_nonpos {σ T t : ℝ} (hT : 0 < T) (ht : t ≤ 0) :
    referenceTrajectory σ T t = 0 :=
  PhiSigma_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hT.le)

/-- `referenceTrajectory σ T t = 1` for $T \le t$ when $\sigma > 0$ and $T > 0$. -/
theorem referenceTrajectory_eq_one_of_le {σ T t : ℝ} (hσ : 0 < σ) (hT : 0 < T) (ht : T ≤ t) :
    referenceTrajectory σ T t = 1 :=
  PhiSigma_eq_one_of_one_le hσ ((one_le_div hT).mpr ht)

/-- `referenceTrajectory σ T t ∈ (0, 1)` for $t \in (0, T)$ when $\sigma > 0$ and $T > 0$. -/
theorem referenceTrajectory_mem_Ioo {σ T t : ℝ} (hσ : 0 < σ) (hT : 0 < T) (ht : t ∈ Set.Ioo 0 T) :
    referenceTrajectory σ T t ∈ Set.Ioo 0 1 :=
  PhiSigma_mem_Ioo hσ ⟨div_pos ht.1 hT, (div_lt_one hT).mpr ht.2⟩

/-- `referenceTrajectory σ T` belongs to Gevrey class $1 + 1/\sigma$ for every $\sigma > 0$. -/
theorem isGevreyClass_referenceTrajectory {σ T : ℝ} (hσ : 0 < σ) :
    IsGevreyClass (1 + 1 / σ) (referenceTrajectory σ T) := by
  have heq : referenceTrajectory σ T = fun t ↦ PhiSigma σ (T⁻¹ * t) := by
    funext t; rw [referenceTrajectory_def, div_eq_inv_mul]
  rw [heq]
  exact (isGevreyClass_PhiSigma hσ).comp_mul_const T⁻¹

/-- `referenceTrajectory σ T` is smooth ($C^\infty$) for every $\sigma > 0$. -/
theorem contDiff_referenceTrajectory {σ T : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ ∞ (referenceTrajectory σ T) :=
  (isGevreyClass_referenceTrajectory hσ).contDiff

/-- For $\sigma > 0$ and $T > 0$, `referenceTrajectory σ T` is not real-analytic on any open
interval `(a, b)` containing `0` or `T`. -/
theorem not_analyticOn_referenceTrajectory_Ioo {σ T a b : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (_hab : a < b) (h0T : (0 : ℝ) ∈ Set.Ioo a b ∨ T ∈ Set.Ioo a b) :
    ¬ AnalyticOn ℝ (referenceTrajectory σ T) (Set.Ioo a b) := by
  intro hanal
  have hnhd : AnalyticOnNhd ℝ (referenceTrajectory σ T) (Set.Ioo a b) :=
    (isOpen_Ioo.analyticOn_iff_analyticOnNhd).mp hanal
  rcases h0T with h0 | hT_mem
  · set x₀ : ℝ := a / 2
    have hx₀_mem : x₀ ∈ Set.Ioo a b := by
      dsimp only [x₀]
      exact ⟨by linarith [h0.1], by linarith [h0.1, h0.2]⟩
    have hev : referenceTrajectory σ T =ᶠ[𝓝 x₀] fun _ : ℝ ↦ (0 : ℝ) := by
      have hx₀_neg : x₀ < (0 : ℝ) := by dsimp only [x₀]; linarith [h0.1]
      filter_upwards [gt_mem_nhds hx₀_neg] with t ht
      exact referenceTrajectory_eq_zero_of_nonpos hT ht.le
    have heqOn : Set.EqOn (referenceTrajectory σ T) (fun _ ↦ (0 : ℝ)) (Set.Ioo a b) :=
      hnhd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo hx₀_mem hev
    set x₁ : ℝ := min b T / 2
    have hmin_pos : 0 < min b T := lt_min h0.2 hT
    have hx₁_Ioo : x₁ ∈ Set.Ioo a b := by
      dsimp only [x₁]
      have hmin_le_b : min b T ≤ b := min_le_left b T
      exact ⟨by linarith [h0.1], by linarith⟩
    have hx₁_0T : x₁ ∈ Set.Ioo 0 T := by
      dsimp only [x₁]
      have hmin_le_T : min b T ≤ T := min_le_right b T
      exact ⟨by linarith, by linarith⟩
    have hval0 : referenceTrajectory σ T x₁ = 0 := heqOn hx₁_Ioo
    have hpos := (referenceTrajectory_mem_Ioo hσ hT hx₁_0T).1
    linarith
  · set x₀ : ℝ := (T + b) / 2
    have hx₀_mem : x₀ ∈ Set.Ioo a b := by
      dsimp only [x₀]
      exact ⟨by linarith [hT_mem.1, hT_mem.2], by linarith [hT_mem.2]⟩
    have hev : referenceTrajectory σ T =ᶠ[𝓝 x₀] fun _ : ℝ ↦ (1 : ℝ) := by
      have hx₀_gt : (T : ℝ) < x₀ := by dsimp only [x₀]; linarith [hT_mem.2]
      filter_upwards [lt_mem_nhds hx₀_gt] with t ht
      exact referenceTrajectory_eq_one_of_le hσ hT ht.le
    have heqOn : Set.EqOn (referenceTrajectory σ T) (fun _ ↦ (1 : ℝ)) (Set.Ioo a b) :=
      hnhd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo hx₀_mem hev
    set x₁ : ℝ := (max a 0 + T) / 2
    have hmax_lt : max a 0 < T := max_lt hT_mem.1 hT
    have hx₁_Ioo : x₁ ∈ Set.Ioo a b := by
      dsimp only [x₁]
      have ha_le : a ≤ max a 0 := le_max_left a 0
      exact ⟨by linarith, by linarith [hT_mem.2]⟩
    have hx₁_0T : x₁ ∈ Set.Ioo 0 T := by
      dsimp only [x₁]
      have h0_le : 0 ≤ max a 0 := le_max_right a 0
      exact ⟨by linarith, by linarith⟩
    have hval1 : referenceTrajectory σ T x₁ = 1 := heqOn hx₁_Ioo
    have hlt1 := (referenceTrajectory_mem_Ioo hσ hT hx₁_0T).2
    linarith

/-- For $\sigma > 0$ and $T > 0$, `referenceTrajectory σ T` is not real-analytic on
$(0, \infty)$. -/
theorem not_analyticOn_referenceTrajectory_Ioi {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ¬ AnalyticOn ℝ (referenceTrajectory σ T) (Set.Ioi 0) := by
  intro hanal
  have hsub : Set.Ioo (0 : ℝ) (T + 1) ⊆ Set.Ioi 0 := fun _ hx ↦ hx.1
  exact not_analyticOn_referenceTrajectory_Ioo hσ hT (by linarith)
    (Or.inr ⟨hT, by linarith⟩) (hanal.mono hsub)

/-! ### Section 5: Baire-Category Analyticity and Series Divergence (Section 4.2, lines 598–607) -/

private lemma contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private lemma analyticOnNhd_phiSigma_Ioo (σ : ℝ) :
    AnalyticOnNhd ℝ (phiSigma σ) (Set.Ioo 0 1) := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hF_anal : AnalyticOnNhd ℂ (complexPhiAux σ) {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (complexPhiAux_differentiableOn σ).analyticOnNhd hU_open
  intro t ht
  have htU : (t : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} := by simpa using ht
  have h_ofReal : AnalyticAt ℝ (fun x : ℝ ↦ complexPhiAux σ (x : ℂ)) t :=
    ((hF_anal (t : ℂ) htU).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
  have hre_anal : AnalyticAt ℝ (fun z : ℂ ↦ z.re) (complexPhiAux σ (t : ℂ)) :=
    Complex.reCLM.analyticAt _
  have h_re : AnalyticAt ℝ (fun x : ℝ ↦ (complexPhiAux σ (x : ℂ)).re) t :=
    hre_anal.comp_of_eq h_ofReal rfl
  refine h_re.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  have hx' : 0 < x ∧ x < 1 := hx
  rw [complexPhiAux_ofReal hx, Complex.ofReal_re, phiSigma_def,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hx')]

private lemma deriv_referenceTrajectory {σ T : ℝ} (hσ : 0 < σ) (t : ℝ) :
    deriv (referenceTrajectory σ T) t = (T * ∫ τ, phiSigma σ τ)⁻¹ * phiSigma σ (t / T) := by
  have hcont : Continuous (phiSigma σ) := (contDiff_phiSigma hσ).continuous
  have h0 : (∫ τ in Set.Iic (0 : ℝ), phiSigma σ τ) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ phiSigma_eq_zero_of_nonpos hτ
  have hint := integrable_phiSigma hσ
  have hF_eq : ∀ s : ℝ, (∫ τ in Set.Iic s, phiSigma σ τ) = ∫ τ in (0 : ℝ)..s, phiSigma σ τ := by
    intro s
    by_cases hs : 0 ≤ s
    · rw [intervalIntegral.integral_of_le hs, ← Set.Iic_union_Ioc_eq_Iic hs,
        MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn, h0, zero_add]
    · push Not at hs
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs.le,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic s)
          fun τ hτ ↦ phiSigma_eq_zero_of_nonpos (hτ.trans hs.le),
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioc s 0)
          fun τ hτ ↦ phiSigma_eq_zero_of_nonpos hτ.2, neg_zero]
  have hhasDeriv_Phi :
      ∀ s : ℝ, HasDerivAt (PhiSigma σ) ((∫ τ, phiSigma σ τ)⁻¹ * phiSigma σ s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ ∫ τ in Set.Iic x, phiSigma σ τ) (phiSigma σ s) s := by
      rw [show (fun x : ℝ ↦ ∫ τ in Set.Iic x, phiSigma σ τ) =
        (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, phiSigma σ τ) from funext hF_eq]
      exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
    exact h1.const_mul (∫ τ, phiSigma σ τ)⁻¹
  have hhasDeriv_div : HasDerivAt (fun x : ℝ ↦ x / T) T⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const T⁻¹
  have hcomp : HasDerivAt (PhiSigma σ ∘ fun x : ℝ ↦ x / T)
      (((∫ τ, phiSigma σ τ)⁻¹ * phiSigma σ (t / T)) * T⁻¹) t :=
    (hhasDeriv_Phi (t / T)).comp t hhasDeriv_div
  have href_eq : referenceTrajectory σ T = PhiSigma σ ∘ fun x : ℝ ↦ x / T :=
    funext fun x ↦ referenceTrajectory_def σ T x
  rw [href_eq, hcomp.deriv, mul_inv]
  ring

private lemma exists_subinterval_entire_extension_of_even_deriv_bound
    {f : ℝ → ℝ} {I : Set ℝ} {r : ℝ}
    (hf : ContDiff ℝ ∞ f) (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hr : 0 < r)
    (hbound : ∀ t ∈ I, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |iteratedDeriv (2 * k) f t| ≤ C * r ^ (2 * k)) :
    ∃ (a b : ℝ) (g : ℝ → ℝ), a < b ∧ Set.Ioo a b ⊆ I ∧
      AnalyticOnNhd ℝ g Set.univ ∧ Set.EqOn g f (Set.Ioo a b) := by
  have : BaireSpace I := hI_open.baireSpace
  have : Nonempty I := hI_ne.to_subtype
  let F : ℕ → Set I := fun N ↦
    {x : I | ∀ k : ℕ, |iteratedDeriv (2 * k) f x.1| ≤ ((N : ℝ) + 1) * r ^ (2 * k)}
  have hF_closed : ∀ N : ℕ, IsClosed (F N) := by
    intro N
    have heq : F N = ⋂ k : ℕ,
        {x : I | |iteratedDeriv (2 * k) f x.1| ≤ ((N : ℝ) + 1) * r ^ (2 * k)} := by
      ext x; simp [F]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
    exact ((contDiff_iteratedDeriv_infty hf (2 * k)).continuous.comp continuous_subtype_val).abs
  have hF_union : (⋃ N : ℕ, F N) = Set.univ := by
    ext ⟨t, ht⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨C, _, hC⟩ := hbound t ht
    refine ⟨Nat.floor C, fun k ↦ (hC k).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one C).le (by positivity)
  obtain ⟨N, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_union
  have hU_open : IsOpen (Subtype.val '' interior (F N)) :=
    hI_open.isOpenMap_subtype_val _ isOpen_interior
  have hx₀_mem : x₀.1 ∈ Subtype.val '' interior (F N) := ⟨x₀, hx₀, rfl⟩
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open x₀.1 hx₀_mem
  set a : ℝ := x₀.1 - δ
  set b : ℝ := x₀.1 + δ
  have hab : a < b := by dsimp only [a, b]; linarith
  have hIoo_sub_U : Set.Ioo a b ⊆ Subtype.val '' interior (F N) := by
    intro t ht
    apply hball_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo_sub_I : Set.Ioo a b ⊆ I := fun t ht ↦ by
    obtain ⟨y, _, rfl⟩ := hIoo_sub_U ht
    exact y.2
  set M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have heven_bound : ∀ t ∈ Set.Ioo a b, ∀ k : ℕ,
      |iteratedDeriv (2 * k) f t| ≤ M * r ^ (2 * k) := by
    intro t ht k
    obtain ⟨y, hy_int, rfl⟩ := hIoo_sub_U ht
    exact interior_subset hy_int k
  have hodd_bound : ∀ t ∈ Set.Ioo a b, ∀ k : ℕ,
      |iteratedDeriv (2 * k + 1) f t| ≤
        (M / r * (2 / min ((b - t) / 2) (1 / r) + min ((b - t) / 2) (1 / r) * r ^ 2 / 2)) *
          r ^ (2 * k + 1) := by
    intro t ht k
    set h : ℝ := min ((b - t) / 2) (1 / r)
    have hh_pos : 0 < h := lt_min (half_pos (sub_pos.mpr ht.2)) (one_div_pos.mpr hr)
    have hh_bt : h ≤ (b - t) / 2 := min_le_left _ _
    have hh_r : h ≤ 1 / r := min_le_right _ _
    have hth_mem : t + h ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hne : t ≠ t + h := by linarith
    obtain ⟨ξ, hξ_mem, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := iteratedDeriv (2 * k) f) (n := 1) hne
      ((contDiff_iteratedDeriv_infty hf (2 * k)).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one] at hlag
    have huDiff : UniqueDiffOn ℝ (Set.uIcc t (t + h)) := uniqueDiffOn_uIcc hne
    have ht_in : t ∈ Set.uIcc t (t + h) := Set.left_mem_uIcc
    have hd0 : iteratedDerivWithin 0 (iteratedDeriv (2 * k) f) (Set.uIcc t (t + h)) t =
        iteratedDeriv (2 * k) f t := by
      simp [iteratedDerivWithin_zero]
    have hd1 : iteratedDerivWithin 1 (iteratedDeriv (2 * k) f) (Set.uIcc t (t + h)) t =
        iteratedDeriv (2 * k + 1) f t := by
      rw [iteratedDerivWithin_eq_iteratedDeriv huDiff
        ((contDiff_iteratedDeriv_infty hf (2 * k)).contDiffAt.of_le (by simp)) ht_in,
        iteratedDeriv_succ, iteratedDeriv_zero, ← iteratedDeriv_succ]
    rw [hd0, hd1] at hlag
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      Nat.factorial_one, pow_one, add_sub_cancel_left, smul_eq_mul] at hlag
    have hξ_Ioo : ξ ∈ Set.Ioo a b := by
      rw [Set.uIoo_of_le (by linarith)] at hξ_mem
      exact ⟨by linarith [ht.1, hξ_mem.1], by linarith [hth_mem.2, hξ_mem.2]⟩
    have hd2 : iteratedDeriv 2 (iteratedDeriv (2 * k) f) ξ = iteratedDeriv (2 * k + 2) f ξ := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
        ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    rw [hd2] at hlag
    have hsolve : iteratedDeriv (2 * k + 1) f t =
        (iteratedDeriv (2 * k) f (t + h) - iteratedDeriv (2 * k) f t) / h -
          (h / 2) * iteratedDeriv (2 * k + 2) f ξ := by
      have hh_ne : h ≠ 0 := hh_pos.ne'
      have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [hfac2] at hlag
      norm_num at hlag
      field_simp at hlag ⊢
      linarith
    have hb_th : |iteratedDeriv (2 * k) f (t + h)| ≤ M * r ^ (2 * k) :=
      heven_bound (t + h) hth_mem k
    have hb_t : |iteratedDeriv (2 * k) f t| ≤ M * r ^ (2 * k) := heven_bound t ht k
    have hb_xi : |iteratedDeriv (2 * k + 2) f ξ| ≤ M * r ^ (2 * k + 2) := by
      simpa only [show 2 * (k + 1) = 2 * k + 2 by ring] using heven_bound ξ hξ_Ioo (k + 1)
    rw [hsolve]
    calc
      |(iteratedDeriv (2 * k) f (t + h) - iteratedDeriv (2 * k) f t) / h -
          (h / 2) * iteratedDeriv (2 * k + 2) f ξ|
        ≤ |(iteratedDeriv (2 * k) f (t + h) - iteratedDeriv (2 * k) f t) / h| +
            |(h / 2) * iteratedDeriv (2 * k + 2) f ξ| := abs_sub _ _
      _ ≤ (|iteratedDeriv (2 * k) f (t + h)| + |iteratedDeriv (2 * k) f t|) / h +
            (h / 2) * |iteratedDeriv (2 * k + 2) f ξ| := by
            rw [abs_div, abs_of_pos hh_pos, abs_mul, abs_of_pos (half_pos hh_pos)]
            gcongr
            exact abs_sub _ _
      _ ≤ (M * r ^ (2 * k) + M * r ^ (2 * k)) / h + (h / 2) * (M * r ^ (2 * k + 2)) := by
            gcongr
      _ = (M / r * (2 / h + h * r ^ 2 / 2)) * r ^ (2 * k + 1) := by
            have hr_ne : r ≠ 0 := hr.ne'
            have hr_pow : r ^ (2 * k + 2) = r ^ (2 * k + 1) * r := by rw [← pow_succ]
            rw [hr_pow]
            field_simp
            ring
  have hall_bound : ∀ t ∈ Set.Ioo a b, ∃ C_t : ℝ, 0 < C_t ∧
      ∀ n : ℕ, |iteratedDeriv n f t| ≤ C_t * r ^ n := by
    intro t ht
    set h : ℝ := min ((b - t) / 2) (1 / r)
    have hh_pos : 0 < h := lt_min (half_pos (sub_pos.mpr ht.2)) (one_div_pos.mpr hr)
    set C_odd : ℝ := M / r * (2 / h + h * r ^ 2 / 2)
    have hC_odd_pos : 0 < C_odd := by dsimp only [C_odd]; positivity
    refine ⟨max M C_odd, lt_of_lt_of_le hM_pos (le_max_left _ _), fun n ↦ ?_⟩
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      exact (heven_bound t ht k).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hodd_bound t ht k).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hx₀_Ioo : x₀.1 ∈ Set.Ioo a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  obtain ⟨C₀, hC₀_pos, hC₀_bound⟩ := hall_bound x₀.1 hx₀_Ioo
  set p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * iteratedDeriv n f x₀.1
  have hp_radius : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun R ↦ ?_
    refine p.le_radius_of_bound (C₀ * Real.exp (r * (R : ℝ))) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul,
      abs_inv, Nat.abs_cast]
    calc
      (n.factorial : ℝ)⁻¹ * |iteratedDeriv n f x₀.1| * (R : ℝ) ^ n
        ≤ (n.factorial : ℝ)⁻¹ * (C₀ * r ^ n) * (R : ℝ) ^ n := by gcongr; exact hC₀_bound n
      _ = C₀ * ((r * (R : ℝ)) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ C₀ * Real.exp (r * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.pow_div_factorial_le_exp (r * (R : ℝ)) (by positivity) n) hC₀_pos.le
  let g : ℝ → ℝ := fun x ↦ p.sum (x - x₀.1)
  have hg0 : HasFPowerSeriesOnBall g p x₀.1 ⊤ := {
    r_le := hp_radius.ge
    r_pos := ENNReal.coe_lt_top
    hasSum := fun {y} _ ↦ by
      dsimp only [g]
      rw [add_sub_cancel_left]
      exact p.hasSum (hp_radius ▸ ENNReal.coe_lt_top)
  }
  have hg_series : ∀ x : ℝ, HasFPowerSeriesOnBall g (p.changeOrigin (x - x₀.1)) x ⊤ := by
    intro x
    have hx_lt : (‖x - x₀.1‖₊ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    have hco := hg0.changeOrigin hx_lt
    rw [add_sub_cancel, ENNReal.top_sub_coe] at hco
    exact hco
  have hg_anal : AnalyticOnNhd ℝ g Set.univ := fun x _ ↦
    ⟨p.changeOrigin (x - x₀.1), ⊤, hg_series x⟩
  have heq_Ioo : Set.EqOn g f (Set.Ioo a b) := by
    intro x hx
    rcases eq_or_ne x x₀.1 with rfl | hne
    · dsimp only [g, FormalMultilinearSeries.sum]
      rw [sub_self]
      have hterm0 : ∀ n : ℕ, p n (fun _ ↦ (0 : ℝ)) = if n = 0 then f x₀.1 else 0 := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [p]
        · simp [p, hn, zero_pow hn]
      have hs0 : HasSum (fun n : ℕ ↦ p n (fun _ ↦ (0 : ℝ))) (f x₀.1) := by
        rw [funext hterm0]
        exact hasSum_ite_eq 0 (f x₀.1)
      exact hs0.tsum_eq
    · have huIcc_sub : Set.uIcc x₀.1 x ⊆ Set.Ioo a b := by
        intro z hz
        rw [Set.mem_uIcc] at hz
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hx₀_Ioo.1 h1, lt_of_le_of_lt h2 hx.2⟩
        · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hx₀_Ioo.2⟩
      set h_min : ℝ := min ((b - max x₀.1 x) / 2) (1 / r)
      have hh_min_pos : 0 < h_min :=
        lt_min (half_pos (sub_pos.mpr (max_lt hx₀_Ioo.2 hx.2))) (one_div_pos.mpr hr)
      set C_u : ℝ := max M (M / r * (2 / h_min + (1 / r) * r ^ 2 / 2))
      have hC_u_pos : 0 < C_u := lt_of_lt_of_le hM_pos (le_max_left _ _)
      have hC_u_bound : ∀ ξ ∈ Set.uIcc x₀.1 x, ∀ n : ℕ,
          |iteratedDeriv n f ξ| ≤ C_u * r ^ n := by
        intro ξ hξ n
        have hξ_Ioo : ξ ∈ Set.Ioo a b := huIcc_sub hξ
        have hξ_le : ξ ≤ max x₀.1 x := (Set.mem_uIcc.mp hξ).elim
          (fun h ↦ h.2.trans (le_max_right _ _)) (fun h ↦ h.2.trans (le_max_left _ _))
        set hξ_step : ℝ := min ((b - ξ) / 2) (1 / r)
        have hhξ_pos : 0 < hξ_step :=
          lt_min (half_pos (sub_pos.mpr hξ_Ioo.2)) (one_div_pos.mpr hr)
        have hh_min_le : h_min ≤ hξ_step := min_le_min (by linarith) le_rfl
        have hhξ_le_r : hξ_step ≤ 1 / r := min_le_right _ _
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [← two_mul]
          exact (heven_bound ξ hξ_Ioo k).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · refine (hodd_bound ξ hξ_Ioo k).trans
            (mul_le_mul_of_nonneg_right (le_trans (?_ :
              M / r * (2 / min ((b - ξ) / 2) (1 / r) + min ((b - ξ) / 2) (1 / r) * r ^ 2 / 2) ≤
                M / r * (2 / h_min + (1 / r) * r ^ 2 / 2)) (le_max_right _ _)) (by positivity))
          have hdiv_le : 2 / min ((b - ξ) / 2) (1 / r) ≤ 2 / h_min :=
            div_le_div_of_nonneg_left (by norm_num) hh_min_pos hh_min_le
          have hmul_le : min ((b - ξ) / 2) (1 / r) * r ^ 2 / 2 ≤ (1 / r) * r ^ 2 / 2 := by gcongr
          gcongr
      have hterm_eq : ∀ n : ℕ, p n (fun _ ↦ x - x₀.1) =
          (n.factorial : ℝ)⁻¹ * (x - x₀.1) ^ n * iteratedDeriv n f x₀.1 := by
        intro n; dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring
      have hs_tendsto : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), p k (fun _ ↦ x - x₀.1))
          atTop (𝓝 (f x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hrem_tendsto : Tendsto (fun n : ℕ ↦ C_u * ((r * |x - x₀.1|) ^ (n + 1) /
            ((n + 1).factorial : ℝ))) atTop (𝓝 0) := by
          have hs := (Real.summable_pow_div_factorial (r * |x - x₀.1|)).tendsto_atTop_zero
          simpa only [Function.comp_def, mul_zero] using
            (hs.comp (tendsto_add_atTop_nat 1)).const_mul C_u
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrem_tendsto
        obtain ⟨ξ, hξ_mem, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
          (f := f) (n := n) hne.symm (hf.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        rw [taylor_within_apply] at hlag
        have huDiff : UniqueDiffOn ℝ (Set.uIcc x₀.1 x) := uniqueDiffOn_uIcc hne.symm
        have hx₀_in : x₀.1 ∈ Set.uIcc x₀.1 x := Set.left_mem_uIcc
        have hsum_eq : ∑ k ∈ Finset.range (n + 1), p k (fun _ ↦ x - x₀.1) =
            ∑ k ∈ Finset.range (n + 1),
              ((k.factorial : ℝ)⁻¹ * (x - x₀.1) ^ k) •
                iteratedDerivWithin k f (Set.uIcc x₀.1 x) x₀.1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hterm_eq, iteratedDerivWithin_eq_iteratedDeriv huDiff
            (hf.contDiffAt.of_le (by simp)) hx₀_in, smul_eq_mul]
        rw [hsum_eq, norm_sub_rev, Real.norm_eq_abs, hlag]
        have hξ_bound := hC_u_bound ξ (Set.Ioo_subset_Icc_self hξ_mem) (n + 1)
        rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
        calc
          |iteratedDeriv (n + 1) f ξ| * |x - x₀.1| ^ (n + 1) / ((n + 1).factorial : ℝ)
            ≤ (C_u * r ^ (n + 1)) * |x - x₀.1| ^ (n + 1) / ((n + 1).factorial : ℝ) := by gcongr
          _ = C_u * ((r * |x - x₀.1|) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by rw [mul_pow]; ring
      have hg_tendsto : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), p k (fun _ ↦ x - x₀.1))
          atTop (𝓝 (g x)) :=
        (p.hasSum (hp_radius ▸ ENNReal.coe_lt_top)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique hg_tendsto hs_tendsto
  exact ⟨a, b, g, hab, hIoo_sub_I, hg_anal, heq_Ioo⟩

/-- **Baire-category real-analyticity criterion (Section 4.2, lines 598–607)**: if $f \in C^\infty$
satisfies pointwise even-derivative bounds $|f^{(2k)}(t)| \le C_t r^{2k}$ on a nonempty open set
$I \subseteq \mathbb{R}$, then there exists a nonempty open subinterval $(a, b) \subseteq I$ on
which $f$ is real-analytic. -/
theorem exists_subinterval_analyticOn_of_even_deriv_bound {f : ℝ → ℝ} {I : Set ℝ} {r : ℝ}
    (hf : ContDiff ℝ ∞ f) (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hr : 0 < r)
    (hbound : ∀ t ∈ I, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |iteratedDeriv (2 * k) f t| ≤ C * r ^ (2 * k)) :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ I ∧ AnalyticOn ℝ f (Set.Ioo a b) := by
  obtain ⟨a, b, g, hab, hsub, hg_anal, heq⟩ :=
    exists_subinterval_entire_extension_of_even_deriv_bound hf hI_ne hI_open hr hbound
  exact ⟨a, b, hab, hsub, ((hg_anal.mono (Set.subset_univ _)).analyticOn).congr heq.symm⟩

private lemma even_deriv_bound_of_summable_lower_bound {μ : ℕ → ℝ} {y : ℝ → ℝ} {I : Set ℝ}
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hμ : ∀ k : ℕ, c * r ^ k ≤ μ k)
    (hsum : ∀ t ∈ I, Summable (fun k : ℕ ↦ μ k * iteratedDeriv (2 * k) y t)) :
    ∀ t ∈ I, ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, |iteratedDeriv (2 * k) y t| ≤ C * (Real.sqrt r⁻¹) ^ (2 * k) := by
  intro t ht
  obtain ⟨B, hB⟩ := (hsum t ht).norm.tendsto_atTop_zero.bddAbove_range
  let B' : ℝ := max B 1
  refine ⟨B' / c, div_pos (lt_of_lt_of_le zero_lt_one (le_max_right B 1)) hc, fun k ↦ ?_⟩
  have hnorm_le : |μ k * iteratedDeriv (2 * k) y t| ≤ B' := by
    simpa only [Real.norm_eq_abs] using (hB ⟨k, rfl⟩).trans (le_max_left B 1)
  have hcrk_pos : 0 < c * r ^ k := by positivity
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le hcrk_pos (hμ k))] at hnorm_le
  have hdiv_le : |iteratedDeriv (2 * k) y t| ≤ B' / (c * r ^ k) :=
    (le_div_iff₀' hcrk_pos).mpr ((mul_le_mul_of_nonneg_right (hμ k) (abs_nonneg _)).trans hnorm_le)
  have hpow_eq : (Real.sqrt r⁻¹) ^ (2 * k) = (r ^ k)⁻¹ := by
    rw [pow_mul, Real.sq_sqrt (inv_nonneg.mpr hr.le), inv_pow]
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← div_eq_mul_inv] at hdiv_le
  rwa [hpow_eq]

/-- **Divergence of exponentially lower-bounded even-derivative series (Section 4.2, lines
598–607)**: if $\mu_k \ge c r^k$ ($c > 0, r > 0$) and $y \in C^\infty$ fails to be real-analytic
on every nonempty open subinterval of a nonempty open set $I \subseteq \mathbb{R}$, then the
formal series $\sum_{k=0}^\infty \mu_k y^{(2k)}(t)$ cannot converge at every $t \in I$. -/
theorem not_summable_even_deriv_series_of_lower_bound {μ : ℕ → ℝ} {y : ℝ → ℝ} {I : Set ℝ}
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hμ : ∀ k : ℕ, c * r ^ k ≤ μ k)
    (hy : ContDiff ℝ ∞ y) (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hnot_anal : ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ I → ¬ AnalyticOn ℝ y (Set.Ioo a b)) :
    ¬ ∀ t ∈ I, Summable (fun k : ℕ ↦ μ k * iteratedDeriv (2 * k) y t) := by
  intro hsum
  obtain ⟨a, b, hab, hsub, hanal⟩ := exists_subinterval_analyticOn_of_even_deriv_bound hy hI_ne
    hI_open (Real.sqrt_pos.mpr (inv_pos.mpr hr))
    (even_deriv_bound_of_summable_lower_bound hc hr hμ hsum)
  exact hnot_anal a b hab hsub hanal

/-- Specialization to the reference trajectory $y(t) = \Phi_\sigma(t / T)$ on $(0, \infty)$:
for any $\sigma > 0$, $T > 0$, and coefficients $\mu_k \ge c r^k$ ($c > 0, r > 0$), the series
$\sum_{k=0}^\infty \mu_k y^{(2k)}(t)$ cannot converge for all $t \in (0, \infty)$. -/
theorem not_summable_referenceTrajectory {μ : ℕ → ℝ} {σ T c r : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hc : 0 < c) (hr : 0 < r) (hμ : ∀ k : ℕ, c * r ^ k ≤ μ k) :
    ¬ ∀ t ∈ Set.Ioi (0 : ℝ),
      Summable (fun k : ℕ ↦ μ k * iteratedDeriv (2 * k) (referenceTrajectory σ T) t) := by
  intro hsum
  set y : ℝ → ℝ := referenceTrajectory σ T
  have hy : ContDiff ℝ ∞ y := contDiff_referenceTrajectory hσ
  have hsum_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) T, Summable (fun k : ℕ ↦ μ k * iteratedDeriv (2 * k) y t) :=
    fun t ht ↦ hsum t ht.1
  have hI'_ne : (Set.Ioo (0 : ℝ) T).Nonempty := ⟨T / 2, half_pos hT, half_lt_self hT⟩
  obtain ⟨a, b, g, hab, hsub, hg_anal, heq_ab⟩ :=
    exists_subinterval_entire_extension_of_even_deriv_bound hy hI'_ne
      isOpen_Ioo (Real.sqrt_pos.mpr (inv_pos.mpr hr))
      (even_deriv_bound_of_summable_lower_bound hc hr hμ hsum_Ioo)
  have hderiv_ab : Set.EqOn (deriv g) (deriv y) (Set.Ioo a b) := fun t ht ↦
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq_ab).deriv_eq
  have hderiv_y_anal : AnalyticOnNhd ℝ (deriv y) (Set.Ioo 0 T) := by
    intro t ht
    have ht01 : t / T ∈ Set.Ioo 0 1 := ⟨div_pos ht.1 hT, (div_lt_one hT).mpr ht.2⟩
    have hdiv_anal : AnalyticAt ℝ (fun x : ℝ ↦ T⁻¹ * x) t :=
      AnalyticAt.mul analyticAt_const analyticAt_id
    have hdiv_anal' : AnalyticAt ℝ (fun x : ℝ ↦ x / T) t :=
      hdiv_anal.congr (Eventually.of_forall fun x ↦ by ring)
    have hphi_anal : AnalyticAt ℝ (phiSigma σ) (t / T) :=
      analyticOnNhd_phiSigma_Ioo σ (t / T) ht01
    have hcomp : AnalyticAt ℝ (fun x : ℝ ↦ (T * ∫ τ, phiSigma σ τ)⁻¹ * phiSigma σ (x / T)) t :=
      analyticAt_const.mul (hphi_anal.comp_of_eq hdiv_anal' rfl)
    exact hcomp.congr (Eventually.of_forall fun x ↦ (deriv_referenceTrajectory hσ x).symm)
  set x₁ : ℝ := (a + b) / 2
  have hx₁_ab : x₁ ∈ Set.Ioo a b := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
  have hderiv_0T : Set.EqOn (deriv g) (deriv y) (Set.Ioo 0 T) :=
    (hg_anal.deriv.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      hderiv_y_anal isPreconnected_Ioo (hsub hx₁_ab)
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx₁_ab) hderiv_ab)
  have hderiv_y_zero : ∀ n : ℕ, iteratedDeriv n (deriv y) 0 = 0 := by
    intro n
    have hfn : deriv y = fun t : ℝ ↦ (T * ∫ τ, phiSigma σ τ)⁻¹ * phiSigma σ (T⁻¹ * t) :=
      funext fun t ↦ by rw [deriv_referenceTrajectory hσ t, div_eq_inv_mul]
    rw [hfn, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul ((contDiff_phiSigma hσ).of_le (WithTop.coe_le_coe.mpr le_top))]
    dsimp only
    rw [mul_zero, iteratedDeriv_phiSigma_eq_aux hσ n, phiIteratedAux,
      ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 0 h.1), mul_zero, mul_zero]
  have hderiv_g_zero : ∀ n : ℕ, iteratedDeriv n (deriv g) 0 = 0 := by
    intro n
    have h_it_eq : Set.EqOn (iteratedDeriv n (deriv g)) (iteratedDeriv n (deriv y)) (Set.Ioo 0 T) :=
      fun t ht ↦ hderiv_0T.iteratedDeriv_of_isOpen isOpen_Ioo n ht
    have hcont_g : Continuous (iteratedDeriv n (deriv g)) := by
      rw [← iteratedDeriv_succ']
      exact (contDiff_iteratedDeriv_infty hg_anal.contDiff (n + 1)).continuous
    have hcont_y : Continuous (iteratedDeriv n (deriv y)) := by
      rw [← iteratedDeriv_succ']
      exact (contDiff_iteratedDeriv_infty hy (n + 1)).continuous
    have hcl := h_it_eq.closure hcont_g hcont_y
    rw [closure_Ioo hT.ne] at hcl
    rw [hcl ⟨le_rfl, hT.le⟩, hderiv_y_zero n]
  obtain ⟨q, R, hq⟩ := hg_anal.deriv 0 (Set.mem_univ 0)
  have hq_zero : q = 0 := by
    ext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (q n)]
    have hfac := hq.factorial_smul (1 : ℝ) n
    rw [← iteratedDeriv_eq_iteratedFDeriv, hderiv_g_zero n, nsmul_eq_mul, mul_eq_zero] at hfac
    simp [hfac.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hdg_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hq.r_pos] with t ht
    have hs := hq.hasSum (by simpa using ht : t - 0 ∈ Metric.eball (0 : ℝ) R)
    rw [zero_add] at hs
    have hs0 : HasSum (fun n : ℕ ↦ q n (fun _ ↦ t - 0)) 0 := by simp [hq_zero]
    simpa using hs.unique hs0
  have hdg_all_zero : Set.EqOn (deriv g) 0 Set.univ :=
    hg_anal.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hdg_ev
  have hT2_mem : T / 2 ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hdg_T2 : deriv g (T / 2) = 0 := hdg_all_zero (Set.mem_univ _)
  rw [hderiv_0T hT2_mem, deriv_referenceTrajectory hσ (T / 2)] at hdg_T2
  have hdiv_half : (T / 2) / T = 1 / 2 := by field_simp
  rw [hdiv_half] at hdg_T2
  have hpos_rhs : 0 < (T * ∫ τ, phiSigma σ τ)⁻¹ * phiSigma σ (1 / 2) :=
    mul_pos (inv_pos.mpr (mul_pos hT (integral_phiSigma_pos hσ)))
      (phiSigma_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1))
  linarith

end Papers.arxiv_1810_13276
