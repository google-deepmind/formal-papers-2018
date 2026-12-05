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

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_1803_11039.StationaryKernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# Large-Time Asymptotics, Hölder Continuity, and Convexity/Concavity of the Stationary fOU Kernel

This module establishes the large-time $O(t^{2H - 2})$ algebraic decay, $L^2((0, \infty))$
integrability, eventual strict negativity of $r''(t)$, global $2H$-Hölder continuity, and short-time
convexity / long-time concavity regimes (Lemma 3.1) for the stationary fractional
Ornstein–Uhlenbeck covariance kernel `fouStationaryCov` from Section 3.1.1 of Zhongmin Qian and
Xingcheng Xu, *"Lévy Area Analysis and Parameter Estimation for fOU Processes via Non-Geometric
Rough Path Theory"* (`arXiv:1803.11039v3`), proved under standard Lean axioms.

## Main declarations

* `abs_fouStationaryCov_le_mul_rpow`, `tendsto_fouStationaryCov_atTop`,
  `integrableOn_sq_fouStationaryCov_Ici`, `bdd_fouStationaryCov`.
* `bdd_deriv2_fouStationaryCov_Icc`, `bdd_deriv2_fouStationaryCov_Ici`,
  `eventually_deriv2_fouStationaryCov_lt_zero`.
* `holder_fouStationaryCov_real`, `holder_fouStationaryCov`,
  `exists_convex_concave_fouStationaryCov` (Lemma 3.1).

-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology

/-! ### 1. Large-Time $O(t^{2H - 2})$ Decay, $L^2$ Integrability, and Tail Sign of $r''$ -/

private lemma exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
  have h1 : x ^ k ≤ Real.exp x * (k.factorial : ℝ) := (div_le_iff₀ (by positivity)).mp <|
    (Finset.single_le_sum (f := fun i : ℕ ↦ x ^ i / (i.factorial : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Real.sum_le_exp_of_nonneg hx.le (k + 1))
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity), one_mul]
  linarith

private lemma integrableOn_exp_add_rpow_Ioi {lam t q : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (hq : q ≤ 0) : IntegrableOn (fun v : ℝ ↦ Real.exp (-lam * v) * (t + v) ^ q) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul (t ^ q)).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), mul_comm (t ^ q)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht (by linarith) hq)
    (Real.exp_pos _).le

private lemma intervalIntegrable_exp_sub_half {lam t q : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun v ↦ Real.exp (-lam * v) * (t - v) ^ q) volume 0 (t / 2) :=
  ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le (by linarith)]
    exact (by fun_prop : ContinuousOn (fun v : ℝ ↦ Real.exp (-lam * v)) (Icc 0 (t / 2))).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hv ↦
        Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hv.2])))

private lemma ibp_Ioi_exp_add_rpow {lam t p : ℝ} (hlam : 0 < lam) (ht : 0 < t) (hp : p ≤ 0) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ p =
      t ^ p / lam + (p / lam) * ∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (p - 1) := by
  let F : ℝ → ℝ := fun v ↦ -(1 / lam) * Real.exp (-lam * v) * (t + v) ^ p
  have hd : ∀ v ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-lam * v) * (t + v) ^ p -
      (p / lam) * (Real.exp (-lam * v) * (t + v) ^ (p - 1))) v := fun v (hv : 0 ≤ v) ↦
    (((((hasDerivAt_id v).const_mul (-lam)).exp).const_mul (-(1 / lam))).mul
      (((hasDerivAt_id v).const_add t).rpow_const
        (Or.inl (by dsimp only [id_eq]; linarith)))).congr_deriv
      (by dsimp only [id_eq]; field_simp [hlam.ne']; ring)
  have h1 := integrableOn_exp_add_rpow_Ioi hlam ht hp
  have h2 := integrableOn_exp_add_rpow_Ioi hlam ht (by linarith : p - 1 ≤ 0)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hd (h1.sub (h2.const_mul (p / lam)))
    (squeeze_zero_norm' (a := fun v ↦ (1 / lam) * t ^ p * Real.exp (-lam * v)) (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
        dsimp [F]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hlam),
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
          mul_comm ((1 / lam) * Real.exp _), ← mul_assoc, mul_comm ((t + v) ^ p)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ht (by linarith) hp) (one_div_pos.mpr hlam).le)
          (Real.exp_pos _).le)
      (by simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).const_mul ((1 / lam) * t ^ p))))
  rw [integral_sub h1 (h2.const_mul (p / lam)), integral_const_mul] at hint
  have hF0 : F 0 = -(t ^ p / lam) := by simp [F, div_eq_mul_inv, mul_comm]
  linarith

private lemma ibp_half_exp_sub_rpow {lam t p : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    ∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t - v) ^ p =
      t ^ p / lam - (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ p -
        (p / lam) * ∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t - v) ^ (p - 1) := by
  let G : ℝ → ℝ := fun v ↦ -(1 / lam) * Real.exp (-lam * v) * (t - v) ^ p
  have hd : ∀ v ∈ uIcc (0 : ℝ) (t / 2), HasDerivAt G (Real.exp (-lam * v) * (t - v) ^ p +
      (p / lam) * (Real.exp (-lam * v) * (t - v) ^ (p - 1))) v := fun v hv ↦ by
    rw [uIcc_of_le (by linarith)] at hv
    exact (((((hasDerivAt_id v).const_mul (-lam)).exp).const_mul (-(1 / lam))).mul
      (((hasDerivAt_id v).const_sub t).rpow_const
        (Or.inl (by dsimp only [id_eq]; linarith [hv.2])))).congr_deriv
      (by dsimp only [id_eq]; field_simp [hlam.ne'])
  have h1 : IntervalIntegrable (fun v ↦ Real.exp (-lam * v) * (t - v) ^ p) volume 0 (t / 2) :=
    intervalIntegrable_exp_sub_half ht
  have h2 : IntervalIntegrable (fun v ↦ Real.exp (-lam * v) * (t - v) ^ (p - 1)) volume 0 (t / 2) :=
    intervalIntegrable_exp_sub_half ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h1.add (h2.const_mul (p / lam)))
  rw [intervalIntegral.integral_add h1 (h2.const_mul (p / lam)),
    intervalIntegral.integral_const_mul] at hftc
  have hG0 : G 0 = -(t ^ p / lam) := by simp [G, div_eq_mul_inv, mul_comm]
  have hGh : G (t / 2) = -(1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ p := by
    dsimp [G]; rw [show t - t / 2 = t / 2 by ring]
  linarith

private lemma fouStationaryCov_eq_ibp1 {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    fouStationaryCov H σ lam t =
      (σ ^ 2 * H / 2) *
        (((2 * H - 1) / lam) *
            ((∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (2 * H - 2)) +
              ∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t - v) ^ (2 * H - 2)) +
          lam ^ (-2 * H) * Real.Gamma (2 * H) * Real.exp (-lam * t) +
          (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 1) -
          ∫ v in (t / 2)..t, Real.exp (-lam * v) * (t - v) ^ (2 * H - 1)) := by
  rw [fouStationaryCov_eq_exp_integral hH0 σ hlam ht.le]
  have hi_b : IntervalIntegrable (fun v ↦ Real.exp (-lam * v) * (t - v) ^ (2 * H - 1))
      volume (t / 2) t := by
    have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t / 2)
      (r := 2 * H - 1) (by linarith)).comp_sub_left t
    simp only [sub_zero, sub_sub_self] at hr; exact hr.symm.continuousOn_mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_exp_sub_half ht) hi_b,
    ibp_Ioi_exp_add_rpow hlam ht (by linarith), ibp_half_exp_sub_rpow hlam ht]
  simp only [show 2 * H - 1 - 1 = 2 * H - 2 by ring]; ring

/-- Large-time algebraic decay $|r(t)| \le C t^{2H - 2}$ for $0 < H < \tfrac{1}{2}$ and
$\lambda > 0$ ($t \ge 1$). -/
theorem abs_fouStationaryCov_le_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ t ≥ 1, |fouStationaryCov H σ lam t| ≤ C * t ^ (2 * H - 2) := by
  have h1m2H : 0 < 1 - 2 * H := by linarith
  have hΓ_pos : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (by positivity)
  let c₁ : ℝ := (1 - 2 * H) / lam ^ 2
  let c₂ : ℝ := ((1 - 2 * H) / lam ^ 2) * (1 / 2 : ℝ) ^ (2 * H - 2)
  let c₃ : ℝ := lam ^ (-2 * H) * Real.Gamma (2 * H) * (2 / lam ^ 2)
  let c₄ : ℝ := (8 / lam ^ 3) * (1 / 2 : ℝ) ^ (2 * H - 1)
  let c₅ : ℝ := (48 / (lam ^ 3 * (2 * H))) * (1 / 2 : ℝ) ^ (2 * H)
  let C : ℝ := 1 + (σ ^ 2 * H / 2) * (c₁ + c₂ + c₃ + c₄ + c₅)
  refine ⟨C, by dsimp [C, c₁, c₂, c₃, c₄, c₅]; positivity, fun t (ht1 : 1 ≤ t) ↦ ?_⟩
  have ht : 0 < t := by linarith
  have h2H2_neg : 2 * H - 2 ≤ 0 := by linarith
  rw [fouStationaryCov_eq_ibp1 hH0 hH1 σ hlam ht, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 * H / 2)]
  set I1 : ℝ := ∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (2 * H - 2)
  set I2 : ℝ := ∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t - v) ^ (2 * H - 2)
  set I3 : ℝ := ∫ v in (t / 2)..t, Real.exp (-lam * v) * (t - v) ^ (2 * H - 1)
  set T3 : ℝ := lam ^ (-2 * H) * Real.Gamma (2 * H) * Real.exp (-lam * t)
  set T4 : ℝ := (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 1)
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun _ (hv : 0 < _) ↦ by positivity
  have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg (by linarith) fun _ hv ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hv.2]) _)
  have hI3_nn : 0 ≤ I3 := intervalIntegral.integral_nonneg (by linarith) fun _ hv ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hv.2]) _)
  have ht2 : (t ^ 2)⁻¹ ≤ t ^ (2 * H - 2) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith)
  have hI1 : I1 ≤ (1 / lam) * t ^ (2 * H - 2) := by
    have hm := setIntegral_mono_on (integrableOn_exp_add_rpow_Ioi hlam ht h2H2_neg)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul (t ^ (2 * H - 2)))
      measurableSet_Ioi fun v (hv : 0 < v) ↦ show Real.exp (-lam * v) * (t + v) ^ (2 * H - 2) ≤
        t ^ (2 * H - 2) * Real.exp (-lam * v) by
        rw [mul_comm (t ^ _)]; exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ht (by linarith) h2H2_neg) (Real.exp_pos _).le
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 0] at hm
    simpa [I1, div_eq_mul_inv, mul_comm] using hm
  have hI2 : I2 ≤ ((1 / 2 : ℝ) ^ (2 * H - 2) / lam) * t ^ (2 * H - 2) := by
    have hm := intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_exp_sub_half ht)
      ((by fun_prop : Continuous fun v ↦ (t / 2) ^ (2 * H - 2) * Real.exp (-lam * v)
        ).intervalIntegrable 0 (t / 2)) fun v hv ↦ by
        rw [mul_comm ((t / 2) ^ _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hv.2]) h2H2_neg)
          (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul] at hm
    have hle_toi : (∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v)) ≤ 1 / lam := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hsub := setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)
        (show Ioc (0 : ℝ) (t / 2) ⊆ Ioi 0 from Ioc_subset_Ioi_self).eventuallySubset
      rw [integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 0] at hsub; simpa using hsub
    exact (hm.trans (mul_le_mul_of_nonneg_left hle_toi (by positivity))).trans_eq (by
      rw [show (t / 2) ^ (2 * H - 2) = (1 / 2 : ℝ) ^ (2 * H - 2) * t ^ (2 * H - 2) by
        rw [div_eq_mul_inv, mul_comm t, Real.mul_rpow (by positivity) ht.le, one_div]]; ring)
  have hI3 : I3 ≤ c₅ * t ^ (2 * H - 2) := by
    have hi_r : IntervalIntegrable (fun v ↦ (t - v) ^ (2 * H - 1)) volume (t / 2) t := by
      have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - t / 2)
        (r := 2 * H - 1) (by linarith)).comp_sub_left t
      simpa only [sub_zero, sub_sub_self] using hr.symm
    have hm := intervalIntegral.integral_mono_on (by linarith) (hi_r.continuousOn_mul (by fun_prop))
      (hi_r.const_mul (Real.exp (-lam * (t / 2)))) fun _ hv ↦ mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv.1 (by linarith : -lam ≤ 0)))
        (Real.rpow_nonneg (by linarith [hv.2]) _)
    have heval : (∫ v in (t / 2)..t, (t - v) ^ (2 * H - 1)) = (t / 2) ^ (2 * H) / (2 * H) := by
      have hsh := intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (2 * H - 1)) t
        (a := t / 2) (b := t)
      rw [sub_self, show t - t / 2 = t / 2 by ring] at hsh
      rw [hsh, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith : 2 * H - 1 + 1 ≠ 0), sub_zero,
        show 2 * H - 1 + 1 = 2 * H by ring]
    rw [intervalIntegral.integral_const_mul, heval] at hm
    have hexp3 : Real.exp (-lam * (t / 2)) ≤ 6 / (lam * (t / 2)) ^ 3 := by
      rw [show -lam * (t / 2) = -(lam * (t / 2)) by ring]
      simpa [Nat.factorial] using exp_neg_le_factorial_div_pow (by positivity : 0 < lam * (t / 2)) 3
    calc I3 ≤ (6 / (lam * (t / 2)) ^ 3) * ((t / 2) ^ (2 * H) / (2 * H)) :=
          hm.trans (mul_le_mul_of_nonneg_right hexp3 (by positivity))
      _ = c₅ * (t ^ (2 * H) / t ^ 3) := by
          rw [show (t / 2) ^ (2 * H) = (1 / 2 : ℝ) ^ (2 * H) * t ^ (2 * H) by
            rw [div_eq_mul_inv, mul_comm t, Real.mul_rpow (by positivity) ht.le, one_div]]
          dsimp [c₅]; field_simp [hlam.ne', hH0.ne']; ring
      _ ≤ c₅ * t ^ (2 * H - 2) := by
          rw [show t ^ (2 * H) / t ^ 3 = t ^ (2 * H - 3) by
            rw [← Real.rpow_natCast t 3, ← Real.rpow_sub ht]; push_cast; ring]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
            (by dsimp [c₅]; positivity)
  have hterm3 : T3 ≤ c₃ * t ^ (2 * H - 2) := by
    have he : Real.exp (-lam * t) ≤ 2 / (lam * t) ^ 2 := by
      rw [show -lam * t = -(lam * t) by ring]
      simpa [Nat.factorial] using exp_neg_le_factorial_div_pow (by positivity : 0 < lam * t) 2
    exact ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by dsimp [c₃]; ring)).trans
      (mul_le_mul_of_nonneg_left ht2 (by positivity))
  have hterm4 : T4 ≤ c₄ * t ^ (2 * H - 2) := by
    have he : Real.exp (-lam * (t / 2)) ≤ 2 / (lam * (t / 2)) ^ 2 := by
      rw [show -lam * (t / 2) = -(lam * (t / 2)) by ring]
      simpa [Nat.factorial] using exp_neg_le_factorial_div_pow (by positivity : 0 < lam * (t / 2)) 2
    have hh1 : (t / 2) ^ (2 * H - 1) ≤ (1 / 2 : ℝ) ^ (2 * H - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hh1
      (by positivity) (by positivity)).trans_eq (by dsimp [c₄]; field_simp [hlam.ne']; ring)).trans
      (mul_le_mul_of_nonneg_left ht2 (by dsimp [c₄]; positivity))
  have habs_main : |((2 * H - 1) / lam) * (I1 + I2)| ≤ (c₁ + c₂) * t ^ (2 * H - 2) := by
    rw [abs_mul, abs_div, abs_of_pos hlam, show |2 * H - 1| = 1 - 2 * H by
        rw [abs_of_neg (by linarith)]; ring, abs_of_nonneg (add_nonneg hI1_nn hI2_nn)]
    exact (mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) (by positivity)).trans_eq
      (by dsimp [c₁, c₂]; ring)
  have htri : |((2 * H - 1) / lam) * (I1 + I2) + T3 + T4 - I3| ≤
      (c₁ + c₂ + c₃ + c₄ + c₅) * t ^ (2 * H - 2) := by
    have h1 := abs_sub (((2 * H - 1) / lam) * (I1 + I2) + T3 + T4) I3
    have h2 := abs_add_le (((2 * H - 1) / lam) * (I1 + I2) + T3) T4
    have h3 := abs_add_le (((2 * H - 1) / lam) * (I1 + I2)) T3
    rw [abs_of_nonneg hI3_nn] at h1; rw [abs_of_nonneg (by positivity : 0 ≤ T4)] at h2
    rw [abs_of_nonneg (by positivity : 0 ≤ T3)] at h3
    exact (h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)).trans
      ((add_le_add (add_le_add (add_le_add habs_main hterm3) hterm4) hI3).trans_eq (by ring))
  calc (σ ^ 2 * H / 2) * |((2 * H - 1) / lam) * (I1 + I2) + T3 + T4 - I3|
      ≤ (σ ^ 2 * H / 2) * ((c₁ + c₂ + c₃ + c₄ + c₅) * t ^ (2 * H - 2)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ C * t ^ (2 * H - 2) := by
        rw [show (σ ^ 2 * H / 2) * ((c₁ + c₂ + c₃ + c₄ + c₅) * t ^ (2 * H - 2)) =
          ((σ ^ 2 * H / 2) * (c₁ + c₂ + c₃ + c₄ + c₅)) * t ^ (2 * H - 2) by ring]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.rpow_nonneg ht.le _)

/-- Asymptotic vanishing $\lim_{t \to \infty} r(t) = 0$ for $0 < H < \tfrac{1}{2}$ and
$\lambda > 0$. -/
theorem tendsto_fouStationaryCov_atTop {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) : Tendsto (fouStationaryCov H σ lam) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := abs_fouStationaryCov_le_mul_rpow hH0 hH1 σ hlam
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * t ^ (2 * H - 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; rw [Real.norm_eq_abs]; exact hbd t ht
  · simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * H - 2))).const_mul C

/-- Square-integrability $r \in L^2((0, \infty))$ for $0 < H < \tfrac{1}{2}$ and $\lambda > 0$. -/
theorem integrableOn_sq_fouStationaryCov_Ici {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ (fouStationaryCov H σ lam t) ^ 2) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union
    (((continuous_fouStationaryCov hH0 σ lam).pow 2).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) ?_
  obtain ⟨C, _, hbd⟩ := abs_fouStationaryCov_le_mul_rpow hH0 hH1 σ hlam
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : 4 * H - 4 < -1) zero_lt_one).const_mul
    (C ^ 2)).mono' (((continuous_fouStationaryCov hH0 σ lam).pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hbd t ht.le) 2).trans_eq (by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (2 * H - 2)) 2, ← Real.rpow_mul (by linarith)]
    push_cast; ring_nf)

/-- Global uniform boundedness of $r(t)$ on `ℝ` for $0 < H < \tfrac{1}{2}$ and $\lambda > 0$. -/
theorem bdd_fouStationaryCov {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) : ∃ M > 0, ∀ t : ℝ, |fouStationaryCov H σ lam t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (continuous_fouStationaryCov hH0 σ lam).continuousOn
  obtain ⟨C, hC, hbd⟩ := abs_fouStationaryCov_le_mul_rpow hH0 hH1 σ hlam
  refine ⟨max (max M₀ C) 1, by positivity, fun t ↦ ?_⟩
  rw [← fouStationaryCov_abs]; rcases le_or_gt |t| 1 with hle | hgt
  · exact (hM₀ |t| ⟨abs_nonneg t, hle⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((hbd |t| hgt.le).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hgt.le (by linarith)) hC.le).trans_eq
        (by simp))).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Boundedness of $r''(t)$ on compact positive intervals $[a, b] \subset (0, \infty)$. -/
theorem bdd_deriv2_fouStationaryCov_Icc {H : ℝ} (hH : 0 < H) (σ lam : ℝ) {a b : ℝ} (ha : 0 < a)
    (_hab : a ≤ b) : ∃ M ≥ 0, ∀ t ∈ Icc a b, |deriv (deriv (fouStationaryCov H σ lam)) t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    ((continuousOn_deriv2_fouStationaryCov hH σ lam).mono fun _ ht ↦ lt_of_lt_of_le ha ht.1)
  exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM t ht).trans (le_max_left _ _)⟩

/-- Boundedness of $r''(t)$ on $[a, \infty)$ ($a > 0$) for $0 < H < \tfrac{1}{2}$ and
$\lambda > 0$. -/
theorem bdd_deriv2_fouStationaryCov_Ici {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) {a : ℝ} (ha : 0 < a) :
    ∃ M ≥ 0, ∀ t ∈ Ici a, |deriv (deriv (fouStationaryCov H σ lam)) t| ≤ M := by
  have hA_nn : 0 ≤ σ ^ 2 * H * (1 - 2 * H) :=
    mul_nonneg (mul_nonneg (sq_nonneg σ) hH0.le) (by linarith)
  obtain ⟨M₀, hM₀, hbd0⟩ := bdd_fouStationaryCov hH0 hH1 σ hlam
  refine ⟨lam ^ 2 * M₀ + σ ^ 2 * H * (1 - 2 * H) * a ^ (2 * H - 2),
    add_nonneg (mul_nonneg (sq_nonneg lam) hM₀.le) (mul_nonneg hA_nn (Real.rpow_nonneg ha.le _)),
    fun t (ht : a ≤ t) ↦ ?_⟩
  rw [deriv2_fouStationaryCov hH0 σ lam (lt_of_lt_of_le ha ht)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg lam),
    abs_of_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (ha.le.trans ht) _))]
  exact add_le_add (mul_le_mul_of_nonneg_left (hbd0 t) (sq_nonneg lam))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht (by linarith)) hA_nn)

private lemma tail_sub_add_lower {H lam t : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hlam : 0 < lam) (ht2 : 2 ≤ t) :
    2 * (3 - 2 * H) * ((3 / 2 : ℝ) * t) ^ (2 * H - 4) *
        (∫ v in (0 : ℝ)..1, Real.exp (-lam * v) * v) -
      (1 / lam) * Real.exp (-lam * (t / 2)) * t ^ (2 * H - 3) ≤
      (∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t - v) ^ (2 * H - 3)) -
        ∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (2 * H - 3) := by
  have ht : 0 < t := by linarith
  have h3m2H : 0 < 3 - 2 * H := by linarith
  have h2H3 : 2 * H - 3 ≤ 0 := by linarith
  have hsplit : (∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (2 * H - 3)) =
      (∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t + v) ^ (2 * H - 3)) +
        ∫ v in Ioi (t / 2), Real.exp (-lam * v) * (t + v) ^ (2 * H - 3) := by
    have hi := integrableOn_exp_add_rpow_Ioi hlam ht h2H3
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ t / 2),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
        (hi.mono_set (Ioi_subset_Ioi (by linarith))), intervalIntegral.integral_of_le (by linarith)]
  have htail_bd : (∫ v in Ioi (t / 2), Real.exp (-lam * v) * (t + v) ^ (2 * H - 3)) ≤
      (1 / lam) * Real.exp (-lam * (t / 2)) * t ^ (2 * H - 3) := by
    have hm := setIntegral_mono_on
      ((integrableOn_exp_add_rpow_Ioi hlam ht h2H3).mono_set (Ioi_subset_Ioi (by linarith)))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) (t / 2)).const_mul (t ^ (2 * H - 3)))
      measurableSet_Ioi fun v (hv : t / 2 < v) ↦ show Real.exp (-lam * v) * (t + v) ^ (2 * H - 3) ≤
        t ^ (2 * H - 3) * Real.exp (-lam * v) by
        rw [mul_comm (t ^ _)]; exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ht (by linarith) h2H3) (Real.exp_pos _).le
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) (t / 2)] at hm
    refine hm.trans_eq ?_; field_simp [hlam.ne']
  have hdiff_pt (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (t / 2)) :
      2 * (3 - 2 * H) * ((3 / 2 : ℝ) * t) ^ (2 * H - 4) * (Real.exp (-lam * v) * v) ≤
        Real.exp (-lam * v) * ((t - v) ^ (2 * H - 3) - (t + v) ^ (2 * H - 3)) := by
    rcases hv.1.eq_or_lt with rfl | hv_pos; · simp
    · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (2 * H - 3))
        (fun x ↦ (2 * H - 3) * x ^ (2 * H - 4)) (by linarith [hv.2] : t - v < t + v)
        (continuousOn_id.rpow_const fun _ hx ↦
          Or.inl (by dsimp only [id_eq]; linarith [hx.1, hv.2]))
        (fun _ hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1, hv.2]))).congr_deriv
          (by simp [show 2 * H - 3 - 1 = 2 * H - 4 by ring]))
      have hm : (2 * H - 3) * ξ ^ (2 * H - 4) * ((t + v) - (t - v)) =
          (t + v) ^ (2 * H - 3) - (t - v) ^ (2 * H - 3) := by
        rw [hsl, div_mul_cancel₀ _ (by linarith)]
      have hbd : 2 * (3 - 2 * H) * ((3 / 2 : ℝ) * t) ^ (2 * H - 4) * v ≤
          (t - v) ^ (2 * H - 3) - (t + v) ^ (2 * H - 3) := by
        rw [show (t - v) ^ (2 * H - 3) - (t + v) ^ (2 * H - 3) =
            (3 - 2 * H) * ξ ^ (2 * H - 4) * (2 * v) by linear_combination hm,
          show 2 * (3 - 2 * H) * ((3 / 2 : ℝ) * t) ^ (2 * H - 4) * v =
            (3 - 2 * H) * ((3 / 2 : ℝ) * t) ^ (2 * H - 4) * (2 * v) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith [hξ.1, hv.2]) (by linarith [hξ.2, hv.2])
            (by linarith)) h3m2H.le) (by positivity)
      exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq' (by ring)
  have hi_add : IntervalIntegrable (fun v ↦ Real.exp (-lam * v) * (t + v) ^ (2 * H - 3))
      volume 0 (t / 2) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by linarith)]
      exact (by fun_prop : ContinuousOn (fun v : ℝ ↦ Real.exp (-lam * v)) (Icc 0 (t / 2))).mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun _ hv ↦
          Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [hv.1])))
  have hmono : 2 * (3 - 2 * H) * ((3 / 2 : ℝ) * t) ^ (2 * H - 4) *
      (∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * v) ≤
      (∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t - v) ^ (2 * H - 3)) -
        ∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t + v) ^ (2 * H - 3) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_exp_sub_half ht) hi_add,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-lam * v) * v).const_mul _
        ).intervalIntegrable 0 (t / 2))
      ((intervalIntegrable_exp_sub_half ht).sub hi_add) fun v hv ↦
        (hdiff_pt v hv).trans_eq (by ring)
  have h01 : (∫ v in (0 : ℝ)..1, Real.exp (-lam * v) * v) ≤
      ∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * v := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set ((by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-lam * v) * v
        ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          exact mul_nonneg (Real.exp_pos _).le hv.1.le)
      (Ioc_subset_Ioc_right (by linarith)).eventuallySubset
  rw [hsplit]
  exact (sub_le_sub ((mul_le_mul_of_nonneg_left h01
    (mul_nonneg (mul_nonneg zero_le_two h3m2H.le) (by positivity))).trans hmono) htail_bd).trans_eq
    (by ring)

/-- Eventual strict negativity $r''(t) < 0$ as $t \to \infty$ for $0 < H < \tfrac{1}{2}$,
$\lambda > 0$, and $\sigma \ne 0$. -/
theorem eventually_deriv2_fouStationaryCov_lt_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {σ : ℝ} (hσ : σ ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ T₁ > 0, ∀ t ≥ T₁, deriv (deriv (fouStationaryCov H σ lam)) t < 0 := by
  have h1m2H : 0 < 1 - 2 * H := by linarith
  have h2m2H : 0 < 2 - 2 * H := by linarith
  have h3m2H : 0 < 3 - 2 * H := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hΓ_pos : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (by positivity)
  have hI0_pos : 0 < ∫ v in (0 : ℝ)..1, Real.exp (-lam * v) * v :=
    intervalIntegral.integral_pos zero_lt_one (by fun_prop)
      (fun _ hv ↦ mul_nonneg (Real.exp_pos _).le hv.1.le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (Real.exp_pos _) (by norm_num)⟩
  obtain ⟨I0, hI0_eq⟩ : ∃ x, (∫ v in (0 : ℝ)..1, Real.exp (-lam * v) * v) = x := ⟨_, rfl⟩
  rw [hI0_eq] at hI0_pos
  obtain ⟨c₀, hc₀⟩ : ∃ x, (σ ^ 2 * H * (1 - 2 * H) * (2 - 2 * H)) / 2 = x := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by
    rw [← hc₀]; exact div_pos (mul_pos (mul_pos (mul_pos hσ2 hH0) h1m2H) h2m2H) zero_lt_two
  obtain ⟨k_main, hk_main⟩ :
      ∃ x, c₀ * (2 * (3 - 2 * H) * (3 / 2 : ℝ) ^ (2 * H - 4) * I0) = x := ⟨_, rfl⟩
  have hk_pos : 0 < k_main := by
    rw [← hk_main]; exact mul_pos hc₀_pos (mul_pos (mul_pos (mul_pos zero_lt_two h3m2H)
      (by positivity)) hI0_pos)
  obtain ⟨A_rem, hA_rem⟩ : ∃ x, c₀ * (1 / lam) +
      (σ ^ 2 * H * (1 - 2 * H) / 2) * (1 / 2 : ℝ) ^ (2 * H - 2) +
      (lam ^ 2 * σ ^ 2 * H / 2) * (lam ^ (-2 * H) * Real.Gamma (2 * H) + (1 / lam) *
        (1 / 2 : ℝ) ^ (2 * H - 1)) = x := ⟨_, rfl⟩
  have hA_nn : 0 ≤ A_rem := by
    rw [← hA_rem]; exact add_nonneg (add_nonneg (mul_nonneg hc₀_pos.le (by positivity))
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hσ2.le hH0.le) h1m2H.le) zero_le_two)
        (by positivity))) (by positivity)
  let R₀ : ℝ := 2 + 3840 * (A_rem + 1) / (lam ^ 5 * k_main)
  refine ⟨R₀, by dsimp [R₀]; positivity, fun t (htR : R₀ ≤ t) ↦ ?_⟩
  have hR_nn : 0 ≤ 3840 * (A_rem + 1) / (lam ^ 5 * k_main) := by positivity
  have ht2 : 2 ≤ t := by dsimp [R₀] at htR; linarith
  have ht : 0 < t := by linarith
  have hlow_int := tail_sub_add_lower hH0 hH1 hlam ht2; rw [hI0_eq] at hlow_int
  rw [deriv2_fouStationaryCov hH0 σ lam ht, fouStationaryCov_eq_ibp1 hH0 hH1 σ hlam ht,
    ibp_Ioi_exp_add_rpow hlam ht (by linarith), ibp_half_exp_sub_rpow hlam ht]
  simp only [show 2 * H - 2 - 1 = 2 * H - 3 by ring]
  obtain ⟨J_add, hJ_add⟩ :
      ∃ x, (∫ v in Ioi (0 : ℝ), Real.exp (-lam * v) * (t + v) ^ (2 * H - 3)) = x := ⟨_, rfl⟩
  obtain ⟨J_sub, hJ_sub⟩ :
      ∃ x, (∫ v in (0 : ℝ)..(t / 2), Real.exp (-lam * v) * (t - v) ^ (2 * H - 3)) = x := ⟨_, rfl⟩
  obtain ⟨J_tail, hJ_tail⟩ :
      ∃ x, (∫ v in (t / 2)..t, Real.exp (-lam * v) * (t - v) ^ (2 * H - 1)) = x := ⟨_, rfl⟩
  have hJ_tail_nn : 0 ≤ J_tail := by
    rw [← hJ_tail]; exact intervalIntegral.integral_nonneg (by linarith) fun _ hv ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hv.2]) _)
  rw [hJ_add, hJ_sub] at hlow_int; rw [hJ_add, hJ_sub, hJ_tail]
  clear hJ_add hJ_sub hJ_tail hI0_eq
  rw [show lam ^ 2 * ((σ ^ 2 * H / 2) * (((2 * H - 1) / lam) *
        ((t ^ (2 * H - 2) / lam + ((2 * H - 2) / lam) * J_add) +
          (t ^ (2 * H - 2) / lam - (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 2) -
            ((2 * H - 2) / lam) * J_sub)) +
        lam ^ (-2 * H) * Real.Gamma (2 * H) * Real.exp (-lam * t) +
        (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 1) - J_tail)) +
        σ ^ 2 * H * (1 - 2 * H) * t ^ (2 * H - 2) =
      -c₀ * (J_sub - J_add) +
        (σ ^ 2 * H * (1 - 2 * H) / 2) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 2) +
        (lam ^ 2 * σ ^ 2 * H / 2) * (lam ^ (-2 * H) * Real.Gamma (2 * H) * Real.exp (-lam * t) +
          (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 1) - J_tail) by
      rw [← hc₀]; field_simp [hlam.ne']; ring]
  have h1 : c₀ * ((1 / lam) * Real.exp (-lam * (t / 2)) * t ^ (2 * H - 3)) ≤
      c₀ * (1 / lam) * Real.exp (-lam * (t / 2)) := by
    have ht3 : t ^ (2 * H - 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact (show c₀ * ((1 / lam) * Real.exp (-lam * (t / 2)) * t ^ (2 * H - 3)) =
      c₀ * (1 / lam) * Real.exp (-lam * (t / 2)) * t ^ (2 * H - 3) by ring).trans_le <|
      (mul_le_mul_of_nonneg_left ht3 (mul_nonneg (mul_nonneg hc₀_pos.le (by positivity))
        (Real.exp_pos _).le)).trans_eq (mul_one _)
  have h2 : (σ ^ 2 * H * (1 - 2 * H) / 2) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 2) ≤
      (σ ^ 2 * H * (1 - 2 * H) / 2) * (1 / 2 : ℝ) ^ (2 * H - 2) * Real.exp (-lam * (t / 2)) := by
    have ht2_le : (t / 2) ^ (2 * H - 2) ≤ (1 / 2 : ℝ) ^ (2 * H - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left ht2_le
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hσ2.le hH0.le) h1m2H.le) zero_le_two)
        (Real.exp_pos _).le)).trans_eq (by ring)
  have h3 : (lam ^ 2 * σ ^ 2 * H / 2) *
      (lam ^ (-2 * H) * Real.Gamma (2 * H) * Real.exp (-lam * t) +
      (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 1) - J_tail) ≤
      (lam ^ 2 * σ ^ 2 * H / 2) * (lam ^ (-2 * H) * Real.Gamma (2 * H) +
        (1 / lam) * (1 / 2 : ℝ) ^ (2 * H - 1)) * Real.exp (-lam * (t / 2)) := by
    have hexp_t_le : Real.exp (-lam * t) ≤ Real.exp (-lam * (t / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have ht1_le : (t / 2) ^ (2 * H - 1) ≤ (1 / 2 : ℝ) ^ (2 * H - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have ha_le := mul_le_mul_of_nonneg_left hexp_t_le
      (by positivity : 0 ≤ lam ^ (-2 * H) * Real.Gamma (2 * H))
    have hb_le : (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 1) ≤
        (1 / lam) * (1 / 2 : ℝ) ^ (2 * H - 1) * Real.exp (-lam * (t / 2)) :=
      (mul_le_mul_of_nonneg_left ht1_le
        (by positivity : 0 ≤ (1 / lam) * Real.exp (-lam * (t / 2)))).trans_eq (by ring)
    have hsum : lam ^ (-2 * H) * Real.Gamma (2 * H) * Real.exp (-lam * t) +
        (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 1) - J_tail ≤
        (lam ^ (-2 * H) * Real.Gamma (2 * H) + (1 / lam) * (1 / 2 : ℝ) ^ (2 * H - 1)) *
          Real.exp (-lam * (t / 2)) :=
      (sub_le_self _ hJ_tail_nn).trans ((add_le_add ha_le hb_le).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hneg : -c₀ * (J_sub - J_add) ≤ -k_main * t ^ (2 * H - 4) +
      c₀ * ((1 / lam) * Real.exp (-lam * (t / 2)) * t ^ (2 * H - 3)) := by
    have hm := mul_le_mul_of_nonneg_left hlow_int hc₀_pos.le
    rw [mul_sub, show c₀ * (2 * (3 - 2 * H) * ((3 / 2 : ℝ) * t) ^ (2 * H - 4) * I0) =
      k_main * t ^ (2 * H - 4) by rw [Real.mul_rpow (by positivity) ht.le, ← hk_main]; ring] at hm
    linarith
  have hexp5 : Real.exp (-lam * (t / 2)) ≤ 120 / (lam * (t / 2)) ^ 5 := by
    rw [show -lam * (t / 2) = -(lam * (t / 2)) by ring]
    simpa [Nat.factorial] using exp_neg_le_factorial_div_pow (by positivity : 0 < lam * (t / 2)) 5
  have hexp_lt : A_rem * Real.exp (-lam * (t / 2)) < k_main * t ^ (2 * H - 4) := by
    have ht4 : (t ^ 4)⁻¹ ≤ t ^ (2 * H - 4) := by
      rw [← Real.rpow_natCast t 4, ← Real.rpow_neg ht.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have hcoeff : 3840 * A_rem / (lam ^ 5 * t) < k_main := by
      rw [div_lt_iff₀ (by positivity)]
      have hdiv : 3840 * (A_rem + 1) / (lam ^ 5 * k_main) < t := by dsimp [R₀] at htR; linarith
      have hm := (div_lt_iff₀ (by positivity : 0 < lam ^ 5 * k_main)).mp hdiv
      linarith
    calc A_rem * Real.exp (-lam * (t / 2))
        ≤ (3840 * A_rem / (lam ^ 5 * t)) * (t ^ 4)⁻¹ :=
          (mul_le_mul_of_nonneg_left hexp5 hA_nn).trans_eq (by field_simp [hlam.ne', ht.ne']; ring)
      _ ≤ (3840 * A_rem / (lam ^ 5 * t)) * t ^ (2 * H - 4) :=
          mul_le_mul_of_nonneg_left ht4 (by positivity)
      _ < k_main * t ^ (2 * H - 4) := mul_lt_mul_of_pos_right hcoeff (Real.rpow_pos_of_pos ht _)
  have hrem : c₀ * ((1 / lam) * Real.exp (-lam * (t / 2)) * t ^ (2 * H - 3)) +
      (σ ^ 2 * H * (1 - 2 * H) / 2) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 2) +
      (lam ^ 2 * σ ^ 2 * H / 2) * (lam ^ (-2 * H) * Real.Gamma (2 * H) * Real.exp (-lam * t) +
        (1 / lam) * Real.exp (-lam * (t / 2)) * (t / 2) ^ (2 * H - 1) - J_tail) ≤
      A_rem * Real.exp (-lam * (t / 2)) :=
    (add_le_add (add_le_add h1 h2) h3).trans_eq (by rw [← hA_rem]; ring)
  linarith

/-! ### 2. Lemma 3.1: $2H$-Hölder Continuity and Convexity/Concavity Regimes -/

/-- Lemma 3.1(i): global $2H$-Hölder continuity of $r$ on `ℝ` ($0 < H < \tfrac{1}{2}$,
$\lambda > 0$). -/
theorem holder_fouStationaryCov_real {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C_H ≥ 0, ∀ s t : ℝ, |fouStationaryCov H σ lam t - fouStationaryCov H σ lam s| ≤
      C_H * |t - s| ^ (2 * H) := by
  have hH_lt1 : H < 1 := by linarith
  have h1m2H : 0 < 1 - 2 * H := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi * H) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ_pos : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by positivity)
  let K₀ : ℝ :=
    (σ ^ 2 / lam ^ (2 * H)) * (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) / Real.pi)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨K₀ * (lam / (1 - 2 * H) + 1 / H),
    mul_nonneg hK₀ (add_nonneg (div_nonneg hlam.le h1m2H.le) (one_div_nonneg.mpr hH0.le)),
    fun s t ↦ ?_⟩
  rcases eq_or_ne t s with rfl | hne
  · simp [Real.zero_rpow (by positivity : 2 * H ≠ 0)]
  · set h : ℝ := |t - s|; have hh : 0 < h := abs_pos.mpr (sub_ne_zero.mpr hne)
    set g : ℝ → ℝ := fun x ↦ x ^ (1 - 2 * H) / (1 + x ^ 2)
    set Δc : ℝ → ℝ := fun x ↦ Real.cos (lam * t * x) - Real.cos (lam * s * x)
    rw [fouStationaryCov_eq_spectral_integral hH0 hH_lt1 σ hlam t,
      fouStationaryCov_eq_spectral_integral hH0 hH_lt1 σ hlam s, ← mul_sub, abs_mul,
      abs_of_nonneg hK₀, ← integral_sub (integrableOn_spectral_fouStationaryCov hH0 hH_lt1 _)
        (integrableOn_spectral_fouStationaryCov hH0 hH_lt1 _)]
    have hint : IntegrableOn (fun x ↦ Δc x * g x) (Ioi 0) :=
      ((integrableOn_spectral_fouStationaryCov hH0 hH_lt1 (lam * t)).sub
        (integrableOn_spectral_fouStationaryCov hH0 hH_lt1 (lam * s))).congr_fun
        (fun _ _ ↦ by dsimp [Δc, g, Pi.sub_apply]; ring) measurableSet_Ioi
    have hsplit : (∫ x in Ioi (0 : ℝ), Δc x * g x) =
        (∫ x in Ioc (0 : ℝ) (1 / h), Δc x * g x) + ∫ x in Ioi (1 / h), Δc x * g x := by
      rw [← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 1 / h),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (by positivity)))]
    have hg_le (x : ℝ) (hx : 0 < x) : g x ≤ x ^ (-1 - 2 * H) :=
      calc g x ≤ x ^ (1 - 2 * H) / x ^ 2 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by positivity) (by linarith)
        _ = x ^ (-1 - 2 * H) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_sub hx]; push_cast; ring_nf
    have hI1 : |∫ x in Ioc (0 : ℝ) (1 / h), Δc x * g x| ≤ (lam / (1 - 2 * H)) * h ^ (2 * H) := by
      have hi_dom : IntegrableOn (fun x : ℝ ↦ (lam * h) * x ^ (-2 * H)) (Ioc 0 (1 / h)) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (lam * h)
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hint.mono_set Ioc_subset_Ioi_self).norm hi_dom measurableSet_Ioc
        fun x hx ↦ ?_).trans_eq ?_)
      · have hg_nn : 0 ≤ g x := div_nonneg (Real.rpow_nonneg hx.1.le _) (by positivity)
        have hlip : |Δc x| ≤ lam * h * x := by
          have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cos)
            (f' := fun u ↦ -Real.sin u) (s := univ)
            (fun u _ ↦ (Real.hasDerivAt_cos u).hasDerivWithinAt)
            (fun u _ ↦ by simpa using Real.abs_sin_le_one u) convex_univ
            (mem_univ (lam * s * x)) (mem_univ (lam * t * x))
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hl
          exact hl.trans_eq (by rw [show lam * t * x - lam * s * x = lam * (t - s) * x by ring,
            abs_mul, abs_mul, abs_of_pos hlam, abs_of_nonneg hx.1.le, one_mul])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
        have hx1 : 0 ≤ x := hx.1.le
        exact (mul_le_mul hlip (hg_le x hx.1) hg_nn (by positivity)).trans_eq (by
          rw [mul_assoc, ← Real.rpow_one_add' hx1 (by linarith : (1 : ℝ) + (-1 - 2 * H) ≠ 0)]
          ring_nf)
      · rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
          integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : -2 * H + 1 ≠ 0),
          sub_zero, one_div, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le,
          show -(-2 * H + 1) = 2 * H - 1 by ring, show -2 * H + 1 = 1 - 2 * H by ring,
          show (lam * h) * (h ^ (2 * H - 1) / (1 - 2 * H)) =
            (lam / (1 - 2 * H)) * (h * h ^ (2 * H - 1)) by ring,
          ← Real.rpow_one_add' hh.le (by linarith : (1 : ℝ) + (2 * H - 1) ≠ 0)]; ring_nf
    have hI2 : |∫ x in Ioi (1 / h), Δc x * g x| ≤ (1 / H) * h ^ (2 * H) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hint.mono_set (Ioi_subset_Ioi (by positivity))).norm
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - 2 * H < -1) (by positivity)).const_mul 2)
        measurableSet_Ioi fun x (hx : 1 / h < x) ↦ ?_).trans_eq ?_)
      · have hx_pos : 0 < x := lt_trans (by positivity) hx
        have hg_nn : 0 ≤ g x := div_nonneg (Real.rpow_nonneg hx_pos.le _) (by positivity)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
        have hc2 : |Δc x| ≤ 2 := by
          have htri := abs_add_le (Real.cos (lam * t * x)) (-Real.cos (lam * s * x))
          rw [← sub_eq_add_neg, abs_neg] at htri
          linarith [Real.abs_cos_le_one (lam * t * x), Real.abs_cos_le_one (lam * s * x)]
        exact mul_le_mul hc2 (hg_le x hx_pos) hg_nn zero_le_two
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -1 - 2 * H < -1)
          (by positivity), one_div, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le,
          show -(-1 - 2 * H + 1) = 2 * H by ring, show -1 - 2 * H + 1 = -(2 * H) by ring]
        field_simp [hH0.ne']
    have htot := (abs_add_le _ _).trans (add_le_add hI1 hI2); rw [← hsplit] at htot
    rw [show (∫ x in Ioi (0 : ℝ), Real.cos (lam * t * x) * g x - Real.cos (lam * s * x) * g x) =
      ∫ x in Ioi (0 : ℝ), Δc x * g x from setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        dsimp [Δc]; ring]
    exact (mul_le_mul_of_nonneg_left htot hK₀).trans_eq (by ring)

/-- Lemma 3.1(i) specialized to $[0, \infty)$ ($0 < H < \tfrac{1}{2}$, $\lambda > 0$). -/
theorem holder_fouStationaryCov {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (σ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C_H ≥ 0, ∀ s ≥ 0, ∀ t ≥ 0, |fouStationaryCov H σ lam t - fouStationaryCov H σ lam s| ≤
      C_H * |t - s| ^ (2 * H) := by
  obtain ⟨C_H, hC, hbd⟩ := holder_fouStationaryCov_real hH0 hH1 σ hlam
  exact ⟨C_H, hC, fun s _ t _ ↦ hbd s t⟩

/-- Lemma 3.1(ii): existence of short-time convexity threshold $T_0 > 0$ ($r''(T_0) = 0$) and
long-time concavity threshold $T_1 > T_0$ ($0 < H < \tfrac{1}{2}$, $\lambda > 0$,
$\sigma \ne 0$). -/
theorem exists_convex_concave_fouStationaryCov {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {σ : ℝ} (hσ : σ ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ T₀ T₁ : ℝ, 0 < T₀ ∧ T₀ < T₁ ∧
      deriv (deriv (fouStationaryCov H σ lam)) T₀ = 0 ∧
      (∀ t ∈ Ioo 0 T₀, 0 < deriv (deriv (fouStationaryCov H σ lam)) t) ∧
      (∀ t ∈ Ioi T₁, deriv (deriv (fouStationaryCov H σ lam)) t < 0) ∧
      ConvexOn ℝ (Icc 0 T₀) (fouStationaryCov H σ lam) ∧
      ConcaveOn ℝ (Ici T₁) (fouStationaryCov H σ lam) ∧
      ConcaveOn ℝ (Ioi T₁) (fouStationaryCov H σ lam) := by
  obtain ⟨M, hM_pos, hM⟩ := bdd_fouStationaryCov hH0 hH1 σ hlam
  obtain ⟨T₁', _, hT₁'⟩ := eventually_deriv2_fouStationaryCov_lt_zero hH0 hH1 hσ hlam
  let A : ℝ := σ ^ 2 * H * (1 - 2 * H)
  let B : ℝ := lam ^ 2 * M + 1
  have hA : 0 < A := mul_pos (mul_pos (sq_pos_of_ne_zero hσ) hH0) (by linarith)
  have hB : 0 < B := by dsimp [B]; positivity
  let δ : ℝ := (B / A) ^ (1 / (2 * H - 2))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hB hA) _
  have hsmall : ∀ t ∈ Ioo 0 δ, 0 < deriv (deriv (fouStationaryCov H σ lam)) t := fun t ht ↦ by
    rw [deriv2_fouStationaryCov hH0 σ lam ht.1]
    have hA_mul : B ≤ A * t ^ (2 * H - 2) := by
      have hp := Real.rpow_le_rpow_of_nonpos ht.1 ht.2.le (by linarith : 2 * H - 2 ≤ 0)
      rw [show δ ^ (2 * H - 2) = B / A by dsimp [δ]; rw [← Real.rpow_mul (div_pos hB hA).le,
        one_div_mul_cancel (by linarith : 2 * H - 2 ≠ 0), Real.rpow_one]] at hp
      exact (show B = A * (B / A) by field_simp [hA.ne']).trans_le
        (mul_le_mul_of_nonneg_left hp hA.le)
    have hlow : -M ≤ fouStationaryCov H σ lam t := (abs_le.mp (hM t)).1
    dsimp [A, B] at hA_mul; nlinarith [sq_nonneg lam]
  set T₁ : ℝ := max T₁' (δ + 1)
  have hδT₁ : δ / 2 ≤ T₁ := by dsimp [T₁]; linarith [le_max_right T₁' (δ + 1)]
  have hT₁_lt : ∀ t ∈ Ioi T₁, deriv (deriv (fouStationaryCov H σ lam)) t < 0 := fun t ht ↦
    hT₁' t (le_trans (le_max_left _ _) ht.le)
  let r2 : ℝ → ℝ := deriv (deriv (fouStationaryCov H σ lam))
  have hr2_cont : ContinuousOn r2 (Icc (δ / 2) T₁) :=
    (continuousOn_deriv2_fouStationaryCov hH0 σ lam).mono
      fun _ ht ↦ lt_of_lt_of_le (by positivity) ht.1
  have hδ2_pos : 0 < r2 (δ / 2) := hsmall (δ / 2) ⟨by positivity, by linarith⟩
  have hT₁_neg : r2 T₁ < 0 := hT₁' T₁ (le_max_left _ _)
  let Z : Set ℝ := {t ∈ Icc (δ / 2) T₁ | r2 t = 0}
  have hZ_comp : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hr2_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) (fun _ ht ↦ ht.1)
  obtain ⟨T₀, hT₀Z, hT₀_min⟩ := hZ_comp.exists_isLeast (by
    obtain ⟨t₀, ht₀, hr0⟩ := intermediate_value_Icc' hδT₁ hr2_cont ⟨hT₁_neg.le, hδ2_pos.le⟩
    exact ⟨t₀, ht₀, hr0⟩)
  have hT₀_left : ∀ t ∈ Ioo 0 T₀, 0 < r2 t := fun t ht ↦ by
    rcases lt_or_ge t δ with hlt | hge; · exact hsmall t ⟨ht.1, hlt⟩
    · by_contra! hle; rcases hle.eq_or_lt with heq0 | hlt0
      · exact not_le_of_gt ht.2 (hT₀_min ⟨⟨by linarith, ht.2.le.trans hT₀Z.1.2⟩, heq0⟩)
      · obtain ⟨t', ht', hr0⟩ := intermediate_value_Icc' (by linarith : δ / 2 ≤ t)
          (hr2_cont.mono (Icc_subset_Icc_right (ht.2.le.trans hT₀Z.1.2))) ⟨hlt0.le, hδ2_pos.le⟩
        exact not_lt_of_ge (hT₀_min ⟨⟨ht'.1, ht'.2.trans (ht.2.le.trans hT₀Z.1.2)⟩, hr0⟩)
          (lt_of_le_of_lt ht'.2 ht.2)
  have hconv : ConvexOn ℝ (Icc 0 T₀) (fouStationaryCov H σ lam) := by
    refine (strictConvexOn_of_deriv2_pos (convex_Icc 0 T₀)
      (continuous_fouStationaryCov hH0 σ lam).continuousOn ?_).convexOn
    rw [interior_Icc]; exact hT₀_left
  have hconc : ConcaveOn ℝ (Ici T₁) (fouStationaryCov H σ lam) := by
    refine (strictConcaveOn_of_deriv2_neg (convex_Ici T₁)
      (continuous_fouStationaryCov hH0 σ lam).continuousOn ?_).concaveOn
    rw [interior_Ici]; exact hT₁_lt
  exact ⟨T₀, T₁, lt_of_lt_of_le (by positivity) hT₀Z.1.1,
    lt_of_le_of_ne hT₀Z.1.2 (fun h ↦ by have := hT₀Z.2; rw [h] at this; linarith),
    hT₀Z.2, hT₀_left, hT₁_lt, hconv, hconc,
    ⟨convex_Ioi T₁, fun _ hx _ hy _ _ ha hb hab ↦ hconc.2 hx.le hy.le ha hb hab⟩⟩

end Papers.arxiv_1803_11039
