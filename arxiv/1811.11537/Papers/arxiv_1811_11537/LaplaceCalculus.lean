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

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_1811_11537.DiffusiveModel

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Laplace Transform Calculus and Diffusive ODE Transforms

Provides real-axis Laplace transform operational calculus on the canonical
`LaplaceTransform.realLaplaceTransform` carrier for Jian Yuan, Guozhong Xiu, and Bao Shi,
*Equivalence of the Initialized Riemann-Liouville Derivatives and the Initialized Caputo
Derivatives* (`arXiv:1811.11537v1`):

- congruence, linearity, and exponential-growth integrability on $(0, \infty)$;
- first-order and $n$-th-order derivative Laplace transform rules from right-hand limits at $0^+$;
- Lerch uniqueness bridge (`eqOn_of_realLaplaceTransform_eq`) via
  `PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness`;
- Laplace transforms of the initialized Riemann–Liouville and Caputo frequency-distributed state
  ODEs (Eqs. (6), (12), (26), and (39)).

## Main declarations

- `Papers.arxiv_1811_11537.integrableOn_exp_neg_mul_of_exp_bound`
- `Papers.arxiv_1811_11537.realLaplaceTransform_deriv_of_tendsto`,
  `Papers.arxiv_1811_11537.realLaplaceTransform_iteratedDeriv_of_tendsto`,
  `Papers.arxiv_1811_11537.realLaplaceTransform_iteratedDeriv`
- `Papers.arxiv_1811_11537.eqOn_of_realLaplaceTransform_eq`
- `Papers.arxiv_1811_11537.abs_uninitDiffusiveState_le_exp_div`,
  `Papers.arxiv_1811_11537.integrableOn_exp_neg_mul_initDiffusiveState`
- `Papers.arxiv_1811_11537.realLaplaceTransform_initDiffusiveState`,
  `Papers.arxiv_1811_11537.realLaplaceTransform_caputoDiffusiveState`

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- §3.1 Eq. (6) (line 120): `realLaplaceTransform_initDiffusiveState`.
- §3.2 Eq. (12) (line 164), §4.2 Eq. (26) (line 265), §5.2 Eq. (39) (lines 390–394):
  `realLaplaceTransform_caputoDiffusiveState`.
- §3.1 Eq. (7), §4.1 Eq. (21), §5.1 Eq. (33): `realLaplaceTransform_iteratedDeriv_of_tendsto`.
- §3.2 Eq. (19), §4.2 Eq. (31), §5.2 Eq. (45): `eqOn_of_realLaplaceTransform_eq`.

## Formalization Notes

In `arXiv:1811.11537v1`, Eq. (39) (line 391) prints $-s^{n-1} f'(0)$ instead of
$-s^{n-2} f'(0)$ (subsequently corrected in Eq. (41)), and several display equations write
$Z_{RL}(\omega, t)$ or $Z_C(\omega, t)$ for the Laplace variable $s$; see
`README.md#formalization-notes`.
-/

public section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

/-! ### Basic Properties and Derivative Rules for `realLaplaceTransform` -/

/-- Congruence of `realLaplaceTransform` for functions agreeing on $(0, \infty)$. -/
theorem realLaplaceTransform_congr_Ioi {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) (s : ℝ) :
    realLaplaceTransform f s = realLaplaceTransform g s := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h ht]

/-- Additivity of `realLaplaceTransform`. -/
theorem realLaplaceTransform_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * g t) (Ioi 0)) :
    realLaplaceTransform (fun t ↦ f t + g t) s =
      realLaplaceTransform f s + realLaplaceTransform g s := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, realLaplaceTransform_def,
    ← integral_add hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_add _ _ _

/-- Constant scalar homogeneity of `realLaplaceTransform`. -/
theorem realLaplaceTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    realLaplaceTransform (fun t ↦ c * f t) s = c * realLaplaceTransform f s := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Laplace-exponential integrability on $(0, \infty)$ under a pointwise exponential bound
$|f(t)| \le C e^{c t}$ for $t \ge 0$ and $s > c$. -/
theorem integrableOn_exp_neg_mul_of_exp_bound {f : ℝ → ℝ} {C c s : ℝ} (hcs : c < s)
    (hf : ContinuousOn f (Ioi 0)) (hbound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s - c) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s - c) < 0) 0).const_mul C
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-s * t) * f t)
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hf.aestronglyMeasurable measurableSet_Ioi)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * t) * |f t|
      ≤ Real.exp (-s * t) * (C * Real.exp (c * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht.le) (Real.exp_pos _).le
    _ = C * (Real.exp (-s * t) * Real.exp (c * t)) := by ring
    _ = C * Real.exp (-(s - c) * t) := by rw [← Real.exp_add]; congr 2; ring

/-- First-order derivative rule for `realLaplaceTransform` from a right-hand limit at $0^+$:
$\mathcal{L}\{h'\}(s) = s \mathcal{L}\{h\}(s) - h(0^+)$. -/
theorem realLaplaceTransform_deriv_of_tendsto {h : ℝ → ℝ} {s h₀ : ℝ}
    (hdiff : ∀ t > 0, DifferentiableAt ℝ h t) (h0 : Tendsto h (𝓝[>] 0) (𝓝 h₀))
    (hh : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * h t) (Ioi 0))
    (hh' : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * deriv h t) (Ioi 0)) :
    realLaplaceTransform (deriv h) s = s * realLaplaceTransform h s - h₀ := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def]
  have hu : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (-s * Real.exp (-s * t)) t := fun t _ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (deriv h t) t := fun t ht ↦ (hdiff t ht).hasDerivAt
  have hu'v : IntegrableOn ((fun t : ℝ ↦ -s * Real.exp (-s * t)) * h) (Ioi 0) :=
    IntegrableOn.congr_fun (hh.const_mul (-s))
      (fun _ _ ↦ by simp [Pi.mul_apply, mul_assoc]) measurableSet_Ioi
  have hzero : Tendsto ((fun x : ℝ ↦ Real.exp (-s * x)) * h) (𝓝[>] 0) (𝓝 h₀) := by
    have he : Tendsto (fun x : ℝ ↦ Real.exp (-s * x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (-s * x)) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    simpa [Pi.mul_def, one_mul] using he.mul h0
  have hinf : Tendsto ((fun x : ℝ ↦ Real.exp (-s * x)) * h) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht ↦ (hu t ht).mul (hv t ht)) (hu'v.add hh') hh
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hh' hu'v hzero hinf
  rw [hibp]
  have hpull : ∫ t in Ioi (0 : ℝ), (-s * Real.exp (-s * t)) * h t =
      -s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * h t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [hpull]
  ring

/-- Higher-order derivative rule for `realLaplaceTransform` from right-hand limits at $0^+$:
$\mathcal{L}\{h^{(m)}\}(s) = s^m \mathcal{L}\{h\}(s) - \sum_{k=0}^{m-1} s^{m-1-k} h^{(k)}(0^+)$. -/
theorem realLaplaceTransform_iteratedDeriv_of_tendsto {h : ℝ → ℝ} {s : ℝ} (m : ℕ)
    (h₀ : ℕ → ℝ)
    (hdiff : ∀ k < m, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k h) t)
    (htend : ∀ k < m, Tendsto (iteratedDeriv k h) (𝓝[>] 0) (𝓝 (h₀ k)))
    (hint : ∀ k ≤ m, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * iteratedDeriv k h t) (Ioi 0)) :
    realLaplaceTransform (iteratedDeriv m h) s =
      s ^ m * realLaplaceTransform h s -
        ∑ k ∈ Finset.range m, s ^ (m - 1 - k) * h₀ k := by
  induction m with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ m ih =>
    have hstep : realLaplaceTransform (iteratedDeriv (m + 1) h) s =
        s * realLaplaceTransform (iteratedDeriv m h) s - h₀ m := by
      have heq : iteratedDeriv (m + 1) h = deriv (iteratedDeriv m h) := iteratedDeriv_succ
      rw [heq]
      refine realLaplaceTransform_deriv_of_tendsto
        (hdiff m (Nat.lt_succ_self m)) (htend m (Nat.lt_succ_self m))
        (hint m (Nat.le_succ m)) ?_
      rw [← heq]
      exact hint (m + 1) le_rfl
    have hih := ih
      (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ htend k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hint k (Nat.le_succ_of_le hk))
    rw [hstep, hih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      mul_sub, ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range m, s * (s ^ (m - 1 - k) * h₀ k) =
        ∑ k ∈ Finset.range m, s ^ (m - k) * h₀ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < m := Finset.mem_range.mp hk
      have hexp : m - 1 - k + 1 = m - k := by omega
      rw [← mul_assoc, ← pow_succ', hexp]
    rw [hsum]
    ring

/-- Higher-order derivative rule for `realLaplaceTransform` on a $C^m$ function:
$\mathcal{L}\{h^{(m)}\}(s) = s^m \mathcal{L}\{h\}(s) - \sum_{k=0}^{m-1} s^{m-1-k} h^{(k)}(0)$. -/
theorem realLaplaceTransform_iteratedDeriv {h : ℝ → ℝ} {s : ℝ} {m : ℕ}
    (hh : ContDiff ℝ m h)
    (hint : ∀ k ≤ m, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * iteratedDeriv k h t) (Ioi 0)) :
    realLaplaceTransform (iteratedDeriv m h) s =
      s ^ m * realLaplaceTransform h s -
        ∑ k ∈ Finset.range m, s ^ (m - 1 - k) * iteratedDeriv k h 0 := by
  refine realLaplaceTransform_iteratedDeriv_of_tendsto m (fun k ↦ iteratedDeriv k h 0) ?_ ?_ hint
  · intro k hk t _
    exact (hh.differentiable_iteratedDeriv k (by exact_mod_cast hk)).differentiableAt
  · intro k hk
    exact (hh.continuous_iteratedDeriv k (by exact_mod_cast hk.le)).continuousWithinAt

/-- Lerch uniqueness theorem on the canonical `LaplaceTransform.realLaplaceTransform` carrier:
two functions continuous on $(0, \infty)$ whose real Laplace transforms exist at $s_0$ and agree
for all $s \ge s_0$ agree pointwise on $(0, \infty)$. -/
theorem eqOn_of_realLaplaceTransform_eq {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * g t) (Ioi 0))
    (hlap : ∀ s ≥ s₀, realLaplaceTransform f s = realLaplaceTransform g s) :
    EqOn f g (Ioi 0) := by
  refine eq_of_laplace_eq_of_continuousOn (s₀ := s₀) hf_cont hg_cont ?_ ?_ ?_
  · exact IntegrableOn.congr_fun hf_int (fun t _ ↦ by rw [neg_mul]) measurableSet_Ioi
  · exact IntegrableOn.congr_fun hg_int (fun t _ ↦ by rw [neg_mul]) measurableSet_Ioi
  · intro s hs
    have h := hlap s hs
    rw [realLaplaceTransform_def, realLaplaceTransform_def] at h
    simpa only [neg_mul] using h

/-! ### Exponential Bounds and Laplace Transforms of Diffusive States -/

/-- Pointwise exponential bound on the uninitialized diffusive state:
$|z_0(\omega, t)| \le C e^{c_1 t} / (c_1 + \omega)$ for $t \ge 0$, $\omega > 0$, $c \le c_1$,
and $0 < c_1$. -/
theorem abs_uninitDiffusiveState_le_exp_div {f : ℝ → ℝ} {C c c₁ ω t : ℝ}
    (hC : 0 ≤ C) (hcc₁ : c ≤ c₁) (hc₁ : 0 < c₁) (hω : 0 < ω) (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hbound : ∀ τ ≥ 0, |f τ| ≤ C * Real.exp (c * τ)) :
    |uninitDiffusiveState f ω t| ≤ C * Real.exp (c₁ * t) / (c₁ + ω) := by
  rw [uninitDiffusiveState_def]
  have hsum_pos : 0 < c₁ + ω := by linarith
  have hexp_cont : Continuous (fun τ : ℝ ↦ Real.exp (-ω * (t - τ))) := by fun_prop
  have hint_f : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-ω * (t - τ)) * f τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact (hexp_cont.continuousOn.mul hf).integrableOn_Icc
  have hint_maj : IntervalIntegrable
      (fun τ : ℝ ↦ Real.exp (-ω * t) * (C * Real.exp ((c₁ + ω) * τ))) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have habs : |∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * f τ| ≤
      ∫ τ in (0 : ℝ)..t, Real.exp (-ω * t) * (C * Real.exp ((c₁ + ω) * τ)) := by
    calc |∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * f τ|
        ≤ ∫ τ in (0 : ℝ)..t, |Real.exp (-ω * (t - τ)) * f τ| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-ω * t) * (C * Real.exp ((c₁ + ω) * τ)) := by
          refine intervalIntegral.integral_mono_on ht hint_f.abs hint_maj fun τ hτ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : |f τ| ≤ C * Real.exp (c₁ * τ) :=
            (hbound τ hτ.1).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcc₁ hτ.1)) hC)
          have h2 : Real.exp (-ω * (t - τ)) * (C * Real.exp (c₁ * τ)) =
              Real.exp (-ω * t) * (C * Real.exp ((c₁ + ω) * τ)) := by
            have he : Real.exp (-ω * (t - τ)) * Real.exp (c₁ * τ) =
                Real.exp (-ω * t) * Real.exp ((c₁ + ω) * τ) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc Real.exp (-ω * (t - τ)) * (C * Real.exp (c₁ * τ))
                = C * (Real.exp (-ω * (t - τ)) * Real.exp (c₁ * τ)) := by ring
              _ = C * (Real.exp (-ω * t) * Real.exp ((c₁ + ω) * τ)) := by rw [he]
              _ = Real.exp (-ω * t) * (C * Real.exp ((c₁ + ω) * τ)) := by ring
          exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq h2
  refine habs.trans ?_
  have hderiv : ∀ τ ∈ uIcc 0 t,
      HasDerivAt (fun x : ℝ ↦ Real.exp (-ω * t) * (C / (c₁ + ω) * Real.exp ((c₁ + ω) * x)))
        (Real.exp (-ω * t) * (C * Real.exp ((c₁ + ω) * τ))) τ := by
    intro τ _
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp ((c₁ + ω) * x))
        ((c₁ + ω) * Real.exp ((c₁ + ω) * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (c₁ + ω)).exp
    convert (hd.const_mul (C / (c₁ + ω))).const_mul (Real.exp (-ω * t)) using 1
    field_simp [hsum_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_maj]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hexp_prod : Real.exp (-ω * t) * Real.exp ((c₁ + ω) * t) = Real.exp (c₁ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ Real.exp (-ω * t) * (C / (c₁ + ω)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hC hsum_pos.le)
  have hlhs : Real.exp (-ω * t) * (C / (c₁ + ω) * Real.exp ((c₁ + ω) * t)) =
      C * Real.exp (c₁ * t) / (c₁ + ω) := by
    calc Real.exp (-ω * t) * (C / (c₁ + ω) * Real.exp ((c₁ + ω) * t))
        = C / (c₁ + ω) * (Real.exp (-ω * t) * Real.exp ((c₁ + ω) * t)) := by ring
      _ = C / (c₁ + ω) * Real.exp (c₁ * t) := by rw [hexp_prod]
      _ = C * Real.exp (c₁ * t) / (c₁ + ω) := by ring
  linarith

/-- Laplace integrability of `initDiffusiveState a f_in f ω` for $\omega > 0$ and
$s > \max(c, 0)$. -/
theorem integrableOn_exp_neg_mul_initDiffusiveState {a C c s ω : ℝ}
    (hs : max c 0 < s) (hω : 0 < ω) {f_in f : ℝ → ℝ}
    (hf : Continuous f) (hbound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * initDiffusiveState a f_in f ω t) (Ioi 0) := by
  have hC : 0 ≤ C := by
    have h0 := hbound 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  let c₁ : ℝ := (s + max c 0) / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [le_max_right c 0]
  have hcc₁ : c ≤ c₁ := by dsimp [c₁]; linarith [le_max_left c 0]
  have hc₁s : c₁ < s := by dsimp [c₁]; linarith
  have hcont : Continuous (fun t : ℝ ↦ initDiffusiveState a f_in f ω t) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_initDiffusiveState hf ω t).continuousAt
  refine integrableOn_exp_neg_mul_of_exp_bound (C := |initDiffusiveState0 a f_in ω| + C / (c₁ + ω))
    hc₁s hcont.continuousOn fun t ht ↦ ?_
  rw [initDiffusiveState_def]
  have h1 : |Real.exp (-ω * t) * initDiffusiveState0 a f_in ω| ≤
      |initDiffusiveState0 a f_in ω| * Real.exp (c₁ * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : |uninitDiffusiveState f ω t| ≤ C / (c₁ + ω) * Real.exp (c₁ * t) := by
    have h := abs_uninitDiffusiveState_le_exp_div hC hcc₁ hc₁_pos hω ht hf.continuousOn hbound
    simpa [mul_div_right_comm] using h
  calc |Real.exp (-ω * t) * initDiffusiveState0 a f_in ω + uninitDiffusiveState f ω t|
      ≤ |Real.exp (-ω * t) * initDiffusiveState0 a f_in ω| + |uninitDiffusiveState f ω t| :=
        abs_add_le _ _
    _ ≤ |initDiffusiveState0 a f_in ω| * Real.exp (c₁ * t) +
        C / (c₁ + ω) * Real.exp (c₁ * t) := add_le_add h1 h2
    _ = (|initDiffusiveState0 a f_in ω| + C / (c₁ + ω)) * Real.exp (c₁ * t) := by ring

/-- Laplace transform of the initialized frequency-distributed state
$z(\omega, t)$ solving $\partial_t z(\omega, t) = -\omega z(\omega, t) + f(t)$:
$Z(\omega, s) = \frac{z(\omega, 0) + F(s)}{s + \omega}$ for $\omega > 0$ and $s > \max(c, 0)$. -/
theorem realLaplaceTransform_initDiffusiveState {a C c s ω : ℝ}
    (hs : max c 0 < s) (hω : 0 < ω) {f_in f : ℝ → ℝ}
    (hf : Continuous f) (hbound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initDiffusiveState a f_in f ω) s =
      (initDiffusiveState0 a f_in ω + realLaplaceTransform f s) / (s + ω) := by
  have hz_int := integrableOn_exp_neg_mul_initDiffusiveState (a := a) (f_in := f_in) hs hω hf hbound
  have hf_int := integrableOn_exp_neg_mul_of_exp_bound (lt_of_le_of_lt (le_max_left c 0) hs)
    hf.continuousOn hbound
  have hderiv_eq : deriv (initDiffusiveState a f_in f ω) =
      fun t ↦ -ω * initDiffusiveState a f_in f ω t + f t :=
    funext fun t ↦ (hasDerivAt_initDiffusiveState hf ω t).deriv
  have hz'_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * deriv (initDiffusiveState a f_in f ω) t) (Ioi 0) := by
    rw [hderiv_eq]
    have h1 : IntegrableOn
        (fun t : ℝ ↦ (-ω) * (Real.exp (-s * t) * initDiffusiveState a f_in f ω t)) (Ioi 0) :=
      hz_int.const_mul (-ω)
    refine IntegrableOn.congr_fun (h1.add hf_int)
      (fun t _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hcont : Continuous (initDiffusiveState a f_in f ω) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_initDiffusiveState hf ω t).continuousAt
  have hlap_d := realLaplaceTransform_deriv_of_tendsto
    (fun t _ ↦ (hasDerivAt_initDiffusiveState hf ω t).differentiableAt)
    (by
      have ht := (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
      rwa [initDiffusiveState_zero] at ht)
    hz_int hz'_int
  have hlap_rhs : realLaplaceTransform (deriv (initDiffusiveState a f_in f ω)) s =
      -ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s + realLaplaceTransform f s := by
    rw [hderiv_eq,
      realLaplaceTransform_add
        (IntegrableOn.congr_fun (hz_int.const_mul (-ω)) (fun _ _ ↦ by ring) measurableSet_Ioi)
        hf_int,
      realLaplaceTransform_const_mul]
  have hsω : s + ω ≠ 0 := by linarith [le_max_right c 0]
  rw [eq_div_iff hsω]
  linarith

/-- Laplace transform of the Caputo frequency-distributed state $z_C(\omega, t)$ driven by
$f^{(n)}$:
$Z_C(\omega, s) = \frac{z_C(\omega, 0) + s^n F(s) - \sum_{k=0}^{n-1} s^{n-1-k} f^{(k)}(0)}
{s + \omega}$. -/
theorem realLaplaceTransform_caputoDiffusiveState {n : ℕ} {a C c s ω : ℝ}
    (hs : max c 0 < s) (hω : 0 < ω) {f_in f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hbound : ∀ k ≤ n, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initDiffusiveState a (iteratedDeriv n f_in) (iteratedDeriv n f) ω) s =
      (initDiffusiveState0 a (iteratedDeriv n f_in) ω + s ^ n * realLaplaceTransform f s -
        ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0) / (s + ω) := by
  have hfn_cont : Continuous (iteratedDeriv n f) := hf.continuous_iteratedDeriv n le_rfl
  rw [realLaplaceTransform_initDiffusiveState hs hω hfn_cont (hbound n le_rfl)]
  have hint : ∀ k ≤ n, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * iteratedDeriv k f t)
      (Ioi 0) := fun k hk ↦
    integrableOn_exp_neg_mul_of_exp_bound (lt_of_le_of_lt (le_max_left c 0) hs)
      (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn (hbound k hk)
  rw [realLaplaceTransform_iteratedDeriv hf hint]
  ring

end Papers.arxiv_1811_11537
