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

public import Papers.arxiv_1811_11537.LaplaceCalculus

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Higher-Order Diffusive State Calculus and Differentiation Under the Integral Sign

Establishes the differential and integration-by-parts identities for the frequency-distributed
states of Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of the Initialized Riemann-Liouville
Derivatives and the Initialized Caputo Derivatives* (`arXiv:1811.11537v1`):

- higher-order time derivatives of `initDiffusiveState` from the ODE recursion
  $\partial_t z(\omega, t) = -\omega z(\omega, t) + f(t)$ (main.tex:340–346);
- one-step and $n$-fold integration by parts for the distributed initial condition
  `initDiffusiveState0` (Eqs. (15), (27), and (40));
- exact shift identity $\partial_t^k z_{RL}(\omega, t) = z^{(k)}(\omega, t)$ under matching
  boundary conditions at $t = -a$ and $t = 0$;
- continuity in $\omega$, uniform dominating bounds, differentiating under the diffusive
  integral sign, and right-hand limits at $t = 0^+$.

## Main declarations

- `Papers.arxiv_1811_11537.iteratedDeriv_initDiffusiveState_ode`
- `Papers.arxiv_1811_11537.initDiffusiveState0_deriv_ibp`,
  `Papers.arxiv_1811_11537.initDiffusiveState0_iteratedDeriv_ibp`
- `Papers.arxiv_1811_11537.iteratedDeriv_initDiffusiveState_eq_shift`
- `Papers.arxiv_1811_11537.continuous_initDiffusiveState_omega`,
  `Papers.arxiv_1811_11537.integrableOn_diffusiveKernel_mul_initDiffusiveState`,
  `Papers.arxiv_1811_11537.continuousOn_diffusiveIntegral`,
  `Papers.arxiv_1811_11537.hasDerivAt_diffusiveIntegral`,
  `Papers.arxiv_1811_11537.iteratedDeriv_initializedRLIntegral_eq_diffusive`,
  `Papers.arxiv_1811_11537.differentiableAt_iteratedDeriv_initializedRLIntegral`,
  `Papers.arxiv_1811_11537.tendsto_iteratedDeriv_initializedRLIntegral_zero`

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- §3.2 Eq. (15) (lines 183–189), §4.2 Eq. (27) (lines 270–276), §5.2 Eq. (40) (lines 396–401):
  `initDiffusiveState0_deriv_ibp`, `initDiffusiveState0_iteratedDeriv_ibp`.
- §5.1 high-order derivatives of $z_{RL}$ (lines 339–346): `iteratedDeriv_initDiffusiveState_ode`.
- §3.1 Eq. (7), §4.1 Eq. (21), §5.1 Eq. (33) boundary limits:
  `iteratedDeriv_initializedRLIntegral_eq_diffusive`,
  `tendsto_iteratedDeriv_initializedRLIntegral_zero`.

## Formalization Notes

In `arXiv:1811.11537v1`, line 340 writes $+f''(t)$ instead of $+f'(t)$ in the second-order
derivative of $z_{RL}(\omega, t)$, and Eqs. (15), (27), (40) drop boundary terms at $-a$ and
equate $f_{\mathrm{in}}^{(j)}(0) = f^{(j)}(0)$ without stating those conditions; see
`README.md#formalization-notes`.
-/

public section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

private lemma contDiff_one_iteratedDeriv {n k : ℕ} (hkn : k + 1 ≤ n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ 1 (iteratedDeriv k f) :=
  (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hf.of_le (by exact_mod_cast hkn))).2

/-! ### Higher-Order Derivatives and Integration by Parts for Diffusive States -/

/-- Exact ODE recursion for higher-order time derivatives of `initDiffusiveState`:
$\partial_t^k z(\omega, t) = (-\omega)^k z(\omega, t) + \sum_{j=0}^{k-1} (-\omega)^{k-1-j}
f^{(j)}(t)$ for all $k \le n$ when $f \in C^n(\mathbb{R})$. -/
theorem iteratedDeriv_initDiffusiveState_ode {n k : ℕ} (hkn : k ≤ n) {a : ℝ} {f_in f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (ω t : ℝ) :
    iteratedDeriv k (initDiffusiveState a f_in f ω) t =
      (-ω) ^ k * initDiffusiveState a f_in f ω t +
        ∑ j ∈ Finset.range k, (-ω) ^ (k - 1 - j) * iteratedDeriv j f t := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hfun : iteratedDeriv k (initDiffusiveState a f_in f ω) = fun s ↦
        (-ω) ^ k * initDiffusiveState a f_in f ω s +
          ∑ j ∈ Finset.range k, (-ω) ^ (k - 1 - j) * iteratedDeriv j f s :=
      funext (ih hkn')
    rw [iteratedDeriv_succ, hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ (-ω) ^ k * initDiffusiveState a f_in f ω s)
        ((-ω) ^ k * (-ω * initDiffusiveState a f_in f ω t + f t)) t :=
      (hasDerivAt_initDiffusiveState hf.continuous ω t).const_mul _
    have h2 : HasDerivAt
        (fun s : ℝ ↦ ∑ j ∈ Finset.range k, (-ω) ^ (k - 1 - j) * iteratedDeriv j f s)
        (∑ j ∈ Finset.range k, (-ω) ^ (k - 1 - j) * iteratedDeriv (j + 1) f t) t := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hd : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
        rw [iteratedDeriv_succ]
        exact (hf.differentiable_iteratedDeriv j
          (by exact_mod_cast (lt_of_lt_of_le hjlt hkn'))).differentiableAt.hasDerivAt
      exact hd.const_mul _
    rw [(h1.fun_add h2).deriv]
    have hsum_shift : ∑ j ∈ Finset.range (k + 1), (-ω) ^ (k - j) * iteratedDeriv j f t =
        (-ω) ^ k * f t +
          ∑ j ∈ Finset.range k, (-ω) ^ (k - 1 - j) * iteratedDeriv (j + 1) f t := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, iteratedDeriv_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k - (j + 1) = k - 1 - j by omega]
    simp only [Nat.add_sub_cancel]
    rw [hsum_shift, pow_succ]
    ring

/-- One-step integration by parts for the distributed initial state with explicit boundary terms:
$\int_{-a}^0 e^{\omega\tau} g'(\tau)\,\mathrm{d}\tau = g(0) - e^{-\omega a} g(-a) -
\omega \int_{-a}^0 e^{\omega\tau} g(\tau)\,\mathrm{d}\tau$. -/
theorem initDiffusiveState0_deriv_ibp (a ω : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    initDiffusiveState0 a (deriv g) ω =
      g 0 - Real.exp (-ω * a) * g (-a) - ω * initDiffusiveState0 a g ω := by
  rw [initDiffusiveState0_def, initDiffusiveState0_def]
  have hu : ∀ τ ∈ uIcc (-a) 0,
      HasDerivAt (fun x : ℝ ↦ Real.exp (ω * x)) (ω * Real.exp (ω * τ)) τ := fun τ _ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul ω).exp
  have hv : ∀ τ ∈ uIcc (-a) 0, HasDerivAt g (deriv g τ) τ := fun τ _ ↦
    (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hu' : IntervalIntegrable (fun τ : ℝ ↦ ω * Real.exp (ω * τ)) volume (-a) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hv' : IntervalIntegrable (deriv g) volume (-a) 0 :=
    (hg.continuous_deriv le_rfl).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [mul_zero, Real.exp_zero, one_mul] at hibp
  rw [hibp, show ω * (-a) = -ω * a by ring, ← intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_congr fun τ _ ↦ by ring

/-- $n$-fold integration by parts for the distributed initial state under the boundary and
interface matching conditions $f_{\mathrm{in}}^{(j)}(-a) = 0$ and
$f_{\mathrm{in}}^{(j)}(0) = f^{(j)}(0)$ for all $j < n$:
$z^{(k)}(\omega, 0) = \sum_{j=0}^{k-1} (-\omega)^{k-1-j} f^{(j)}(0) + (-\omega)^k z(\omega, 0)$
for every $k \le n$. -/
theorem initDiffusiveState0_iteratedDeriv_ibp {n k : ℕ} (hkn : k ≤ n) (a ω : ℝ)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in)
    (h_left : ∀ j < n, iteratedDeriv j f_in (-a) = 0)
    (h_match : ∀ j < n, iteratedDeriv j f_in 0 = iteratedDeriv j f 0) :
    initDiffusiveState0 a (iteratedDeriv k f_in) ω =
      (∑ j ∈ Finset.range k, (-ω) ^ (k - 1 - j) * iteratedDeriv j f 0) +
        (-ω) ^ k * initDiffusiveState0 a f_in ω := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hkn' : k < n := Nat.lt_of_succ_le hkn
    have hcd1 : ContDiff ℝ 1 (iteratedDeriv k f_in) := contDiff_one_iteratedDeriv hkn hf_in
    have hstep : initDiffusiveState0 a (iteratedDeriv (k + 1) f_in) ω =
        iteratedDeriv k f 0 - ω * initDiffusiveState0 a (iteratedDeriv k f_in) ω := by
      rw [iteratedDeriv_succ, initDiffusiveState0_deriv_ibp a ω hcd1,
        h_left k hkn', h_match k hkn', mul_zero, sub_zero]
    rw [hstep, ih hkn'.le, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, mul_add, Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range k, ω * ((-ω) ^ (k - 1 - j) * iteratedDeriv j f 0) =
        -(∑ j ∈ Finset.range k, (-ω) ^ (k - j) * iteratedDeriv j f 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hexp : k - 1 - j + 1 = k - j := by omega
      rw [← hexp, pow_succ]
      ring
    rw [hsum, pow_succ]
    ring

/-- Exact derivative shift identity: under matching conditions $f_{\mathrm{in}}^{(j)}(-a) = 0$ and
$f_{\mathrm{in}}^{(j)}(0) = f^{(j)}(0)$ for all $j < n$, differentiating `initDiffusiveState` $k$
times shifts both history and forcing to their $k$-th derivatives:
$\partial_t^k z(\omega, t) = z^{(k)}(\omega, t)$ for all $k \le n$ and $t \in \mathbb{R}$. -/
theorem iteratedDeriv_initDiffusiveState_eq_shift {n k : ℕ} (hkn : k ≤ n) (a ω t : ℝ)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ j < n, iteratedDeriv j f_in (-a) = 0)
    (h_match : ∀ j < n, iteratedDeriv j f_in 0 = iteratedDeriv j f 0) :
    iteratedDeriv k (initDiffusiveState a f_in f ω) t =
      initDiffusiveState a (iteratedDeriv k f_in) (iteratedDeriv k f) ω t := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hkn' : k < n := Nat.lt_of_succ_le hkn
    have hfun : iteratedDeriv k (initDiffusiveState a f_in f ω) =
        initDiffusiveState a (iteratedDeriv k f_in) (iteratedDeriv k f) ω :=
      funext (ih hkn'.le)
    rw [iteratedDeriv_succ, hfun]
    have hfk_cont : Continuous (iteratedDeriv k f) :=
      hf.continuous_iteratedDeriv k (by exact_mod_cast hkn'.le)
    rw [(hasDerivAt_initDiffusiveState hfk_cont ω t).deriv]
    have hcd1_in : ContDiff ℝ 1 (iteratedDeriv k f_in) := contDiff_one_iteratedDeriv hkn hf_in
    have hcd1_f : ContDiff ℝ 1 (iteratedDeriv k f) := contDiff_one_iteratedDeriv hkn hf
    have hibp_in : initDiffusiveState0 a (iteratedDeriv (k + 1) f_in) ω =
        iteratedDeriv k f 0 - ω * initDiffusiveState0 a (iteratedDeriv k f_in) ω := by
      rw [iteratedDeriv_succ, initDiffusiveState0_deriv_ibp a ω hcd1_in,
        h_left k hkn', h_match k hkn', mul_zero, sub_zero]
    have hibp_f : uninitDiffusiveState (iteratedDeriv (k + 1) f) ω t =
        iteratedDeriv k f t - Real.exp (-ω * t) * iteratedDeriv k f 0 -
          ω * uninitDiffusiveState (iteratedDeriv k f) ω t := by
      rw [uninitDiffusiveState_eq_exp_mul, uninitDiffusiveState_eq_exp_mul, iteratedDeriv_succ]
      have hu : ∀ τ ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ ↦ Real.exp (ω * x)) (ω * Real.exp (ω * τ)) τ := fun τ _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul ω).exp
      have hv : ∀ τ ∈ uIcc (0 : ℝ) t,
          HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) τ) τ := fun τ _ ↦
        (hcd1_f.differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hu' : IntervalIntegrable (fun τ : ℝ ↦ ω * Real.exp (ω * τ)) volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hv' : IntervalIntegrable (deriv (iteratedDeriv k f)) volume 0 t :=
        (hcd1_f.continuous_deriv le_rfl).intervalIntegrable _ _
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
      simp only [mul_zero, Real.exp_zero, one_mul] at h1
      have hcongr : ∫ τ in (0 : ℝ)..t, ω * Real.exp (ω * τ) * iteratedDeriv k f τ =
          ω * ∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * iteratedDeriv k f τ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun τ _ ↦ by ring
      rw [h1, hcongr]
      have hexp : Real.exp (-ω * t) * Real.exp (ω * t) = 1 := by
        rw [← Real.exp_add, show -ω * t + ω * t = 0 by ring, Real.exp_zero]
      calc Real.exp (-ω * t) * (Real.exp (ω * t) * iteratedDeriv k f t - iteratedDeriv k f 0 -
              ω * ∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * iteratedDeriv k f τ)
          = (Real.exp (-ω * t) * Real.exp (ω * t)) * iteratedDeriv k f t -
              Real.exp (-ω * t) * iteratedDeriv k f 0 -
              ω * (Real.exp (-ω * t) *
                ∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * iteratedDeriv k f τ) := by ring
        _ = iteratedDeriv k f t - Real.exp (-ω * t) * iteratedDeriv k f 0 -
              ω * (Real.exp (-ω * t) *
                ∫ τ in (0 : ℝ)..t, Real.exp (ω * τ) * iteratedDeriv k f τ) := by
            rw [hexp, one_mul]
    rw [initDiffusiveState_def, initDiffusiveState_def, hibp_in, hibp_f]
    ring

/-! ### Differentiating Under the Diffusive Integral Sign and Right Continuity -/

private lemma abs_uninitDiffusiveState_le_min_inv {f : ℝ → ℝ} {T M ω t : ℝ}
    (hM : 0 ≤ M) (hω : 0 < ω) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hbound : ∀ τ ∈ Icc 0 T, |f τ| ≤ M) :
    |uninitDiffusiveState f ω t| ≤ M * min T ω⁻¹ := by
  rw [uninitDiffusiveState_def]
  have hexp_cont : Continuous (fun τ : ℝ ↦ Real.exp (-ω * (t - τ))) := by fun_prop
  have hint_f : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-ω * (t - τ)) * f τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    exact (hexp_cont.continuousOn.mul (hf.mono (Icc_subset_Icc_right htT))).integrableOn_Icc
  have hint_M : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-ω * (t - τ)) * M) volume 0 t :=
    (hexp_cont.mul continuous_const).intervalIntegrable _ _
  have habs : |∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * f τ| ≤
      ∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * M := by
    calc |∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * f τ|
        ≤ ∫ τ in (0 : ℝ)..t, |Real.exp (-ω * (t - τ)) * f τ| :=
          intervalIntegral.abs_integral_le_integral_abs ht0
      _ ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * M := by
          refine intervalIntegral.integral_mono_on ht0 hint_f.abs hint_M fun τ hτ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hbound τ ⟨hτ.1, hτ.2.trans htT⟩) (Real.exp_pos _).le
  refine habs.trans ?_
  rw [mul_min_of_nonneg _ _ hM, le_min_iff]
  constructor
  · have hle1 : ∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * M ≤ ∫ _ in (0 : ℝ)..t, M := by
      refine intervalIntegral.integral_mono_on ht0 hint_M intervalIntegrable_const fun τ hτ ↦ ?_
      have hexp1 : Real.exp (-ω * (t - τ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hτ.2])
      nlinarith
    have hval : (∫ _ in (0 : ℝ)..t, M) = t * M := by simp
    rw [hval] at hle1
    nlinarith
  · have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ Real.exp (-ω * (t - x)) * (M * ω⁻¹))
          (Real.exp (-ω * (t - τ)) * M) τ := by
      intro τ _
      have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) τ := by
        simpa using (hasDerivAt_const τ t).fun_sub (hasDerivAt_id τ)
      have hd1 : HasDerivAt (fun x : ℝ ↦ -ω * (t - x)) ω τ := by
        simpa using hsub.const_mul (-ω)
      convert (hd1.exp).mul_const (M * ω⁻¹) using 1
      field_simp [hω.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_M]
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
    have hnn : 0 ≤ Real.exp (-ω * (t - 0)) * (M * ω⁻¹) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hM (inv_nonneg.mpr hω.le))
    linarith

/-- Continuity in the frequency variable $\omega \mapsto z(\omega, t)$ for fixed
$t \in \mathbb{R}$. -/
theorem continuous_initDiffusiveState_omega {a t : ℝ} (ha : 0 ≤ a)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : Continuous f) :
    Continuous (fun ω : ℝ ↦ initDiffusiveState a f_in f ω t) := by
  have h1 : Continuous (fun ω : ℝ ↦ initDiffusiveState0 a f_in ω) := by
    have heq : (fun ω : ℝ ↦ initDiffusiveState0 a f_in ω) =
        fun ω ↦ ∫ τ in Ioo (-a) 0, Real.exp (ω * τ) * f_in τ := by
      ext ω
      rw [initDiffusiveState0_def, intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo]
    rw [heq]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_in
    refine continuous_iff_continuousAt.mpr fun ω₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ Real.exp ((|ω₀| + 1) * a) * max M 0)
      ?_ ?_ (integrableOn_const (by simp)) ?_
    · refine Eventually.of_forall fun ω ↦ ?_
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((hf_in.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    · filter_upwards [Metric.ball_mem_nhds ω₀ one_pos] with ω hω
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hω_le : |ω| ≤ |ω₀| + 1 := by
        have hdist : |ω - ω₀| < 1 := by simpa [Real.dist_eq] using hω
        have htri := abs_add_le (ω - ω₀) ω₀
        rw [sub_add_cancel] at htri
        linarith
      have hτ_le : |τ| ≤ a := abs_le.mpr ⟨hτ.1.le, by linarith [hτ.2]⟩
      have hexp_le : Real.exp (ω * τ) ≤ Real.exp ((|ω₀| + 1) * a) := by
        refine Real.exp_le_exp.mpr ?_
        calc ω * τ ≤ |ω * τ| := le_abs_self _
          _ = |ω| * |τ| := abs_mul _ _
          _ ≤ (|ω₀| + 1) * a := mul_le_mul hω_le hτ_le (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp_le ((hM τ (Ioo_subset_Icc_self hτ)).trans (le_max_left _ _))
        (abs_nonneg _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
      exact (Continuous.continuousAt (by fun_prop))
  have h2 : Continuous (fun ω : ℝ ↦ uninitDiffusiveState f ω t) := by
    have heq : (fun ω : ℝ ↦ uninitDiffusiveState f ω t) =
        fun ω ↦ ∫ τ in (0 : ℝ)..t, Real.exp (-ω * (t - τ)) * f τ :=
      funext fun ω ↦ uninitDiffusiveState_def f ω t
    rw [heq]
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s := uIcc (0 : ℝ) t)
      hf.continuousOn
    refine continuous_iff_continuousAt.mpr fun ω₀ ↦ ?_
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ ↦ Real.exp ((|ω₀| + 1) * |t|) * max M 0) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun ω ↦
        (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards [Metric.ball_mem_nhds ω₀ one_pos] with ω hω
      refine Eventually.of_forall fun τ hτ ↦ ?_
      have hω_le : |ω| ≤ |ω₀| + 1 := by
        have hdist : |ω - ω₀| < 1 := by simpa [Real.dist_eq] using hω
        have htri := abs_add_le (ω - ω₀) ω₀
        rw [sub_add_cancel] at htri
        linarith
      have hτ_mem : τ ∈ uIcc (0 : ℝ) t := uIoc_subset_uIcc hτ
      have hsub_le : |t - τ| ≤ |t| := by
        rcases le_total 0 t with ht0 | ht0
        · rw [uIcc_of_le ht0] at hτ_mem
          rw [abs_of_nonneg (sub_nonneg.mpr hτ_mem.2), abs_of_nonneg ht0]; linarith [hτ_mem.1]
        · rw [uIcc_of_ge ht0] at hτ_mem
          rw [abs_of_nonpos (sub_nonpos.mpr hτ_mem.1), abs_of_nonpos ht0]; linarith [hτ_mem.2]
      have hexp_le : Real.exp (-ω * (t - τ)) ≤ Real.exp ((|ω₀| + 1) * |t|) := by
        refine Real.exp_le_exp.mpr ?_
        calc -ω * (t - τ) ≤ |-ω * (t - τ)| := le_abs_self _
          _ = |ω| * |t - τ| := by rw [abs_mul, abs_neg]
          _ ≤ (|ω₀| + 1) * |t| := mul_le_mul hω_le hsub_le (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hexp_le ((hM τ hτ_mem).trans (le_max_left _ _))
        (abs_nonneg _) (Real.exp_pos _).le
    · refine Eventually.of_forall fun τ _ ↦ ?_
      have hc : Continuous (fun ω : ℝ ↦ Real.exp (-ω * (t - τ)) * f τ) := by fun_prop
      exact hc.continuousAt
  have hfun : (fun ω : ℝ ↦ initDiffusiveState a f_in f ω t) =
      fun ω ↦ Real.exp (-ω * t) * initDiffusiveState0 a f_in ω + uninitDiffusiveState f ω t :=
    funext fun ω ↦ initDiffusiveState_def a f_in f ω t
  rw [hfun]
  exact ((Continuous.mul (by fun_prop) h1).add h2)

/-- Uniform dominating bound for $\mu_\beta(\omega) z(\omega, t)$ on $t \in [0, T]$. -/
private lemma exists_diffusive_dominator {β a T : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 ≤ a) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Icc 0 T)) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ ω > 0, ∀ t ∈ Icc 0 T, ‖diffusiveKernel β ω * initDiffusiveState a f_in f ω t‖ ≤ B ω := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_in
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M : ℝ := max M₁ 0 + max M₂ 0
  let C : ℝ := max a T
  have hC : 0 ≤ C := le_trans ha (le_max_left _ _)
  refine ⟨fun ω ↦ M * (diffusiveKernel β ω * min C ω⁻¹),
    (integrableOn_diffusiveKernel_mul_min_inv hβ0 hβ1 hC).const_mul M, fun ω hω t ht ↦ ?_⟩
  have hμ_nn : 0 ≤ diffusiveKernel β ω := diffusiveKernel_nonneg hβ0 hβ1 hω
  have h1 : |Real.exp (-ω * t) * initDiffusiveState0 a f_in ω| ≤ max M₁ 0 * min C ω⁻¹ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-ω * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hi := abs_initDiffusiveState0_le ha (le_max_right M₁ 0) hω hf_in
      fun τ hτ ↦ (hM₁ τ hτ).trans (le_max_left _ _)
    calc Real.exp (-ω * t) * |initDiffusiveState0 a f_in ω|
        ≤ 1 * (max M₁ 0 * min a ω⁻¹) :=
          mul_le_mul he1 hi (abs_nonneg _) zero_le_one
      _ = max M₁ 0 * min a ω⁻¹ := one_mul _
      _ ≤ max M₁ 0 * min C ω⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_min_right _ (le_max_left a T)) (le_max_right _ _)
  have h2 : |uninitDiffusiveState f ω t| ≤ max M₂ 0 * min C ω⁻¹ := by
    have hu := abs_uninitDiffusiveState_le_min_inv (le_max_right M₂ 0) hω ht.1 ht.2 hf
      fun τ hτ ↦ (hM₂ τ hτ).trans (le_max_left _ _)
    exact hu.trans (mul_le_mul_of_nonneg_left (min_le_min_right _ (le_max_right a T))
      (le_max_right _ _))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ_nn, initDiffusiveState_def]
  calc diffusiveKernel β ω *
        |Real.exp (-ω * t) * initDiffusiveState0 a f_in ω + uninitDiffusiveState f ω t|
      ≤ diffusiveKernel β ω * (max M₁ 0 * min C ω⁻¹ + max M₂ 0 * min C ω⁻¹) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hμ_nn
    _ = M * (diffusiveKernel β ω * min C ω⁻¹) := by dsimp [M]; ring

/-- Integrability of $\omega \mapsto \mu_\beta(\omega) z(\omega, t)$ on $(0, \infty)$ for all
$t \ge 0$ (including $t = 0$). -/
theorem integrableOn_diffusiveKernel_mul_initDiffusiveState {β a t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 ≤ a) (ht : 0 ≤ t) {f_in f : ℝ → ℝ}
    (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : Continuous f) :
    IntegrableOn (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState a f_in f ω t) (Ioi 0) := by
  obtain ⟨B, hB_int, hB⟩ := exists_diffusive_dominator (T := t) hβ0 hβ1 ha hf_in hf.continuousOn
  have hmeas : AEStronglyMeasurable
      (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState a f_in f ω t)
      (volume.restrict (Ioi 0)) :=
    ((continuousOn_diffusiveKernel β).aestronglyMeasurable measurableSet_Ioi).mul
      (continuous_initDiffusiveState_omega ha hf_in hf).aestronglyMeasurable
  refine hB_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
  exact hB ω hω t ⟨ht, le_rfl⟩

/-- Continuity on $[0, \infty)$ of the diffusive integral
$t \mapsto \int_0^\infty \mu_\beta(\omega) z(\omega, t)\,\mathrm{d}\omega$. -/
theorem continuousOn_diffusiveIntegral {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : Continuous f) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω * initDiffusiveState a f_in f ω t)
      (Ici 0) := by
  intro t₀ _
  have ht₀_lt : t₀ < t₀ + 1 := by linarith
  obtain ⟨B, hB_int, hB⟩ := exists_diffusive_dominator (T := t₀ + 1) hβ0 hβ1 ha
    hf_in hf.continuousOn
  have hmem : Icc 0 (t₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t₀ + 1), isOpen_Iio, ht₀_lt, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  refine continuousWithinAt_of_dominated (bound := B) ?_ ?_ hB_int ?_
  · refine Eventually.of_forall fun t ↦
      ((continuousOn_diffusiveKernel β).aestronglyMeasurable measurableSet_Ioi).mul
        (continuous_initDiffusiveState_omega ha hf_in hf).aestronglyMeasurable
  · filter_upwards [hmem] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    exact hB ω hω t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
    have hcont_t : Continuous (fun t : ℝ ↦ initDiffusiveState a f_in f ω t) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_initDiffusiveState hf ω t).continuousAt
    exact (continuous_const.mul hcont_t).continuousWithinAt

/-- Differentiating under the diffusive integral sign on $(0, \infty)$ when
$f_{\mathrm{in}}(-a) = 0$ and $f_{\mathrm{in}}(0) = f(0)$. -/
theorem hasDerivAt_diffusiveIntegral {β a t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a)
    (ht : 0 < t) {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ 1 f_in) (hf : ContDiff ℝ 1 f)
    (h_left : f_in (-a) = 0) (h_match : f_in 0 = f 0) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω * initDiffusiveState a f_in f ω u)
      (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel β ω * initDiffusiveState a (deriv f_in) (deriv f) ω t) t := by
  obtain ⟨B, hB_int, hB⟩ := exists_diffusive_dominator (T := 2 * t) hβ0 hβ1 ha
    (hf_in.continuous_deriv le_rfl).continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  have hs : Ioo (0 : ℝ) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds ht (by linarith)
  have hdiff_shift : ∀ ω u, HasDerivAt (fun x ↦ initDiffusiveState a f_in f ω x)
      (initDiffusiveState a (deriv f_in) (deriv f) ω u) u := by
    intro ω u
    have h1 := hasDerivAt_initDiffusiveState (a := a) (f_in := f_in) hf.continuous ω u
    have h2 : deriv (initDiffusiveState a f_in f ω) u =
        initDiffusiveState a (deriv f_in) (deriv f) ω u := by
      have h := iteratedDeriv_initDiffusiveState_eq_shift (n := 1) (k := 1) le_rfl a ω u hf_in hf
        (fun j hj ↦ by interval_cases j; simpa using h_left)
        (fun j hj ↦ by interval_cases j; simpa using h_match)
      simpa only [iteratedDeriv_one] using h
    rw [← h2, h1.deriv]
    exact h1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun u ω ↦ diffusiveKernel β ω * initDiffusiveState a f_in f ω u)
    (F' := fun u ω ↦ diffusiveKernel β ω * initDiffusiveState a (deriv f_in) (deriv f) ω u)
    hs ?_ ?_ ?_ ?_ hB_int ?_).2
  · refine Eventually.of_forall fun u ↦
      ((continuousOn_diffusiveKernel β).aestronglyMeasurable measurableSet_Ioi).mul
        (continuous_initDiffusiveState_omega ha hf_in.continuous.continuousOn
          hf.continuous).aestronglyMeasurable
  · exact integrableOn_diffusiveKernel_mul_initDiffusiveState hβ0 hβ1 ha ht.le
      hf_in.continuous.continuousOn hf.continuous
  · exact ((continuousOn_diffusiveKernel β).aestronglyMeasurable measurableSet_Ioi).mul
      (continuous_initDiffusiveState_omega ha
        (hf_in.continuous_deriv le_rfl).continuousOn
        (hf.continuous_deriv le_rfl)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω u hu
    exact hB ω hω u ⟨hu.1.le, hu.2.le⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _ u _
    exact (hdiff_shift ω u).const_mul (diffusiveKernel β ω)

/-- Higher-order derivative under the diffusive integral sign: for $k \le n$ and $t > 0$,
$\frac{\mathrm{d}^k}{\mathrm{d}t^k} {}_0 D_t^{-\beta} f(t) =
\int_0^\infty \mu_\beta(\omega) z^{(k)}(\omega, t)\,\mathrm{d}\omega$. -/
theorem iteratedDeriv_initializedRLIntegral_eq_diffusive {n k : ℕ} (hkn : k ≤ n)
    {β a t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ j < n, iteratedDeriv j f_in (-a) = 0)
    (h_match : ∀ j < n, iteratedDeriv j f_in 0 = iteratedDeriv j f 0) :
    iteratedDeriv k (initializedRLIntegral β a f_in f) t =
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω *
        initDiffusiveState a (iteratedDeriv k f_in) (iteratedDeriv k f) ω t := by
  induction k generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact lemma2_init_diffusive_repr_state hβ0 hβ1 ha ht hf_in.continuous.continuousOn
      hf.continuous.continuousOn
  | succ k ih =>
    have hkn' : k < n := Nat.lt_of_succ_le hkn
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (initializedRLIntegral β a f_in f) =ᶠ[𝓝 t]
        fun u ↦ ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω *
          initDiffusiveState a (iteratedDeriv k f_in) (iteratedDeriv k f) ω u := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact ih hkn'.le hu
    rw [hev.deriv_eq]
    have hcd1_in : ContDiff ℝ 1 (iteratedDeriv k f_in) := contDiff_one_iteratedDeriv hkn hf_in
    have hcd1_f : ContDiff ℝ 1 (iteratedDeriv k f) := contDiff_one_iteratedDeriv hkn hf
    have hd := hasDerivAt_diffusiveIntegral hβ0 hβ1 ha ht hcd1_in hcd1_f
      (h_left k hkn') (h_match k hkn')
    simpa only [iteratedDeriv_succ] using hd.deriv

/-- Differentiability on $(0, \infty)$ of `iteratedDeriv k (initializedRLIntegral β a f_in f)`
for all $k < n$. -/
theorem differentiableAt_iteratedDeriv_initializedRLIntegral {n k : ℕ} (hkn : k < n)
    {β a t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ j < n, iteratedDeriv j f_in (-a) = 0)
    (h_match : ∀ j < n, iteratedDeriv j f_in 0 = iteratedDeriv j f 0) :
    DifferentiableAt ℝ (iteratedDeriv k (initializedRLIntegral β a f_in f)) t := by
  have hev : iteratedDeriv k (initializedRLIntegral β a f_in f) =ᶠ[𝓝 t]
      fun u ↦ ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω *
        initDiffusiveState a (iteratedDeriv k f_in) (iteratedDeriv k f) ω u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact iteratedDeriv_initializedRLIntegral_eq_diffusive hkn.le hβ0 hβ1 ha hu hf_in hf
      h_left h_match
  have hcd1_in : ContDiff ℝ 1 (iteratedDeriv k f_in) := contDiff_one_iteratedDeriv hkn hf_in
  have hcd1_f : ContDiff ℝ 1 (iteratedDeriv k f) := contDiff_one_iteratedDeriv hkn hf
  exact (hasDerivAt_diffusiveIntegral hβ0 hβ1 ha ht hcd1_in hcd1_f
    (h_left k hkn) (h_match k hkn)).differentiableAt.congr_of_eventuallyEq hev

/-- Right-hand limit at $t = 0^+$ of $\frac{\mathrm{d}^k}{\mathrm{d}t^k} {}_0 D_t^{-\beta} f(t)$,
yielding the initial-time boundary values for the higher-order Laplace transform derivative rule:
$\lim_{t \to 0^+} \frac{\mathrm{d}^k}{\mathrm{d}t^k} {}_0 D_t^{-\beta} f(t) =
\int_0^\infty \mu_\beta(\omega) \partial_t^k z_{RL}(\omega, 0)\,\mathrm{d}\omega$. -/
theorem tendsto_iteratedDeriv_initializedRLIntegral_zero {n k : ℕ} (hkn : k ≤ n)
    {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ j < n, iteratedDeriv j f_in (-a) = 0)
    (h_match : ∀ j < n, iteratedDeriv j f_in 0 = iteratedDeriv j f 0) :
    Tendsto (iteratedDeriv k (initializedRLIntegral β a f_in f)) (𝓝[>] 0)
      (𝓝 (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel β ω * iteratedDeriv k (initDiffusiveState a f_in f ω) 0)) := by
  have hcont := continuousOn_diffusiveIntegral hβ0 hβ1 ha
    (hf_in.continuous_iteratedDeriv k (by exact_mod_cast hkn)).continuousOn
    (hf.continuous_iteratedDeriv k (by exact_mod_cast hkn))
  have htend : Tendsto
      (fun t : ℝ ↦ ∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω *
        initDiffusiveState a (iteratedDeriv k f_in) (iteratedDeriv k f) ω t)
      (𝓝[>] 0)
      (𝓝 (∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω *
        initDiffusiveState a (iteratedDeriv k f_in) (iteratedDeriv k f) ω 0)) :=
    (hcont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have heq : (∫ ω in Ioi (0 : ℝ), diffusiveKernel β ω *
        initDiffusiveState a (iteratedDeriv k f_in) (iteratedDeriv k f) ω 0) =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel β ω * iteratedDeriv k (initDiffusiveState a f_in f ω) 0 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
    rw [iteratedDeriv_initDiffusiveState_eq_shift hkn a ω 0 hf_in hf h_left h_match]
  rw [← heq]
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (iteratedDeriv_initializedRLIntegral_eq_diffusive hkn hβ0 hβ1 ha ht hf_in hf
    h_left h_match).symm

end Papers.arxiv_1811_11537
