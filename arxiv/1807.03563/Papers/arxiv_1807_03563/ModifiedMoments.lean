module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Carlotta Giannelli, Tadej
   Kanduc, Maria Lucia Sampoli, Alessandra Sestini, "An adaptive IGA-BEM with hierarchical
   B-splines based on quasi-interpolation quadrature schemes", arXiv:1807.03563 (v1),
   https://arxiv.org/abs/1807.03563, DOI: https://doi.org/10.1002/nme.5990. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_03563.KernelSplitting

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Analytical Modified Moments and Cox–de Boor Recurrence (`arXiv:1807.03563v1`)

Formalizes Section 4.4 (`Quadrature.tex:203–256`) on B-spline modified moments for weakly singular
and nearly singular logarithmic boundary integrals across open and closed boundary curves:

1. **Modified moments and Cox–de Boor moment recurrence (`Quadrature.tex:203–212`)**:
   * B-spline modified moments $\mu_r^{(i)}(s) = \int_{c_1}^{c_2} K_2(s, t) \,
     B_{r, p+d}^{(\boldsymbol{\tau}_\Pi)}(t) \, dt$ (`modifiedMoment`, `\eqref{modmom}`), matrix
     $M^{(i,j)}$ (`modifiedMomentMatrix`), monomial logarithmic moments
     $I_{K_2}(t^k \chi_{[c_1, c_2]}, s)$ (`monomialLogIntegral`), and monomial-weighted B-spline
     moments (`bsplineMonomialMoment`).
   * Exact a.e. bridge `modifiedMoment_eq_bsplineMonomialMoment_zero` at $k = 0$, degree-$0$ base
     evaluation `bsplineMonomialMoment_zero` reducing to `monomialLogIntegral` when
     $[t_r, t_{r+1}] \subseteq [c_1, c_2]$, and degree-$(q + 1)$ linear recurrence
     `bsplineMonomialMoment_succ` derived by integrating the Cox–de Boor recursion against
     $K_2(s, \tau) \, \tau^k$.
2. **Exact analytical monomial moments (`Quadrature.tex:214–232`)**:
   * Antiderivative $F_j(z) = \frac{z^{j+1}}{j + 1}(\log|z| - \frac{1}{j + 1})$
     (`logPowPrimitive`) and improper-integral evaluation
     $\int_u^v \log|z| \, z^j \, dz = F_j(v) - F_j(u)$ for all $u, v \in \mathbb{R}$
     (`integral_log_abs_mul_pow`).
   * Repaired open-curve closed-form formula `monomialLogIntegral_open_eq_sum` (with inner
     summation exponent $j + 1$ in `\eqref{eqn:momentsValues}`), closed-curve plus/minus shifted
     identities `integral_log_closed_plus_mul_pow` and `integral_log_closed_minus_mul_pow`
     (`\eqref{eqn:momentsValues2}`), and three-part decomposition
     `monomialLogIntegral_closed_eq_add_three`.
3. **Translation invariance (`Quadrature.tex:255`)**:
   * Shifted knot vector `shiftKnotVector` and shift invariance of individual moments
     (`modifiedMoment_shiftKnotVector`) and of the modified-moment matrix
     $M^{(i', j')} = M^{(i, j)}$ (`modifiedMomentMatrix_shiftKnotVector`).

## Main declarations

* `Papers.«arxiv-1807.03563».modifiedMoment`, `Papers.«arxiv-1807.03563».modifiedMomentMatrix`
* `Papers.«arxiv-1807.03563».monomialLogIntegral`,
  `Papers.«arxiv-1807.03563».bsplineMonomialMoment`,
  `Papers.«arxiv-1807.03563».modifiedMoment_eq_bsplineMonomialMoment_zero`,
  `Papers.«arxiv-1807.03563».bsplineMonomialMoment_zero`,
  `Papers.«arxiv-1807.03563».bsplineMonomialMoment_succ`
* `Papers.«arxiv-1807.03563».logPowPrimitive`,
  `Papers.«arxiv-1807.03563».integral_log_abs_mul_pow`,
  `Papers.«arxiv-1807.03563».monomialLogIntegral_open_eq_sum`,
  `Papers.«arxiv-1807.03563».integral_log_closed_plus_mul_pow`,
  `Papers.«arxiv-1807.03563».integral_log_closed_minus_mul_pow`,
  `Papers.«arxiv-1807.03563».monomialLogIntegral_closed_eq_add_three`
* `Papers.«arxiv-1807.03563».shiftKnotVector`,
  `Papers.«arxiv-1807.03563».modifiedMoment_shiftKnotVector`,
  `Papers.«arxiv-1807.03563».modifiedMomentMatrix_shiftKnotVector`

## Source correspondence

* `Quadrature.tex` (`arXiv:1807.03563v1`, lines 203–256):
  `\eqref{modmom}`, Cox–de Boor modified-moment recurrence, `\eqref{eqn:momentsValues}`,
  `\eqref{eqn:newDistSplit}`, `\eqref{eqn:momentsValues2}`, modified-moment matrix $M^{(i,j)}$,
  and translation invariance.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped BigOperators Interval Real

namespace Papers.arxiv_1807_03563

/-! ### 1. Modified Moments and Monomial Logarithmic Integrals (`Quadrature.tex:203–212`) -/

/-- B-spline modified moment $\mu_r^{(i)}(s) := \int_{c_1}^{c_2} K_2(s, t) \,
B_{r, p+d}^{(\boldsymbol{\tau}_\Pi)}(t) \, dt$ on a local product knot vector $\Xi_{\mathrm{prod}}$
(`\eqref{modmom}`). -/
noncomputable def modifiedMoment (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  ∫ t in c₁..c₂, singularSplitKernel isClosed a b s t * BSpline.clampedBasisFun Ξ_prod r t

theorem modifiedMoment_def (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ : ℝ) (r : ℕ) (s : ℝ) :
    modifiedMoment isClosed a b Ξ_prod c₁ c₂ r s =
      ∫ t in c₁..c₂,
        singularSplitKernel isClosed a b s t * BSpline.clampedBasisFun Ξ_prod r t := by rfl

@[simp, grind =]
theorem modifiedMoment_apply (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ : ℝ) (r : ℕ) (s : ℝ) :
    modifiedMoment isClosed a b Ξ_prod c₁ c₂ r s =
      ∫ t in c₁..c₂,
        singularSplitKernel isClosed a b s t * BSpline.clampedBasisFun Ξ_prod r t := by rfl

/-- Modified-moment matrix $(M^{(i,j)})_{k, r} := \mu_r^{(j)}(\tau_k^{(i)})$ evaluated at
quadrature nodes $\tau$ (`Quadrature.tex:252`). -/
noncomputable def modifiedMomentMatrix {ι : Type*} (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ : ℝ) (τ : ι → ℝ) :
    Matrix ι (Fin Ξ_prod.numBasis) ℝ :=
  Matrix.of fun k r ↦ modifiedMoment isClosed a b Ξ_prod c₁ c₂ r.val (τ k)

theorem modifiedMomentMatrix_def {ι : Type*} (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ : ℝ) (τ : ι → ℝ) :
    modifiedMomentMatrix isClosed a b Ξ_prod c₁ c₂ τ =
      Matrix.of fun k r ↦ modifiedMoment isClosed a b Ξ_prod c₁ c₂ r.val (τ k) := by rfl

@[simp, grind =]
theorem modifiedMomentMatrix_apply {ι : Type*} (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ : ℝ) (τ : ι → ℝ)
    (k : ι) (r : Fin Ξ_prod.numBasis) :
    modifiedMomentMatrix isClosed a b Ξ_prod c₁ c₂ τ k r =
      modifiedMoment isClosed a b Ξ_prod c₁ c₂ r.val (τ k) := by rfl

/-- Monomial logarithmic moment $I_{K_2}(t^k \chi_{[c_1, c_2]}, s) := \int_{c_1}^{c_2}
K_2(s, t) \, t^k \, dt$ seeding the Cox–de Boor modified-moment recurrence
(`Quadrature.tex:210`). -/
noncomputable def monomialLogIntegral (isClosed : Bool) (a b c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∫ t in c₁..c₂, singularSplitKernel isClosed a b s t * t ^ k

theorem monomialLogIntegral_def (isClosed : Bool) (a b c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) :
    monomialLogIntegral isClosed a b c₁ c₂ k s =
      ∫ t in c₁..c₂, singularSplitKernel isClosed a b s t * t ^ k := by rfl

@[simp, grind =]
theorem monomialLogIntegral_apply (isClosed : Bool) (a b c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) :
    monomialLogIntegral isClosed a b c₁ c₂ k s =
      ∫ t in c₁..c₂, singularSplitKernel isClosed a b s t * t ^ k := by rfl

/-! ### 2. Exact Analytical Monomial Moments (`Quadrature.tex:214–232`) -/

/-- Antiderivative $F_j(z) := \frac{z^{j+1}}{j + 1} \left(\log|z| - \frac{1}{j + 1}\right)$ of
$z \mapsto \log|z| \, z^j$, vanishing continuously at $z = 0$. -/
noncomputable def logPowPrimitive (j : ℕ) (z : ℝ) : ℝ :=
  z ^ (j + 1) / (j + 1 : ℝ) * (Real.log |z| - 1 / (j + 1 : ℝ))

theorem logPowPrimitive_def (j : ℕ) (z : ℝ) :
    logPowPrimitive j z =
      z ^ (j + 1) / (j + 1 : ℝ) * (Real.log |z| - 1 / (j + 1 : ℝ)) := by rfl

@[simp, grind =]
theorem logPowPrimitive_apply (j : ℕ) (z : ℝ) :
    logPowPrimitive j z =
      z ^ (j + 1) / (j + 1 : ℝ) * (Real.log |z| - 1 / (j + 1 : ℝ)) := by rfl

/-- Vanishing of `logPowPrimitive` at the origin $z = 0$. -/
theorem logPowPrimitive_zero (j : ℕ) : logPowPrimitive j 0 = 0 := by simp

/-- Interval integrability of $z \mapsto \log|z| \, z^j$ on every compact interval $[u, v]$
(including when $0 \in [u, v]$). -/
theorem intervalIntegrable_log_abs_mul_pow (j : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun z : ℝ ↦ Real.log |z| * z ^ j) volume u v := by
  have hlog : IntervalIntegrable (fun z : ℝ ↦ Real.log |z|) volume u v := by
    simp [Real.log_abs, intervalIntegral.intervalIntegrable_log']
  exact hlog.mul_continuousOn (continuous_pow j).continuousOn

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → ℝ} {u v : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume u v) :
    (∫ x in u..v, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in u..v, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : IntervalIntegrable (f a) volume u v := hf a (mem_insert_self a s)
    have hs_int : ∀ i ∈ s, IntervalIntegrable (f i) volume u v := fun i hi ↦
      hf i (mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume u v := by
      clear ih ha ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        simpa [sum_insert hb] using (hs_int b (mem_insert_self b t)).add
          (iht fun i hi ↦ hs_int i (mem_insert_of_mem hi))
    simp_rw [sum_insert ha]
    rw [intervalIntegral.integral_add ha_int hsum_int, ih hs_int]

private lemma integral_log_abs_mul_pow_from_zero_of_pos (j : ℕ) {w : ℝ} (hw : 0 < w) :
    ∫ z in (0 : ℝ)..w, Real.log |z| * z ^ j = logPowPrimitive j w := by
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ z ∈ Set.Ioo (0 : ℝ) w,
      HasDerivAt (logPowPrimitive j) (Real.log |z| * z ^ j) z := by
    intro z hz
    have hzp : z ≠ 0 := hz.1.ne'
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (j + 1) / ((j : ℝ) + 1)) (z ^ j) z :=
      ((hasDerivAt_pow (j + 1) z).div_const ((j : ℝ) + 1)).congr_deriv
        (by push_cast; field_simp [hj1])
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log |x| - 1 / ((j : ℝ) + 1)) z⁻¹ z := by
      simp only [Real.log_abs]
      simpa using (Real.hasDerivAt_log hzp).sub_const (1 / ((j : ℝ) + 1))
    refine (hpow.mul hlog).congr_deriv ?_
    have hzpow : z ^ (j + 1) / ((j : ℝ) + 1) * z⁻¹ = z ^ j / ((j : ℝ) + 1) := by
      rw [pow_succ]; field_simp [hzp, hj1]
    rw [mul_sub, hzpow]; ring
  have hlim0 : Tendsto (logPowPrimitive j) (𝓝[>] 0) (𝓝 0) := by
    have hrpow := (tendsto_log_mul_rpow_nhdsGT_zero (r := (j : ℝ) + 1) (by positivity)).div_const
      ((j : ℝ) + 1)
    rw [zero_div] at hrpow
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (j + 1) * Real.log x / ((j : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
      refine hrpow.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [← Real.rpow_natCast x (j + 1), Nat.cast_add, Nat.cast_one, mul_comm]
    have hc : Continuous fun x : ℝ ↦ x ^ (j + 1) / ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) := by
      fun_prop
    have h2 : Tendsto (fun x : ℝ ↦ x ^ (j + 1) / ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)))
        (𝓝[>] 0) (𝓝 0) := by simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [logPowPrimitive_def, Real.log_abs]; ring
  have hlimw : Tendsto (logPowPrimitive j) (𝓝[<] w) (𝓝 (logPowPrimitive j w)) := by
    have hc : ContinuousAt (logPowPrimitive j) w := by
      have hcongr : logPowPrimitive j = fun x : ℝ ↦
          x ^ (j + 1) / ((j : ℝ) + 1) * (Real.log x - 1 / ((j : ℝ) + 1)) := by ext x; simp
      rw [hcongr]
      exact (((continuous_pow (j + 1)).continuousAt.div_const _).mul
        ((Real.continuousAt_log hw.ne').sub continuousAt_const))
    exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hw hd
    (intervalIntegrable_log_abs_mul_pow j 0 w) hlim0 hlimw, sub_zero]

/-- Improper integral evaluation $\int_0^w \log|z| \, z^j \, dz = F_j(w)$ for every $w \in
\mathbb{R}$. -/
theorem integral_log_abs_mul_pow_from_zero (j : ℕ) (w : ℝ) :
    ∫ z in (0 : ℝ)..w, Real.log |z| * z ^ j = logPowPrimitive j w := by
  rcases lt_trichotomy w 0 with hlt | rfl | hgt
  · have hpos : 0 < -w := neg_pos.mpr hlt
    have hcomp : (∫ x in (0 : ℝ)..-w, Real.log |-x| * (-x) ^ j) =
        ∫ z in w..0, Real.log |z| * z ^ j := by
      simpa using intervalIntegral.integral_comp_neg (a := 0) (b := -w)
        (fun z : ℝ ↦ Real.log |z| * z ^ j)
    rw [intervalIntegral.integral_symm, ← hcomp]
    have hpull : (∫ x in (0 : ℝ)..-w, Real.log |-x| * (-x) ^ j) =
        (-1 : ℝ) ^ j * ∫ x in (0 : ℝ)..-w, Real.log |x| * x ^ j := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [abs_neg, neg_eq_neg_one_mul x, mul_pow]; ring
    rw [hpull, integral_log_abs_mul_pow_from_zero_of_pos j hpos, logPowPrimitive_def,
      logPowPrimitive_def, abs_neg, show (-w) ^ (j + 1) = -((-1 : ℝ) ^ j * w ^ (j + 1)) by
        rw [neg_eq_neg_one_mul w, mul_pow, pow_succ]; ring]
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc -((-1 : ℝ) ^ j * (-((-1 : ℝ) ^ j * w ^ (j + 1)) / ((j : ℝ) + 1) *
            (Real.log |w| - 1 / ((j : ℝ) + 1))))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
            (w ^ (j + 1) / ((j : ℝ) + 1) * (Real.log |w| - 1 / ((j : ℝ) + 1))) := by ring
      _ = w ^ (j + 1) / ((j : ℝ) + 1) * (Real.log |w| - 1 / ((j : ℝ) + 1)) := by
          rw [hsq, one_mul]
  · simp
  · exact integral_log_abs_mul_pow_from_zero_of_pos j hgt

/-- Exact antiderivative formula $\int_u^v \log|z| \, z^j \, dz = F_j(v) - F_j(u)$ valid for all
$u, v \in \mathbb{R}$, including singular intervals containing $0$. -/
theorem integral_log_abs_mul_pow (j : ℕ) (u v : ℝ) :
    ∫ z in u..v, Real.log |z| * z ^ j = logPowPrimitive j v - logPowPrimitive j u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_abs_mul_pow j u 0)
    (intervalIntegrable_log_abs_mul_pow j 0 v),
    intervalIntegral.integral_symm 0 u,
    integral_log_abs_mul_pow_from_zero j u,
    integral_log_abs_mul_pow_from_zero j v]
  ring

private lemma intervalIntegrable_log_abs_mul_pow_affine (j : ℕ) {c : ℝ} (hc : c ≠ 0)
    (d u v : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log |c * t + d| * (c * t + d) ^ j) volume u v := by
  have h1 := (intervalIntegrable_log_abs_mul_pow j (c * u + d) (c * v + d)).comp_add_right d
  rw [add_sub_cancel_right, add_sub_cancel_right] at h1
  have h2 := h1.comp_mul_left (c := c)
  rwa [mul_div_cancel_left₀ u hc, mul_div_cancel_left₀ v hc] at h2

private lemma integral_log_affine_mul_pow {α : ℝ} (hα : α ≠ 0) (β c₁ c₂ : ℝ) (k : ℕ) :
    (∫ t in c₁..c₂, Real.log |α⁻¹ * t + (-α⁻¹ * β)| * t ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * α ^ (j + 1) * β ^ (k - j) *
          (∫ z in (α⁻¹ * c₁ + (-α⁻¹ * β))..(α⁻¹ * c₂ + (-α⁻¹ * β)), Real.log |z| * z ^ j) := by
  have hc : α⁻¹ ≠ 0 := inv_ne_zero hα
  let φ : ℝ → ℝ := fun t ↦ α⁻¹ * t + (-α⁻¹ * β)
  have hexpand : ∀ t : ℝ, Real.log |φ t| * t ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * α ^ j * β ^ (k - j) * (Real.log |φ t| * (φ t) ^ j) := fun t ↦ by
    have ht_pow : t ^ k = (α * φ t + β) ^ k := by
      congr 1; simp only [φ]; field_simp [hα]; ring
    rw [ht_pow, add_pow, mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  rw [intervalIntegral.integral_congr fun t _ ↦ hexpand t, intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (∫ t in c₁..c₂, Real.log |φ t| * (φ t) ^ j) =
        α * ∫ z in (φ c₁)..(φ c₂), Real.log |z| * z ^ j := by
      rw [← intervalIntegral.mul_integral_comp_mul_add, mul_inv_cancel_left₀ hα]
    rw [intervalIntegral.integral_const_mul, hsub, pow_succ]
    ring
  · intro j _
    exact (intervalIntegrable_log_abs_mul_pow_affine j hc (-α⁻¹ * β) c₁ c₂).const_mul _

/-- Open-curve monomial logarithmic integral shift expansion into centered $\int \log|z| \, z^j$
moments, valid for all $c_1, c_2, s \in \mathbb{R}$ (including $s \in [c_1, c_2]$). -/
theorem integral_log_abs_sub_mul_pow (c₁ c₂ s : ℝ) (k : ℕ) :
    ∫ t in c₁..c₂, Real.log |s - t| * t ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * s ^ (k - j) *
          (∫ z in (c₁ - s)..(c₂ - s), Real.log |z| * z ^ j) := by
  have h := integral_log_affine_mul_pow one_ne_zero s c₁ c₂ k
  simp only [inv_one, one_mul, neg_one_mul, one_pow, mul_one, ← sub_eq_add_neg] at h
  refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_) h
  rw [abs_sub_comm]

/-- Repaired analytical closed-form expression for the open-curve monomial logarithmic integral
$I_{K_2}(t^k \chi_{[c_1, c_2]}, s)$, using inner exponent $j + 1$ in `logPowPrimitive j`
(`\eqref{eqn:momentsValues}`). -/
theorem monomialLogIntegral_open_eq_sum (a b c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) :
    monomialLogIntegral false a b c₁ c₂ k s =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * s ^ (k - j) *
          (logPowPrimitive j (c₂ - s) - logPowPrimitive j (c₁ - s)) := by
  rw [monomialLogIntegral_def]
  simp only [singularSplitKernel_apply, distSplit_false, openDistSplit_apply]
  rw [integral_log_abs_sub_mul_pow]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_log_abs_mul_pow]

/-- Closed-curve plus-sign monomial logarithmic moment identity for $\gamma = b - a > 0$
(`\eqref{eqn:momentsValues2}`):
$\int_{c_1}^{c_2} \log\frac{|(s - t) + \gamma|}{\gamma} \, t^k \, dt = \sum_{j=0}^k \binom{k}{j}
(-\gamma)^{j+1} (s + \gamma)^{k-j} \int_{(s - c_1 + \gamma)/\gamma}^{(s - c_2 + \gamma)/\gamma}
\log|z| \, z^j \, dz$. -/
theorem integral_log_closed_plus_mul_pow {a b : ℝ} (hab : a < b) (c₁ c₂ s : ℝ) (k : ℕ) :
    ∫ t in c₁..c₂, Real.log (|(s - t) + (b - a)| / (b - a)) * t ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-(b - a)) ^ (j + 1) * (s + (b - a)) ^ (k - j) *
          (∫ z in ((s - c₁ + (b - a)) / (b - a))..((s - c₂ + (b - a)) / (b - a)),
            Real.log |z| * z ^ j) := by
  set γ := b - a
  have hγ : 0 < γ := sub_pos.mpr hab
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have h := integral_log_affine_mul_pow (neg_ne_zero.mpr hγ_ne) (s + γ) c₁ c₂ k
  have hφ : ∀ t : ℝ, (-γ)⁻¹ * t + (-(-γ)⁻¹ * (s + γ)) = (s - t + γ) / γ := fun t ↦ by
    field_simp [hγ_ne]; ring
  rw [hφ c₁, hφ c₂] at h
  refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_) h
  rw [hφ t, abs_div, abs_of_pos hγ, show (s - t) + γ = s - t + γ by ring]

/-- Closed-curve minus-sign monomial logarithmic moment identity for $\gamma = b - a > 0$
(`\eqref{eqn:momentsValues2}`):
$\int_{c_1}^{c_2} \log\frac{|(s - t) - \gamma|}{\gamma} \, t^k \, dt = \sum_{j=0}^k \binom{k}{j}
\gamma^{j+1} (s - \gamma)^{k-j} \int_{-(s - c_1 - \gamma)/\gamma}^{-(s - c_2 - \gamma)/\gamma}
\log|z| \, z^j \, dz$. -/
theorem integral_log_closed_minus_mul_pow {a b : ℝ} (hab : a < b) (c₁ c₂ s : ℝ) (k : ℕ) :
    ∫ t in c₁..c₂, Real.log (|(s - t) - (b - a)| / (b - a)) * t ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (b - a) ^ (j + 1) * (s - (b - a)) ^ (k - j) *
          (∫ z in (-(s - c₁ - (b - a)) / (b - a))..(-(s - c₂ - (b - a)) / (b - a)),
            Real.log |z| * z ^ j) := by
  set γ := b - a
  have hγ : 0 < γ := sub_pos.mpr hab
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have h := integral_log_affine_mul_pow hγ_ne (s - γ) c₁ c₂ k
  have hψ : ∀ t : ℝ, γ⁻¹ * t + (-γ⁻¹ * (s - γ)) = -(s - t - γ) / γ := fun t ↦ by
    field_simp [hγ_ne]; ring
  rw [hψ c₁, hψ c₂] at h
  refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_) h
  rw [hψ t, abs_div, abs_neg, abs_of_pos hγ, show (s - t) - γ = s - t - γ by ring]

private lemma ae_ne_and_period_ne_moments (a b s : ℝ) :
    ∀ᵐ t ∂volume, s ≠ t ∧ |s - t| ≠ b - a := by
  let E : Finset ℝ := {s, s - (b - a), s + (b - a)}
  have hnull : volume (E : Set ℝ) = 0 := E.finite_toSet.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
  refine ⟨fun hst ↦ ht (by simp [E, hst.symm]), fun hper ↦ ht ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hper with h1 | h2
  · simp [E, show t = s - (b - a) by linarith]
  · simp [E, show t = s + (b - a) by linarith]

/-- Interval integrability of $t \mapsto K_2(s, t)$ on every compact interval $[c_1, c_2]$ for
open curves and closed curves ($a < b$). -/
theorem intervalIntegrable_singularSplitKernel (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) (s c₁ c₂ : ℝ) :
    IntervalIntegrable (singularSplitKernel isClosed a b s) volume c₁ c₂ := by
  have hi0 : IntervalIntegrable (fun t : ℝ ↦ Real.log |s - t|) volume c₁ c₂ := by
    have h := intervalIntegrable_log_abs_mul_pow_affine 0 (neg_ne_zero.mpr one_ne_zero) s c₁ c₂
    refine h.congr fun t _ ↦ ?_
    simp [sub_eq_add_neg, add_comm]
  cases isClosed with
  | false => exact hi0.congr fun t _ ↦ by simp
  | true =>
    set γ := b - a
    have hγ : 0 < γ := sub_pos.mpr (hab rfl)
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hip : IntervalIntegrable (fun t : ℝ ↦ Real.log (|(s - t) + γ| / γ)) volume c₁ c₂ := by
      have h := intervalIntegrable_log_abs_mul_pow_affine 0
        (neg_ne_zero.mpr (inv_ne_zero hγ_ne)) ((s + γ) / γ) c₁ c₂
      refine h.congr fun t _ ↦ ?_
      rw [pow_zero, mul_one, show -(γ⁻¹) * t + (s + γ) / γ = ((s - t) + γ) / γ by
        field_simp [hγ_ne]; ring, abs_div, abs_of_pos hγ]
    have him : IntervalIntegrable (fun t : ℝ ↦ Real.log (|(s - t) - γ| / γ)) volume c₁ c₂ := by
      have h := intervalIntegrable_log_abs_mul_pow_affine 0 (inv_ne_zero hγ_ne)
        (-(s - γ) / γ) c₁ c₂
      refine h.congr fun t _ ↦ ?_
      rw [pow_zero, mul_one, show γ⁻¹ * t + -(s - γ) / γ = -((s - t) - γ) / γ by
        field_simp [hγ_ne]; ring, abs_div, abs_neg, abs_of_pos hγ]
    refine ((hi0.add hip).add him).congr_ae ?_
    filter_upwards [(ae_ne_and_period_ne_moments a b s).filter_mono ae_restrict_le] with
      t ⟨hst, hper⟩
    rw [singularSplitKernel_apply, distSplit_true, log_closedDistSplit (hab rfl) hst hper]

/-- Three-term decomposition of `monomialLogIntegral true` into the open-curve logarithmic moment
plus both shifted closed-curve logarithmic moments ($a < b$). -/
theorem monomialLogIntegral_closed_eq_add_three {a b : ℝ} (hab : a < b)
    (c₁ c₂ : ℝ) (k : ℕ) (s : ℝ) :
    monomialLogIntegral true a b c₁ c₂ k s =
      (∫ t in c₁..c₂, Real.log |s - t| * t ^ k) +
        (∫ t in c₁..c₂, Real.log (|(s - t) + (b - a)| / (b - a)) * t ^ k) +
        (∫ t in c₁..c₂, Real.log (|(s - t) - (b - a)| / (b - a)) * t ^ k) := by
  set γ := b - a
  have hγ : 0 < γ := sub_pos.mpr hab
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hi0 : IntervalIntegrable (fun t : ℝ ↦ Real.log |s - t| * t ^ k) volume c₁ c₂ :=
    ((intervalIntegrable_singularSplitKernel false (a := a) (b := b)
      (by simp) s c₁ c₂).mul_continuousOn (continuous_pow k).continuousOn).congr fun t _ ↦ by simp
  have hip :
      IntervalIntegrable (fun t : ℝ ↦ Real.log (|(s - t) + γ| / γ) * t ^ k) volume c₁ c₂ := by
    have h := intervalIntegrable_log_abs_mul_pow_affine 0
      (neg_ne_zero.mpr (inv_ne_zero hγ_ne)) ((s + γ) / γ) c₁ c₂
    refine (h.congr fun t _ ↦ ?_).mul_continuousOn (continuous_pow k).continuousOn
    rw [pow_zero, mul_one, show -(γ⁻¹) * t + (s + γ) / γ = ((s - t) + γ) / γ by
      field_simp [hγ_ne]; ring, abs_div, abs_of_pos hγ]
  have him :
      IntervalIntegrable (fun t : ℝ ↦ Real.log (|(s - t) - γ| / γ) * t ^ k) volume c₁ c₂ := by
    have h := intervalIntegrable_log_abs_mul_pow_affine 0 (inv_ne_zero hγ_ne)
      (-(s - γ) / γ) c₁ c₂
    refine (h.congr fun t _ ↦ ?_).mul_continuousOn (continuous_pow k).continuousOn
    rw [pow_zero, mul_one, show γ⁻¹ * t + -(s - γ) / γ = -((s - t) - γ) / γ by
      field_simp [hγ_ne]; ring, abs_div, abs_neg, abs_of_pos hγ]
  rw [monomialLogIntegral_def, ← intervalIntegral.integral_add hi0 hip,
    ← intervalIntegral.integral_add (hi0.add hip) him]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_and_period_ne_moments a b s] with t ⟨hst, hper⟩ _
  simp only [singularSplitKernel_apply, distSplit_true, log_closedDistSplit hab hst hper, γ]
  ring

/-! ### 3. Cox–de Boor Modified-Moment Recurrence (`Quadrature.tex:208–212`) -/

/-- Monomial-weighted B-spline logarithmic moment
$\int_{c_1}^{c_2} K_2(s, \tau) \, \tau^k \, B_{r, q}^{(t)}(\tau) \, d\tau$,
connecting `modifiedMoment` ($k = 0$) to `monomialLogIntegral` ($q = 0$) via the Cox–de Boor
recurrence (`Quadrature.tex:208–212`). -/
noncomputable def bsplineMonomialMoment (isClosed : Bool) (a b : ℝ)
    (t : ℕ → ℝ) (c₁ c₂ : ℝ) (q r k : ℕ) (s : ℝ) : ℝ :=
  ∫ τ in c₁..c₂, singularSplitKernel isClosed a b s τ * τ ^ k * BSpline.basis t q r τ

theorem bsplineMonomialMoment_def (isClosed : Bool) (a b : ℝ)
    (t : ℕ → ℝ) (c₁ c₂ : ℝ) (q r k : ℕ) (s : ℝ) :
    bsplineMonomialMoment isClosed a b t c₁ c₂ q r k s =
      ∫ τ in c₁..c₂, singularSplitKernel isClosed a b s τ * τ ^ k * BSpline.basis t q r τ := by rfl

@[simp, grind =]
theorem bsplineMonomialMoment_apply (isClosed : Bool) (a b : ℝ)
    (t : ℕ → ℝ) (c₁ c₂ : ℝ) (q r k : ℕ) (s : ℝ) :
    bsplineMonomialMoment isClosed a b t c₁ c₂ q r k s =
      ∫ τ in c₁..c₂, singularSplitKernel isClosed a b s τ * τ ^ k * BSpline.basis t q r τ := by rfl

/-- Exact bridge from `modifiedMoment` (`\eqref{modmom}`) to `bsplineMonomialMoment` at monomial
exponent $k = 0$, since `BSpline.clampedBasisFun` agrees almost everywhere with `BSpline.basis`. -/
theorem modifiedMoment_eq_bsplineMonomialMoment_zero (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ : ℝ) (r : ℕ) (s : ℝ) :
    modifiedMoment isClosed a b Ξ_prod c₁ c₂ r s =
      bsplineMonomialMoment isClosed a b Ξ_prod.expandedKnot c₁ c₂ Ξ_prod.degree r 0 s := by
  rw [modifiedMoment_def, bsplineMonomialMoment_def]
  set x_end := Ξ_prod.expandedKnot (Ξ_prod.numBasis - 1 + 1)
  have hnull : volume ({x_end} : Set ℝ) = 0 := (Set.finite_singleton x_end).measure_zero volume
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with τ hτ _
  have hne : τ ≠ x_end := fun heq ↦ hτ (Set.mem_singleton_iff.mpr heq)
  rw [BSpline.clampedBasisFun_apply,
    BSpline.clampedBasis_eq_basis_of_ne _ _ _ _ hne, pow_zero, mul_one]

private lemma measurable_bsplineBasis (t : ℕ → ℝ) :
    ∀ q r : ℕ, Measurable (BSpline.basis t q r)
  | 0, r => by
    rw [BSpline.basis_zero_def]
    exact Measurable.ite (measurableSet_Ici.inter measurableSet_Iio)
      measurable_const measurable_const
  | q + 1, r => by
    have h1 := measurable_bsplineBasis t q r
    have h2 := measurable_bsplineBasis t q (r + 1)
    have heq : BSpline.basis t (q + 1) r = fun τ ↦
        (if t (r + q + 1) = t r then 0
         else ((τ - t r) / (t (r + q + 1) - t r)) * BSpline.basis t q r τ) +
        (if t (r + q + 2) = t (r + 1) then 0
         else ((t (r + q + 2) - τ) / (t (r + q + 2) - t (r + 1))) *
           BSpline.basis t q (r + 1) τ) := by
      ext τ; exact BSpline.basis_succ_apply t q r τ
    rw [heq]
    refine Measurable.add ?_ ?_
    · split_ifs
      · exact measurable_const
      · exact ((measurable_id.sub measurable_const).div measurable_const).mul h1
    · split_ifs
      · exact measurable_const
      · exact ((measurable_const.sub measurable_id).div measurable_const).mul h2

/-- Interval integrability of the monomial-weighted B-spline logarithmic integrand
$\tau \mapsto K_2(s, \tau) \, \tau^k \, B_{r, q}^{(t)}(\tau)$ on every compact interval. -/
theorem intervalIntegrable_singularSplitKernel_mul_pow_mul_basis
    (isClosed : Bool) {a b : ℝ} (hab : isClosed = true → a < b)
    {t : ℕ → ℝ} (ht : Monotone t) (c₁ c₂ : ℝ) (q r k : ℕ) (s : ℝ) :
    IntervalIntegrable
      (fun τ ↦ singularSplitKernel isClosed a b s τ * τ ^ k * BSpline.basis t q r τ)
      volume c₁ c₂ := by
  have hbase : IntervalIntegrable
      (fun τ ↦ singularSplitKernel isClosed a b s τ * τ ^ k) volume c₁ c₂ :=
    (intervalIntegrable_singularSplitKernel isClosed hab s c₁ c₂).mul_continuousOn
      (continuous_pow k).continuousOn
  have hmeas : Measurable (BSpline.basis t q r) := measurable_bsplineBasis t q r
  have hbound : ∀ τ : ℝ,
      ‖singularSplitKernel isClosed a b s τ * τ ^ k * BSpline.basis t q r τ‖ ≤
        ‖singularSplitKernel isClosed a b s τ * τ ^ k‖ := fun τ ↦ by
    rw [norm_mul, Real.norm_of_nonneg (BSpline.basis_nonneg ht q r τ)]
    exact mul_le_of_le_one_right (norm_nonneg _) (BSpline.basis_le_one ht q r τ)
  refine ⟨Integrable.mono hbase.1 (hbase.1.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound),
    Integrable.mono hbase.2 (hbase.2.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
      (Filter.Eventually.of_forall hbound)⟩

/-- Degree-$0$ base case of the Cox–de Boor modified-moment recurrence (`Quadrature.tex:209–212`):
whenever $c_1 \le t_r \le t_{r+1} \le c_2$, integrating $K_2(s, \tau) \, \tau^k \,
B_{r, 0}^{(t)}(\tau)$ over $[c_1, c_2]$ yields `monomialLogIntegral isClosed a b (t r) (t (r + 1))
k s`. -/
theorem bsplineMonomialMoment_zero (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) (t : ℕ → ℝ) {c₁ c₂ : ℝ} {r : ℕ}
    (hc₁ : c₁ ≤ t r) (htr : t r ≤ t (r + 1)) (hc₂ : t (r + 1) ≤ c₂)
    (k : ℕ) (s : ℝ) :
    bsplineMonomialMoment isClosed a b t c₁ c₂ 0 r k s =
      monomialLogIntegral isClosed a b (t r) (t (r + 1)) k s := by
  let f : ℝ → ℝ := fun τ ↦ singularSplitKernel isClosed a b s τ * τ ^ k * BSpline.basis t 0 r τ
  have hf_int : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦ by
    have hbase : IntervalIntegrable
        (fun τ ↦ singularSplitKernel isClosed a b s τ * τ ^ k) volume u v :=
      (intervalIntegrable_singularSplitKernel isClosed hab s u v).mul_continuousOn
        (continuous_pow k).continuousOn
    have hmeas : Measurable (BSpline.basis t 0 r) := measurable_bsplineBasis t 0 r
    have hbound : ∀ τ : ℝ, ‖f τ‖ ≤ ‖singularSplitKernel isClosed a b s τ * τ ^ k‖ := fun τ ↦ by
      dsimp only [f]
      rw [BSpline.basis_zero_apply]
      split_ifs
      · rw [mul_one]
      · rw [mul_zero, norm_zero]
        exact norm_nonneg _
    exact ⟨Integrable.mono hbase.1 (hbase.1.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
        (Filter.Eventually.of_forall hbound),
      Integrable.mono hbase.2 (hbase.2.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
        (Filter.Eventually.of_forall hbound)⟩
  rw [bsplineMonomialMoment_def, monomialLogIntegral_def]
  change (∫ τ in c₁..c₂, f τ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int c₁ (t r)) (hf_int (t r) c₂),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_int (t r) (t (r + 1))) (hf_int (t (r + 1)) c₂)]
  have hleft : (∫ τ in c₁..(t r), f τ) = 0 := by
    have hnull : volume ({t r} : Set ℝ) = 0 := (Set.finite_singleton (t r)).measure_zero volume
    have hcongr : (∫ τ in c₁..(t r), f τ) = ∫ _ in c₁..(t r), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull] with τ hτ hmem
      rw [Set.uIoc_of_le hc₁] at hmem
      have hlt : τ < t r := lt_of_le_of_ne hmem.2 (fun heq ↦ hτ (Set.mem_singleton_iff.mpr heq))
      dsimp only [f]
      rw [BSpline.basis_zero_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le_of_gt hlt)),
        mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : (∫ τ in (t (r + 1))..c₂, f τ) = 0 := by
    have hcongr : (∫ τ in (t (r + 1))..c₂, f τ) = ∫ _ in (t (r + 1))..c₂, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hmem ↦ ?_)
      rw [Set.uIoc_of_le hc₂] at hmem
      dsimp only [f]
      rw [BSpline.basis_zero_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt_of_ge hmem.1.le)), mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid : (∫ τ in (t r)..(t (r + 1)), f τ) =
      ∫ τ in (t r)..(t (r + 1)), singularSplitKernel isClosed a b s τ * τ ^ k := by
    have hnull : volume ({t (r + 1)} : Set ℝ) = 0 :=
      (Set.finite_singleton (t (r + 1))).measure_zero volume
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with τ hτ hmem
    rw [Set.uIoc_of_le htr] at hmem
    have hlt : τ < t (r + 1) :=
      lt_of_le_of_ne hmem.2 (fun heq ↦ hτ (Set.mem_singleton_iff.mpr heq))
    dsimp only [f]
    rw [BSpline.basis_zero_apply, ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hmem.1.le, hlt⟩ hnot),
      mul_one]
  rw [hleft, hright, hmid, zero_add, add_zero]

/-- Set-inclusion form of `bsplineMonomialMoment_zero` on any monotone knot sequence when
$[t_r, t_{r+1}] \subseteq [c_1, c_2]$. -/
theorem bsplineMonomialMoment_zero_of_subset (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) {t : ℕ → ℝ} (ht : Monotone t) {c₁ c₂ : ℝ} {r : ℕ}
    (hsub : Set.Icc (t r) (t (r + 1)) ⊆ Set.Icc c₁ c₂) (k : ℕ) (s : ℝ) :
    bsplineMonomialMoment isClosed a b t c₁ c₂ 0 r k s =
      monomialLogIntegral isClosed a b (t r) (t (r + 1)) k s := by
  have htr : t r ≤ t (r + 1) := ht (Nat.le_succ r)
  exact bsplineMonomialMoment_zero isClosed hab t (hsub ⟨le_rfl, htr⟩).1 htr
    (hsub ⟨htr, le_rfl⟩).2 k s

/-- Degree-$(q + 1)$ Cox–de Boor linear recurrence for monomial-weighted B-spline modified moments
(`Quadrature.tex:208–212`), expressing `bsplineMonomialMoment` at degree $q + 1$ in terms of
degree-$q$ moments of orders $k$ and $k + 1$ at indices $r$ and $r + 1$. -/
theorem bsplineMonomialMoment_succ (isClosed : Bool) {a b : ℝ}
    (hab : isClosed = true → a < b) {t : ℕ → ℝ} (ht : Monotone t)
    (c₁ c₂ : ℝ) (q r k : ℕ) (s : ℝ) :
    bsplineMonomialMoment isClosed a b t c₁ c₂ (q + 1) r k s =
      (if t (r + q + 1) = t r then 0
       else
         (bsplineMonomialMoment isClosed a b t c₁ c₂ q r (k + 1) s -
            t r * bsplineMonomialMoment isClosed a b t c₁ c₂ q r k s) /
           (t (r + q + 1) - t r)) +
      (if t (r + q + 2) = t (r + 1) then 0
       else
         (t (r + q + 2) * bsplineMonomialMoment isClosed a b t c₁ c₂ q (r + 1) k s -
            bsplineMonomialMoment isClosed a b t c₁ c₂ q (r + 1) (k + 1) s) /
           (t (r + q + 2) - t (r + 1))) := by
  let L : ℝ → ℝ := fun τ ↦ singularSplitKernel isClosed a b s τ * τ ^ k *
    (if t (r + q + 1) = t r then 0
     else ((τ - t r) / (t (r + q + 1) - t r)) * BSpline.basis t q r τ)
  let R : ℝ → ℝ := fun τ ↦ singularSplitKernel isClosed a b s τ * τ ^ k *
    (if t (r + q + 2) = t (r + 1) then 0
     else ((t (r + q + 2) - τ) / (t (r + q + 2) - t (r + 1))) * BSpline.basis t q (r + 1) τ)
  have hL : IntervalIntegrable L volume c₁ c₂ ∧
      (∫ τ in c₁..c₂, L τ) =
        if t (r + q + 1) = t r then 0
        else
          (bsplineMonomialMoment isClosed a b t c₁ c₂ q r (k + 1) s -
             t r * bsplineMonomialMoment isClosed a b t c₁ c₂ q r k s) /
            (t (r + q + 1) - t r) := by
    by_cases heq : t (r + q + 1) = t r
    · have hzero : L = fun _ ↦ 0 := by ext τ; simp [L, heq]
      rw [hzero]; simp [heq]
    · have h1 := intervalIntegrable_singularSplitKernel_mul_pow_mul_basis
        isClosed hab ht c₁ c₂ q r (k + 1) s
      have h0 := intervalIntegrable_singularSplitKernel_mul_pow_mul_basis
        isClosed hab ht c₁ c₂ q r k s
      have hfun : L = fun τ ↦
          (singularSplitKernel isClosed a b s τ * τ ^ (k + 1) * BSpline.basis t q r τ -
            t r * (singularSplitKernel isClosed a b s τ * τ ^ k * BSpline.basis t q r τ)) /
          (t (r + q + 1) - t r) := by
        ext τ
        dsimp only [L]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), pow_succ]
        simp only [div_eq_mul_inv]
        ring
      rw [hfun, ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      refine ⟨(h1.sub (h0.const_mul (t r))).mul_const (t (r + q + 1) - t r)⁻¹, ?_⟩
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub h1 (h0.const_mul (t r)),
        intervalIntegral.integral_const_mul, ← bsplineMonomialMoment_def,
        ← bsplineMonomialMoment_def]
  have hR : IntervalIntegrable R volume c₁ c₂ ∧
      (∫ τ in c₁..c₂, R τ) =
        if t (r + q + 2) = t (r + 1) then 0
        else
          (t (r + q + 2) * bsplineMonomialMoment isClosed a b t c₁ c₂ q (r + 1) k s -
             bsplineMonomialMoment isClosed a b t c₁ c₂ q (r + 1) (k + 1) s) /
            (t (r + q + 2) - t (r + 1)) := by
    by_cases heq : t (r + q + 2) = t (r + 1)
    · have hzero : R = fun _ ↦ 0 := by ext τ; simp [R, heq]
      rw [hzero]; simp [heq]
    · have h0 := intervalIntegrable_singularSplitKernel_mul_pow_mul_basis
        isClosed hab ht c₁ c₂ q (r + 1) k s
      have h1 := intervalIntegrable_singularSplitKernel_mul_pow_mul_basis
        isClosed hab ht c₁ c₂ q (r + 1) (k + 1) s
      have hfun : R = fun τ ↦
          (t (r + q + 2) *
              (singularSplitKernel isClosed a b s τ * τ ^ k * BSpline.basis t q (r + 1) τ) -
            singularSplitKernel isClosed a b s τ * τ ^ (k + 1) * BSpline.basis t q (r + 1) τ) /
          (t (r + q + 2) - t (r + 1)) := by
        ext τ
        dsimp only [R]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), pow_succ]
        simp only [div_eq_mul_inv]
        ring
      rw [hfun, ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      refine ⟨((h0.const_mul (t (r + q + 2))).sub h1).mul_const (t (r + q + 2) - t (r + 1))⁻¹, ?_⟩
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub (h0.const_mul (t (r + q + 2))) h1,
        intervalIntegral.integral_const_mul, ← bsplineMonomialMoment_def,
        ← bsplineMonomialMoment_def]
  rw [bsplineMonomialMoment_def]
  have hsplit : (fun τ ↦ singularSplitKernel isClosed a b s τ * τ ^ k *
      BSpline.basis t (q + 1) r τ) = fun τ ↦ L τ + R τ := by
    ext τ
    rw [BSpline.basis_succ_apply, mul_add]
  rw [hsplit, intervalIntegral.integral_add hL.1 hR.1, hL.2, hR.2]

/-! ### 4. Knot-Vector Shift and Modified-Moment Translation Invariance (`Quadrature.tex:255`) -/

/-- Uniformly shifted knot vector $\Xi + \xi$ translating all breakpoints by $+\xi$ while
preserving multiplicities, degree, and basis count definitionally. -/
@[expose] def shiftKnotVector (Ξ : BSpline.KnotVector) (ξ : ℝ) : BSpline.KnotVector :=
  ⟨Ξ.numIntervals, fun i ↦ Ξ.knot i + ξ, Ξ.mult, Ξ.degree⟩

theorem shiftKnotVector_def (Ξ : BSpline.KnotVector) (ξ : ℝ) :
    shiftKnotVector Ξ ξ = ⟨Ξ.numIntervals, fun i ↦ Ξ.knot i + ξ, Ξ.mult, Ξ.degree⟩ := by rfl

@[simp, grind =]
theorem shiftKnotVector_numBasis (Ξ : BSpline.KnotVector) (ξ : ℝ) :
    (shiftKnotVector Ξ ξ).numBasis = Ξ.numBasis := by rfl

/-- Shift identity for the expanded knot sequence of `shiftKnotVector`. -/
theorem expandedKnot_shiftKnotVector (Ξ : BSpline.KnotVector) (ξ : ℝ) (idx : ℕ) :
    (shiftKnotVector Ξ ξ).expandedKnot idx = Ξ.expandedKnot idx + ξ := by
  rw [BSpline.KnotVector.expandedKnot_def, BSpline.KnotVector.expandedKnot_def]
  dsimp only [shiftKnotVector]
  change
    (if h :
        (Finset.univ.filter (fun i : Fin (Ξ.numIntervals + 1) ↦ idx < Ξ.cumMult i)).Nonempty
      then Ξ.knot ((Finset.univ.filter (fun i ↦ idx < Ξ.cumMult i)).min' h) + ξ
      else Ξ.knot (Fin.last Ξ.numIntervals) + ξ) = _
  split_ifs <;> rfl

private lemma basis_shift (k : ℕ → ℝ) (ξ : ℝ) (p i : ℕ) (x : ℝ) :
    BSpline.basis (fun m ↦ k m + ξ) p i (x + ξ) = BSpline.basis k p i x := by
  induction p generalizing i with
  | zero => simp [BSpline.basis_zero_apply]
  | succ p ih =>
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, ih i, ih (i + 1)]
    simp [add_sub_add_right_eq_sub]

private lemma clampedBasis_shift (k : ℕ → ℝ) (ξ : ℝ) (p n i : ℕ) (x : ℝ) :
    BSpline.clampedBasis (fun m ↦ k m + ξ) p n i (x + ξ) = BSpline.clampedBasis k p n i x := by
  rw [BSpline.clampedBasis_def, BSpline.clampedBasis_def, basis_shift]
  simp

/-- Shift covariance $B_r^{(\Xi + \xi)}(u) = B_r^{(\Xi)}(u - \xi)$ of clamped B-spline basis
functions under knot-vector translation. -/
theorem clampedBasisFun_shiftKnotVector (Ξ : BSpline.KnotVector) (ξ : ℝ) (r : ℕ) (u : ℝ) :
    BSpline.clampedBasisFun (shiftKnotVector Ξ ξ) r u =
      BSpline.clampedBasisFun Ξ r (u - ξ) := by
  have heq : (shiftKnotVector Ξ ξ).expandedKnot = fun m ↦ Ξ.expandedKnot m + ξ := by
    ext m; exact expandedKnot_shiftKnotVector Ξ ξ m
  rw [BSpline.clampedBasisFun_apply, BSpline.clampedBasisFun_apply, heq,
    show (shiftKnotVector Ξ ξ).degree = Ξ.degree from rfl, shiftKnotVector_numBasis,
    ← sub_add_cancel u ξ]
  conv_lhs => rw [clampedBasis_shift]
  simp

/-- Translation invariance of individual B-spline modified moments under simultaneous shift of the
product knot vector, support interval $[c_1, c_2]$, and evaluation point $s$ by $+\xi$. -/
theorem modifiedMoment_shiftKnotVector (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ ξ : ℝ) (r : ℕ) (s : ℝ) :
    modifiedMoment isClosed a b (shiftKnotVector Ξ_prod ξ) (c₁ + ξ) (c₂ + ξ) r (s + ξ) =
      modifiedMoment isClosed a b Ξ_prod c₁ c₂ r s := by
  rw [modifiedMoment_def, modifiedMoment_def,
    ← intervalIntegral.integral_comp_add_right
      (fun u ↦ singularSplitKernel isClosed a b (s + ξ) u *
        BSpline.clampedBasisFun (shiftKnotVector Ξ_prod ξ) r u) ξ]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [singularSplitKernel_add_right, clampedBasisFun_shiftKnotVector, add_sub_cancel_right]

/-- Translation invariance $M^{(i', j')} = M^{(i, j)}$ of the modified-moment matrix when the
local product knot vector, support interval $[c_1, c_2]$, and quadrature nodes $\tau$ are
translated by a common shift $\xi \in \mathbb{R}$. -/
theorem modifiedMomentMatrix_shiftKnotVector {ι : Type*} (isClosed : Bool) (a b : ℝ)
    (Ξ_prod : BSpline.KnotVector) (c₁ c₂ ξ : ℝ) (τ : ι → ℝ) :
    modifiedMomentMatrix isClosed a b (shiftKnotVector Ξ_prod ξ) (c₁ + ξ) (c₂ + ξ)
      (fun k ↦ τ k + ξ) =
      modifiedMomentMatrix isClosed a b Ξ_prod c₁ c₂ τ := by
  ext k r
  exact modifiedMoment_shiftKnotVector isClosed a b Ξ_prod c₁ c₂ ξ r.val (τ k)

end Papers.arxiv_1807_03563
