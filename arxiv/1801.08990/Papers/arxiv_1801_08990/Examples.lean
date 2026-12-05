module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Guendouz, Faouzi Haddouchi, and
   Slimane Benaicha, "Existence of Positive Solutions for a Nonlinear Third-order Integral
   Boundary Value Problem", arXiv:1801.08990 (v1), https://arxiv.org/abs/1801.08990 (published in
   Ann. Acad. Rom. Sci. Ser. Math. Appl., Vol. 10, No. 2/2018). Original paper copyright (c) 2018
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_1801_08990.Existence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Superlinear and Sublinear Examples for the Third-Order Integral BVP

Formalizes the two concrete boundary value problem examples from Section 4 in Lean with standard
axioms:

1. **Superlinear example**: $u'''(t) + u(t)^2 e^{u(t)} = 0$ on $(0, 1)$,
   $u(0) = u'(0) = 0$, $u(1) = \int_0^1 s^4 u(s)\,ds$, with $\mu = \frac{1}{7} < 1$,
   $f_0 = 0$, $f_\infty = \infty$, and existence of a positive classical solution.
2. **Sublinear example**: $u'''(t) + \sqrt{u(t)} + \ln(1 + u(t)) = 0$ on $(0, 1)$,
   $u(0) = u'(0) = 0$, $u(1) = \int_0^1 s^6 u(s)\,ds$, with $\mu = \frac{1}{9} < 1$,
   $f_0 = \infty$, $f_\infty = 0$, and existence of a positive classical solution.

## Main declarations

- `exampleSuperlinearF`, `exampleSuperlinearG`: $f(u) = u^2 e^u$ and $g(t) = t^4$.
- `weightMoment_exampleSuperlinearG`: $\mu = \int_0^1 t^2 g(t)\,dt = \frac{1}{7}$.
- `tendsto_exampleSuperlinearF_div_zero`, `tendsto_exampleSuperlinearF_div_atTop`:
  $f_0 = 0$ and $f_\infty = \infty$.
- `exists_isPositiveBVPSolution_exampleSuperlinear`: existence of a positive classical solution
  for the superlinear example.
- `exampleSublinearF`, `exampleSublinearG`: $f(u) = \sqrt{u} + \ln(1 + u)$ and $g(t) = t^6$.
- `weightMoment_exampleSublinearG`: $\mu = \int_0^1 t^2 g(t)\,dt = \frac{1}{9}$.
- `tendsto_exampleSublinearF_div_zero`, `tendsto_exampleSublinearF_div_atTop`:
  $f_0 = \infty$ and $f_\infty = 0$.
- `exists_isPositiveBVPSolution_exampleSublinear`: existence of a positive classical solution
  for the sublinear example.

## Source correspondence

- `main.tex` (`arXiv:1801.08990v1`):
  - Sec. 4, Ex. 4.1 (eqs. (4.1)–(4.2), lines 476–491):
    `exampleSuperlinearF`, `exampleSuperlinearG`, `weightMoment_exampleSuperlinearG`,
    `isNonnegContinuousNonlinear_exampleSuperlinearF`,
    `isAdmissibleBoundaryWeight_exampleSuperlinearG`, `tendsto_exampleSuperlinearF_div_zero`,
    `tendsto_exampleSuperlinearF_div_atTop`, `exists_isPositiveBVPSolution_exampleSuperlinear`.
  - Sec. 4, Ex. 4.2 (eqs. (4.3)–(4.4), lines 493–507):
    `exampleSublinearF`, `exampleSublinearG`, `weightMoment_exampleSublinearG`,
    `isNonnegContinuousNonlinear_exampleSublinearF`,
    `isAdmissibleBoundaryWeight_exampleSublinearG`, `tendsto_exampleSublinearF_div_zero`,
    `tendsto_exampleSublinearF_div_atTop`, `exists_isPositiveBVPSolution_exampleSublinear`.
-/

@[expose] public section

namespace Papers.arxiv_1801_08990

open Filter Topology

/-! ### 1. Superlinear Example: $f(u) = u^2 e^u$ and $g(t) = t^4$ -/

/-- Superlinear nonlinearity $f(u) = u^2 e^u$. -/
noncomputable def exampleSuperlinearF (u : ℝ) : ℝ := u ^ 2 * Real.exp u
lemma exampleSuperlinearF_def : exampleSuperlinearF = fun u ↦ u ^ 2 * Real.exp u := rfl
@[simp, grind =] lemma exampleSuperlinearF_apply (u : ℝ) :
    exampleSuperlinearF u = u ^ 2 * Real.exp u := rfl

/-- Boundary weight $g(t) = t^4$ for the superlinear example. -/
def exampleSuperlinearG (t : ℝ) : ℝ := t ^ 4
lemma exampleSuperlinearG_def : exampleSuperlinearG = fun t ↦ t ^ 4 := rfl
@[simp, grind =] lemma exampleSuperlinearG_apply (t : ℝ) : exampleSuperlinearG t = t ^ 4 := rfl

/-- Standing condition `(H1)` holds for `exampleSuperlinearF`. -/
theorem isNonnegContinuousNonlinear_exampleSuperlinearF :
    IsNonnegContinuousNonlinear exampleSuperlinearF :=
  ⟨((continuous_pow 2).mul Real.continuous_exp).continuousOn, fun u _ ↦ by
    rw [exampleSuperlinearF_apply]; positivity⟩

/-- Exact boundary moment $\mu = \int_0^1 t^6\,dt = \frac{1}{7}$ for `exampleSuperlinearG`. -/
theorem weightMoment_exampleSuperlinearG : weightMoment exampleSuperlinearG = 1 / 7 := by
  rw [weightMoment_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ (1 / 7 : ℝ) * t ^ 7) (f' := fun t : ℝ ↦ t ^ 2 * exampleSuperlinearG t)
    (fun t _ ↦ by
      convert (hasDerivAt_pow 7 t).const_mul (1 / 7 : ℝ) using 1
      rw [exampleSuperlinearG_apply]; ring)
    (((continuous_pow 2).mul (continuous_pow 4)).intervalIntegrable _ _)]
  norm_num

/-- Standing condition `(H2)` holds for `exampleSuperlinearG`. -/
theorem isAdmissibleBoundaryWeight_exampleSuperlinearG :
    IsAdmissibleBoundaryWeight exampleSuperlinearG :=
  ⟨(continuous_pow 4).continuousOn, fun t _ ↦ by rw [exampleSuperlinearG_apply]; positivity,
    by rw [weightMoment_exampleSuperlinearG]; norm_num,
    by rw [weightMoment_exampleSuperlinearG]; norm_num⟩

/-- Asymptotic limit $f_0 = \lim_{u \to 0^+} \frac{u^2 e^u}{u} = 0$. -/
theorem tendsto_exampleSuperlinearF_div_zero :
    Tendsto (fun u ↦ exampleSuperlinearF u / u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ u * Real.exp u) (𝓝[>] (0 : ℝ)) (𝓝 (0 * Real.exp 0)) :=
    ((continuous_id.mul Real.continuous_exp).continuousWithinAt).mono_left le_rfl
  rw [zero_mul] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  dsimp only; rw [exampleSuperlinearF_apply]; field_simp [(Set.mem_Ioi.mp hu).ne']

/-- Asymptotic limit $f_\infty = \lim_{u \to +\infty} \frac{u^2 e^u}{u} = +\infty$. -/
theorem tendsto_exampleSuperlinearF_div_atTop :
    Tendsto (fun u ↦ exampleSuperlinearF u / u) atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨(1 : ℝ), fun u hu ↦ ?_⟩)
    (Real.tendsto_exp_atTop)
  dsimp only; rw [exampleSuperlinearF_apply]
  have hu_pos : (0 : ℝ) < u := by linarith
  have heq : u ^ 2 * Real.exp u / u = u * Real.exp u := by field_simp [hu_pos.ne']
  rw [heq]
  exact le_mul_of_one_le_left (Real.exp_pos u).le hu

/-- Existence of a positive classical solution for $u''' + u^2 e^u = 0$ on $(0, 1)$ with
$u(0) = u'(0) = 0$ and $u(1) = \int_0^1 s^4 u(s)\,ds$. -/
theorem exists_isPositiveBVPSolution_exampleSuperlinear :
    ∃ u : ℝ → ℝ, IsPositiveBVPSolution exampleSuperlinearF exampleSuperlinearG u :=
  exists_isPositiveBVPSolution_superlinear isNonnegContinuousNonlinear_exampleSuperlinearF
    isAdmissibleBoundaryWeight_exampleSuperlinearG tendsto_exampleSuperlinearF_div_zero
    tendsto_exampleSuperlinearF_div_atTop

/-! ### 2. Sublinear Example: $f(u) = \sqrt{u} + \ln(1 + u)$ and $g(t) = t^6$ -/

/-- Sublinear nonlinearity $f(u) = \sqrt{u} + \ln(1 + u)$. -/
noncomputable def exampleSublinearF (u : ℝ) : ℝ := Real.sqrt u + Real.log (1 + u)
lemma exampleSublinearF_def : exampleSublinearF = fun u ↦ Real.sqrt u + Real.log (1 + u) := rfl
@[simp, grind =] lemma exampleSublinearF_apply (u : ℝ) :
    exampleSublinearF u = Real.sqrt u + Real.log (1 + u) := rfl

/-- Boundary weight $g(t) = t^6$ for the sublinear example. -/
def exampleSublinearG (t : ℝ) : ℝ := t ^ 6
lemma exampleSublinearG_def : exampleSublinearG = fun t ↦ t ^ 6 := rfl
@[simp, grind =] lemma exampleSublinearG_apply (t : ℝ) : exampleSublinearG t = t ^ 6 := rfl

/-- Standing condition `(H1)` holds for `exampleSublinearF`. -/
theorem isNonnegContinuousNonlinear_exampleSublinearF :
    IsNonnegContinuousNonlinear exampleSublinearF := by
  refine ⟨Real.continuous_sqrt.continuousOn.add (ContinuousOn.comp Real.continuousOn_log
    (continuous_const.add continuous_id).continuousOn fun u hu ↦ ?_), fun u hu ↦ ?_⟩
  · exact Set.mem_compl_singleton_iff.mpr (by linarith [Set.mem_Ici.mp hu])
  · rw [exampleSublinearF_apply]
    exact add_nonneg (Real.sqrt_nonneg u) (Real.log_nonneg (by linarith))

/-- Exact boundary moment $\mu = \int_0^1 t^8\,dt = \frac{1}{9}$ for `exampleSublinearG`. -/
theorem weightMoment_exampleSublinearG : weightMoment exampleSublinearG = 1 / 9 := by
  rw [weightMoment_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ (1 / 9 : ℝ) * t ^ 9) (f' := fun t : ℝ ↦ t ^ 2 * exampleSublinearG t)
    (fun t _ ↦ by
      convert (hasDerivAt_pow 9 t).const_mul (1 / 9 : ℝ) using 1
      rw [exampleSublinearG_apply]; ring)
    (((continuous_pow 2).mul (continuous_pow 6)).intervalIntegrable _ _)]
  norm_num

/-- Standing condition `(H2)` holds for `exampleSublinearG`. -/
theorem isAdmissibleBoundaryWeight_exampleSublinearG :
    IsAdmissibleBoundaryWeight exampleSublinearG :=
  ⟨(continuous_pow 6).continuousOn, fun t _ ↦ by rw [exampleSublinearG_apply]; positivity,
    by rw [weightMoment_exampleSublinearG]; norm_num,
    by rw [weightMoment_exampleSublinearG]; norm_num⟩

/-- Asymptotic limit $f_0 = \lim_{u \to 0^+} \frac{\sqrt{u} + \ln(1 + u)}{u} = +\infty$. -/
theorem tendsto_exampleSublinearF_div_zero :
    Tendsto (fun u ↦ exampleSublinearF u / u) (𝓝[>] (0 : ℝ)) atTop := by
  have hsqrt_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦
      Real.sqrt_pos.mpr hu⟩
    simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hsqrt : Tendsto (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero hsqrt_zero
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) (eventually_nhdsWithin_of_forall fun u hu ↦ ?_) hsqrt
  have hu_pos : (0 : ℝ) < u := hu
  dsimp only; rw [exampleSublinearF_apply]
  have hlog : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hinv : (Real.sqrt u)⁻¹ = Real.sqrt u / u := by
    calc (Real.sqrt u)⁻¹ = Real.sqrt u / (Real.sqrt u * Real.sqrt u) := by
          field_simp [(Real.sqrt_pos.mpr hu_pos).ne']
      _ = Real.sqrt u / u := by rw [Real.mul_self_sqrt hu_pos.le]
  rw [hinv]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hlog) hu_pos.le

/-- Asymptotic limit $f_\infty = \lim_{u \to +\infty} \frac{\sqrt{u} + \ln(1 + u)}{u} = 0$. -/
theorem tendsto_exampleSublinearF_div_atTop :
    Tendsto (fun u ↦ exampleSublinearF u / u) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun u ↦ by
      rw [Real.sqrt_eq_rpow]
  have hupper : Tendsto (fun u : ℝ ↦ 3 * (Real.sqrt u)⁻¹) atTop (𝓝 (3 * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt_top)
  rw [mul_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (eventually_atTop.mpr ⟨(1 : ℝ), fun u hu ↦ by
      rw [exampleSublinearF_apply]
      have hu_pos : (0 : ℝ) < u := by linarith
      exact div_nonneg (add_nonneg (Real.sqrt_nonneg u) (Real.log_nonneg (by linarith))) hu_pos.le⟩)
    (eventually_atTop.mpr ⟨(1 : ℝ), fun u hu ↦ ?_⟩)
  rw [exampleSublinearF_apply]
  have hu_pos : (0 : ℝ) < u := by linarith
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog_le : Real.log (1 + u) ≤ 2 * Real.sqrt u := by
    have hs1 : Real.sqrt (1 + u) ≤ 1 + Real.sqrt u := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sqrt_nonneg u, Real.mul_self_sqrt hu_pos.le]
    have hlt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 + u))
    have hsq : Real.log (1 + u) = 2 * Real.log (Real.sqrt (1 + u)) := by
      have hnonneg : (0 : ℝ) ≤ 1 + u := by linarith
      calc Real.log (1 + u) = Real.log (Real.sqrt (1 + u) ^ 2) := by
            rw [Real.sq_sqrt hnonneg]
        _ = 2 * Real.log (Real.sqrt (1 + u)) := Real.log_pow _ 2
    linarith
  have hinv : (Real.sqrt u)⁻¹ = Real.sqrt u / u := by
    calc (Real.sqrt u)⁻¹ = Real.sqrt u / (Real.sqrt u * Real.sqrt u) := by
          field_simp [hs_pos.ne']
      _ = Real.sqrt u / u := by rw [Real.mul_self_sqrt hu_pos.le]
  calc (Real.sqrt u + Real.log (1 + u)) / u
      ≤ (Real.sqrt u + 2 * Real.sqrt u) / u :=
        div_le_div_of_nonneg_right (add_le_add_right hlog_le _) hu_pos.le
    _ = 3 * (Real.sqrt u / u) := by ring
    _ = 3 * (Real.sqrt u)⁻¹ := by rw [hinv]

/-- Existence of a positive classical solution for $u''' + \sqrt{u} + \ln(1 + u) = 0$ on $(0, 1)$
with $u(0) = u'(0) = 0$ and $u(1) = \int_0^1 s^6 u(s)\,ds$. -/
theorem exists_isPositiveBVPSolution_exampleSublinear :
    ∃ u : ℝ → ℝ, IsPositiveBVPSolution exampleSublinearF exampleSublinearG u :=
  exists_isPositiveBVPSolution_sublinear isNonnegContinuousNonlinear_exampleSublinearF
    isAdmissibleBoundaryWeight_exampleSublinearG tendsto_exampleSublinearF_div_zero
    tendsto_exampleSublinearF_div_atTop

end Papers.arxiv_1801_08990
