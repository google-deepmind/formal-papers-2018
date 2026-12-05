module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Azhar Hussain, Muhammad Ishfaq, Tanzeela Kanwal, Stojan Radenović, "Gerghaty type results via
simulation and \mathcal{C}-class functions with application", arXiv:1810.10868 (v1),
https://arxiv.org/abs/1810.10868. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Interval Dirichlet Green's Function and Integral-Operator Equivalence

Analytic infrastructure for Section 5 ("Application to Differential Equations") of Hussain, Ishfaq,
Kanwal, and Radenović, *Gerghaty type results via simulation and $\mathcal{C}$-class functions with
application* (`arXiv:1810.10868v1`, lines 610–674):

1. Uniform-metric identities on the complete metric space `C(Set.Icc (0 : ℝ) 1, ℝ)` confirming
   $d(x, y) = \max_{t \in [0, 1]} |x(t) - y(t)|$.
2. The unit-interval Dirichlet Green's function `unitDirichletGreen`, its $\min(t, s) - t s$ form,
   symmetry, joint continuity, boundary vanishing, nonnegativity on $[0, 1]^2$, exact quadrature
   $-t^2/2 + t/2$, and sharp supremum $1/8$.
3. The linear Green potential `unitGreenLinearFun` and derivative functional `unitGreenLinearDeriv`,
   their split integral formula, boundary vanishing, $1/8$-supremum estimate, $C^2([0, 1])$
   regularity, second-derivative inversion $-u'' = h$, and homogeneous Dirichlet uniqueness.
4. The continuous Hammerstein operator `unitGreenOperator` on `C(Set.Icc (0 : ℝ) 1, ℝ)` and the
   equivalence between its fixed points and $C^2([0, 1])$ solutions of $-x''(t) = f(t, x(t))$ with
   $x(0) = x(1) = 0$.

## Main declarations

- `abs_sub_apply_le_dist`, `exists_mem_Icc_dist_eq_abs_sub`, `dist_continuousMap_unitIcc_eq_sSup`:
  pointwise bound, maximum attainment, and `sSup` formula on `C(Set.Icc (0 : ℝ) 1, ℝ)`.
- `unitDirichletGreen`, `unitDirichletGreen_eq_min_sub_mul`, `unitDirichletGreen_comm`,
  `continuous_uncurry_unitDirichletGreen`, `unitDirichletGreen_nonneg`,
  `integral_unitDirichletGreen_eq`, `integral_unitDirichletGreen_le_one_eighth`,
  `integral_unitDirichletGreen_one_half`, `sSup_integral_unitDirichletGreen`: Green's kernel
  properties, quadrature, and supremum $1/8$.
- `unitGreenLinearFun`, `unitGreenLinearDeriv`, `unitGreenLinearFun_eq_split`,
  `unitGreenLinearFun_zero`, `unitGreenLinearFun_one`, `abs_unitGreenLinearFun_le`,
  `hasDerivWithinAt_unitGreenLinearFun`, `hasDerivWithinAt_unitGreenLinearDeriv`,
  `contDiffOn_two_unitGreenLinearFun`, `neg_iteratedDerivWithin_two_unitGreenLinearFun`,
  `neg_deriv_deriv_unitGreenLinearFun`, `eqOn_unitGreenLinearFun_of_neg_deriv_deriv_eq`: linear
  Green operator calculus and $C^2([0, 1])$ Dirichlet BVP uniqueness.
- `unitGreenOperator`, `unitGreenOperator_zero`, `unitGreenOperator_one`,
  `dist_unitGreenOperator_le`, `continuous_unitGreenOperator`,
  `exists_contDiffOn_two_of_isFixedPt_unitGreenOperator`,
  `isFixedPt_unitGreenOperator_of_contDiffOn_two`, `isFixedPt_unitGreenOperator_iff`: nonlinear
  Hammerstein operator and fixed-point $\leftrightarrow$ $C^2([0, 1])$ BVP equivalence.

## Source correspondence

- Source file: `main.tex` (`arXiv:1810.10868v1`, Section 5, lines 610–674)
- Equation `(20)` (lines 610–616): `C(Set.Icc (0 : ℝ) 1, ℝ)` with `abs_sub_apply_le_dist`,
  `exists_mem_Icc_dist_eq_abs_sub`, `dist_continuousMap_unitIcc_eq_sSup`
- $G(t, s)$ and quadrature/supremum (lines 625–631, 670–671): `unitDirichletGreen`,
  `unitDirichletGreen_nonneg`, `integral_unitDirichletGreen_eq`,
  `integral_unitDirichletGreen_le_one_eighth`, `integral_unitDirichletGreen_one_half`,
  `sSup_integral_unitDirichletGreen`
- Equations `(21)`–`(23)` and kernel bound for Equation `(24)` (lines 619–624, 636–637, 648–674):
  `unitGreenLinearFun`, `unitGreenLinearDeriv`, `contDiffOn_two_unitGreenLinearFun`,
  `eqOn_unitGreenLinearFun_of_neg_deriv_deriv_eq`, `unitGreenOperator`,
  `dist_unitGreenOperator_le`, `continuous_unitGreenOperator`,
  `exists_contDiffOn_two_of_isFixedPt_unitGreenOperator`, `isFixedPt_unitGreenOperator_iff`

## Formalization notes

In `arXiv:1810.10868v1`, `main.tex` line 622 (Equation `(21)`) prints the boundary condition as
$x(0) = x(1) = 1$, whereas the Green's function $G(t, s)$ on lines 627–630 vanishes at $t = 0$ and
$t = 1$ (`unitDirichletGreen_zero_left`, `unitDirichletGreen_one_left`). Consequently, the integral
equation $x(t) = \int_0^1 G(t, s) f(s, x(s))\,ds$ (Equation `(22)`, line 652, cited from
Jleli–Samet 2014) enforces $x(0) = x(1) = 0$ (`unitGreenOperator_zero`, `unitGreenOperator_one`)
and is equivalent to $-x''(t) = f(t, x(t))$ with homogeneous Dirichlet boundary conditions
$x(0) = x(1) = 0$ (`isFixedPt_unitGreenOperator_iff`), while
$x(t) = 1 + \int_0^1 G(t, s) f(s, x(s))\,ds$ corresponds to $x(0) = x(1) = 1$.
-/

@[expose] public section

namespace Papers.arxiv_1810_10868

open Filter Metric Set Topology

/-! ### 1. Supremum Metric on $C([0, 1], \mathbb{R})$ -/

section ContinuousMapUnitIcc

/-- Pointwise differences on $[0, 1]$ are bounded above by `dist x y` on
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem abs_sub_apply_le_dist (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    |x t - y t| ≤ dist x y := by
  simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := x) (g := y) t

/-- On the compact unit interval $[0, 1]$, `dist x y` is attained as `|x t - y t|` at some
`t : Set.Icc (0 : ℝ) 1`. -/
theorem exists_mem_Icc_dist_eq_abs_sub (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃ t : Set.Icc (0 : ℝ) 1, dist x y = |x t - y t| := by
  have hne : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn hne
    ((x.continuous.sub y.continuous).abs.continuousOn)
  refine ⟨t, le_antisymm ((ContinuousMap.dist_le (abs_nonneg _)).mpr fun s ↦ ?_)
    (abs_sub_apply_le_dist x y t)⟩
  simpa only [Real.dist_eq, Pi.sub_apply] using isMaxOn_iff.mp ht s (mem_univ s)

/-- The uniform metric on `C(Set.Icc (0 : ℝ) 1, ℝ)` equals the supremum of `|x t - y t|` over
`t : Set.Icc (0 : ℝ) 1`. -/
theorem dist_continuousMap_unitIcc_eq_sSup (x y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    dist x y = sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |x t - y t|) '' Set.univ) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  rw [ContinuousMap.dist_eq_iSup, image_univ, ← sSup_range]
  simp only [Real.dist_eq]

end ContinuousMapUnitIcc

/-! ### 2. Unit-Interval Homogeneous Dirichlet Green's Function -/

section GreenKernel

/-- The homogeneous two-point Dirichlet Green's function on $[0, 1]$ for $-u'' = h$, given by
$t(1 - s)$ for $t \le s$ and $s(1 - t)$ for $s < t$. -/
noncomputable def unitDirichletGreen (t s : ℝ) : ℝ :=
  if t ≤ s then t * (1 - s) else s * (1 - t)

/-- Function-level unfolding identity for `unitDirichletGreen`. -/
lemma unitDirichletGreen_def :
    unitDirichletGreen = fun t s : ℝ ↦ if t ≤ s then t * (1 - s) else s * (1 - t) := rfl

/-- Pointwise evaluation formula for `unitDirichletGreen t s`. -/
lemma unitDirichletGreen_apply (t s : ℝ) :
    unitDirichletGreen t s = if t ≤ s then t * (1 - s) else s * (1 - t) := rfl

@[simp, grind =] lemma unitDirichletGreen_of_le {t s : ℝ} (h : t ≤ s) :
    unitDirichletGreen t s = t * (1 - s) := by simp [unitDirichletGreen, h]

@[simp, grind =] lemma unitDirichletGreen_of_ge {t s : ℝ} (h : s ≤ t) :
    unitDirichletGreen t s = s * (1 - t) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp [unitDirichletGreen]
  · simp [unitDirichletGreen, not_le_of_gt hlt]

/-- Branch-free algebraic representation `unitDirichletGreen t s = min t s - t * s`. -/
theorem unitDirichletGreen_eq_min_sub_mul (t s : ℝ) :
    unitDirichletGreen t s = min t s - t * s := by
  rcases le_total t s with h | h
  · rw [unitDirichletGreen_of_le h, min_eq_left h]; ring
  · rw [unitDirichletGreen_of_ge h, min_eq_right h]; ring

/-- Symmetry of the Green's function: `unitDirichletGreen t s = unitDirichletGreen s t`. -/
theorem unitDirichletGreen_comm (t s : ℝ) :
    unitDirichletGreen t s = unitDirichletGreen s t := by
  rw [unitDirichletGreen_eq_min_sub_mul, unitDirichletGreen_eq_min_sub_mul, min_comm, mul_comm]

/-- Joint continuity of `unitDirichletGreen` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_uncurry_unitDirichletGreen :
    Continuous (Function.uncurry unitDirichletGreen) := by
  rw [show Function.uncurry unitDirichletGreen = fun p : ℝ × ℝ ↦ min p.1 p.2 - p.1 * p.2 from
    funext fun ⟨t, s⟩ ↦ unitDirichletGreen_eq_min_sub_mul t s]
  exact (continuous_fst.min continuous_snd).sub (continuous_fst.mul continuous_snd)

private lemma continuous_unitDirichletGreen_right (t : ℝ) : Continuous (unitDirichletGreen t) :=
  continuous_uncurry_unitDirichletGreen.comp (continuous_const.prodMk continuous_id)

@[simp, grind =] lemma unitDirichletGreen_zero_left {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    unitDirichletGreen 0 s = 0 := by simp [unitDirichletGreen_of_le hs.1]

@[simp, grind =] lemma unitDirichletGreen_one_left {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    unitDirichletGreen 1 s = 0 := by simp [unitDirichletGreen_of_ge hs.2]

@[simp, grind =] lemma unitDirichletGreen_zero_right {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    unitDirichletGreen t 0 = 0 := by simp [unitDirichletGreen_of_ge ht.1]

@[simp, grind =] lemma unitDirichletGreen_one_right {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    unitDirichletGreen t 1 = 0 := by simp [unitDirichletGreen_of_le ht.2]

/-- Nonnegativity of `unitDirichletGreen t s` on $[0, 1] \times [0, 1]$. -/
theorem unitDirichletGreen_nonneg {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ unitDirichletGreen t s := by
  rcases le_total t s with h | h
  · rw [unitDirichletGreen_of_le h]; exact mul_nonneg ht.1 (sub_nonneg.mpr hs.2)
  · rw [unitDirichletGreen_of_ge h]; exact mul_nonneg hs.1 (sub_nonneg.mpr ht.2)

private lemma integral_id_zero_to (t : ℝ) : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s : ℝ ↦ s ^ 2 / 2) (f' := fun s : ℝ ↦ s)
    (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s).div_const 2)
    (continuous_id.intervalIntegrable _ _)
  linarith

private lemma integral_one_sub_to_one (t : ℝ) : ∫ s in t..1, (1 - s) = (1 - t) ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := 1)
    (f := fun s : ℝ ↦ s - s ^ 2 / 2) (f' := fun s : ℝ ↦ 1 - s)
    (fun s _ ↦ by simpa using (hasDerivAt_id s).fun_sub ((hasDerivAt_pow 2 s).div_const 2))
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)
  linarith

/-- Exact quadrature formula $\int_0^1 G(t, s)\,ds = -t^2/2 + t/2$ for $t \in [0, 1]$. -/
theorem integral_unitDirichletGreen_eq {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∫ s in (0 : ℝ)..1, unitDirichletGreen t s = -(t ^ 2 / 2) + t / 2 := by
  have hcont := continuous_unitDirichletGreen_right t
  have hc1 : EqOn (unitDirichletGreen t) (fun s ↦ (1 - t) * s) (uIcc 0 t) := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs; rw [unitDirichletGreen_of_ge hs.2, mul_comm]
  have hc2 : EqOn (unitDirichletGreen t) (fun s ↦ t * (1 - s)) (uIcc t 1) := fun s hs ↦ by
    rw [uIcc_of_le ht.2] at hs; exact unitDirichletGreen_of_le hs.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1),
    intervalIntegral.integral_congr hc1, intervalIntegral.integral_const_mul, integral_id_zero_to,
    intervalIntegral.integral_congr hc2, intervalIntegral.integral_const_mul,
    integral_one_sub_to_one]
  ring

/-- Uniform upper bound $\int_0^1 G(t, s)\,ds \le 1/8$ for all $t \in [0, 1]$. -/
theorem integral_unitDirichletGreen_le_one_eighth {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∫ s in (0 : ℝ)..1, unitDirichletGreen t s ≤ 1 / 8 := by
  rw [integral_unitDirichletGreen_eq ht]; nlinarith [sq_nonneg (t - 1 / 2)]

/-- Attainment of the upper bound $1/8$ at the midpoint $t = 1/2$. -/
theorem integral_unitDirichletGreen_one_half :
    ∫ s in (0 : ℝ)..1, unitDirichletGreen (1 / 2) s = 1 / 8 := by
  rw [integral_unitDirichletGreen_eq ⟨by norm_num, by norm_num⟩]; norm_num

/-- Sharp supremum $\sup_{t \in [0, 1]} \int_0^1 G(t, s)\,ds = 1/8$. -/
theorem sSup_integral_unitDirichletGreen :
    sSup ((fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, unitDirichletGreen t s) '' Set.Icc 0 1) = 1 / 8 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨1 / 8, 1 / 2, ⟨by norm_num, by norm_num⟩, integral_unitDirichletGreen_one_half⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩; exact integral_unitDirichletGreen_le_one_eighth ht
  · intro w hw
    exact ⟨1 / 8, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, integral_unitDirichletGreen_one_half⟩, hw⟩

end GreenKernel

/-! ### 3. Linear Green Integral Operator and $C^2([0, 1])$ Dirichlet Calculus -/

section LinearGreenOperator

/-- Linear Green integral operator $(\mathcal{G} h)(t) = \int_0^1 G(t, s) h(s)\,ds$. -/
noncomputable def unitGreenLinearFun (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, unitDirichletGreen t s * h s

/-- Function-level unfolding identity for `unitGreenLinearFun`. -/
lemma unitGreenLinearFun_def (h : ℝ → ℝ) :
    unitGreenLinearFun h = fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, unitDirichletGreen t s * h s := rfl

@[simp, grind =] lemma unitGreenLinearFun_apply (h : ℝ → ℝ) (t : ℝ) :
    unitGreenLinearFun h t = ∫ s in (0 : ℝ)..1, unitDirichletGreen t s * h s := rfl

/-- Explicit first-derivative integral expression associated with `unitGreenLinearFun h`:
$- \int_0^t s h(s)\,ds + \int_t^1 (1 - s) h(s)\,ds$. -/
noncomputable def unitGreenLinearDeriv (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∫ s in (0 : ℝ)..t, s * h s) + ∫ s in t..1, (1 - s) * h s

/-- Function-level unfolding identity for `unitGreenLinearDeriv`. -/
lemma unitGreenLinearDeriv_def (h : ℝ → ℝ) :
    unitGreenLinearDeriv h =
      fun t : ℝ ↦ -(∫ s in (0 : ℝ)..t, s * h s) + ∫ s in t..1, (1 - s) * h s := rfl

@[simp, grind =] lemma unitGreenLinearDeriv_apply (h : ℝ → ℝ) (t : ℝ) :
    unitGreenLinearDeriv h t = -(∫ s in (0 : ℝ)..t, s * h s) + ∫ s in t..1, (1 - s) * h s := rfl

/-- Split integral representation of `unitGreenLinearFun h t` on $[0, 1]$ for continuous $h$. -/
theorem unitGreenLinearFun_eq_split {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    unitGreenLinearFun h t =
      (1 - t) * (∫ s in (0 : ℝ)..t, s * h s) + t * (∫ s in t..1, (1 - s) * h s) := by
  have hGh : ContinuousOn (fun s ↦ unitDirichletGreen t s * h s) (Set.Icc 0 1) :=
    (continuous_unitDirichletGreen_right t).continuousOn.mul hh
  have hI1 : IntervalIntegrable (fun s ↦ unitDirichletGreen t s * h s) MeasureTheory.volume 0 t :=
    (hGh.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hI2 : IntervalIntegrable (fun s ↦ unitDirichletGreen t s * h s) MeasureTheory.volume t 1 :=
    (hGh.mono (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
  have hc1 : EqOn (fun s ↦ unitDirichletGreen t s * h s)
      (fun s ↦ (1 - t) * (s * h s)) (uIcc 0 t) := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs; dsimp only; rw [unitDirichletGreen_of_ge hs.2]; ring
  have hc2 : EqOn (fun s ↦ unitDirichletGreen t s * h s)
      (fun s ↦ t * ((1 - s) * h s)) (uIcc t 1) := fun s hs ↦ by
    rw [uIcc_of_le ht.2] at hs; dsimp only; rw [unitDirichletGreen_of_le hs.1, mul_assoc]
  rw [unitGreenLinearFun_apply, ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
    intervalIntegral.integral_congr hc1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr hc2, intervalIntegral.integral_const_mul]

/-- Homogeneous left boundary value `unitGreenLinearFun h 0 = 0`. -/
theorem unitGreenLinearFun_zero (h : ℝ → ℝ) : unitGreenLinearFun h 0 = 0 := by
  have hc : EqOn (fun s ↦ unitDirichletGreen 0 s * h s) (fun _ ↦ 0) (uIcc 0 1) := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; simp [unitDirichletGreen_zero_left hs]
  rw [unitGreenLinearFun_apply, intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]

/-- Homogeneous right boundary value `unitGreenLinearFun h 1 = 0`. -/
theorem unitGreenLinearFun_one (h : ℝ → ℝ) : unitGreenLinearFun h 1 = 0 := by
  have hc : EqOn (fun s ↦ unitDirichletGreen 1 s * h s) (fun _ ↦ 0) (uIcc 0 1) := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; simp [unitDirichletGreen_one_left hs]
  rw [unitGreenLinearFun_apply, intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]

/-- Subtractivity of `unitGreenLinearFun` for functions continuous on $[0, 1]$. -/
theorem unitGreenLinearFun_sub {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 1)) (hh₂ : ContinuousOn h₂ (Set.Icc 0 1)) (t : ℝ) :
    unitGreenLinearFun (fun s ↦ h₁ s - h₂ s) t =
      unitGreenLinearFun h₁ t - unitGreenLinearFun h₂ t := by
  have hG : ContinuousOn (unitDirichletGreen t) (Set.Icc 0 1) :=
    (continuous_unitDirichletGreen_right t).continuousOn
  simp only [unitGreenLinearFun_apply, mul_sub]
  exact intervalIntegral.integral_sub
    ((hG.mul hh₁).intervalIntegrable_of_Icc zero_le_one)
    ((hG.mul hh₂).intervalIntegrable_of_Icc zero_le_one)

/-- Sharp pointwise estimate `|unitGreenLinearFun h t| ≤ (1 / 8) * M` on $[0, 1]$ whenever
`|h s| ≤ M` across $[0, 1]$. -/
theorem abs_unitGreenLinearFun_le {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ s ∈ Set.Icc 0 1, |h s| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |unitGreenLinearFun h t| ≤ (1 / 8) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hG := continuous_unitDirichletGreen_right t
  rw [unitGreenLinearFun_apply, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s ↦ unitDirichletGreen t s * M) zero_le_one ?_
    ((hG.mul continuous_const).intervalIntegrable 0 1)).trans ?_
  · filter_upwards with s hs
    have hs' : s ∈ Set.Icc 0 1 := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unitDirichletGreen_nonneg ht hs')]
    exact mul_le_mul_of_nonneg_left (hM s hs') (unitDirichletGreen_nonneg ht hs')
  · rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_unitDirichletGreen_le_one_eighth ht) hM_nn

private lemma unitGreenLinear_hasDerivWithinAt_integrals {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, s * h s) (t * h t) (Set.Icc 0 1) t ∧
      HasDerivWithinAt (fun x ↦ ∫ s in x..1, (1 - s) * h s) (-((1 - t) * h t)) (Set.Icc 0 1) t := by
  have : Fact (t ∈ Set.Icc 0 1) := ⟨ht⟩
  have hf₁ : ContinuousOn (fun s ↦ s * h s) (Set.Icc 0 1) := continuousOn_id.mul hh
  have hf₂ : ContinuousOn (fun s ↦ (1 - s) * h s) (Set.Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul hh
  exact ⟨intervalIntegral.integral_hasDerivWithinAt_right
      (hf₁.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
      (hf₁.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf₁ t ht),
    intervalIntegral.integral_hasDerivWithinAt_left
      (hf₂.mono (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
      (hf₂.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf₂ t ht)⟩

/-- First derivative within $[0, 1]$ of `unitGreenLinearFun h` at $t \in [0, 1]$. -/
theorem hasDerivWithinAt_unitGreenLinearFun {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasDerivWithinAt (unitGreenLinearFun h) (unitGreenLinearDeriv h t) (Set.Icc 0 1) t := by
  obtain ⟨hI₁, hI₂⟩ := unitGreenLinear_hasDerivWithinAt_integrals hh ht
  let splitFun : ℝ → ℝ :=
    fun x ↦ (1 - x) * (∫ s in (0 : ℝ)..x, s * h s) + x * (∫ s in x..1, (1 - s) * h s)
  have hsplit : HasDerivWithinAt splitFun (unitGreenLinearDeriv h t) (Set.Icc 0 1) t := by
    have hd1 := ((hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)).fun_sub
      (hasDerivWithinAt_id t (Set.Icc 0 1))).fun_mul hI₁
    convert hd1.fun_add ((hasDerivWithinAt_id t (Set.Icc 0 1)).fun_mul hI₂) using 1
    · rfl
    · rw [unitGreenLinearDeriv_apply, id_eq]; ring
  exact hsplit.congr (fun x hx ↦ unitGreenLinearFun_eq_split hh hx)
    (unitGreenLinearFun_eq_split hh ht)

/-- Derivative within $[0, 1]$ of `unitGreenLinearDeriv h` at $t \in [0, 1]$, equal to $-h(t)$. -/
theorem hasDerivWithinAt_unitGreenLinearDeriv {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasDerivWithinAt (unitGreenLinearDeriv h) (-h t) (Set.Icc 0 1) t := by
  obtain ⟨hI₁, hI₂⟩ := unitGreenLinear_hasDerivWithinAt_integrals hh ht
  convert hI₁.fun_neg.fun_add hI₂ using 1
  · rfl
  · ring

/-- For continuous $h$ on $[0, 1]$, `unitGreenLinearFun h` belongs to $C^2([0, 1])$. -/
theorem contDiffOn_two_unitGreenLinearFun {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 (unitGreenLinearFun h) (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hcd1 : ContDiffOn ℝ 1 (unitGreenLinearDeriv h) (Set.Icc 0 1) :=
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun _ ht ↦ (hasDerivWithinAt_unitGreenLinearDeriv hh ht).differentiableWithinAt,
       hh.neg.congr fun _ ht ↦
         (hasDerivWithinAt_unitGreenLinearDeriv hh ht).derivWithin (hud _ ht)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ ht ↦ (hasDerivWithinAt_unitGreenLinearFun hh ht).differentiableWithinAt,
    fun htop ↦ absurd htop (by decide),
    hcd1.congr fun _ ht ↦ (hasDerivWithinAt_unitGreenLinearFun hh ht).derivWithin (hud _ ht)⟩

/-- Second `iteratedDerivWithin` inversion `-iteratedDerivWithin 2 (unitGreenLinearFun h)
(Set.Icc 0 1) t = h t` across all of $[0, 1]$. -/
theorem neg_iteratedDerivWithin_two_unitGreenLinearFun {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    -iteratedDerivWithin 2 (unitGreenLinearFun h) (Set.Icc 0 1) t = h t := by
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hd1 : EqOn (derivWithin (unitGreenLinearFun h) (Set.Icc 0 1)) (unitGreenLinearDeriv h)
      (Set.Icc 0 1) :=
    fun _ hs ↦ (hasDerivWithinAt_unitGreenLinearFun hh hs).derivWithin (hud _ hs)
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 ht),
    (hasDerivWithinAt_unitGreenLinearDeriv hh ht).derivWithin (hud t ht), neg_neg]

/-- Interior second-derivative inversion `-deriv (deriv (unitGreenLinearFun h)) t = h t` for
$t \in (0, 1)$. -/
theorem neg_deriv_deriv_unitGreenLinearFun {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    -deriv (deriv (unitGreenLinearFun h)) t = h t := by
  have hid := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
    ((contDiffOn_two_unitGreenLinearFun hh).contDiffAt (Icc_mem_nhds ht.1 ht.2))
    (Ioo_subset_Icc_self ht)
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hid
  rw [← hid]
  exact neg_iteratedDerivWithin_two_unitGreenLinearFun hh (Ioo_subset_Icc_self ht)

private lemma contDiffOn_two_unit_hasDerivAt {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt u (deriv u t) t :=
  ((hu.differentiableOn (by decide)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

private lemma contDiffOn_two_unit_deriv_hasDerivAt {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (deriv u) (deriv (deriv u) t) t :=
  ((((hu.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt

/-- Uniqueness for the homogeneous Dirichlet problem on $[0, 1]$: any $u \in C^2([0, 1])$ with
$u(0) = u(1) = 0$ and $-u''(t) = h(t)$ on $(0, 1)$ agrees on $[0, 1]$ with `unitGreenLinearFun h`.
-/
theorem eqOn_unitGreenLinearFun_of_neg_deriv_deriv_eq {h u : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hode : ∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = h t) :
    Set.EqOn u (unitGreenLinearFun h) (Set.Icc 0 1) := by
  let g := unitGreenLinearFun h
  have hg : ContDiffOn ℝ 2 g (Set.Icc 0 1) := contDiffOn_two_unitGreenLinearFun hh
  let w : ℝ → ℝ := fun t ↦ u t - g t
  have hw : ContDiffOn ℝ 2 w (Set.Icc 0 1) := hu.sub hg
  have hmid : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hw'_const : ∀ t ∈ Set.Ioo 0 1, deriv w t = deriv w (1 / 2) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦
        (contDiffOn_two_unit_deriv_hasDerivAt hw hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hd1 : deriv w =ᶠ[𝓝 s] fun x ↦ deriv u x - deriv g x :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ hx ↦
            ((contDiffOn_two_unit_hasDerivAt hu hx).fun_sub
              (contDiffOn_two_unit_hasDerivAt hg hx)).deriv
        have hu'' : deriv (deriv u) s = -h s := by linarith [hode s hs]
        have hg'' : deriv (deriv g) s = -h s := by
          linarith [neg_deriv_deriv_unitGreenLinearFun hh hs]
        rw [hd1.deriv_eq, ((contDiffOn_two_unit_deriv_hasDerivAt hu hs).fun_sub
          (contDiffOn_two_unit_deriv_hasDerivAt hg hs)).deriv, hu'', hg'', sub_self]; rfl)
      ht hmid
  let c : ℝ := deriv w (1 / 2)
  let φ : ℝ → ℝ := fun t ↦ w t - t * c
  have hφ_d : ∀ t ∈ Set.Ioo 0 1, HasDerivAt φ 0 t := fun t ht ↦ by
    have hw_at : HasDerivAt w c t := by
      have h := contDiffOn_two_unit_hasDerivAt hw ht; rwa [hw'_const t ht] at h
    convert hw_at.fun_sub ((hasDerivAt_id t).mul_const c) using 1
    · rfl
    · ring
  have hφ_Icc : ∀ t ∈ Set.Icc 0 1, φ t = φ (1 / 2) := fun t ht ↦
    ((closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).symm.trans_subset
      (c := Set.Icc 0 1 ∩ φ ⁻¹' {φ (1 / 2)})
      (closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs,
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun x hx ↦ (hφ_d x hx).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ (hφ_d x hx).deriv) hs hmid⟩)
        ((hw.continuousOn.sub (continuousOn_id.mul
          continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)) ht).2
  have hφ_mid : φ (1 / 2) = 0 := by
    rw [← hφ_Icc 0 ⟨le_rfl, zero_le_one⟩]
    dsimp only [φ, w, g]; rw [hu0, unitGreenLinearFun_zero]; ring
  have hφ1 : φ 1 = 0 := (hφ_Icc 1 ⟨zero_le_one, le_rfl⟩).trans hφ_mid
  have hc0 : c = 0 := by
    dsimp only [φ, w, g] at hφ1; rw [hu1, unitGreenLinearFun_one] at hφ1; linarith
  intro t ht
  have ht0 := (hφ_Icc t ht).trans hφ_mid
  dsimp only [φ, w, g] at ht0; rw [hc0] at ht0; linarith

end LinearGreenOperator

/-! ### 4. Nonlinear Hammerstein Operator and $C^2([0, 1])$ BVP Equivalence -/

section HammersteinOperator

/-- Continuity on $[0, 1]$ of the Nemytskii composition
$s \mapsto f(s, x(\mathrm{proj}_{[0, 1]} s))$ associated with continuous
$f : [0, 1] \times \mathbb{R} \to \mathbb{R}$ and $x \in C([0, 1])$. -/
theorem continuousOn_unitGreenRhs {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))) (Set.Icc 0 1) :=
  hf.comp (continuousOn_id.prodMk (x.continuous.comp continuous_projIcc).continuousOn)
    fun _ hs ↦ ⟨hs, trivial⟩

/-- Nonlinear Hammerstein Green integral operator $T : C([0, 1], \mathbb{R}) \to C([0, 1],
\mathbb{R})$ defined by $(T x)(t) = \int_0^1 G(t, s) f(s, x(s))\,ds$. -/
noncomputable def unitGreenOperator (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..1, unitDirichletGreen t.1 s * f s (x (Set.projIcc 0 1 zero_le_one s)),
    (contDiffOn_two_unitGreenLinearFun
      (continuousOn_unitGreenRhs hf x)).continuousOn.comp_continuous
        continuous_subtype_val Subtype.prop⟩

/-- Constructor unfolding identity for `unitGreenOperator`. -/
lemma unitGreenOperator_def (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    unitGreenOperator f hf x =
      ⟨fun t ↦ ∫ s in (0 : ℝ)..1,
          unitDirichletGreen t.1 s * f s (x (Set.projIcc 0 1 zero_le_one s)),
        (contDiffOn_two_unitGreenLinearFun
          (continuousOn_unitGreenRhs hf x)).continuousOn.comp_continuous
            continuous_subtype_val Subtype.prop⟩ := rfl

@[simp, grind =] lemma unitGreenOperator_apply (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    unitGreenOperator f hf x t =
      ∫ s in (0 : ℝ)..1, unitDirichletGreen t.1 s * f s (x (Set.projIcc 0 1 zero_le_one s)) := rfl

/-- Left boundary value `(unitGreenOperator f hf x) ⟨0, _⟩ = 0`. -/
theorem unitGreenOperator_zero (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    unitGreenOperator f hf x ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 :=
  unitGreenLinearFun_zero _

/-- Right boundary value `(unitGreenOperator f hf x) ⟨1, _⟩ = 0`. -/
theorem unitGreenOperator_one (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    unitGreenOperator f hf x ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 :=
  unitGreenLinearFun_one _

/-- Uniform distance bound `dist (unitGreenOperator f hf x) (unitGreenOperator f hf y) ≤
(1 / 8) * M` whenever `|f t.1 (x t) - f t.1 (y t)| ≤ M` across `t : Set.Icc (0 : ℝ) 1`. -/
theorem dist_unitGreenOperator_le {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    {x y : C(Set.Icc (0 : ℝ) 1, ℝ)} {M : ℝ}
    (hM : ∀ t : Set.Icc (0 : ℝ) 1, |f t.1 (x t) - f t.1 (y t)| ≤ M) :
    dist (unitGreenOperator f hf x) (unitGreenOperator f hf y) ≤ (1 / 8) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
  rw [Real.dist_eq, show unitGreenOperator f hf x t - unitGreenOperator f hf y t =
    unitGreenLinearFun (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s)) -
      f s (y (Set.projIcc 0 1 zero_le_one s))) t.1 from
    (unitGreenLinearFun_sub (continuousOn_unitGreenRhs hf x)
      (continuousOn_unitGreenRhs hf y) t.1).symm]
  refine abs_unitGreenLinearFun_le (fun s hs ↦ ?_) t.2
  rw [Set.projIcc_of_mem zero_le_one hs]
  exact hM ⟨s, hs⟩

/-- Continuity of the Hammerstein Green integral operator `unitGreenOperator f hf` on
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem continuous_unitGreenOperator {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ)) :
    Continuous (unitGreenOperator f hf) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let R : ℝ := ‖x₀‖ + 1
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hf.mono (prod_mono Subset.rfl (subset_univ _)))) ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun x hx ↦ ?_⟩
  have hx1 : dist x x₀ < 1 := lt_of_lt_of_le hx (min_le_left 1 δ)
  have hxδ : dist x x₀ < δ := lt_of_lt_of_le hx (min_le_right 1 δ)
  have hpt : ∀ t : Set.Icc (0 : ℝ) 1, |f t.1 (x t) - f t.1 (x₀ t)| ≤ ε := fun t ↦ by
    have hxt : x t ∈ Metric.closedBall (0 : ℝ) R := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have h2 : |x₀ t| ≤ ‖x₀‖ := by simpa [Real.norm_eq_abs] using x₀.norm_coe_le_norm t
      linarith [abs_sub_apply_le_dist x x₀ t, abs_sub_abs_le_abs_sub (x t) (x₀ t)]
    have hx₀t : x₀ t ∈ Metric.closedBall (0 : ℝ) R :=
      mem_closedBall_zero_iff.mpr ((x₀.norm_coe_le_norm t).trans (by dsimp [R]; linarith))
    have hd : dist (t.1, x t) (t.1, x₀ t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact (abs_sub_apply_le_dist x x₀ t).trans_lt hxδ
    exact (Real.dist_eq _ _ ▸ hδs (t.1, x t) ⟨t.2, hxt⟩ (t.1, x₀ t) ⟨t.2, hx₀t⟩ hd).le
  exact (dist_unitGreenOperator_le hf hpt).trans_lt (by linarith)

/-- Every fixed point `x : C(Set.Icc (0 : ℝ) 1, ℝ)` of `unitGreenOperator f hf` extends (via
`unitGreenLinearFun (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s)))`) to a function
`u : ℝ → ℝ` agreeing with `x` on $[0, 1]$ and satisfying `ContDiffOn ℝ 2 u (Set.Icc 0 1)`,
`u 0 = 0`, `u 1 = 0`, `-deriv (deriv u) t = f t (u t)` on $(0, 1)$, and
`-iteratedDerivWithin 2 u (Set.Icc 0 1) t = f t (u t)` on $[0, 1]$. -/
theorem exists_contDiffOn_two_of_isFixedPt_unitGreenOperator {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)} (hx : Function.IsFixedPt (unitGreenOperator f hf) x) :
    ∃ u : ℝ → ℝ,
      (∀ t : Set.Icc (0 : ℝ) 1, u t.1 = x t) ∧
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
      u 0 = 0 ∧ u 1 = 0 ∧
      (∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = f t (u t)) ∧
      (∀ t ∈ Set.Icc 0 1, -iteratedDerivWithin 2 u (Set.Icc 0 1) t = f t (u t)) := by
  let rhs : ℝ → ℝ := fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))
  have hrhs : ContinuousOn rhs (Set.Icc 0 1) := continuousOn_unitGreenRhs hf x
  let u : ℝ → ℝ := unitGreenLinearFun rhs
  have hux : ∀ t : Set.Icc (0 : ℝ) 1, u t.1 = x t := fun t ↦
    congrArg (fun y : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ y t) hx
  have hrhs_eq : ∀ {t : ℝ} (ht : t ∈ Set.Icc 0 1), rhs t = f t (u t) := fun {t} ht ↦ by
    dsimp [rhs]; rw [Set.projIcc_of_mem zero_le_one ht, ← hux ⟨t, ht⟩]
  refine ⟨u, hux, contDiffOn_two_unitGreenLinearFun hrhs, unitGreenLinearFun_zero rhs,
    unitGreenLinearFun_one rhs,
    fun t ht ↦ by rw [neg_deriv_deriv_unitGreenLinearFun hrhs ht, hrhs_eq (Ioo_subset_Icc_self ht)],
    fun t ht ↦ by rw [neg_iteratedDerivWithin_two_unitGreenLinearFun hrhs ht, hrhs_eq ht]⟩

/-- Conversely, any $u : \mathbb{R} \to \mathbb{R}$ with `ContDiffOn ℝ 2 u (Set.Icc 0 1)`,
`u 0 = 0`, `u 1 = 0`, and `-deriv (deriv u) t = f t (u t)` on $(0, 1)$ restricts on $[0, 1]$ to a
fixed point of `unitGreenOperator f hf`. -/
theorem isFixedPt_unitGreenOperator_of_contDiffOn_two {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hode : ∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = f t (u t)) :
    Function.IsFixedPt (unitGreenOperator f hf)
      ⟨fun t ↦ u t.1, hu.continuousOn.comp_continuous continuous_subtype_val Subtype.prop⟩ := by
  let x : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ u t.1, hu.continuousOn.comp_continuous continuous_subtype_val Subtype.prop⟩
  let rhs : ℝ → ℝ := fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))
  have hrhs : ContinuousOn rhs (Set.Icc 0 1) := continuousOn_unitGreenRhs hf x
  have hode_rhs : ∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = rhs t := fun t ht ↦ by
    rw [hode t ht]; dsimp [rhs, x]; rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
  have heq := eqOn_unitGreenLinearFun_of_neg_deriv_deriv_eq hrhs hu hu0 hu1 hode_rhs
  ext t; exact (heq t.2).symm

/-- Exact equivalence between fixed points `x : C(Set.Icc (0 : ℝ) 1, ℝ)` of
`unitGreenOperator f hf` and continuous functions on $[0, 1]$ extending to a $C^2([0, 1])$
solution of the homogeneous Dirichlet boundary value problem $-u''(t) = f(t, u(t))$ on $(0, 1)$
with $u(0) = u(1) = 0$. -/
theorem isFixedPt_unitGreenOperator_iff {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 1 ×ˢ Set.univ))
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Function.IsFixedPt (unitGreenOperator f hf) x ↔
      ∃ u : ℝ → ℝ,
        (∀ t : Set.Icc (0 : ℝ) 1, u t.1 = x t) ∧
        ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        u 0 = 0 ∧ u 1 = 0 ∧
        ∀ t ∈ Set.Ioo 0 1, -deriv (deriv u) t = f t (u t) := by
  constructor
  · intro hx
    obtain ⟨u, hux, hu, hu0, hu1, hode, -⟩ :=
      exists_contDiffOn_two_of_isFixedPt_unitGreenOperator hf hx
    exact ⟨u, hux, hu, hu0, hu1, hode⟩
  · rintro ⟨u, hux, hu, hu0, hu1, hode⟩
    have hx_eq : x = ⟨fun t ↦ u t.1,
        hu.continuousOn.comp_continuous continuous_subtype_val Subtype.prop⟩ := by
      ext t; exact (hux t).symm
    rw [hx_eq]
    exact isFixedPt_unitGreenOperator_of_contDiffOn_two hf hu hu0 hu1 hode

end HammersteinOperator

end Papers.arxiv_1810_10868
