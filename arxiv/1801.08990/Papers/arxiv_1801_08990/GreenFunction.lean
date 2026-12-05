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

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Green's Function, Cone Invariance, and Complete Continuity for a Third-Order Integral BVP

This module formalizes the problem setup, Green's function representation, a priori cone bounds,
and integral operator analysis under standard Lean axioms for the third-order integral boundary
value problem
$$u'''(t) + f(u(t)) = 0 \quad (t \in (0, 1)), \qquad
u(0) = u'(0) = 0, \quad u(1) = \int_0^1 g(s) u(s)\,ds.$$

## Main declarations

- **Hypotheses & solutions**: `IsNonnegContinuousNonlinear`, `weightMoment`, `weightIntegral`,
  `weightTruncMoment`, `IsAdmissibleBoundaryWeight`, `IsLinearBVPSolution`,
  `IsNonlinearBVPSolution`, `IsPositiveBVPSolution`, `IsPositiveSolutionC`.
- **Green's function & linear BVP**: `greenFun`, `greenLowerProfile`, `continuous_greenFun`,
  `greenFun_nonneg`, `greenFun_le`, `greenLowerProfile_mul_le_greenFun`,
  `half_theta_sq_mul_le_greenFun`, `linearBVPSolutionFun`,
  `contDiffOn_three_linearBVPSolutionFun`, `isLinearBVPSolution_linearBVPSolutionFun`,
  `eqOn_linearBVPSolutionFun_of_isLinearBVPSolution`,
  `isLinearBVPSolution_iff_eqOn_linearBVPSolutionFun`.
- **Cone, operator, & fixed points**: `coneFactor`, `bvpCone`, `isProperConvexCone_bvpCone`,
  `norm_le_of_isLinearBVPSolution`, `coneFactor_mul_norm_le_of_isLinearBVPSolution`,
  `coneFactor_mul_norm_le_sInf_of_isLinearBVPSolution`, `unitClamp`, `bvpOperator`,
  `mapsTo_bvpOperator_bvpCone`, `continuous_bvpOperator`,
  `isCompact_closure_image_bvpOperator`, `exists_isPositiveBVPSolution_of_fixedPt_bvpOperator`,
  `isPositiveSolutionC_iff_mem_bvpCone_fixedPt_ne_zero`,
  `exists_isPositiveBVPSolution_iff_exists_mem_bvpCone_fixedPt_ne_zero`,
  `zero_fixedPt_bvpOperator_not_positive`.

## Source correspondence

- `main.tex` (`arXiv:1801.08990v1`):
  - Sec. 1 (eqs. (1.1)–(1.2), `(H1)`–`(H2)`): `IsNonnegContinuousNonlinear`,
    `IsAdmissibleBoundaryWeight`, `IsNonlinearBVPSolution`.
  - Sec. 2, Def. 2.3: `IsPositiveBVPSolution`, `IsPositiveSolutionC`.
  - Sec. 2, Lem. 2.5 (eqs. (2.1)–(2.4)): `IsLinearBVPSolution`, `greenFun`, `weightMoment`,
    `linearBVPSolutionFun`, `isLinearBVPSolution_linearBVPSolutionFun`,
    `eqOn_linearBVPSolutionFun_of_isLinearBVPSolution`,
    `isLinearBVPSolution_iff_eqOn_linearBVPSolutionFun`.
  - Sec. 2, Lem. 2.6 (eqs. (2.5)–(2.10)): `greenLowerProfile`, `greenFun_nonneg`, `greenFun_le`,
    `greenLowerProfile_mul_le_greenFun`, `half_theta_sq_mul_le_greenFun`.
  - Sec. 2, Lem. 2.7 (eqs. (2.11)–(2.13)): `weightIntegral`, `weightTruncMoment`, `coneFactor`,
    `linearBVPSolutionFun_nonneg`, `linearBVPSolutionFun_le`, `norm_le_of_isLinearBVPSolution`,
    `coneFactor_mul_norm_le_of_isLinearBVPSolution`,
    `coneFactor_mul_norm_le_sInf_of_isLinearBVPSolution`.
  - Sec. 2, $K$, $A$ (eq. (2.14)), Rem. 2.8, Lem. 2.9: `bvpCone`, `isProperConvexCone_bvpCone`,
    `bvpOperator`, `bvpOperator_apply_le`, `norm_bvpOperator_le`,
    `bvpOperator_apply_ge_of_mem_Icc_theta`,
    `IsPositiveBVPSolution.mem_bvpCone_and_fixedPt_ne_zero`,
    `exists_isPositiveBVPSolution_of_fixedPt_bvpOperator`,
    `isPositiveSolutionC_iff_mem_bvpCone_fixedPt_ne_zero`,
    `exists_isPositiveBVPSolution_iff_exists_mem_bvpCone_fixedPt_ne_zero`,
    `zero_fixedPt_bvpOperator_not_positive`, `mapsTo_bvpOperator_bvpCone`,
    `continuous_bvpOperator`, `isCompact_closure_image_bvpOperator`.

## Formalization notes

- **Remark 2.8 (`main.tex` lines 366–368)**: The paper states that the nonlinear boundary value
  problem has a positive solution $u$ if and only if $u$ is a fixed point of $A$ in $K$. When
  $f(0) = 0$ (as in the superlinear example $f(u) = u^2 e^u$ of Section 4), $u = 0 \in K$ is a
  fixed point of $A$ that is not positive on $(0, 1)$. The exact equivalence requires $u \neq 0$,
  formalized in `isPositiveSolutionC_iff_mem_bvpCone_fixedPt_ne_zero` and witnessed by
  `zero_fixedPt_bvpOperator_not_positive`.
- **Operator domain (`main.tex` line 362)**: Condition `(H1)` only gives continuity of $f$ on
  $[0, \infty)$. To extend $A$ to all of $C([0, 1])$ cleanly while preserving the exact integral
  formula on $K$ and all nonnegative functions, `bvpOperator` evaluates $f(\max(0, u(s)))$ and
  defaults to $0$ only when the resulting integrand fails interval integrability on $[0, 1]$ (which
  never occurs under `(H1)`).
-/

@[expose] public section

namespace Papers.arxiv_1801_08990

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Standing Hypotheses, Boundary Moments, and Classical Solutions -/

/-- Standing hypothesis `(H1)`: $f$ is continuous and nonnegative on $[0, \infty)$. -/
def IsNonnegContinuousNonlinear (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ ∀ u : ℝ, 0 ≤ u → 0 ≤ f u
lemma isNonnegContinuousNonlinear_def (f : ℝ → ℝ) : IsNonnegContinuousNonlinear f =
    (ContinuousOn f (Set.Ici 0) ∧ ∀ u : ℝ, 0 ≤ u → 0 ≤ f u) := rfl
@[simp, grind =] lemma isNonnegContinuousNonlinear_iff {f : ℝ → ℝ} : IsNonnegContinuousNonlinear f ↔
    ContinuousOn f (Set.Ici 0) ∧ ∀ u : ℝ, 0 ≤ u → 0 ≤ f u := Iff.rfl

namespace IsNonnegContinuousNonlinear
lemma continuousOn {f : ℝ → ℝ} (hf : IsNonnegContinuousNonlinear f) :
    ContinuousOn f (Set.Ici 0) := hf.1
lemma nonneg {f : ℝ → ℝ} (hf : IsNonnegContinuousNonlinear f) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ f u := hf.2 u hu
end IsNonnegContinuousNonlinear
/-- Quadratic moment parameter $\mu = \int_0^1 t^2 g(t)\,dt$ of the boundary weight $g$. -/
noncomputable def weightMoment (g : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ 2 * g t
lemma weightMoment_def (g : ℝ → ℝ) : weightMoment g = ∫ t in (0 : ℝ)..1, t ^ 2 * g t := rfl
/-- Total boundary integral parameter $\alpha = \int_0^1 g(t)\,dt$ of the boundary weight $g$. -/
noncomputable def weightIntegral (g : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, g t
lemma weightIntegral_def (g : ℝ → ℝ) : weightIntegral g = ∫ t in (0 : ℝ)..1, g t := rfl
/-- Truncated boundary parameter $\beta(\theta) = \theta^2 \int_\theta^{1 - \theta} g(t)\,dt$. -/
noncomputable def weightTruncMoment (g : ℝ → ℝ) (θ : ℝ) : ℝ := θ ^ 2 * ∫ t in θ..(1 - θ), g t
lemma weightTruncMoment_def (g : ℝ → ℝ) (θ : ℝ) :
    weightTruncMoment g θ = θ ^ 2 * ∫ t in θ..(1 - θ), g t := rfl

private lemma integral_Icc_theta_le_integral_zero_one {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 1)) (hφ_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ s)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∫ s in θ..(1 - θ), φ s ≤ ∫ s in (0 : ℝ)..1, φ s := by
  have h0θ : (0 : ℝ) ≤ θ := hθ.1.le; have hθ1 : θ ≤ 1 - θ := by linarith [hθ.2]
  have h1θ : 1 - θ ≤ 1 := by linarith [hθ.1]
  have h1 : IntervalIntegrable φ volume 0 θ :=
    (hφ_cont.mono (Icc_subset_Icc le_rfl (by linarith [hθ.1]))).intervalIntegrable_of_Icc h0θ
  have h2 : IntervalIntegrable φ volume θ (1 - θ) :=
    (hφ_cont.mono (Icc_subset_Icc h0θ h1θ)).intervalIntegrable_of_Icc hθ1
  have h3 : IntervalIntegrable φ volume (1 - θ) 1 :=
    (hφ_cont.mono (Icc_subset_Icc (by linarith [hθ.2]) le_rfl)).intervalIntegrable_of_Icc h1θ
  have ha : 0 ≤ ∫ s in (0 : ℝ)..θ, φ s :=
    intervalIntegral.integral_nonneg h0θ fun s hs ↦ hφ_nn s ⟨hs.1, hs.2.trans (by linarith)⟩
  have hb : 0 ≤ ∫ s in (1 - θ)..1, φ s := intervalIntegral.integral_nonneg h1θ
    fun s hs ↦ hφ_nn s ⟨(by linarith : (0 : ℝ) ≤ 1 - θ).trans hs.1, hs.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]; linarith

/-- Standing hypothesis `(H2)`: $g$ is continuous and nonnegative on $[0, 1]$ and satisfies
$0 < \int_0^1 t^2 g(t)\,dt < 1$. -/
def IsAdmissibleBoundaryWeight (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧
    0 < weightMoment g ∧ weightMoment g < 1
lemma isAdmissibleBoundaryWeight_def (g : ℝ → ℝ) : IsAdmissibleBoundaryWeight g =
    (ContinuousOn g (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧
      0 < weightMoment g ∧ weightMoment g < 1) := rfl
@[simp, grind =] lemma isAdmissibleBoundaryWeight_iff {g : ℝ → ℝ} : IsAdmissibleBoundaryWeight g ↔
    ContinuousOn g (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧
      0 < weightMoment g ∧ weightMoment g < 1 := Iff.rfl
namespace IsAdmissibleBoundaryWeight
lemma continuousOn {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) : ContinuousOn g (Set.Icc 0 1) :=
  hg.1
lemma nonneg {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ g t := hg.2.1 t ht
lemma weightMoment_pos {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) :
    0 < weightMoment g := hg.2.2.1
lemma weightMoment_lt_one {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) :
    weightMoment g < 1 := hg.2.2.2
lemma one_sub_weightMoment_pos {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) :
    0 < 1 - weightMoment g := sub_pos.mpr hg.weightMoment_lt_one
lemma weightIntegral_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) :
    0 ≤ weightIntegral g := intervalIntegral.integral_nonneg zero_le_one fun _ hs ↦ hg.nonneg hs
lemma weightTruncMoment_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ weightTruncMoment g θ :=
  mul_nonneg (sq_nonneg θ) (intervalIntegral.integral_nonneg (by linarith [hθ.2]) fun _ hs ↦
    hg.nonneg ⟨hθ.1.trans hs.1, hs.2.trans (by linarith [hθ.1])⟩)
lemma weightTruncMoment_le_weightIntegral {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) : weightTruncMoment g θ ≤ weightIntegral g := by
  have hmid := integral_Icc_theta_le_integral_zero_one hg.continuousOn (fun _ hs ↦ hg.nonneg hs) hθ
  have hnn : 0 ≤ ∫ t in θ..(1 - θ), g t := intervalIntegral.integral_nonneg (by linarith [hθ.2])
    fun _ hs ↦ hg.nonneg ⟨hθ.1.le.trans hs.1, hs.2.trans (by linarith [hθ.1])⟩
  have hsq : θ ^ 2 ≤ 1 := by nlinarith only [hθ.1, hθ.2]
  exact (mul_le_mul_of_nonneg_right hsq hnn).trans (by simpa [weightIntegral_def] using hmid)
lemma one_sub_weightMoment_add_weightIntegral_pos {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) :
    0 < 1 - weightMoment g + weightIntegral g :=
  add_pos_of_pos_of_nonneg hg.one_sub_weightMoment_pos hg.weightIntegral_nonneg
lemma one_sub_weightMoment_add_weightTruncMoment_pos {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < 1 - weightMoment g + weightTruncMoment g θ :=
  add_pos_of_pos_of_nonneg hg.one_sub_weightMoment_pos (hg.weightTruncMoment_nonneg hθ)
lemma one_sub_weightMoment_add_weightTruncMoment_le {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    1 - weightMoment g + weightTruncMoment g θ ≤ 1 - weightMoment g + weightIntegral g :=
  add_le_add_right (hg.weightTruncMoment_le_weightIntegral hθ) _
end IsAdmissibleBoundaryWeight

/-- Classical solution predicate for the linear third-order integral boundary value problem
$u'''(t) + h(t) = 0$ on $(0, 1)$ with $u(0) = u'(0) = 0$ and $u(1) = \int_0^1 g(s) u(s)\,ds$. -/
def IsLinearBVPSolution (g h u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ DifferentiableOn ℝ (iteratedDeriv 2 u) (Set.Ioo 0 1) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 u t + h t = 0) ∧
    u 0 = 0 ∧ derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = ∫ s in (0 : ℝ)..1, g s * u s
lemma isLinearBVPSolution_def (g h u : ℝ → ℝ) : IsLinearBVPSolution g h u =
    (ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ DifferentiableOn ℝ (iteratedDeriv 2 u) (Set.Ioo 0 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 u t + h t = 0) ∧
      u 0 = 0 ∧ derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = ∫ s in (0 : ℝ)..1, g s * u s) := rfl
@[simp, grind =] lemma isLinearBVPSolution_iff {g h u : ℝ → ℝ} : IsLinearBVPSolution g h u ↔
    ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ DifferentiableOn ℝ (iteratedDeriv 2 u) (Set.Ioo 0 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 u t + h t = 0) ∧
      u 0 = 0 ∧ derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = ∫ s in (0 : ℝ)..1, g s * u s := Iff.rfl

/-- Classical solution predicate for the nonlinear third-order integral boundary value problem
$u'''(t) + f(u(t)) = 0$ on $(0, 1)$ with $u(0) = u'(0) = 0$ and $u(1) = \int_0^1 g(s) u(s)\,ds$. -/
def IsNonlinearBVPSolution (f g u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ DifferentiableOn ℝ (iteratedDeriv 2 u) (Set.Ioo 0 1) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 u t + f (u t) = 0) ∧
    u 0 = 0 ∧ derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = ∫ s in (0 : ℝ)..1, g s * u s
lemma isNonlinearBVPSolution_def (f g u : ℝ → ℝ) : IsNonlinearBVPSolution f g u =
    (ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ DifferentiableOn ℝ (iteratedDeriv 2 u) (Set.Ioo 0 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 u t + f (u t) = 0) ∧
      u 0 = 0 ∧ derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = ∫ s in (0 : ℝ)..1, g s * u s) := rfl
@[simp, grind =] lemma isNonlinearBVPSolution_iff {f g u : ℝ → ℝ} : IsNonlinearBVPSolution f g u ↔
    ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ DifferentiableOn ℝ (iteratedDeriv 2 u) (Set.Ioo 0 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 u t + f (u t) = 0) ∧
      u 0 = 0 ∧ derivWithin u (Set.Icc 0 1) 0 = 0 ∧ u 1 = ∫ s in (0 : ℝ)..1, g s * u s := Iff.rfl

/-- A positive classical solution of the nonlinear third-order integral boundary value problem:
a classical solution $u$ on $[0, 1]$ satisfying $u(t) > 0$ for all $t \in (0, 1)$. -/
def IsPositiveBVPSolution (f g u : ℝ → ℝ) : Prop :=
  IsNonlinearBVPSolution f g u ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < u t
lemma isPositiveBVPSolution_def (f g u : ℝ → ℝ) : IsPositiveBVPSolution f g u =
    (IsNonlinearBVPSolution f g u ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < u t) := rfl
@[simp, grind =] lemma isPositiveBVPSolution_iff {f g u : ℝ → ℝ} : IsPositiveBVPSolution f g u ↔
    IsNonlinearBVPSolution f g u ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < u t := Iff.rfl
lemma IsPositiveBVPSolution.nonneg_on_Icc {f g u : ℝ → ℝ} (hu : IsPositiveBVPSolution f g u) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u t := fun t ht ↦ by
  have hsub : closure (Set.Ioo (0 : ℝ) 1) ⊆ Set.Icc (0 : ℝ) 1 ∩ u ⁻¹' Set.Ici (0 : ℝ) :=
    closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, (hu.2 s hs).le⟩)
      (hu.1.1.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  exact (hsub ((closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).symm ▸ ht)).2

/-- Predicate on $C([0, 1], \mathbb{R})$ asserting that $u$ is the restriction to $[0, 1]$ of a
positive classical solution of the nonlinear third-order integral boundary value problem. -/
def IsPositiveSolutionC (f g : ℝ → ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) : Prop :=
  ∃ U : ℝ → ℝ, (∀ t : Set.Icc (0 : ℝ) 1, U t.1 = u t) ∧ IsPositiveBVPSolution f g U
lemma isPositiveSolutionC_def (f g : ℝ → ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsPositiveSolutionC f g u =
      ∃ U : ℝ → ℝ, (∀ t : Set.Icc (0 : ℝ) 1, U t.1 = u t) ∧ IsPositiveBVPSolution f g U := rfl
@[simp, grind =] lemma isPositiveSolutionC_iff {f g : ℝ → ℝ} {u : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    IsPositiveSolutionC f g u ↔
      ∃ U : ℝ → ℝ, (∀ t : Set.Icc (0 : ℝ) 1, U t.1 = u t) ∧ IsPositiveBVPSolution f g U := Iff.rfl

/-! ### 2. Green's Function, Lower Weight, and Pointwise Bounds -/

/-- Green's function $G(t, s)$ defined by $\frac{1}{2} s (1 - t)(2t - ts - s)$ for $s \le t$ and
$\frac{1}{2} (1 - s)^2 t^2$ for $t \le s$. -/
noncomputable def greenFun (t s : ℝ) : ℝ :=
  if s ≤ t then (1 / 2 : ℝ) * s * (1 - t) * (2 * t - t * s - s)
  else (1 / 2 : ℝ) * (1 - s) ^ 2 * t ^ 2
lemma greenFun_def : greenFun = fun t s ↦
    if s ≤ t then (1 / 2 : ℝ) * s * (1 - t) * (2 * t - t * s - s)
    else (1 / 2 : ℝ) * (1 - s) ^ 2 * t ^ 2 := rfl
@[simp, grind =] lemma greenFun_apply (t s : ℝ) : greenFun t s =
    if s ≤ t then (1 / 2 : ℝ) * s * (1 - t) * (2 * t - t * s - s)
    else (1 / 2 : ℝ) * (1 - s) ^ 2 * t ^ 2 := rfl
lemma greenFun_of_le {t s : ℝ} (hst : s ≤ t) :
    greenFun t s = (1 / 2 : ℝ) * s * (1 - t) * (2 * t - t * s - s) := by simp [hst]
lemma greenFun_of_ge {t s : ℝ} (hts : t ≤ s) :
    greenFun t s = (1 / 2 : ℝ) * (1 - s) ^ 2 * t ^ 2 := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · simp only [greenFun_apply, le_refl, ↓reduceIte]; ring
  · simp [not_le.mpr hlt]
lemma greenFun_one_left {s : ℝ} (hs : s ≤ 1) : greenFun 1 s = 0 := by rw [greenFun_of_le hs]; ring

/-- Joint continuity of `Function.uncurry greenFun` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_greenFun : Continuous (Function.uncurry greenFun) := by
  change Continuous fun p : ℝ × ℝ ↦
    if p.2 ≤ p.1 then (1 / 2 : ℝ) * p.2 * (1 - p.1) * (2 * p.1 - p.1 * p.2 - p.2)
    else (1 / 2 : ℝ) * (1 - p.2) ^ 2 * p.1 ^ 2
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd continuous_fst ?_
  intro p hp; have heq : p.2 = p.1 := hp; rw [heq]; ring
lemma continuous_greenFun_snd (t : ℝ) : Continuous (greenFun t) :=
  continuous_greenFun.comp (continuous_const.prodMk continuous_id)
lemma continuous_greenFun_fst (s : ℝ) : Continuous (fun t ↦ greenFun t s) :=
  continuous_greenFun.comp (continuous_id.prodMk continuous_const)

/-- Lower weight profile $\rho(t) = \frac{1}{2} \min\{t^2, t(1 - t)\}$ for the Green's
function. -/
noncomputable def greenLowerProfile (t : ℝ) : ℝ := (1 / 2 : ℝ) * min (t ^ 2) (t * (1 - t))
lemma greenLowerProfile_def :
    greenLowerProfile = fun t ↦ (1 / 2 : ℝ) * min (t ^ 2) (t * (1 - t)) := rfl
@[simp, grind =] lemma greenLowerProfile_apply (t : ℝ) :
    greenLowerProfile t = (1 / 2 : ℝ) * min (t ^ 2) (t * (1 - t)) := rfl
lemma greenLowerProfile_eq_ite {t : ℝ} (ht : 0 ≤ t) :
    greenLowerProfile t = (1 / 2 : ℝ) * if t ≤ 1 / 2 then t ^ 2 else t * (1 - t) := by
  rw [greenLowerProfile_apply]; congr 1
  split_ifs with h
  · exact min_eq_left (by nlinarith only [ht, h])
  · exact min_eq_right (by nlinarith only [ht, h])
lemma greenLowerProfile_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ greenLowerProfile t :=
  mul_nonneg (by norm_num) (le_min (sq_nonneg t) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)))
lemma greenLowerProfile_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < greenLowerProfile t :=
  mul_pos (by norm_num) (lt_min (sq_pos_of_pos ht.1) (mul_pos ht.1 (sub_pos.mpr ht.2)))
lemma greenLowerProfile_ge_half_theta_sq {θ t : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht : t ∈ Set.Icc θ (1 - θ)) : θ ^ 2 / 2 ≤ greenLowerProfile t := by
  have h1 : θ ^ 2 ≤ t ^ 2 := by nlinarith only [hθ.1, ht.1]
  have h2 : θ ^ 2 ≤ t * (1 - t) := by
    have hdiff : t * (1 - t) - θ * (1 - θ) = (t - θ) * (1 - θ - t) := by ring
    have hprod : 0 ≤ (t - θ) * (1 - θ - t) := mul_nonneg (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    nlinarith only [hθ.1, hθ.2, hdiff, hprod]
  rw [greenLowerProfile_apply]; linarith [le_min h1 h2]

/-- Nonnegativity $G(t, s) \ge 0$ for all $t, s \in [0, 1]$. -/
theorem greenFun_nonneg {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ greenFun t s := by
  by_cases hst : s ≤ t
  · rw [greenFun_of_le hst, show (1 / 2 : ℝ) * s * (1 - t) * (2 * t - t * s - s) =
      (1 / 2 : ℝ) * s * (1 - t) * ((t - s) + t * (1 - s)) by ring]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr ht.2))
      (add_nonneg (sub_nonneg.mpr hst) (mul_nonneg ht.1 (sub_nonneg.mpr hs.2)))
  · rw [greenFun_of_ge (not_le.mp hst).le]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)

/-- Upper bound $G(t, s) \le s(1 - s)^2$ for all $t, s \in [0, 1]$. -/
theorem greenFun_le {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    greenFun t s ≤ s * (1 - s) ^ 2 := by
  by_cases hst : s ≤ t
  · rw [greenFun_of_le hst, show (1 / 2 : ℝ) * s * (1 - t) * (2 * t - t * s - s) =
      (1 / 2 : ℝ) * s * (1 - t) * ((t - s) + t * (1 - s)) by ring]
    calc (1 / 2 : ℝ) * s * (1 - t) * ((t - s) + t * (1 - s))
        ≤ (1 / 2 : ℝ) * s * (1 - s) * (2 * (1 - s)) := mul_le_mul (mul_le_mul_of_nonneg_left
            (by linarith) (mul_nonneg (by norm_num) hs.1)) (by nlinarith only [ht.2, hs.2])
          (add_nonneg (sub_nonneg.mpr hst) (mul_nonneg ht.1 (sub_nonneg.mpr hs.2)))
          (mul_nonneg (mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr hs.2))
      _ = s * (1 - s) ^ 2 := by ring
  · have hts : t ≤ s := (not_le.mp hst).le; rw [greenFun_of_ge hts]
    nlinarith only [(by nlinarith only [ht.1, hts, hs.2] : t ^ 2 ≤ s), sq_nonneg (1 - s)]

/-- Lower bound $\rho(t) s(1 - s)^2 \le G(t, s)$ for all $t, s \in [0, 1]$. -/
theorem greenLowerProfile_mul_le_greenFun {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : greenLowerProfile t * (s * (1 - s) ^ 2) ≤ greenFun t s := by
  have hsq : (1 - s) ^ 2 ≤ 1 - s := by nlinarith only [hs.1, sub_nonneg.mpr hs.2]
  by_cases hst : s ≤ t
  · rw [greenFun_of_le hst, show (1 / 2 : ℝ) * s * (1 - t) * (2 * t - t * s - s) =
      (1 / 2 : ℝ) * s * (1 - t) * ((t - s) + t * (1 - s)) by ring]
    calc greenLowerProfile t * (s * (1 - s) ^ 2)
        ≤ (1 / 2 : ℝ) * (t * (1 - t)) * (s * (1 - s) ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
          (mul_nonneg hs.1 (sq_nonneg _))
      _ ≤ (1 / 2 : ℝ) * (t * (1 - t)) * (s * (1 - s)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq hs.1)
          (mul_nonneg (by norm_num) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)))
      _ = (1 / 2 : ℝ) * s * (1 - t) * (t * (1 - s)) := by ring
      _ ≤ (1 / 2 : ℝ) * s * (1 - t) * ((t - s) + t * (1 - s)) := mul_le_mul_of_nonneg_left
          (by linarith [sub_nonneg.mpr hst])
          (mul_nonneg (mul_nonneg (by norm_num) hs.1) (sub_nonneg.mpr ht.2))
  · rw [greenFun_of_ge (not_le.mp hst).le]
    calc greenLowerProfile t * (s * (1 - s) ^ 2)
        ≤ (1 / 2 : ℝ) * t ^ 2 * (s * (1 - s) ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
          (mul_nonneg hs.1 (sq_nonneg _))
      _ ≤ (1 / 2 : ℝ) * t ^ 2 * (1 * (1 - s) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)) (by positivity)
      _ = (1 / 2 : ℝ) * (1 - s) ^ 2 * t ^ 2 := by ring

/-- Uniform positive lower bound $\frac{\theta^2}{2} s(1 - s)^2 \le G(t, s)$ on
$[\theta, 1 - \theta] \times [0, 1]$ for $\theta \in (0, 1/2)$. -/
theorem half_theta_sq_mul_le_greenFun {θ t s : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht : t ∈ Set.Icc θ (1 - θ)) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (θ ^ 2 / 2) * (s * (1 - s) ^ 2) ≤ greenFun t s :=
  (mul_le_mul_of_nonneg_right (greenLowerProfile_ge_half_theta_sq hθ ht)
    (mul_nonneg hs.1 (sq_nonneg _))).trans
    (greenLowerProfile_mul_le_greenFun ⟨hθ.1.le.trans ht.1, ht.2.trans (by linarith [hθ.1])⟩ hs)

/-! ### 3. Linear BVP Representation and Uniqueness -/

/-- Green's integral representation for the linear third-order integral BVP:
$$u(t) = \int_0^1 G(t, s) h(s)\,ds + \frac{t^2}{1 - \mu}
\int_0^1 g(\tau) \left[\int_0^1 G(\tau, s) h(s)\,ds\right] d\tau.$$ -/
noncomputable def linearBVPSolutionFun (g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, greenFun t s * h s) +
    (t ^ 2 / (1 - weightMoment g)) *
      ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s)
lemma linearBVPSolutionFun_def (g h : ℝ → ℝ) : linearBVPSolutionFun g h = fun t ↦
    (∫ s in (0 : ℝ)..1, greenFun t s * h s) + (t ^ 2 / (1 - weightMoment g)) *
      ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s) := rfl
@[simp, grind =] lemma linearBVPSolutionFun_apply (g h : ℝ → ℝ) (t : ℝ) :
    linearBVPSolutionFun g h t = (∫ s in (0 : ℝ)..1, greenFun t s * h s) +
      (t ^ 2 / (1 - weightMoment g)) *
        ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s) := rfl

private lemma continuous_integral_greenFun_mul {h : ℝ → ℝ}
    (hh : IntervalIntegrable h MeasureTheory.volume 0 1) :
    Continuous fun t ↦ ∫ s in (0 : ℝ)..1, greenFun t s * h s := by
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨C₀, hC₀⟩ := (((isCompact_Icc : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1))).prod
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).image_of_continuousOn
      continuous_greenFun.continuousOn).isBounded.subset_closedBall (0 : ℝ)
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun s ↦ max C₀ 0 * |h s|) (x₀ := t₀) (a := 0) (b := 1)
    (Eventually.of_forall fun t ↦ by rw [uIoc_of_le zero_le_one]; exact
      (continuous_greenFun_snd t).aestronglyMeasurable.mul hh.1.aestronglyMeasurable)
    ?_ (hh.abs.const_mul (max C₀ 0))
    (Eventually.of_forall fun s _ ↦ ((continuous_greenFun_fst s).mul continuous_const).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
  have hd : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  rw [abs_sub_lt_iff] at hd
  filter_upwards with s hs; rw [uIoc_of_le zero_le_one] at hs
  have hm := hC₀ ⟨(t, s), ⟨⟨by linarith, by linarith⟩, hs.1.le, hs.2⟩, rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hm; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hm.trans (le_max_left _ _)) (abs_nonneg _)

lemma continuous_linearBVPSolutionFun_of_integrable (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h MeasureTheory.volume 0 1) : Continuous (linearBVPSolutionFun g h) :=
  (continuous_integral_greenFun_mul hh).add (((continuous_pow 2).div_const _).mul continuous_const)
lemma continuous_linearBVPSolutionFun (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) : Continuous (linearBVPSolutionFun g h) :=
  continuous_linearBVPSolutionFun_of_integrable g (hh.intervalIntegrable_of_Icc zero_le_one)

/-- Identity decomposing $\int_0^1 G(t, s) h(s)\,ds$ for $t \in [0, 1]$ into the threefold
Volterra primitive $-\frac{1}{2} \int_0^t (t - s)^2 h(s)\,ds$ plus a quadratic term. -/
theorem integral_greenFun_mul_eq {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∫ s in (0 : ℝ)..1, greenFun t s * h s =
      -(1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, (t - s) ^ 2 * h s) +
        (t ^ 2 / 2) * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * h s := by
  have hG : ContinuousOn (fun s ↦ greenFun t s * h s) (Set.Icc 0 1) :=
    (continuous_greenFun_snd t).continuousOn.mul hh
  have hsq : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ 2 * h s) (Set.Icc 0 1) :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn.mul hh
  have hint_sq1 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ 2 * h s) volume 0 t :=
    (hsq.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint_sq2 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ 2 * h s) volume t 1 :=
    (hsq.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
  have hint_sub : IntervalIntegrable (fun s ↦ (t - s) ^ 2 * h s) volume 0 t :=
    ((((continuous_const.sub continuous_id).pow 2).continuousOn.mul hh).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have h1 : ∫ s in (0 : ℝ)..t, greenFun t s * h s = ∫ s in (0 : ℝ)..t,
      ((t ^ 2 / 2) * ((1 - s) ^ 2 * h s) + -(1 / 2 : ℝ) * ((t - s) ^ 2 * h s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [greenFun_of_le hs.2]; ring
  have h2 : ∫ s in t..1, greenFun t s * h s = ∫ s in t..1, (t ^ 2 / 2) * ((1 - s) ^ 2 * h s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.2] at hs; rw [greenFun_of_ge hs.1]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hG.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    ((hG.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2), h1, h2,
    intervalIntegral.integral_add (hint_sq1.const_mul _) (hint_sub.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals hint_sq1 hint_sq2]; ring

private noncomputable def linearBVPQuadCoeff (g h : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, (1 - s) ^ 2 * h s) +
    (1 / (1 - weightMoment g)) * ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s)
private noncomputable def linearBVPSolutionPoly (g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (t ^ 2 * (∫ s in (0 : ℝ)..t, h s) - 2 * t * (∫ s in (0 : ℝ)..t, s * h s) +
    ∫ s in (0 : ℝ)..t, s ^ 2 * h s) + linearBVPQuadCoeff g h * t ^ 2
private noncomputable def linearBVPSolutionDeriv1 (g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(t * (∫ s in (0 : ℝ)..t, h s) - ∫ s in (0 : ℝ)..t, s * h s) + 2 * linearBVPQuadCoeff g h * t
private noncomputable def linearBVPSolutionDeriv2 (g h : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∫ s in (0 : ℝ)..t, h s) + 2 * linearBVPQuadCoeff g h

private lemma eqOn_linearBVPSolutionPoly {g h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    Set.EqOn (linearBVPSolutionFun g h) (linearBVPSolutionPoly g h) (Set.Icc 0 1) := by
  intro t ht; rw [linearBVPSolutionFun_apply, integral_greenFun_mul_eq hh ht]
  have hint0 : IntervalIntegrable h volume 0 t :=
    (hh.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint1 : IntervalIntegrable (fun s ↦ s * h s) volume 0 t :=
    ((continuousOn_id.mul hh).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * h s) volume 0 t :=
    (((continuousOn_id.pow 2).mul hh).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hexp : ∫ s in (0 : ℝ)..t, (t - s) ^ 2 * h s = t ^ 2 * (∫ s in (0 : ℝ)..t, h s) -
      2 * t * (∫ s in (0 : ℝ)..t, s * h s) + ∫ s in (0 : ℝ)..t, s ^ 2 * h s := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ by ring : Set.EqOn
      (fun s ↦ (t - s) ^ 2 * h s) (fun s ↦ (t ^ 2 * h s - 2 * t * (s * h s)) + s ^ 2 * h s)
      (uIcc 0 t)), intervalIntegral.integral_add
      ((hint0.const_mul (t ^ 2)).sub (hint1.const_mul (2 * t))) hint2,
      intervalIntegral.integral_sub (hint0.const_mul _) (hint1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [linearBVPSolutionPoly, linearBVPQuadCoeff, hexp]; ring

private lemma hasDerivWithinAt_prim_pow {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, s ^ k * h s) (t ^ k * h t) (Set.Icc 0 1) t := by
  have : Fact (t ∈ Set.Icc (0 : ℝ) 1) := ⟨ht⟩; have hfk := (continuousOn_id.pow k).mul hh
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hfk.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hfk.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hfk t ht)

private lemma hasDerivWithinAt_linearBVPSolutionPoly {g h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (linearBVPSolutionPoly g h) (linearBVPSolutionDeriv1 g h t)
      (Set.Icc 0 1) t ∧
    HasDerivWithinAt (linearBVPSolutionDeriv1 g h) (linearBVPSolutionDeriv2 g h t)
      (Set.Icc 0 1) t ∧
    HasDerivWithinAt (linearBVPSolutionDeriv2 g h) (-h t) (Set.Icc 0 1) t := by
  have hd0 : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, h s) (h t) (Set.Icc 0 1) t := by
    simpa using hasDerivWithinAt_prim_pow hh 0 ht
  have hd1 : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, s * h s) (t * h t) (Set.Icc 0 1) t := by
    simpa using hasDerivWithinAt_prim_pow hh 1 ht
  have hsq : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * t) (Set.Icc 0 1) t := by
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Set.Icc 0 1)
  have hlin : HasDerivWithinAt (fun x : ℝ ↦ 2 * x) 2 (Set.Icc 0 1) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).hasDerivWithinAt (s := Set.Icc 0 1)
  have hid : HasDerivWithinAt (fun x : ℝ ↦ x) 1 (Set.Icc 0 1) t :=
    (hasDerivAt_id t).hasDerivWithinAt
  refine ⟨?_, ?_, ?_⟩
  · convert ((((hsq.mul hd0).fun_sub (hlin.mul hd1)).fun_add (hasDerivWithinAt_prim_pow hh 2 ht)
      ).const_mul (-(1 / 2 : ℝ))).fun_add (hsq.const_mul (linearBVPQuadCoeff g h)) using 1
    · funext x; simp only [Pi.mul_apply, linearBVPSolutionPoly]
    · simp only [linearBVPSolutionDeriv1]; ring
  · convert ((hid.mul hd0).fun_sub hd1).neg.fun_add
      (hid.const_mul (2 * linearBVPQuadCoeff g h)) using 1
    · funext x; simp only [Pi.neg_apply, Pi.mul_apply, linearBVPSolutionDeriv1]
    · simp only [linearBVPSolutionDeriv2]; ring
  · convert hd0.neg.add_const (2 * linearBVPQuadCoeff g h) using 1
    funext x; simp only [Pi.neg_apply, linearBVPSolutionDeriv2]

private lemma contDiffOn_succ_of_hasDerivWithinAt {f f' : ℝ → ℝ} {n : ℕ}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t)
    (hcd' : ContDiffOn ℝ n f' (Set.Icc 0 1)) : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, fun h ↦ by simp at h,
    hcd'.congr fun t ht ↦ (hd t ht).derivWithin (hud t ht)⟩

/-- $C^3$-regularity of `linearBVPSolutionFun g h` on $[0, 1]$ for continuous $h$. -/
theorem contDiffOn_three_linearBVPSolutionFun (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContDiffOn ℝ 3 (linearBVPSolutionFun g h) (Set.Icc 0 1) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    hasDerivWithinAt_linearBVPSolutionPoly (g := g) hh ht
  have h2 := contDiffOn_succ_of_hasDerivWithinAt (fun t ht ↦ (hd t ht).2.2)
    (contDiffOn_zero.mpr hh.neg)
  have h1 := contDiffOn_succ_of_hasDerivWithinAt (fun t ht ↦ (hd t ht).2.1) h2
  exact (contDiffOn_succ_of_hasDerivWithinAt (fun t ht ↦ (hd t ht).1) h1).congr
    (eqOn_linearBVPSolutionPoly hh)

/-- Existence part of the linear BVP representation: for continuous $g$ and $h$ on $[0, 1]$ with
$\mu \neq 1$, `linearBVPSolutionFun g h` satisfies `IsLinearBVPSolution g h`. -/
theorem isLinearBVPSolution_linearBVPSolutionFun {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hμ : weightMoment g ≠ 1)
    (hh : ContinuousOn h (Set.Icc 0 1)) : IsLinearBVPSolution g h (linearBVPSolutionFun g h) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hcd2 : ContDiffOn ℝ 2 (linearBVPSolutionFun g h) (Set.Icc 0 1) :=
    (contDiffOn_three_linearBVPSolutionFun g hh).of_le (by decide)
  have h_eq := eqOn_linearBVPSolutionPoly (g := g) hh
  have h_deriv1 : EqOn (derivWithin (linearBVPSolutionFun g h) (Set.Icc 0 1))
      (linearBVPSolutionDeriv1 g h) (Set.Icc 0 1) := fun t ht ↦ by
    rw [derivWithin_congr h_eq (h_eq ht)]
    exact (hasDerivWithinAt_linearBVPSolutionPoly hh ht).1.derivWithin (hud _ ht)
  have h_deriv2 : EqOn (iteratedDerivWithin 2 (linearBVPSolutionFun g h) (Set.Icc 0 1))
      (linearBVPSolutionDeriv2 g h) (Set.Icc 0 1) := fun t ht ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr h_deriv1 (h_deriv1 ht)]
    exact (hasDerivWithinAt_linearBVPSolutionPoly hh ht).2.1.derivWithin (hud _ ht)
  have h_interior : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDeriv 2 (linearBVPSolutionFun g h)) (-h t) t := fun t ht ↦ by
    have hev : iteratedDeriv 2 (linearBVPSolutionFun g h) =ᶠ[𝓝 t] linearBVPSolutionDeriv2 g h :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
        rw [← iteratedDerivWithin_eq_iteratedDeriv hud
          (hcd2.contDiffAt (Icc_mem_nhds hs.1 hs.2)) (Ioo_subset_Icc_self hs)]
        exact h_deriv2 (Ioo_subset_Icc_self hs)
    exact ((hasDerivWithinAt_linearBVPSolutionPoly hh (Ioo_subset_Icc_self ht)).2.2.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq hev
  have hu1 : linearBVPSolutionFun g h 1 = ∫ s in (0 : ℝ)..1, g s * linearBVPSolutionFun g h s := by
    set B : ℝ := ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s)
    have hG1 : ∫ s in (0 : ℝ)..1, greenFun 1 s * h s = 0 := by
      have hc : ∫ s in (0 : ℝ)..1, greenFun 1 s * h s = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs; rw [greenFun_one_left hs.2, zero_mul]
      rw [hc, intervalIntegral.integral_zero]
    have hInt1 : IntervalIntegrable (fun τ ↦ g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s)
        volume 0 1 := (hg.mul (continuous_integral_greenFun_mul
          (hh.intervalIntegrable_of_Icc zero_le_one)).continuousOn).intervalIntegrable_of_Icc
          zero_le_one
    have hInt2 : IntervalIntegrable (fun τ ↦ (B / (1 - weightMoment g)) * (τ ^ 2 * g τ))
        volume 0 1 := (((continuousOn_id.pow 2).mul hg).const_mul _).intervalIntegrable_of_Icc
          zero_le_one
    have h_lhs : linearBVPSolutionFun g h 1 = B / (1 - weightMoment g) := by
      rw [linearBVPSolutionFun_apply, hG1, zero_add, one_pow, one_div, mul_comm, div_eq_mul_inv]
    have h_rhs : ∫ τ in (0 : ℝ)..1, g τ * linearBVPSolutionFun g h τ =
        B + (B / (1 - weightMoment g)) * weightMoment g := by
      have hc : ∫ τ in (0 : ℝ)..1, g τ * linearBVPSolutionFun g h τ = ∫ τ in (0 : ℝ)..1,
          (g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s) +
            (B / (1 - weightMoment g)) * (τ ^ 2 * g τ)) :=
        intervalIntegral.integral_congr fun τ _ ↦ by rw [linearBVPSolutionFun_apply]; ring
      rw [hc, intervalIntegral.integral_add hInt1 hInt2, intervalIntegral.integral_const_mul]; rfl
    rw [h_lhs, h_rhs]; field_simp [sub_ne_zero.mpr hμ.symm]; ring
  refine ⟨hcd2, fun t ht ↦ (h_interior t ht).differentiableAt.differentiableWithinAt,
    fun t ht ↦ by rw [iteratedDeriv_succ, (h_interior t ht).deriv]; ring,
    by rw [h_eq ⟨le_rfl, zero_le_one⟩]; simp [linearBVPSolutionPoly],
    by rw [h_deriv1 ⟨le_rfl, zero_le_one⟩]; simp [linearBVPSolutionDeriv1], hu1⟩

private lemma contDiffOn_two_deriv_hasDerivAt {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv u) (deriv (deriv u) t) t :=
  ((((hu.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt

private lemma eq_zero_on_Icc_of_deriv_eq {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ 0 t) (h0 : φ 0 = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = 0 := fun t ht ↦ by
  have hmin : closure (Set.Ioo (0 : ℝ) 1) ⊆ Set.Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ (1 / 2)} :=
    closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, IsOpen.is_const_of_deriv_eq_zero
      isOpen_Ioo isPreconnected_Ioo
      (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hderiv x hx).deriv) hs ⟨by norm_num, by norm_num⟩⟩)
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have hc := (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).symm.trans_subset hmin
  exact (hc ht).2.trans ((hc ⟨le_rfl, zero_le_one⟩).2.symm.trans h0)

/-- Uniqueness part of the linear BVP representation: any classical solution `u` of
`IsLinearBVPSolution g h` agrees on $[0, 1]$ with `linearBVPSolutionFun g h`. -/
theorem eqOn_linearBVPSolutionFun_of_isLinearBVPSolution {g h u : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hμ : weightMoment g ≠ 1)
    (hh : ContinuousOn h (Set.Icc 0 1)) (hu : IsLinearBVPSolution g h u) :
    Set.EqOn u (linearBVPSolutionFun g h) (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hv := isLinearBVPSolution_linearBVPSolutionFun hg hμ hh
  let v := linearBVPSolutionFun g h; let w : ℝ → ℝ := fun t ↦ u t - v t
  have hw_cd : ContDiffOn ℝ 2 w (Set.Icc 0 1) := hu.1.sub hv.1
  have hw2_deriv_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (iteratedDeriv 2 w) 0 t := fun t ht ↦ by
    have hev : iteratedDeriv 2 w =ᶠ[𝓝 t] fun s ↦ iteratedDeriv 2 u s - iteratedDeriv 2 v s :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
        have hd1 : deriv w =ᶠ[𝓝 s] fun x ↦ deriv u x - deriv v x :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun x hx ↦
            (((hu.1.differentiableOn (by decide)).differentiableAt
              (Icc_mem_nhds hx.1 hx.2)).hasDerivAt.sub (((hv.1.differentiableOn
                (by decide)).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt)).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
          iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq,
          ((contDiffOn_two_deriv_hasDerivAt hu.1 hs).fun_sub
            (contDiffOn_two_deriv_hasDerivAt hv.1 hs)).deriv]
    have hdu2 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t := by
      rw [iteratedDeriv_succ (n := 2)]
      exact ((hu.2.1 t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hdv2 : HasDerivAt (iteratedDeriv 2 v) (iteratedDeriv 3 v t) t := by
      rw [iteratedDeriv_succ (n := 2)]
      exact ((hv.2.1 t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    exact ((by linarith [hu.2.2.1 t ht, hv.2.2.1 t ht] :
      iteratedDeriv 3 u t - iteratedDeriv 3 v t = 0) ▸ hdu2.fun_sub hdv2).congr_of_eventuallyEq hev
  let c : ℝ := iteratedDeriv 2 w (1 / 2)
  have hw2_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 w t = c := fun t ht ↦
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun x hx ↦ (hw2_deriv_zero x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hw2_deriv_zero x hx).deriv) ht ⟨by norm_num, by norm_num⟩
  have hw₁_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin w (Set.Icc 0 1) t = c * t := fun t ht ↦
    sub_eq_zero.mp (eq_zero_on_Icc_of_deriv_eq (φ := fun x ↦ derivWithin w (Set.Icc 0 1) x - c * x)
      (((hw_cd.continuousOn_iteratedDerivWithin (m := 1) (by decide) hud).congr fun x _ ↦
        (congrFun iteratedDerivWithin_one x).symm).sub (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ by
        have hev : derivWithin w (Set.Icc 0 1) =ᶠ[𝓝 s] deriv w := eventually_of_mem
          (isOpen_Ioo.mem_nhds hs) fun x hx ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
        have hdc : deriv (deriv w) s = c := by
          simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
            hw2_const s hs
        convert ((hdc ▸ contDiffOn_two_deriv_hasDerivAt hw_cd hs).congr_of_eventuallyEq
          hev).fun_sub (by simpa using (hasDerivAt_id s).const_mul c) using 1; ring)
      (by have hdw0 : derivWithin w (Set.Icc 0 1) 0 = 0 := by
            rw [(((hu.1.differentiableOn (by decide)) 0
                ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt.fun_sub ((hv.1.differentiableOn
                (by decide)) 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt).derivWithin
                (hud 0 ⟨le_rfl, zero_le_one⟩), hu.2.2.2.2.1, hv.2.2.2.2.1, sub_self]
          rw [hdw0, mul_zero, sub_self]) t ht)
  have hw_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = (c / 2) * t ^ 2 := fun t ht ↦
    sub_eq_zero.mp (eq_zero_on_Icc_of_deriv_eq (φ := fun x ↦ w x - (c / 2) * x ^ 2)
      (hw_cd.continuousOn.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
      (fun s hs ↦ by
        have hdw : deriv w s = c * s := by
          rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
          exact hw₁_zero s (Ioo_subset_Icc_self hs)
        convert (hdw ▸ ((hw_cd.differentiableOn (by decide)).differentiableAt
          (Icc_mem_nhds hs.1 hs.2)).hasDerivAt).fun_sub
          (by convert ((hasDerivAt_pow 2 s).const_mul (c / 2)) using 1) using 1; ring)
      (by have hu0 : u 0 = 0 := hu.2.2.2.1; have hv0 : v 0 = 0 := hv.2.2.2.1
          change (u 0 - v 0) - (c / 2) * 0 ^ 2 = 0; rw [hu0, hv0]; norm_num) t ht)
  have hw1 : w 1 = (c / 2) * weightMoment g := by
    have hgu : IntervalIntegrable (fun s ↦ g s * u s) volume 0 1 :=
      (hg.mul hu.1.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hgv : IntervalIntegrable (fun s ↦ g s * v s) volume 0 1 :=
      (hg.mul hv.1.continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hbc : w 1 = ∫ s in (0 : ℝ)..1, g s * w s := by
      change u 1 - v 1 = _; have hv1 : v 1 = ∫ s in (0 : ℝ)..1, g s * v s := hv.2.2.2.2.2
      rw [hu.2.2.2.2.2, hv1, ← intervalIntegral.integral_sub hgu hgv]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp only [w]; ring
    have hcongr : ∫ s in (0 : ℝ)..1, g s * w s = ∫ s in (0 : ℝ)..1, (c / 2) * (s ^ 2 * g s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs; rw [hw_eq s hs]; ring
    rw [hbc, hcongr, intervalIntegral.integral_const_mul, weightMoment_def]
  have hc0 : c = 0 := by
    have h1 := hw_eq 1 ⟨zero_le_one, le_rfl⟩; rw [one_pow, mul_one] at h1
    rcases mul_eq_zero.mp (by linarith : (c / 2) * (1 - weightMoment g) = 0) with hc2 | h1m
    · linarith
    · exact absurd (sub_eq_zero.mp h1m).symm hμ
  intro t ht; have hwt := hw_eq t ht; simp only [w, hc0, zero_div, zero_mul] at hwt
  exact sub_eq_zero.mp hwt

/-- Full characterization of `IsLinearBVPSolution g h u` as agreement with
`linearBVPSolutionFun g h` on $[0, 1]$ when $g, h \in C([0, 1])$ and $\mu \neq 1$. -/
theorem isLinearBVPSolution_iff_eqOn_linearBVPSolutionFun {g h u : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hμ : weightMoment g ≠ 1)
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsLinearBVPSolution g h u ↔ Set.EqOn u (linearBVPSolutionFun g h) (Set.Icc 0 1) := by
  refine ⟨eqOn_linearBVPSolutionFun_of_isLinearBVPSolution hg hμ hh, fun hEq ↦ ?_⟩
  have hv := isLinearBVPSolution_linearBVPSolutionFun hg hμ hh
  have hev : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDeriv 2 u =ᶠ[𝓝 t] iteratedDeriv 2 (linearBVPSolutionFun g h) := fun t ht ↦ by
    have hev0 : u =ᶠ[𝓝 t] linearBVPSolutionFun g h :=
      eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hs ↦ hEq hs
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact hev0.deriv.deriv
  refine ⟨hv.1.congr hEq,
    fun t ht ↦ (hv.2.1 t ht).congr_of_eventuallyEq ((hev t ht).filter_mono nhdsWithin_le_nhds)
      (hev t ht).eq_of_nhds,
    fun t ht ↦ by
      rw [iteratedDeriv_succ, (hev t ht).deriv_eq, ← iteratedDeriv_succ]; exact hv.2.2.1 t ht,
    by rw [hEq ⟨le_rfl, zero_le_one⟩, hv.2.2.2.1],
    by rw [derivWithin_congr hEq (hEq ⟨le_rfl, zero_le_one⟩), hv.2.2.2.2.1], ?_⟩
  rw [hEq ⟨zero_le_one, le_rfl⟩, hv.2.2.2.2.2]
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le zero_le_one] at hs; rw [hEq hs]

/-- Every classical solution of `IsLinearBVPSolution` with continuous $g, h$ on $[0, 1]$ and
$\mu \neq 1$ is automatically $C^3$ on $[0, 1]$. -/
theorem IsLinearBVPSolution.contDiffOn_three {g h u : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hμ : weightMoment g ≠ 1)
    (hh : ContinuousOn h (Set.Icc 0 1)) (hu : IsLinearBVPSolution g h u) :
    ContDiffOn ℝ 3 u (Set.Icc 0 1) :=
  (contDiffOn_three_linearBVPSolutionFun g hh).congr
    (eqOn_linearBVPSolutionFun_of_isLinearBVPSolution hg hμ hh hu)

/-! ### 4. Cone Factor, A Priori Lower Bound, and Cone `bvpCone` -/

/-- Positive cone ratio factor
$\gamma(g, \theta) = \frac{\theta^2}{2} \left(\frac{1 - \mu + \beta(\theta)}
{1 - \mu + \alpha}\right)$. -/
noncomputable def coneFactor (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (θ ^ 2 / 2) *
    ((1 - weightMoment g + weightTruncMoment g θ) / (1 - weightMoment g + weightIntegral g))
lemma coneFactor_def (g : ℝ → ℝ) (θ : ℝ) : coneFactor g θ = (θ ^ 2 / 2) *
    ((1 - weightMoment g + weightTruncMoment g θ) / (1 - weightMoment g + weightIntegral g)) := rfl
@[simp, grind =] lemma coneFactor_apply (g : ℝ → ℝ) (θ : ℝ) : coneFactor g θ = (θ ^ 2 / 2) *
    ((1 - weightMoment g + weightTruncMoment g θ) / (1 - weightMoment g + weightIntegral g)) := rfl

lemma coneFactor_pos {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < coneFactor g θ :=
  mul_pos (by positivity [hθ.1]) (div_pos
    (hg.one_sub_weightMoment_add_weightTruncMoment_pos ⟨hθ.1.le, hθ.2.le⟩)
    hg.one_sub_weightMoment_add_weightIntegral_pos)
lemma coneFactor_le_half_theta_sq {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) : coneFactor g θ ≤ θ ^ 2 / 2 :=
  mul_le_of_le_one_right (by positivity) ((div_le_one
    hg.one_sub_weightMoment_add_weightIntegral_pos).mpr
    (hg.one_sub_weightMoment_add_weightTruncMoment_le hθ))
lemma coneFactor_lt_one {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) : coneFactor g θ < 1 :=
  (coneFactor_le_half_theta_sq hg hθ).trans_lt (by nlinarith only [hθ.1, hθ.2])

/-- Cone $K \subseteq C([0, 1], \mathbb{R})$ of nonnegative continuous functions satisfying
$u(t) \ge \gamma(g, \theta) \|u\|$ for all $t \in [\theta, 1 - \theta]$. -/
noncomputable def bvpCone (g : ℝ → ℝ) (θ : ℝ) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  {u : C(Set.Icc (0 : ℝ) 1, ℝ) | (∀ t, 0 ≤ u t) ∧
    ∀ t : Set.Icc (0 : ℝ) 1, t.1 ∈ Set.Icc θ (1 - θ) → coneFactor g θ * ‖u‖ ≤ u t}
lemma bvpCone_def (g : ℝ → ℝ) (θ : ℝ) : bvpCone g θ =
    {u : C(Set.Icc (0 : ℝ) 1, ℝ) | (∀ t, 0 ≤ u t) ∧
      ∀ t : Set.Icc (0 : ℝ) 1, t.1 ∈ Set.Icc θ (1 - θ) → coneFactor g θ * ‖u‖ ≤ u t} := rfl
@[simp, grind =] lemma mem_bvpCone_iff {g : ℝ → ℝ} {θ : ℝ} {u : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    u ∈ bvpCone g θ ↔ (∀ t, 0 ≤ u t) ∧
      ∀ t : Set.Icc (0 : ℝ) 1, t.1 ∈ Set.Icc θ (1 - θ) → coneFactor g θ * ‖u‖ ≤ u t := Iff.rfl

/-- Minimum (`sInf`) characterization of `bvpCone` for $\theta \in (0, 1/2)$. -/
theorem mem_bvpCone_iff_sInf {g : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {u : C(Set.Icc (0 : ℝ) 1, ℝ)} : u ∈ bvpCone g θ ↔ (∀ t, 0 ≤ u t) ∧
      coneFactor g θ * ‖u‖ ≤ sInf (u '' {t : Set.Icc (0 : ℝ) 1 | t.1 ∈ Set.Icc θ (1 - θ)}) := by
  have hθ01 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, by linarith [hθ.2]⟩
  have hne : (u '' {t : Set.Icc (0 : ℝ) 1 | t.1 ∈ Set.Icc θ (1 - θ)}).Nonempty :=
    ⟨u ⟨θ, hθ01⟩, ⟨⟨θ, hθ01⟩, ⟨le_rfl, by linarith [hθ.2]⟩, rfl⟩⟩
  refine and_congr_right fun hnn ↦ ⟨fun h ↦ le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact h t ht),
    fun h t ht ↦ h.trans (csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact hnn s⟩ ⟨t, ht, rfl⟩)⟩

/-- Under `(H2)` and $\theta \in (0, 1/2)$, `bvpCone g θ` is a proper closed convex cone in
$C([0, 1], \mathbb{R})$. -/
theorem isProperConvexCone_bvpCone {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) : IsProperConvexCone (bvpCone g θ) := by
  refine ⟨?_, ?_, ⟨fun _ ↦ le_rfl, fun _ _ ↦ by rw [norm_zero, mul_zero]; rfl⟩, ?_, ?_⟩
  · have heq : bvpCone g θ =
        (⋂ t : Set.Icc (0 : ℝ) 1, {u : C(Set.Icc (0 : ℝ) 1, ℝ) | 0 ≤ u t}) ∩
        (⋂ t : {t : Set.Icc (0 : ℝ) 1 // t.1 ∈ Set.Icc θ (1 - θ)},
          {u : C(Set.Icc (0 : ℝ) 1, ℝ) | coneFactor g θ * ‖u‖ ≤ u t.1}) := by
      ext u; simp only [mem_bvpCone_iff, Set.mem_inter_iff, Set.mem_iInter, mem_ofPred_eq,
        Subtype.forall]
    rw [heq]
    exact (isClosed_iInter fun t ↦ isClosed_le continuous_const (continuous_eval_const t)).inter
      (isClosed_iInter fun t ↦
        isClosed_le (continuous_const.mul continuous_norm) (continuous_eval_const t.1))
  · intro u hu v hv a b ha hb _
    refine ⟨fun t ↦ add_nonneg (mul_nonneg ha (hu.1 t)) (mul_nonneg hb (hv.1 t)), fun t ht ↦ ?_⟩
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    calc coneFactor g θ * ‖a • u + b • v‖ ≤ coneFactor g θ * (a * ‖u‖ + b * ‖v‖) :=
          mul_le_mul_of_nonneg_left hnorm (coneFactor_pos hg hθ).le
      _ = a * (coneFactor g θ * ‖u‖) + b * (coneFactor g θ * ‖v‖) := by ring
      _ ≤ a * u t + b * v t := add_le_add (mul_le_mul_of_nonneg_left (hu.2 t ht) ha)
          (mul_le_mul_of_nonneg_left (hv.2 t ht) hb)
  · intro c hc u hu
    refine ⟨fun t ↦ mul_nonneg hc (hu.1 t), fun t ht ↦ ?_⟩
    calc coneFactor g θ * ‖c • u‖ = c * (coneFactor g θ * ‖u‖) := by
          rw [norm_smul, Real.norm_of_nonneg hc]; ring
      _ ≤ c * u t := mul_le_mul_of_nonneg_left (hu.2 t ht) hc
  · intro u hu hnu; ext t; rw [ContinuousMap.zero_apply]
    have h1 := hu.1 t; have h2 := hnu.1 t; rw [ContinuousMap.neg_apply] at h2; linarith

lemma exists_ne_zero_mem_bvpCone {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) : ∃ v ∈ bvpCone g θ, v ≠ 0 := by
  let oneC : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1
  have hnorm : ‖oneC‖ = 1 := le_antisymm ((ContinuousMap.norm_le oneC zero_le_one).mpr fun _ ↦ by
    simp [oneC]) (oneC.apply_le_norm ⟨0, le_rfl, zero_le_one⟩)
  refine ⟨oneC, ⟨fun _ ↦ zero_le_one, fun _ _ ↦ ?_⟩, fun h0 ↦ ?_⟩
  · rw [hnorm, mul_one]; exact (coneFactor_lt_one hg hθ).le
  · have := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f ⟨0, le_rfl, zero_le_one⟩) h0
    norm_num [oneC] at this

private lemma mul_integral_kernel_le_greenFun {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1))
    (hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) {w τ : ℝ}
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, w * (s * (1 - s) ^ 2) ≤ greenFun τ s) :
    w * ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s ≤ ∫ s in (0 : ℝ)..1, greenFun τ s * h s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((((continuousOn_id.mul ((continuous_const.sub continuous_id).pow 2).continuousOn).mul
      hh).const_mul w).intervalIntegrable_of_Icc zero_le_one)
    (((continuous_greenFun_snd τ).continuousOn.mul hh).intervalIntegrable_of_Icc zero_le_one)
    fun s hs ↦ ?_
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw s hs) (hh_nn s hs)

/-- Nonnegativity of `linearBVPSolutionFun g h` on $[0, 1]$ under `(H2)` and $h \ge 0$. -/
theorem linearBVPSolutionFun_nonneg {g h : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g)
    (hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ linearBVPSolutionFun g h t := by
  rw [linearBVPSolutionFun_apply]
  have hint : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∫ s in (0 : ℝ)..1, greenFun τ s * h s := fun τ hτ ↦
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (greenFun_nonneg hτ hs) (hh_nn s hs)
  have hB : 0 ≤ ∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s :=
    intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦ mul_nonneg (hg.nonneg hτ) (hint τ hτ)
  exact add_nonneg (hint t ht)
    (mul_nonneg (div_nonneg (sq_nonneg t) hg.one_sub_weightMoment_pos.le) hB)

/-- Upper bound for `linearBVPSolutionFun g h t` on $[0, 1]$:
$$u(t) \le \frac{1 - \mu + \alpha}{1 - \mu} \int_0^1 s(1 - s)^2 h(s)\,ds.$$ -/
theorem linearBVPSolutionFun_le {g h : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g)
    (hh : ContinuousOn h (Set.Icc 0 1)) (hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : linearBVPSolutionFun g h t ≤
      ((1 - weightMoment g + weightIntegral g) / (1 - weightMoment g)) *
        ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s := by
  let J : ℝ := ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s
  have hG_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..1, greenFun τ s * h s ≤ J := fun τ hτ ↦
    intervalIntegral.integral_mono_on zero_le_one
      (((continuous_greenFun_snd τ).continuousOn.mul hh).intervalIntegrable_of_Icc zero_le_one)
      (((continuousOn_id.mul ((continuous_const.sub continuous_id).pow 2).continuousOn).mul
        hh).intervalIntegrable_of_Icc zero_le_one)
      fun s hs ↦ mul_le_mul_of_nonneg_right (greenFun_le hτ hs) (hh_nn s hs)
  have hB_le : ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s) ≤
      weightIntegral g * J := calc
    ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s)
      ≤ ∫ τ in (0 : ℝ)..1, g τ * J := intervalIntegral.integral_mono_on zero_le_one
        ((hg.continuousOn.mul (continuous_integral_greenFun_mul
          (hh.intervalIntegrable_of_Icc zero_le_one)).continuousOn).intervalIntegrable_of_Icc
          zero_le_one) ((hg.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc
          zero_le_one) fun τ hτ ↦ mul_le_mul_of_nonneg_left (hG_le τ hτ) (hg.nonneg hτ)
    _ = weightIntegral g * J := by
        rw [intervalIntegral.integral_mul_const, weightIntegral_def, mul_comm]
  have hB_nn : 0 ≤ ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * h s) :=
    intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦ mul_nonneg (hg.nonneg hτ)
      (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (greenFun_nonneg hτ hs) (hh_nn s hs))
  have h1m := hg.one_sub_weightMoment_pos
  calc linearBVPSolutionFun g h t
      ≤ J + (1 / (1 - weightMoment g)) * (weightIntegral g * J) := by
        rw [linearBVPSolutionFun_apply]
        exact add_le_add (hG_le t ht) (mul_le_mul (div_le_div_of_nonneg_right
          (by nlinarith only [ht.1, ht.2]) h1m.le) hB_le hB_nn (div_nonneg zero_le_one h1m.le))
    _ = ((1 - weightMoment g + weightIntegral g) / (1 - weightMoment g)) * J := by
        field_simp [h1m.ne']

/-- Sup-norm upper bound for any classical solution $u$ of the linear BVP with $h \ge 0$ on
$[0, 1]$ under `(H2)`. -/
theorem norm_le_of_isLinearBVPSolution {g h u : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g)
    (hh : ContinuousOn h (Set.Icc 0 1)) (hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s)
    (hu : IsLinearBVPSolution g h u) {uc : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (huc : ∀ t : Set.Icc (0 : ℝ) 1, uc t = u t.1) :
    ‖uc‖ ≤ ((1 - weightMoment g + weightIntegral g) / (1 - weightMoment g)) *
      ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s := by
  have hJ_nn : 0 ≤ ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (mul_nonneg hs.1 (sq_nonneg (1 - s))) (hh_nn s hs)
  refine (ContinuousMap.norm_le uc (mul_nonneg (div_nonneg
    hg.one_sub_weightMoment_add_weightIntegral_pos.le hg.one_sub_weightMoment_pos.le) hJ_nn)).mpr
    fun t ↦ ?_
  rw [huc t, eqOn_linearBVPSolutionFun_of_isLinearBVPSolution hg.continuousOn
    (ne_of_lt hg.weightMoment_lt_one) hh hu t.2, Real.norm_of_nonneg
    (linearBVPSolutionFun_nonneg hg hh_nn t.2)]
  exact linearBVPSolutionFun_le hg hh hh_nn t.2

private lemma linearBVPSolutionFun_ge_of_mem_Icc_theta {g h : ℝ → ℝ}
    (hg : IsAdmissibleBoundaryWeight g) (hh : ContinuousOn h (Set.Icc 0 1))
    (hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {t : ℝ} (ht : t ∈ Set.Icc θ (1 - θ)) :
    (θ ^ 2 / 2) * ((1 - weightMoment g + weightTruncMoment g θ) / (1 - weightMoment g)) *
      ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s ≤ linearBVPSolutionFun g h t := by
  let J : ℝ := ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s
  have hlow : ∀ τ ∈ Set.Icc θ (1 - θ), (θ ^ 2 / 2) * J ≤ ∫ s in (0 : ℝ)..1, greenFun τ s * h s :=
    fun τ hτ ↦ mul_integral_kernel_le_greenFun hh hh_nn fun s hs ↦
      half_theta_sq_mul_le_greenFun hθ hτ hs
  have hsub : Set.Icc θ (1 - θ) ⊆ Set.Icc (0 : ℝ) 1 := Icc_subset_Icc hθ.1.le (by linarith [hθ.1])
  have hθ1 : θ ≤ 1 - θ := by linarith [hθ.2]
  let Gint : ℝ → ℝ := fun τ ↦ g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s
  have hGint_cont : ContinuousOn Gint (Set.Icc 0 1) := hg.continuousOn.mul
    (continuous_integral_greenFun_mul (hh.intervalIntegrable_of_Icc zero_le_one)).continuousOn
  have hGint_nn : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Gint τ := fun τ hτ ↦ mul_nonneg (hg.nonneg hτ)
    (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (greenFun_nonneg hτ hs) (hh_nn s hs))
  have h1m := hg.one_sub_weightMoment_pos
  have hmid : (∫ τ in θ..(1 - θ), g τ) * ((θ ^ 2 / 2) * J) ≤ ∫ τ in θ..(1 - θ), Gint τ := calc
    (∫ τ in θ..(1 - θ), g τ) * ((θ ^ 2 / 2) * J)
        = ∫ τ in θ..(1 - θ), g τ * ((θ ^ 2 / 2) * J) := by rw [intervalIntegral.integral_mul_const]
    _ ≤ ∫ τ in θ..(1 - θ), Gint τ := intervalIntegral.integral_mono_on hθ1
        (((hg.continuousOn.mono hsub).mul continuousOn_const).intervalIntegrable_of_Icc hθ1)
        ((hGint_cont.mono hsub).intervalIntegrable_of_Icc hθ1)
        fun τ hτ ↦ mul_le_mul_of_nonneg_left (hlow τ hτ) (hg.nonneg (hsub hτ))
  have hnn_mid : 0 ≤ (∫ τ in θ..(1 - θ), g τ) * ((θ ^ 2 / 2) * J) := by
    have hg_int : 0 ≤ ∫ τ in θ..(1 - θ), g τ :=
      intervalIntegral.integral_nonneg hθ1 fun τ hτ ↦ hg.nonneg (hsub hτ)
    have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (mul_nonneg hs.1 (sq_nonneg (1 - s))) (hh_nn s hs)
    positivity
  have hB_ge : (θ ^ 2 / 2) * (weightTruncMoment g θ / (1 - weightMoment g)) * J ≤
      (t ^ 2 / (1 - weightMoment g)) * ∫ τ in (0 : ℝ)..1, Gint τ := calc
    (θ ^ 2 / 2) * (weightTruncMoment g θ / (1 - weightMoment g)) * J
        = (θ ^ 2 / (1 - weightMoment g)) * ((∫ τ in θ..(1 - θ), g τ) * ((θ ^ 2 / 2) * J)) := by
          rw [weightTruncMoment_def]; ring
    _ ≤ (t ^ 2 / (1 - weightMoment g)) * ∫ τ in (0 : ℝ)..1, Gint τ := mul_le_mul
        (div_le_div_of_nonneg_right (by nlinarith only [hθ.1, ht.1]) h1m.le)
        (hmid.trans (integral_Icc_theta_le_integral_zero_one hGint_cont hGint_nn hθ))
        hnn_mid (div_nonneg (sq_nonneg t) h1m.le)
  calc (θ ^ 2 / 2) * ((1 - weightMoment g + weightTruncMoment g θ) / (1 - weightMoment g)) * J
      = (θ ^ 2 / 2) * J + (θ ^ 2 / 2) * (weightTruncMoment g θ / (1 - weightMoment g)) * J := by
        field_simp [h1m.ne']
    _ ≤ (∫ s in (0 : ℝ)..1, greenFun t s * h s) + (t ^ 2 / (1 - weightMoment g)) *
          ∫ τ in (0 : ℝ)..1, Gint τ := add_le_add (hlow t ht) hB_ge
    _ = linearBVPSolutionFun g h t := (linearBVPSolutionFun_apply g h t).symm

/-- A priori cone lower bound for `linearBVPSolutionFun g h` on $C([0, 1], \mathbb{R})$ under
`(H2)`, $h \ge 0$, and $\theta \in (0, 1/2)$. -/
theorem linearBVPSolutionFun_mem_bvpCone {g h : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g)
    (hh : ContinuousOn h (Set.Icc 0 1)) (hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (⟨fun t ↦ linearBVPSolutionFun g h t.1, (continuous_linearBVPSolutionFun g hh).comp
      continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ bvpCone g θ := by
  let uc : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ linearBVPSolutionFun g h t.1,
    (continuous_linearBVPSolutionFun g hh).comp continuous_subtype_val⟩
  have hu := isLinearBVPSolution_linearBVPSolutionFun hg.continuousOn
    (ne_of_lt hg.weightMoment_lt_one) hh
  have hnorm := norm_le_of_isLinearBVPSolution hg hh hh_nn hu (uc := uc) fun _ ↦ rfl
  refine ⟨fun t ↦ linearBVPSolutionFun_nonneg hg hh_nn t.2, fun t ht ↦ ?_⟩
  have h1m := hg.one_sub_weightMoment_pos
  have hnum := hg.one_sub_weightMoment_add_weightIntegral_pos
  have heq : coneFactor g θ * (((1 - weightMoment g + weightIntegral g) / (1 - weightMoment g)) *
      ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s) = (θ ^ 2 / 2) *
      ((1 - weightMoment g + weightTruncMoment g θ) / (1 - weightMoment g)) *
      ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s := by
    rw [coneFactor_apply]; field_simp [h1m.ne', hnum.ne']
  exact (mul_le_mul_of_nonneg_left hnorm (coneFactor_pos hg hθ).le).trans
    (heq ▸ linearBVPSolutionFun_ge_of_mem_Icc_theta hg hh hh_nn hθ ht)

/-- A priori cone bound for any classical solution $u$ of the linear BVP with $h \ge 0$ on
$[0, 1]$ under `(H2)` and $\theta \in (0, 1/2)$. -/
theorem coneFactor_mul_norm_le_of_isLinearBVPSolution {g h u : ℝ → ℝ}
    (hg : IsAdmissibleBoundaryWeight g) (hh : ContinuousOn h (Set.Icc 0 1))
    (hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hu : IsLinearBVPSolution g h u) {uc : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (huc : ∀ t : Set.Icc (0 : ℝ) 1, uc t = u t.1) : uc ∈ bvpCone g θ := by
  have heq := eqOn_linearBVPSolutionFun_of_isLinearBVPSolution hg.continuousOn
    (ne_of_lt hg.weightMoment_lt_one) hh hu
  rw [show uc = ⟨fun t ↦ linearBVPSolutionFun g h t.1, (continuous_linearBVPSolutionFun g hh).comp
    continuous_subtype_val⟩ from ContinuousMap.ext fun t ↦ (huc t).trans (heq t.2)]
  exact linearBVPSolutionFun_mem_bvpCone hg hh hh_nn hθ

/-- Minimum (`sInf`) form of the a priori cone lower bound for any nonnegative-forcing
classical solution of the linear BVP. -/
theorem coneFactor_mul_norm_le_sInf_of_isLinearBVPSolution {g h u : ℝ → ℝ}
    (hg : IsAdmissibleBoundaryWeight g) (hh : ContinuousOn h (Set.Icc 0 1))
    (hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hu : IsLinearBVPSolution g h u) {uc : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (huc : ∀ t : Set.Icc (0 : ℝ) 1, uc t = u t.1) :
    coneFactor g θ * ‖uc‖ ≤ sInf (uc '' {t : Set.Icc (0 : ℝ) 1 | t.1 ∈ Set.Icc θ (1 - θ)}) :=
  ((mem_bvpCone_iff_sInf hθ).mp
    (coneFactor_mul_norm_le_of_isLinearBVPSolution hg hh hh_nn hθ hu huc)).2

/-! ### 5. Integral Operator, Complete Continuity, and Fixed-Point Equivalence -/

/-- Projection `ℝ → [0, 1]` clamping real arguments onto the unit interval `[0, 1]`. -/
def unitClamp (s : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min s 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma unitClamp_def : unitClamp = fun s ↦
    ⟨max 0 (min s 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩ := rfl
@[simp, grind =] lemma unitClamp_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unitClamp s = ⟨s, hs⟩ := by ext; simp [unitClamp, min_eq_left hs.2, max_eq_right hs.1]
lemma continuous_unitClamp : Continuous unitClamp :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
lemma mem_Icc_unitClamp_of_mem_Icc {θ s : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hs : s ∈ Set.Icc θ (1 - θ)) : (unitClamp s).1 ∈ Set.Icc θ (1 - θ) := by
  rw [unitClamp_of_mem ⟨hθ.1.le.trans hs.1, hs.2.trans (by linarith [hθ.1])⟩]; exact hs
lemma norm_apply_unitClamp_le (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : ℝ) : |u (unitClamp s)| ≤ ‖u‖ :=
  ContinuousMap.norm_coe_le_norm u (unitClamp s)

/-- Integral operator $A : C([0, 1], \mathbb{R}) \to C([0, 1], \mathbb{R})$ associated to the
nonlinear third-order integral BVP. Under `(H1)`, $s \mapsto f(\max(0, u(s)))$ is continuous and
integrable on $[0, 1]$, so `bvpOperator f g u` agrees with the exact Green's integral operator on
all nonnegative $u$ (and in particular on `bvpCone g θ`). -/
noncomputable def bvpOperator (f g : ℝ → ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  let h : ℝ → ℝ := fun s ↦ f (max 0 (u (unitClamp s)))
  @dite _ (IntervalIntegrable h MeasureTheory.volume 0 1) (Classical.propDecidable _)
    (fun hh ↦ ⟨fun t ↦ linearBVPSolutionFun g h t.1,
      (continuous_linearBVPSolutionFun_of_integrable g hh).comp continuous_subtype_val⟩)
    (fun _ ↦ 0)

private lemma intervalIntegrable_bvpEval {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IntervalIntegrable (fun s ↦ f (max 0 (u (unitClamp s)))) MeasureTheory.volume 0 1 :=
  (hf.comp_continuous (continuous_const.max (u.continuous.comp continuous_unitClamp))
    fun _ ↦ le_max_left 0 _).intervalIntegrable 0 1

@[simp, grind =] theorem bvpOperator_apply {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (g : ℝ → ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    bvpOperator f g u t = linearBVPSolutionFun g (fun s ↦ f (max 0 (u (unitClamp s)))) t.1 := by
  rw [bvpOperator]; split_ifs with hh
  · rfl
  · exact absurd (intervalIntegrable_bvpEval hf u) hh

private lemma bvpOperator_apply_linear_of_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (g : ℝ → ℝ) {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ s, 0 ≤ u s) (t : Set.Icc (0 : ℝ) 1) :
    bvpOperator f g u t = linearBVPSolutionFun g (fun s ↦ f (u (unitClamp s))) t.1 := by
  rw [bvpOperator_apply hf g u t, show (fun s ↦ f (max 0 (u (unitClamp s)))) =
    fun s ↦ f (u (unitClamp s)) from funext fun s ↦ by rw [max_eq_right (hu _)]]

/-- Evaluation formula for `bvpOperator` on nonnegative functions $u \ge 0$ without `max`. -/
theorem bvpOperator_apply_of_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) (g : ℝ → ℝ)
    {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ s, 0 ≤ u s) (t : Set.Icc (0 : ℝ) 1) :
    bvpOperator f g u t = (∫ s in (0 : ℝ)..1, greenFun t.1 s * f (u (unitClamp s))) +
      (t.1 ^ 2 / (1 - weightMoment g)) *
        ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * f (u (unitClamp s))) := by
  rw [bvpOperator_apply_linear_of_nonneg hf g hu t, linearBVPSolutionFun_apply]

/-- Evaluation formula for `bvpOperator` on elements of `bvpCone g θ`. -/
theorem bvpOperator_apply_of_mem_bvpCone {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {g : ℝ → ℝ} {θ : ℝ} {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : u ∈ bvpCone g θ)
    (t : Set.Icc (0 : ℝ) 1) :
    bvpOperator f g u t = (∫ s in (0 : ℝ)..1, greenFun t.1 s * f (u (unitClamp s))) +
      (t.1 ^ 2 / (1 - weightMoment g)) *
        ∫ τ in (0 : ℝ)..1, g τ * (∫ s in (0 : ℝ)..1, greenFun τ s * f (u (unitClamp s))) :=
  bvpOperator_apply_of_nonneg hf g hu.1 t

/-- Exact Green's representation equality for `bvpOperator` against any nonnegative extension $U$
of $u$ on $[0, 1]$. -/
theorem bvpOperator_apply_eq_linearBVPSolutionFun {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (g : ℝ → ℝ) {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ s, 0 ≤ u s) {U : ℝ → ℝ}
    (hU : ∀ s : Set.Icc (0 : ℝ) 1, U s.1 = u s) (t : Set.Icc (0 : ℝ) 1) :
    bvpOperator f g u t = linearBVPSolutionFun g (fun s ↦ f (U s)) t.1 := by
  rw [bvpOperator_apply_of_nonneg hf g hu t, linearBVPSolutionFun_apply]
  have hcongr : ∀ τ : ℝ, ∫ s in (0 : ℝ)..1, greenFun τ s * f (u (unitClamp s)) =
      ∫ s in (0 : ℝ)..1, greenFun τ s * f (U s) := fun τ ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; rw [unitClamp_of_mem hs, hU ⟨s, hs⟩]
  simp only [hcongr]

private lemma continuousOn_bvpEval_of_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ s, 0 ≤ u s) :
    ContinuousOn (fun s ↦ f (u (unitClamp s))) (Set.Icc 0 1) :=
  (hf.comp_continuous (u.continuous.comp continuous_unitClamp) fun _ ↦ hu _).continuousOn

/-- Pointwise upper bound on `(bvpOperator f g u) t` for nonnegative $u$ under `(H1)` and
`(H2)`. -/
theorem bvpOperator_apply_le {f g : ℝ → ℝ} (hf : IsNonnegContinuousNonlinear f)
    (hg : IsAdmissibleBoundaryWeight g) {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ s, 0 ≤ u s)
    (t : Set.Icc (0 : ℝ) 1) : bvpOperator f g u t ≤ ((1 - weightMoment g + weightIntegral g) /
      (1 - weightMoment g)) * ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * f (u (unitClamp s)) := by
  rw [bvpOperator_apply_linear_of_nonneg hf.continuousOn g hu t]
  exact linearBVPSolutionFun_le hg (continuousOn_bvpEval_of_nonneg hf.continuousOn hu)
    (fun s _ ↦ hf.nonneg (hu _)) t.2

/-- Sup-norm upper bound on `bvpOperator f g u` for nonnegative $u$ under `(H1)` and `(H2)`. -/
theorem norm_bvpOperator_le {f g : ℝ → ℝ} (hf : IsNonnegContinuousNonlinear f)
    (hg : IsAdmissibleBoundaryWeight g) {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ s, 0 ≤ u s) :
    ‖bvpOperator f g u‖ ≤ ((1 - weightMoment g + weightIntegral g) / (1 - weightMoment g)) *
      ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * f (u (unitClamp s)) := by
  have hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f (u (unitClamp s)) := fun s _ ↦ hf.nonneg (hu _)
  have hJ_nn : 0 ≤ ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * f (u (unitClamp s)) :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (mul_nonneg hs.1 (sq_nonneg (1 - s))) (hnn s hs)
  have hcoef_nn := div_nonneg hg.one_sub_weightMoment_add_weightIntegral_pos.le
    hg.one_sub_weightMoment_pos.le
  refine (ContinuousMap.norm_le (bvpOperator f g u) (mul_nonneg hcoef_nn hJ_nn)).mpr fun t ↦ ?_
  have ht_nn : 0 ≤ bvpOperator f g u t := by
    rw [bvpOperator_apply_linear_of_nonneg hf.continuousOn g hu t]
    exact linearBVPSolutionFun_nonneg hg hnn t.2
  rw [Real.norm_of_nonneg ht_nn]; exact bvpOperator_apply_le hf hg hu t

/-- Pointwise lower bound on `(bvpOperator f g u) t` for $t \in [\theta, 1 - \theta]$ and $u \ge 0$
under `(H1)` and `(H2)`. -/
theorem bvpOperator_apply_ge_of_mem_Icc_theta {f g : ℝ → ℝ} (hf : IsNonnegContinuousNonlinear f)
    (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ s, 0 ≤ u s) {t : Set.Icc (0 : ℝ) 1}
    (ht : t.1 ∈ Set.Icc θ (1 - θ)) : (θ ^ 2 / 2) * ((1 - weightMoment g + weightTruncMoment g θ) /
      (1 - weightMoment g)) * ∫ s in θ..(1 - θ), s * (1 - s) ^ 2 * f (u (unitClamp s)) ≤
      bvpOperator f g u t := by
  let h : ℝ → ℝ := fun s ↦ f (u (unitClamp s))
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := continuousOn_bvpEval_of_nonneg hf.continuousOn hu
  have hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s := fun s _ ↦ hf.nonneg (hu _)
  have hint_fn : ContinuousOn (fun s ↦ s * (1 - s) ^ 2 * h s) (Set.Icc 0 1) :=
    (continuousOn_id.mul ((continuous_const.sub continuous_id).pow 2).continuousOn).mul hh_cont
  have hle_J := integral_Icc_theta_le_integral_zero_one hint_fn (fun s hs ↦
    mul_nonneg (mul_nonneg hs.1 (sq_nonneg _)) (hh_nn s hs)) hθ
  have hcoef_nn : 0 ≤ (θ ^ 2 / 2) * ((1 - weightMoment g + weightTruncMoment g θ) /
      (1 - weightMoment g)) := mul_nonneg (by positivity) (div_nonneg
    (hg.one_sub_weightMoment_add_weightTruncMoment_pos ⟨hθ.1.le, hθ.2.le⟩).le
    hg.one_sub_weightMoment_pos.le)
  rw [bvpOperator_apply_linear_of_nonneg hf.continuousOn g hu t]
  exact (mul_le_mul_of_nonneg_left hle_J hcoef_nn).trans
    (linearBVPSolutionFun_ge_of_mem_Icc_theta hg hh_cont hh_nn hθ ht)

/-- For every $u \in C([0, 1], \mathbb{R})$, `bvpOperator f g u ∈ bvpCone g θ` under `(H1)`,
`(H2)`, and $\theta \in (0, 1/2)$. -/
theorem bvpOperator_mem_bvpCone {f g : ℝ → ℝ} (hf : IsNonnegContinuousNonlinear f)
    (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (u : C(Set.Icc (0 : ℝ) 1, ℝ)) : bvpOperator f g u ∈ bvpCone g θ := by
  let h : ℝ → ℝ := fun s ↦ f (max 0 (u (unitClamp s)))
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := (hf.continuousOn.comp_continuous
    (continuous_const.max (u.continuous.comp continuous_unitClamp))
      fun _ ↦ le_max_left 0 _).continuousOn
  rw [show bvpOperator f g u = ⟨fun t ↦ linearBVPSolutionFun g h t.1,
    (continuous_linearBVPSolutionFun g hh_cont).comp continuous_subtype_val⟩ from
      ContinuousMap.ext fun t ↦ bvpOperator_apply hf.continuousOn g u t]
  exact linearBVPSolutionFun_mem_bvpCone hg hh_cont (fun _ _ ↦ hf.nonneg (le_max_left 0 _)) hθ

/-- Cone invariance $A(K) \subseteq K$ for `bvpOperator f g` under `(H1)`, `(H2)`, and
$\theta \in (0, 1/2)$. -/
theorem mapsTo_bvpOperator_bvpCone {f g : ℝ → ℝ} (hf : IsNonnegContinuousNonlinear f)
    (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Set.MapsTo (bvpOperator f g) (bvpCone g θ) (bvpCone g θ) :=
  fun u _ ↦ bvpOperator_mem_bvpCone hf hg hθ u

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_integral_greenFun_mul_le {h : ℝ → ℝ} {η : ℝ}
    (hη : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h s| ≤ η) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |∫ s in (0 : ℝ)..1, greenFun τ s * h s| ≤ η := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ η) zero_le_one ?_
    intervalIntegrable_const).trans_eq (by simp)
  filter_upwards with s hs; have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hG01 : |greenFun τ s| ≤ 1 := by
    rw [abs_of_nonneg (greenFun_nonneg hτ hs01)]
    exact (greenFun_le hτ hs01).trans (by nlinarith only [hs01.1, hs01.2])
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul hG01 (hη s hs01) (abs_nonneg _) zero_le_one).trans_eq (one_mul η)

private lemma abs_integral_g_greenFun_mul_le {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {η : ℝ} (hη : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h s| ≤ η) :
    |∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s| ≤
      (∫ τ in (0 : ℝ)..1, |g τ|) * η := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun τ ↦ |g τ| * η) zero_le_one ?_
    ((hg.abs.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)).trans_eq
    (by rw [intervalIntegral.integral_mul_const])
  filter_upwards with τ hτ; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_greenFun_mul_le hη ⟨hτ.1.le, hτ.2⟩) (abs_nonneg _)

private lemma abs_linearBVPSolutionFun_le_of_bound {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) {η : ℝ}
    (hη : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h s| ≤ η) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |linearBVPSolutionFun g h t| ≤ (1 + |1 - weightMoment g|⁻¹ * ∫ τ in (0 : ℝ)..1, |g τ|) * η := by
  have htsq : |t ^ 2 / (1 - weightMoment g)| ≤ |1 - weightMoment g|⁻¹ := by
    rw [abs_div, abs_sq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _)) (by nlinarith only [ht.1, ht.2])
  rw [linearBVPSolutionFun_apply]
  calc |(∫ s in (0 : ℝ)..1, greenFun t s * h s) + (t ^ 2 / (1 - weightMoment g)) *
        ∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s|
      ≤ |∫ s in (0 : ℝ)..1, greenFun t s * h s| + |t ^ 2 / (1 - weightMoment g)| *
          |∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ η + |1 - weightMoment g|⁻¹ * ((∫ τ in (0 : ℝ)..1, |g τ|) * η) := add_le_add
        (abs_integral_greenFun_mul_le hη ht) (mul_le_mul htsq
          (abs_integral_g_greenFun_mul_le hg hη) (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _)))
    _ = (1 + |1 - weightMoment g|⁻¹ * ∫ τ in (0 : ℝ)..1, |g τ|) * η := by ring

private lemma linearBVPSolutionFun_sub {g h₁ h₂ : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hh₁ : IntervalIntegrable h₁ volume 0 1) (hh₂ : IntervalIntegrable h₂ volume 0 1) (t : ℝ) :
    linearBVPSolutionFun g h₁ t - linearBVPSolutionFun g h₂ t =
      linearBVPSolutionFun g (fun s ↦ h₁ s - h₂ s) t := by
  have hG : ∀ τ : ℝ, (∫ s in (0 : ℝ)..1, greenFun τ s * h₁ s) -
      ∫ s in (0 : ℝ)..1, greenFun τ s * h₂ s = ∫ s in (0 : ℝ)..1, greenFun τ s * (h₁ s - h₂ s) :=
    fun τ ↦ by
      rw [← intervalIntegral.integral_sub (hh₁.continuousOn_mul
        (continuous_greenFun_snd τ).continuousOn) (hh₂.continuousOn_mul
        (continuous_greenFun_snd τ).continuousOn)]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hg₁ : IntervalIntegrable (fun τ ↦ g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h₁ s) volume 0 1 :=
    (hg.mul (continuous_integral_greenFun_mul hh₁).continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hg₂ : IntervalIntegrable (fun τ ↦ g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h₂ s) volume 0 1 :=
    (hg.mul (continuous_integral_greenFun_mul hh₂).continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hB : (∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h₁ s) -
      (∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h₂ s) =
      ∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * (h₁ s - h₂ s) := by
    rw [← intervalIntegral.integral_sub hg₁ hg₂]
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [← hG τ]; ring
  rw [linearBVPSolutionFun_apply, linearBVPSolutionFun_apply, linearBVPSolutionFun_apply,
    ← hG t, ← hB]; ring

private lemma abs_linearBVPSolutionFun_diff_le {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hh : IntervalIntegrable h volume 0 1)
    {M η₁ : ℝ} (hη₁ : 0 ≤ η₁) (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h s| ≤ M)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, |greenFun t₀ s - greenFun t s| ≤ η₁) :
    |linearBVPSolutionFun g h t₀ - linearBVPSolutionFun g h t| ≤
      η₁ * M + 2 * |t₀ - t| * (|1 - weightMoment g|⁻¹ * ∫ τ in (0 : ℝ)..1, |g τ|) * M := by
  have hG_diff : |(∫ s in (0 : ℝ)..1, greenFun t₀ s * h s) -
      ∫ s in (0 : ℝ)..1, greenFun t s * h s| ≤ η₁ * M := by
    rw [← intervalIntegral.integral_sub
      (hh.continuousOn_mul (continuous_greenFun_snd t₀).continuousOn)
      (hh.continuousOn_mul (continuous_greenFun_snd t).continuousOn),
      intervalIntegral.integral_congr (fun s _ ↦ by ring : Set.EqOn
        (fun s ↦ greenFun t₀ s * h s - greenFun t s * h s)
        (fun s ↦ (greenFun t₀ s - greenFun t s) * h s) (uIcc 0 1)), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ η₁ * M) zero_le_one ?_
      intervalIntegrable_const).trans_eq (by simp)
    filter_upwards with s hs; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hG s ⟨hs.1.le, hs.2⟩) (hM s ⟨hs.1.le, hs.2⟩) (abs_nonneg _) hη₁
  have htsq : |t₀ ^ 2 / (1 - weightMoment g) - t ^ 2 / (1 - weightMoment g)| ≤
      2 * |t₀ - t| * |1 - weightMoment g|⁻¹ := by
    rw [← sub_div, abs_div, div_eq_mul_inv, show t₀ ^ 2 - t ^ 2 = (t₀ + t) * (t₀ - t) by ring,
      abs_mul]
    have hsum : |t₀ + t| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg ht₀.1 ht.1)]; linarith [ht₀.2, ht.2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (abs_nonneg _))
      (inv_nonneg.mpr (abs_nonneg _))
  have hsplit : linearBVPSolutionFun g h t₀ - linearBVPSolutionFun g h t =
      ((∫ s in (0 : ℝ)..1, greenFun t₀ s * h s) - ∫ s in (0 : ℝ)..1, greenFun t s * h s) +
      (t₀ ^ 2 / (1 - weightMoment g) - t ^ 2 / (1 - weightMoment g)) *
        ∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s := by
    rw [linearBVPSolutionFun_apply, linearBVPSolutionFun_apply]; ring
  calc |linearBVPSolutionFun g h t₀ - linearBVPSolutionFun g h t|
      ≤ |(∫ s in (0 : ℝ)..1, greenFun t₀ s * h s) - ∫ s in (0 : ℝ)..1, greenFun t s * h s| +
          |t₀ ^ 2 / (1 - weightMoment g) - t ^ 2 / (1 - weightMoment g)| *
            |∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s| := by
        rw [hsplit, ← abs_mul]; exact abs_add_le _ _
    _ ≤ η₁ * M + (2 * |t₀ - t| * |1 - weightMoment g|⁻¹) * ((∫ τ in (0 : ℝ)..1, |g τ|) * M) :=
        add_le_add hG_diff (mul_le_mul htsq (abs_integral_g_greenFun_mul_le hg hM)
          (abs_nonneg _) (by positivity))
    _ = η₁ * M + 2 * |t₀ - t| * (|1 - weightMoment g|⁻¹ * ∫ τ in (0 : ℝ)..1, |g τ|) * M := by ring

/-- Continuity of `bvpOperator f g` on $C([0, 1], \mathbb{R})$ for continuous $f$ on $[0, \infty)$
and continuous $g$ on $[0, 1]$. -/
theorem continuous_bvpOperator {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Icc 0 1)) : Continuous (bvpOperator f g) := by
  rw [Metric.continuous_iff]; intro u₀ ε hε
  let K_g : ℝ := |1 - weightMoment g|⁻¹ * ∫ τ in (0 : ℝ)..1, |g τ|
  have hK_g : 0 ≤ K_g := mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
  let η : ℝ := ε / (2 * (1 + K_g)); have hη : 0 < η := by positivity
  let R : ℝ := ‖u₀‖ + 1; have hR : 0 ≤ R := by positivity
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc :
    IsCompact (Set.Icc 0 R)).uniformContinuousOn_of_continuous (hf.mono Icc_subset_Ici_self)) η hη
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun u hu ↦ ?_⟩; rw [dist_eq_norm] at hu ⊢
  have hdiff : ∀ s : ℝ,
      |f (max 0 (u (unitClamp s))) - f (max 0 (u₀ (unitClamp s)))| ≤ η := fun s ↦ by
    have h0 : max 0 (u₀ (unitClamp s)) ∈ Set.Icc 0 R :=
      ⟨le_max_left _ _, max_le hR (by linarith [u₀.apply_le_norm (unitClamp s)])⟩
    have h1 : max 0 (u (unitClamp s)) ∈ Set.Icc 0 R := by
      refine ⟨le_max_left _ _, max_le hR ?_⟩
      have htri : |u (unitClamp s)| ≤ |u₀ (unitClamp s)| + |u (unitClamp s) - u₀ (unitClamp s)| :=
        by simpa only [Real.norm_eq_abs] using norm_le_insert' (u (unitClamp s)) (u₀ (unitClamp s))
      have hd1 : |u (unitClamp s) - u₀ (unitClamp s)| ≤ ‖u - u₀‖ :=
        ContinuousMap.norm_coe_le_norm (u - u₀) (unitClamp s)
      have hd0 : |u₀ (unitClamp s)| ≤ ‖u₀‖ := norm_apply_unitClamp_le u₀ s
      linarith [le_abs_self (u (unitClamp s)), lt_of_lt_of_le hu (min_le_left _ _)]
    have hdist : dist (max 0 (u (unitClamp s))) (max 0 (u₀ (unitClamp s))) < δ := by
      rw [Real.dist_eq]
      exact (abs_max_zero_sub_le _ _).trans_lt
        ((ContinuousMap.norm_coe_le_norm (u - u₀) (unitClamp s)).trans_lt
          (lt_of_lt_of_le hu (min_le_right _ _)))
    exact (Real.dist_eq _ _ ▸ hδ_unif _ h1 _ h0 hdist).le
  have hpt : ∀ t : Set.Icc (0 : ℝ) 1,
      ‖(bvpOperator f g u - bvpOperator f g u₀) t‖ ≤ (1 + K_g) * η := fun t ↦ by
    rw [ContinuousMap.sub_apply, bvpOperator_apply hf g u t, bvpOperator_apply hf g u₀ t,
      linearBVPSolutionFun_sub hg (intervalIntegrable_bvpEval hf u)
        (intervalIntegrable_bvpEval hf u₀) t.1, Real.norm_eq_abs]
    exact abs_linearBVPSolutionFun_le_of_bound hg (fun s _ ↦ hdiff s) t.2
  refine ((ContinuousMap.norm_le _ (mul_nonneg (by positivity) hη.le)).mpr hpt).trans_lt ?_
  calc (1 + K_g) * η = ε / 2 := by dsimp [η]; field_simp
    _ < ε := half_lt_self hε

/-- Compactness of images of bounded sets under `bvpOperator f g` via Arzelà–Ascoli for
continuous $f$ on $[0, \infty)$ and continuous $g$ on $[0, 1]$. -/
theorem isCompact_closure_image_bvpOperator {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Icc 0 1)) (B : Set C(Set.Icc (0 : ℝ) 1, ℝ))
    (hB : Bornology.IsBounded B) : IsCompact (closure (bvpOperator f g '' B)) := by
  obtain ⟨R₀, hR₀⟩ := hB.subset_closedBall 0; let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := 0) (b := R)).image_of_continuousOn
    (hf.mono Icc_subset_Ici_self)).isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right _ _
  have h_bound : ∀ u ∈ B, ∀ s : ℝ, |f (max 0 (u (unitClamp s)))| ≤ M := fun u hu s ↦ by
    have hm := hM₀ ⟨max 0 (u (unitClamp s)), ⟨le_max_left _ _, max_le hR ((u.apply_le_norm
      (unitClamp s)).trans ((mem_closedBall_zero_iff.mp (hR₀ hu)).trans (le_max_left R₀ 0)))⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hm; exact hm.trans (le_max_left _ _)
  let K_g : ℝ := |1 - weightMoment g|⁻¹ * ∫ τ in (0 : ℝ)..1, |g τ|
  have hK_g : 0 ≤ K_g := mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)
  have hequi : Equicontinuous fun u : B ↦ ⇑(bvpOperator f g u.1) := by
    intro t₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    let η₁ : ℝ := ε / (2 * (M + 1)); have hη₁ : 0 < η₁ := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁_unif⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        continuous_greenFun.continuousOn : UniformContinuousOn (Function.uncurry greenFun)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) η₁ hη₁
    let δ₂ : ℝ := ε / (4 * (M + 1) * (K_g + 1)); have hδ₂ : 0 < δ₂ := by positivity
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht u ↦ ?_⟩
    have htδ₁ : dist t t₀ < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have htδ₂ : dist t t₀ < δ₂ := lt_of_lt_of_le ht (min_le_right _ _)
    have hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, |greenFun t₀.1 s - greenFun t.1 s| ≤ η₁ := fun s hs ↦ by
      have hpd : dist (t₀.1, s) (t.1, s) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]; exact htδ₁
      exact (Real.dist_eq _ _ ▸ hδ₁_unif (t₀.1, s) ⟨t₀.2, hs⟩ (t.1, s) ⟨t.2, hs⟩ hpd).le
    have hdiff := abs_linearBVPSolutionFun_diff_le hg (intervalIntegrable_bvpEval hf u.1)
      hη₁.le (fun s _ ↦ h_bound u.1 u.2 s) t₀.2 t.2 hG
    have h1_lt : η₁ * M < ε / 2 := calc
      η₁ * M = (ε / 2) * (M / (M + 1)) := by dsimp [η₁]; field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
          (by positivity)
      _ = ε / 2 := mul_one _
    have h2_lt : 2 * |t₀.1 - t.1| * K_g * M < ε / 2 := by
      have hdt : |t₀.1 - t.1| = dist t t₀ := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      have hKM : K_g * M < (M + 1) * (K_g + 1) := by
        linarith [show (M + 1) * (K_g + 1) - K_g * M = M + K_g + 1 by ring]
      calc 2 * |t₀.1 - t.1| * K_g * M ≤ 2 * δ₂ * K_g * M := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by rw [hdt]; linarith [htδ₂]) hK_g) hM
        _ = (ε / 2) * ((K_g * M) / ((M + 1) * (K_g + 1))) := by dsimp [δ₂]; field_simp; ring
        _ < (ε / 2) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hKM) (by positivity)
        _ = ε / 2 := mul_one _
    rw [Real.dist_eq, bvpOperator_apply hf g u.1 t₀, bvpOperator_apply hf g u.1 t]
    exact hdiff.trans_lt ((add_lt_add h1_lt h2_lt).trans_eq (add_halves ε))
  have hfpt : ∀ t : Set.Icc (0 : ℝ) 1,
      ∃ Q : Set ℝ, IsCompact Q ∧ ∀ u : B, bvpOperator f g u.1 t ∈ Q :=
    fun t ↦ ⟨Metric.closedBall 0 ((1 + K_g) * M), isCompact_closedBall 0 _, fun u ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, bvpOperator_apply hf g u.1 t]
      exact abs_linearBVPSolutionFun_le_of_bound hg (fun s _ ↦ h_bound u.1 u.2 s) t.2⟩
  have himg := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hfpt
  rwa [show (range fun u : B ↦ bvpOperator f g u.1) = bvpOperator f g '' B by ext x; simp] at himg

/-- Every positive classical solution restricts to an element of `bvpCone g θ` that is a nonzero
fixed point of `bvpOperator f g`. -/
theorem IsPositiveBVPSolution.mem_bvpCone_and_fixedPt_ne_zero {f g u : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hu : IsPositiveBVPSolution f g u)
    {uc : C(Set.Icc (0 : ℝ) 1, ℝ)} (huc : ∀ t : Set.Icc (0 : ℝ) 1, uc t = u t.1) :
    uc ∈ bvpCone g θ ∧ bvpOperator f g uc = uc ∧ uc ≠ 0 := by
  have hh_cont : ContinuousOn (fun s ↦ f (u s)) (Set.Icc 0 1) :=
    hf.continuousOn.comp hu.1.1.continuousOn fun s hs ↦ hu.nonneg_on_Icc s hs
  have hmem := coneFactor_mul_norm_le_of_isLinearBVPSolution hg hh_cont
    (fun s hs ↦ hf.nonneg (hu.nonneg_on_Icc s hs)) hθ hu.1 huc
  have heq := eqOn_linearBVPSolutionFun_of_isLinearBVPSolution hg.continuousOn
    (ne_of_lt hg.weightMoment_lt_one) hh_cont hu.1
  refine ⟨hmem, ContinuousMap.ext fun t ↦ by rw [bvpOperator_apply_eq_linearBVPSolutionFun
    hf.continuousOn g hmem.1 (fun s ↦ (huc s).symm) t, ← heq t.2, huc t], fun h0 ↦ ?_⟩
  have hval := congrArg (fun φ : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ φ ⟨1 / 2, by norm_num, by norm_num⟩) h0
  have hpos := hu.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← huc ⟨1 / 2, by norm_num, by norm_num⟩] at hpos
  linarith [show uc ⟨1 / 2, by norm_num, by norm_num⟩ = 0 from hval]

/-- Every positive classical solution under `(H1)` and `(H2)` is $C^3$ on $[0, 1]$. -/
theorem IsPositiveBVPSolution.contDiffOn_three {f g u : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g)
    (hu : IsPositiveBVPSolution f g u) : ContDiffOn ℝ 3 u (Set.Icc 0 1) :=
  IsLinearBVPSolution.contDiffOn_three (hu := hu.1) hg.continuousOn
    (ne_of_lt hg.weightMoment_lt_one)
    (hf.continuousOn.comp hu.1.1.continuousOn fun s hs ↦ hu.nonneg_on_Icc s hs)

/-- Any nonzero nonnegative fixed point `u` of `bvpOperator f g` extends to a $C^3$ positive
classical solution `U : ℝ → ℝ` of the nonlinear BVP satisfying $U(t) > 0$ for all $t \in (0, 1)$. -/
theorem exists_isPositiveBVPSolution_of_fixedPt_bvpOperator {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g)
    {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu_nn : ∀ t, 0 ≤ u t) (hfp : bvpOperator f g u = u)
    (hne : u ≠ 0) : ∃ U : ℝ → ℝ, (∀ t : Set.Icc (0 : ℝ) 1, U t.1 = u t) ∧
      ContDiffOn ℝ 3 U (Set.Icc 0 1) ∧ IsPositiveBVPSolution f g U := by
  let h : ℝ → ℝ := fun s ↦ f (u (unitClamp s)); let U : ℝ → ℝ := linearBVPSolutionFun g h
  have hh_cont := continuousOn_bvpEval_of_nonneg hf.continuousOn hu_nn
  have hh_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s := fun s _ ↦ hf.nonneg (hu_nn _)
  have hU_ext : ∀ t : Set.Icc (0 : ℝ) 1, U t.1 = u t := fun t ↦ by
    have ht := congrArg (fun φ : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ φ t) hfp
    rwa [bvpOperator_apply_linear_of_nonneg hf.continuousOn g hu_nn t] at ht
  have hU_lin := isLinearBVPSolution_linearBVPSolutionFun hg.continuousOn
    (ne_of_lt hg.weightMoment_lt_one) hh_cont
  have hU_nl : IsNonlinearBVPSolution f g U := ⟨hU_lin.1, hU_lin.2.1, fun t ht ↦ by
    have ht01 := Ioo_subset_Icc_self ht
    have hht : h t = f (U t) := by dsimp only [h]; rw [unitClamp_of_mem ht01, hU_ext ⟨t, ht01⟩]
    rw [← hht]; exact hU_lin.2.2.1 t ht, hU_lin.2.2.2.1, hU_lin.2.2.2.2.1, hU_lin.2.2.2.2.2⟩
  let J : ℝ := ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * h s
  have hJ_pos : 0 < J := by
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
    have hnb := norm_bvpOperator_le hf hg hu_nn; rw [hfp] at hnb
    have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (mul_nonneg hs.1 (sq_nonneg (1 - s))) (hh_nn s hs)
    by_contra hJ_le; rw [show ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * f (u (unitClamp s)) = J from
      rfl, le_antisymm (not_lt.mp hJ_le) hJ_nn, mul_zero] at hnb; linarith
  have hU_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < U t := fun t ht ↦ by
    have hG_ge := mul_integral_kernel_le_greenFun hh_cont hh_nn fun s hs ↦
      greenLowerProfile_mul_le_greenFun (Ioo_subset_Icc_self ht) hs
    have hB_nn : 0 ≤ (t ^ 2 / (1 - weightMoment g)) *
        ∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s := mul_nonneg
      (div_nonneg (sq_nonneg t) hg.one_sub_weightMoment_pos.le) (intervalIntegral.integral_nonneg
        zero_le_one fun τ hτ ↦ mul_nonneg (hg.nonneg hτ) (intervalIntegral.integral_nonneg
          zero_le_one fun s hs ↦ mul_nonneg (greenFun_nonneg hτ hs) (hh_nn s hs)))
    have hlow := mul_pos (greenLowerProfile_pos ht) hJ_pos
    rw [show U t = (∫ s in (0 : ℝ)..1, greenFun t s * h s) + (t ^ 2 / (1 - weightMoment g)) *
        ∫ τ in (0 : ℝ)..1, g τ * ∫ s in (0 : ℝ)..1, greenFun τ s * h s from rfl]; linarith
  exact ⟨U, hU_ext, contDiffOn_three_linearBVPSolutionFun g hh_cont, ⟨hU_nl, hU_pos⟩⟩

/-- Sharp fixed-point characterization on $C([0, 1], \mathbb{R})$: under `(H1)`, `(H2)`, and
$\theta \in (0, 1/2)$, $u$ restricts from a positive classical solution if and only if $u \in K$,
$A(u) = u$, and $u \neq 0$. -/
theorem isPositiveSolutionC_iff_mem_bvpCone_fixedPt_ne_zero {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {u : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    IsPositiveSolutionC f g u ↔ u ∈ bvpCone g θ ∧ bvpOperator f g u = u ∧ u ≠ 0 :=
  ⟨fun ⟨_, hU_ext, hU⟩ ↦ hU.mem_bvpCone_and_fixedPt_ne_zero hf hg hθ fun t ↦ (hU_ext t).symm,
   fun ⟨hu_cone, hfp, hne⟩ ↦ let ⟨U, hU_ext, _, hU⟩ :=
     exists_isPositiveBVPSolution_of_fixedPt_bvpOperator hf hg hu_cone.1 hfp hne
     ⟨U, hU_ext, hU⟩⟩

/-- Existence equivalence between positive classical solutions of the nonlinear BVP and nonzero
fixed points of `bvpOperator f g` in `bvpCone g θ`. -/
theorem exists_isPositiveBVPSolution_iff_exists_mem_bvpCone_fixedPt_ne_zero {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) : (∃ u : ℝ → ℝ, IsPositiveBVPSolution f g u) ↔
      ∃ u ∈ bvpCone g θ, bvpOperator f g u = u ∧ u ≠ 0 := by
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨⟨fun t ↦ U t.1, hU.1.1.continuousOn.comp_continuous
    continuous_subtype_val fun t ↦ t.2⟩, hU.mem_bvpCone_and_fixedPt_ne_zero hf hg hθ fun _ ↦ rfl⟩,
    fun ⟨u, hu_cone, hfp, hne⟩ ↦ ?_⟩
  obtain ⟨U, _, _, hU⟩ := exists_isPositiveBVPSolution_of_fixedPt_bvpOperator
    hf hg hu_cone.1 hfp hne
  exact ⟨U, hU⟩

/-- Concrete sharpness witness showing that nonzero condition $u \neq 0$ cannot be omitted: for
$f(u) = u^2 e^u$ and $g(t) = t^4$ at $\theta = 1/4$, `(H1)` and `(H2)` hold, $0 \in K$, and
$A(0) = 0$, yet $0$ is not a positive solution. -/
theorem zero_fixedPt_bvpOperator_not_positive :
    let f : ℝ → ℝ := fun u ↦ u ^ 2 * Real.exp u; let g : ℝ → ℝ := fun t ↦ t ^ 4
    IsNonnegContinuousNonlinear f ∧ IsAdmissibleBoundaryWeight g ∧
      (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ bvpCone g (1 / 4) ∧
      bvpOperator f g 0 = 0 ∧ ¬ IsPositiveSolutionC f g 0 := by
  intro f g
  have hf : IsNonnegContinuousNonlinear f :=
    ⟨((continuous_pow 2).mul Real.continuous_exp).continuousOn, fun u _ ↦ by positivity⟩
  have hmu : weightMoment g = 1 / 7 := by
    rw [weightMoment_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ t ^ 7 / 7) (f' := fun t : ℝ ↦ t ^ 2 * g t)
      (fun t _ ↦ by convert (hasDerivAt_pow 7 t).div_const 7 using 1; dsimp [g]; ring)
      (((continuous_pow 2).mul (continuous_pow 4)).intervalIntegrable _ _)]
    norm_num
  have hg : IsAdmissibleBoundaryWeight g :=
    ⟨(continuous_pow 4).continuousOn, fun t _ ↦ by dsimp [g]; positivity,
      by rw [hmu]; norm_num, by rw [hmu]; norm_num⟩
  refine ⟨hf, hg, (isProperConvexCone_bvpCone hg ⟨by norm_num, by norm_num⟩).zero_mem,
    ContinuousMap.ext fun t ↦ by rw [bvpOperator_apply hf.continuousOn g 0 t,
      linearBVPSolutionFun_apply]; simp [f], fun ⟨U, hU_ext, hU⟩ ↦ by
    have hval := hU_ext ⟨1 / 2, by norm_num, by norm_num⟩
    have hpos := hU.2 (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [ContinuousMap.zero_apply] at hval; linarith⟩

end Papers.arxiv_1801_08990
