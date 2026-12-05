module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Rundell, Masahiro Yamamoto,
   "Recovery of a potential in a fractional diffusion equation", arXiv:1811.05971 (v1),
   https://arxiv.org/abs/1811.05971. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Direct Fractional Diffusion Problem and Refutation of Uniqueness Claim

Formalizes the direct initial-boundary value problem (`eqn:direct_prob`) and overposed lateral
flux data (`eqn:overposed_data`) of Rundell and Yamamoto (`arXiv:1811.05971v1`), and proves a
complete standard-Lean-axioms refutation (`not_thm_uniquness`) of `thm:uniquness`.

Because `eqn:direct_prob` prescribes the Neumann flux $u_x(1, t) = a(t)$ for all $t > 0$ with
$\mathrm{supp}(a) \subseteq [0, T]$, while `eqn:overposed_data` measures the same flux
$u_x(1, t) = b(t)$ for $t > T$, every direct solution automatically yields $u_x(1, t) = 0$ for
$t > T$. Using the nontrivial smooth forcing $a(t) = t^3(1 - t)^3 \mathbf{1}_{[0, 1]}(t)$ at
$\alpha = 1/2$, $T = 1$, we construct explicit classical Fourier–Mittag-Leffler solutions for the
distinct constant potentials $q_1 \equiv 1$ and $q_2 \equiv 2$ sharing $b \equiv 0$, alongside a
standing-hypotheses non-vacuity witness and general $a \equiv 0$ non-uniqueness for all
$\alpha \in (0, 1]$.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_1811_05971

/-! ## 1. Direct Problem and Overposed Data Predicates -/

/-- Essential boundedness of the fractional/classical time derivative of the Neumann forcing $a$
on $(0, T]$: `caputoDeriv α 0 a ∈ L^∞(0, T)` for `α < 1` and `deriv a ∈ L^∞(0, T)` for `α = 1`.
-/
def CaputoBounded (α T : ℝ) (a : ℝ → ℝ) : Prop :=
  ContinuousOn a (Icc 0 T) ∧
  (∀ t ∈ Ioo (0 : ℝ) T, DifferentiableAt ℝ a t) ∧
  if α < 1 then
    (∀ t ∈ Ioc (0 : ℝ) T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv a) t) ∧
    MemLp (caputoDeriv α 0 a) ⊤ (volume.restrict (Ioc 0 T))
  else
    MemLp (deriv a) ⊤ (volume.restrict (Ioc 0 T))

/-- Unfolding characterization of `CaputoBounded`. -/
lemma caputoBounded_iff (α T : ℝ) (a : ℝ → ℝ) :
    CaputoBounded α T a ↔
      ContinuousOn a (Icc 0 T) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, DifferentiableAt ℝ a t) ∧
      if α < 1 then
        (∀ t ∈ Ioc (0 : ℝ) T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv a) t) ∧
        MemLp (caputoDeriv α 0 a) ⊤ (volume.restrict (Ioc 0 T))
      else
        MemLp (deriv a) ⊤ (volume.restrict (Ioc 0 T)) := Iff.rfl

/-- Classical solution predicate for the direct fractional/parabolic Neumann IBVP
(`eqn:direct_prob`) on $(0, 1) \times (0, \infty)$ with potential $q$ and right-endpoint flux
$a$. -/
def IsDirectProblemSol (α : ℝ) (q a : ℝ → ℝ) (u u_x u_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ContinuousOn (fun x ↦ u x t) (Icc 0 1)) ∧
  (∀ t > 0, ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun y ↦ u y t) (u_x x t) (Icc 0 1) x) ∧
  (∀ t > 0, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ u_x y t) (u_xx x t) x) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, u x 0 = 0 ∧ ContinuousOn (fun s ↦ u x s) (Ici 0)) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0,
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    if α < 1 then
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun s ↦ u x s) t ∧
      caputoDeriv α 0 (fun s ↦ u x s) t - u_xx x t + q x * u x t = 0
    else
      HasDerivAt (fun s ↦ u x s) (u_xx x t - q x * u x t) t) ∧
  (∀ t > 0, u_x 0 t = 0 ∧ u_x 1 t = a t)

/-- Unfolding characterization of `IsDirectProblemSol`. -/
lemma isDirectProblemSol_iff (α : ℝ) (q a : ℝ → ℝ) (u u_x u_xx : ℝ → ℝ → ℝ) :
    IsDirectProblemSol α q a u u_x u_xx ↔
      (∀ t > 0, ContinuousOn (fun x ↦ u x t) (Icc 0 1)) ∧
      (∀ t > 0, ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun y ↦ u y t) (u_x x t) (Icc 0 1) x) ∧
      (∀ t > 0, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ u_x y t) (u_xx x t) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, u x 0 = 0 ∧ ContinuousOn (fun s ↦ u x s) (Ici 0)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0,
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        if α < 1 then
          RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun s ↦ u x s) t ∧
          caputoDeriv α 0 (fun s ↦ u x s) t - u_xx x t + q x * u x t = 0
        else
          HasDerivAt (fun s ↦ u x s) (u_xx x t - q x * u x t) t) ∧
      (∀ t > 0, u_x 0 t = 0 ∧ u_x 1 t = a t) := Iff.rfl

/-- Overposed lateral flux condition (`eqn:overposed_data`): $u_x(1, t) = b(t)$ for $t > T$. -/
def SatisfiesOverposedData (T : ℝ) (b : ℝ → ℝ) (u_x : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > T, u_x 1 t = b t

/-- Unfolding equivalence for `SatisfiesOverposedData`. -/
@[simp] lemma satisfiesOverposedData_iff (T : ℝ) (b : ℝ → ℝ) (u_x : ℝ → ℝ → ℝ) :
    SatisfiesOverposedData T b u_x ↔ ∀ t > T, u_x 1 t = b t := Iff.rfl

/-! ## 2. Smooth Compactly Supported Forcing and Its Half-Caputo Derivative -/

/-- Smooth nontrivial Neumann forcing $a(t) = t^3(1 - t)^3 \mathbf{1}_{[0, 1]}(t)$. -/
def witnessForcing (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) 1 then t ^ 3 * (1 - t) ^ 3 else 0

/-- Definitional unfolding of `witnessForcing`. -/
lemma witnessForcing_def (t : ℝ) :
    witnessForcing t = if t ∈ Icc (0 : ℝ) 1 then t ^ 3 * (1 - t) ^ 3 else 0 := by rfl

private def witnessForcingDeriv (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) 1 then 3 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) else 0

private def witnessForcingDeriv2 (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) 1 then 6 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2) else 0

private lemma witnessForcing_pos_half : 0 < witnessForcing (1 / 2) := by
  rw [witnessForcing_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, by norm_num⟩ h]
  norm_num

private lemma support_witnessForcing_subset : Function.support witnessForcing ⊆ Icc 0 1 :=
  fun _ ht ↦ by by_contra hm; exact ht (by simp [witnessForcing_def, hm])

private lemma ite_Icc_zero_of_nonpos {P : ℝ → ℝ} (h0 : P 0 = 0) {t : ℝ} (ht : t ≤ 0) :
    (if t ∈ Icc (0 : ℝ) 1 then P t else 0) = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [h0]
  · simp [hlt.not_ge]

private lemma witnessForcing_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : witnessForcing t = 0 :=
  witnessForcing_def t ▸ ite_Icc_zero_of_nonpos (P := fun t ↦ t ^ 3 * (1 - t) ^ 3)
    (by norm_num) ht

private lemma witnessForcingDeriv_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    witnessForcingDeriv t = 0 :=
  ite_Icc_zero_of_nonpos (P := fun t ↦ 3 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)) (by norm_num) ht

private lemma witnessForcingDeriv2_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    witnessForcingDeriv2 t = 0 :=
  ite_Icc_zero_of_nonpos (P := fun t ↦ 6 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)) (by norm_num) ht

private lemma hasDerivAt_piecewise_Icc {P P' : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (P' t) t)
    (h0 : P 0 = 0) (h0' : P' 0 = 0) (h1 : P 1 = 0) (h1' : P' 1 = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ∈ Icc (0 : ℝ) 1 then P s else 0)
      (if t ∈ Icc (0 : ℝ) 1 then P' t else 0) t := by
  let F : ℝ → ℝ := fun s ↦ if s ∈ Icc (0 : ℝ) 1 then P s else 0
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 ht0.not_ge]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Eventually.mono (Iio_mem_nhds ht0) fun _ hs ↦ by simp [hs.not_ge]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, zero_le_one⟩ h, h0']
    have hL : HasDerivWithinAt F 0 (Iic 0) 0 := (hasDerivWithinAt_const 0 (Iic (0 : ℝ)) 0).congr
      (fun _ hs ↦ ite_Icc_zero_of_nonpos h0 hs) (by simp [F, h0])
    have hR : HasDerivWithinAt F 0 (Ici 0) 0 :=
      (((hP 0).hasDerivWithinAt (s := Ici 0)).congr_deriv h0').congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
              with s (hs1 : s < 1) (hs0 : 0 ≤ s); simp [F, hs0, hs1.le]) (by simp [F, h0])
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht0.le, ht1.le⟩ h]
      exact (hP t).congr_of_eventuallyEq <|
        Eventually.mono (Ioo_mem_nhds ht0 ht1) fun _ hs ↦ by simp [hs.1.le, hs.2.le]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨zero_le_one, le_rfl⟩ h, h1']
      have hL : HasDerivWithinAt F 0 (Iic 1) 1 :=
        (((hP 1).hasDerivWithinAt (s := Iic 1)).congr_deriv h1').congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
                with s (hs0 : 0 < s) (hs1 : s ≤ 1); simp [F, hs0.le, hs1]) (by simp [F, h1])
      have hR : HasDerivWithinAt F 0 (Ici 1) 1 := (hasDerivWithinAt_const 1 (Ici (1 : ℝ)) 0).congr
        (fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [F, h1]
          · simp [F, hlt.not_ge])
        (by simp [F, h1])
      exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht1.not_ge]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
        Eventually.mono (Ioi_mem_nhds ht1) fun _ hs ↦ by simp [hs.not_ge]

private lemma hasDerivAt_witnessForcing (t : ℝ) :
    HasDerivAt witnessForcing (witnessForcingDeriv t) t := by
  have hP : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 3 * (1 - r) ^ 3)
      (3 * s ^ 2 * (1 - s) ^ 2 * (1 - 2 * s)) s := fun s ↦
    (((hasDerivAt_id s).pow 3).mul
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 3)).congr_deriv (by dsimp; ring)
  rw [show witnessForcing = fun s : ℝ ↦ if s ∈ Icc (0 : ℝ) 1 then s ^ 3 * (1 - s) ^ 3 else 0
    from funext witnessForcing_def]
  simpa [witnessForcingDeriv] using
    hasDerivAt_piecewise_Icc hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

private lemma hasDerivAt_witnessForcingDeriv (t : ℝ) :
    HasDerivAt witnessForcingDeriv (witnessForcingDeriv2 t) t := by
  have hP : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2 * (1 - r) ^ 2 * (1 - 2 * r))
      (6 * s * (1 - s) * (1 - 5 * s + 5 * s ^ 2)) s := fun s ↦
    (((((hasDerivAt_id s).pow 2).const_mul 3).mul
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2)).mul
      ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 2))).congr_deriv
      (by dsimp; ring)
  exact (hasDerivAt_piecewise_Icc hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) t)

private lemma continuous_witnessForcing : Continuous witnessForcing :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_witnessForcing t).continuousAt

private lemma continuous_witnessForcingDeriv : Continuous witnessForcingDeriv :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_witnessForcingDeriv t).continuousAt

private lemma continuous_witnessForcingDeriv2 : Continuous witnessForcingDeriv2 := by
  refine Continuous.if (fun s hs ↦ ?_) (by fun_prop) continuous_const
  change s ∈ frontier (Icc (0 : ℝ) 1) at hs
  rw [frontier_Icc zero_le_one] at hs
  rcases hs with rfl | rfl <;> norm_num

private lemma contDiff_witnessForcing : ContDiff ℝ 2 witnessForcing := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_witnessForcing t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv witnessForcing = witnessForcingDeriv from
      funext fun t ↦ (hasDerivAt_witnessForcing t).deriv,
    show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_witnessForcingDeriv t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv witnessForcingDeriv = witnessForcingDeriv2 from
      funext fun t ↦ (hasDerivAt_witnessForcingDeriv t).deriv, contDiff_zero]
  exact continuous_witnessForcingDeriv2

private lemma compact_nonpos_bound {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t ≤ 0, f t = 0)
    (R : ℝ) : ∃ M > 0, ∀ t ≤ R, |f t| ≤ M := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 1, by positivity, fun t htR ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [hf0 t ht0, abs_zero]; positivity
  · exact (hM t ⟨ht0.le, htR.trans (le_max_left _ _)⟩).trans (le_max_left _ _)

private lemma setIntegral_Ioo_eq_of_le {R t : ℝ} (htR : t ≤ R) {f : ℝ → ℝ}
    (hf : ∀ u ∈ Ioo 0 R, u ∉ Ioo 0 t → f u = 0) :
    ∫ u in Ioo 0 t, f u = ∫ u in Ioo 0 R, f u := by
  calc ∫ u in Ioo 0 t, f u
      = ∫ u in Ioo 0 R, (Ioo 0 t).indicator f u := by
        rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right htR)]
    _ = ∫ u in Ioo 0 R, f u :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          by_cases hut : u ∈ Ioo 0 t <;> simp [hut, hf u hu]

private lemma integral_Ioo_conv_eq_fixed (K : ℝ → ℝ) {f : ℝ → ℝ} (hf0 : ∀ s ≤ 0, f s = 0)
    {R t : ℝ} (htR : t ≤ R) :
    ∫ u in Ioo 0 t, K u * f (t - u) = ∫ u in Ioo 0 R, K u * f (t - u) := by
  rcases le_or_gt t 0 with ht0 | _
  · rw [Ioo_eq_empty_of_le ht0, setIntegral_empty]
    exact (setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      rw [hf0 (t - u) (by linarith [hu.1]), mul_zero]).symm
  · refine setIntegral_Ioo_eq_of_le htR fun u hu hut ↦ ?_
    have hle : t ≤ u := by by_contra hlt; exact hut ⟨hu.1, lt_of_not_ge hlt⟩
    rw [hf0 (t - u) (sub_nonpos.mpr hle), mul_zero]

private lemma setIntegral_Ioo_sub_left {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ) :
    ∫ u in Ioo 0 t, f (t - u) = ∫ u in Ioo 0 t, f u := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left f t, sub_self, sub_zero]

private lemma setIntegral_Ioo_sub_mul {t : ℝ} (ht : 0 ≤ t) (K f : ℝ → ℝ) :
    ∫ s in Ioo 0 t, K (t - s) * f s = ∫ u in Ioo 0 t, K u * f (t - u) := by
  rw [← setIntegral_Ioo_sub_left ht (fun u ↦ K u * f (t - u))]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [sub_sub_cancel]

private lemma integrableOn_rpow_neg_half_Ioo (R : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioo 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Ioo_eq_empty_of_le hR]; exact integrableOn_empty
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))

private lemma integrableOn_rpow_neg_half_sub_Ioo {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) := by
  have h := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
    (integrableOn_rpow_neg_half_Ioo t)).comp_sub_left t
  rw [sub_self, sub_zero] at h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp h.symm

private lemma integral_rpow_neg_half_Ioo {R : ℝ} (hR : 0 ≤ R) :
    ∫ u in Ioo (0 : ℝ) R, u ^ (-(1 / 2 : ℝ)) = 2 * R ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hR with rfl | _
  · simp
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
      integral_rpow (Or.inl (by norm_num))]
    norm_num; ring

private lemma caputoDeriv_half_eq {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (t : ℝ) :
    caputoDeriv (1 / 2) 0 f t =
      (Real.Gamma (1 / 2))⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * f' s := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def,
    show deriv f = f' from funext fun s ↦ (hf s).deriv,
    show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [smul_eq_mul]; ring

private lemma hasDerivAt_rpow_half_conv {K f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hKm : ∀ R, AEStronglyMeasurable K (volume.restrict (Ioo 0 R)))
    (hKbd : ∀ τ > 0, |K τ| ≤ C * τ ^ (-(1 / 2 : ℝ)))
    (hf_der : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f')
    (hf0 : ∀ s ≤ 0, f s = 0) (hf'0 : ∀ s ≤ 0, f' s = 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in Ioo 0 τ, K s * f (τ - s))
      (∫ s in Ioo 0 t, K s * f' (t - s)) t := by
  let R : ℝ := max t 0 + 1
  have htR : t < R := lt_add_of_le_of_pos (le_max_left t 0) one_pos
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hf_der s).continuousAt
  obtain ⟨M0, _, hbd0⟩ := compact_nonpos_bound hf hf0 R
  obtain ⟨M1, _, hbd1⟩ := compact_nonpos_bound hf' hf'0 R
  let μ : Measure ℝ := volume.restrict (Ioo 0 R)
  have hF_meas : ∀ τ, AEStronglyMeasurable (fun s ↦ K s * f (τ - s)) μ := fun τ ↦
    (hKm R).mul (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbd_mul : ∀ {g : ℝ → ℝ} {M : ℝ}, (∀ x ≤ R, |g x| ≤ M) →
      ∀ᵐ s ∂μ, ∀ τ < R, ‖K s * g (τ - s)‖ ≤ C * M * s ^ (-(1 / 2 : ℝ)) := fun {g M} hg ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs τ hτ
    rw [Real.norm_eq_abs, abs_mul,
      show C * M * s ^ (-(1 / 2 : ℝ)) = (C * s ^ (-(1 / 2 : ℝ))) * M by ring]
    exact mul_le_mul (hKbd s hs.1) (hg (τ - s) (by linarith [hs.1, hτ]))
      (abs_nonneg _) (mul_nonneg hC (Real.rpow_pos_of_pos hs.1 _).le)
  have hF_int : Integrable (fun s ↦ K s * f (t - s)) μ :=
    ((integrableOn_rpow_neg_half_Ioo R).const_mul (C * M0)).mono' (hF_meas t)
      (by filter_upwards [hbd_mul hbd0] with s hs; exact hs t htR)
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Iio R)
    (F' := fun τ s ↦ K s * f' (τ - s)) (Iio_mem_nhds htR) (Eventually.of_forall hF_meas)
    hF_int ((hKm R).mul (hf'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (hbd_mul hbd1) ((integrableOn_rpow_neg_half_Ioo R).const_mul (C * M1))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _ τ _
        simpa [Function.comp_def] using ((hf_der (τ - s)).comp τ
          ((hasDerivAt_id τ).sub_const s)).const_mul (K s))
  rw [← integral_Ioo_conv_eq_fixed K hf'0 htR.le] at hder
  exact hder.2.congr_of_eventuallyEq <|
    Eventually.mono (Iio_mem_nhds htR) fun _ hτ ↦ integral_Ioo_conv_eq_fixed K hf0 hτ.le

private def halfCaputoForcingDeriv (t : ℝ) : ℝ :=
  (Real.Gamma (1 / 2))⁻¹ *
    ∫ u in Ioo 0 t, u ^ (-(1 / 2 : ℝ)) * witnessForcingDeriv2 (t - u)

private lemma caputoDeriv_witnessForcing_eq_sub (t : ℝ) :
    caputoDeriv (1 / 2) 0 witnessForcing t =
      (Real.Gamma (1 / 2))⁻¹ *
        ∫ u in Ioo 0 t, u ^ (-(1 / 2 : ℝ)) * witnessForcingDeriv (t - u) := by
  rw [caputoDeriv_half_eq hasDerivAt_witnessForcing]
  rcases le_or_gt t 0 with ht | ht
  · simp only [Ioo_eq_empty_of_le ht, setIntegral_empty]
  · rw [setIntegral_Ioo_sub_mul ht.le (fun u ↦ u ^ (-(1 / 2 : ℝ))) witnessForcingDeriv]

private lemma continuous_halfCaputoForcingDeriv : Continuous halfCaputoForcingDeriv := by
  rw [continuous_iff_continuousAt]; intro t
  let R : ℝ := max t 0 + 1
  have htR : t < R := lt_add_of_le_of_pos (le_max_left t 0) one_pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦
      6 * s * (1 - s) * (1 - 5 * s + 5 * s ^ 2)))
  let M2 : ℝ := max M 0
  have hbd2 : ∀ s : ℝ, |witnessForcingDeriv2 s| ≤ M2 := fun s ↦ by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · have hMs : |witnessForcingDeriv2 s| ≤ M := by simpa [witnessForcingDeriv2, hs] using hM s hs
      exact hMs.trans (le_max_left _ _)
    · rw [witnessForcingDeriv2, ite_eq_right_iff.mpr fun h ↦ absurd h hs, abs_zero]
      exact le_max_right _ _
  have hcont : Continuous fun τ : ℝ ↦
      ∫ u in Ioo 0 R, u ^ (-(1 / 2 : ℝ)) * witnessForcingDeriv2 (τ - u) := by
    refine continuous_of_dominated (bound := fun u ↦ M2 * u ^ (-(1 / 2 : ℝ)))
      (fun τ ↦ (integrableOn_rpow_neg_half_Ioo R).aestronglyMeasurable.mul
        (continuous_witnessForcingDeriv2.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun τ ↦ ?_) ((integrableOn_rpow_neg_half_Ioo R).const_mul M2)
      (Eventually.of_forall fun _ ↦ continuous_const.mul
        (continuous_witnessForcingDeriv2.comp (continuous_id.sub continuous_const)))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), mul_comm M2]
    exact mul_le_mul_of_nonneg_left (hbd2 (τ - u)) (Real.rpow_pos_of_pos hu.1 _).le
  refine (((continuous_const (y := (Real.Gamma (1 / 2))⁻¹)).mul hcont).continuousAt).congr ?_
  exact Eventually.mono (Iio_mem_nhds htR) fun _ hτ ↦ by
    dsimp only [Pi.mul_apply]
    rw [halfCaputoForcingDeriv,
      integral_Ioo_conv_eq_fixed _ (fun _ hs ↦ witnessForcingDeriv2_eq_zero_of_nonpos hs) hτ.le]

private lemma hasDerivAt_caputoDeriv_witnessForcing (t : ℝ) :
    HasDerivAt (caputoDeriv (1 / 2) 0 witnessForcing) (halfCaputoForcingDeriv t) t := by
  have h := (hasDerivAt_rpow_half_conv zero_le_one
    (fun R ↦ (integrableOn_rpow_neg_half_Ioo R).aestronglyMeasurable)
    (fun τ hτ ↦ by rw [one_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _)])
    hasDerivAt_witnessForcingDeriv continuous_witnessForcingDeriv2
    (fun _ h ↦ witnessForcingDeriv_eq_zero_of_nonpos h)
    (fun _ h ↦ witnessForcingDeriv2_eq_zero_of_nonpos h) t).const_mul (Real.Gamma (1 / 2))⁻¹
  exact h.congr_of_eventuallyEq (Eventually.of_forall caputoDeriv_witnessForcing_eq_sub)

private lemma caputoDeriv_witnessForcing_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    caputoDeriv (1 / 2) 0 witnessForcing t = 0 := by
  rw [caputoDeriv_def]; exact riemannLiouvilleIntegral_of_le ht _

private lemma halfCaputoForcingDeriv_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    halfCaputoForcingDeriv t = 0 := by
  rw [halfCaputoForcingDeriv, Ioo_eq_empty_of_le ht, setIntegral_empty, mul_zero]


/-! ## 3. Cosine Fourier Expansion of $x^2 / 2$ on $[0, 1]$ -/

private def fourierCosCoeff (n : ℕ) : ℝ :=
  if n = 0 then 1 / 6 else 2 * (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 * Real.pi ^ 2)

private lemma fourierCosCoeff_zero : fourierCosCoeff 0 = 1 / 6 := rfl

private lemma fourierCosCoeff_of_pos {n : ℕ} (hn : 0 < n) :
    fourierCosCoeff n = 2 * (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 * Real.pi ^ 2) := by
  simp [fourierCosCoeff, hn.ne']

private lemma abs_fourierCosCoeff_of_pos {n : ℕ} (hn : 0 < n) :
    |fourierCosCoeff n| = 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) := by
  rw [fourierCosCoeff_of_pos hn, abs_div, abs_mul, abs_of_pos two_pos, abs_pow, abs_neg,
    abs_one, one_pow, mul_one,
    abs_of_pos (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hn)) (sq_pos_of_pos Real.pi_pos))]

private lemma summable_inv_pow_ite {p : ℕ} (hp : 1 < p) (K₀ K₁ : ℝ) :
    Summable fun n : ℕ ↦ if n = 0 then K₀ else K₁ / (n : ℝ) ^ p :=
  (summable_nat_add_iff 1).mp <|
    (((Real.summable_one_div_nat_pow.mpr (by exact_mod_cast hp)).mul_left K₁).comp_injective
      Nat.succ_injective).congr fun n ↦ by simp [Nat.succ_eq_add_one]; field_simp

private lemma quadCircleCoeff_eval (k : ℤ) :
    (1 / (2 : ℝ)) • ∫ x in (-1 : ℝ)..1,
        fourier (T := (2 : ℝ)) (-k) (x : AddCircle (2 : ℝ)) • ((x ^ 2 / 2 : ℝ) : ℂ) =
      if k = 0 then (1 / 6 : ℂ)
      else (-1 : ℂ) ^ k / ((k : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, neg_zero, fourier_zero, one_smul, Complex.real_smul]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_div, integral_pow]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    let c : ℂ := -((k : ℂ) * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by simp [c, hk, hpi, Complex.I_ne_zero]
    let E : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ))
    have hE_eq : ∀ x : ℝ, fourier (T := (2 : ℝ)) (-k) (x : AddCircle (2 : ℝ)) = E x := fun x ↦ by
      rw [fourier_coe_apply]; congr 1; push_cast; simp [c]; ring
    have hE_deriv : ∀ x : ℝ, HasDerivAt E (c * E x) x := fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) (c * 1) x :=
        ((Complex.ofRealCLM.hasDerivAt (x := x)).congr_deriv (by simp)).const_mul c
      simpa [E, mul_one, mul_comm] using hlin.cexp
    have hE1 : E 1 = (-1 : ℂ) ^ k := by
      rw [show E 1 = Complex.exp (((-k : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I)) from by
        dsimp [E]; congr 1; simp [c]; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hEm1 : E (-1) = (-1 : ℂ) ^ k := by
      rw [show E (-1) = Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) from by
        dsimp [E]; congr 1; simp [c]; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hc_pull : ∀ g : ℝ → ℂ,
        (∫ x in (-1 : ℝ)..1, g x * (c * E x)) = c * ∫ x in (-1 : ℝ)..1, g x * E x := fun g ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hE_int : IntervalIntegrable (fun x ↦ c * E x) volume (-1) 1 :=
      (continuous_const.mul (by fun_prop : Continuous E)).intervalIntegrable (-1) 1
    have hI0 : ∫ x in (-1 : ℝ)..1, E x = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hE_deriv x) hE_int
      rw [hE1, hEm1, sub_self, intervalIntegral.integral_const_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    have hI1 : ∫ x in (-1 : ℝ)..1, (x : ℂ) * E x = 2 * (-1 : ℂ) ^ k / c := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := fun x : ℝ ↦ (x : ℂ)) (v := E) (u' := fun _ ↦ (1 : ℂ)) (v' := fun x ↦ c * E x)
        (by fun_prop) (by fun_prop)
        (fun x _ ↦ (Complex.ofRealCLM.hasDerivAt (x := x)).congr_deriv (by simp))
        (fun x _ ↦ hE_deriv x) (by simp) hE_int
      simp_rw [hc_pull, one_mul] at h
      rw [hI0, sub_zero, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_one,
        hE1, hEm1, one_mul, neg_one_mul, sub_neg_eq_add, ← two_mul] at h
      exact (eq_div_iff hc).mpr (by rw [mul_comm, h])
    have hI2 : ∫ x in (-1 : ℝ)..1, ((x ^ 2 / 2 : ℝ) : ℂ) * E x =
        2 * (-1 : ℂ) ^ k / ((k : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : ℂ)) (v := E) (u' := fun x : ℝ ↦ (x : ℂ))
        (v' := fun x ↦ c * E x) (by fun_prop) (by fun_prop)
        (fun x _ ↦ ((((hasDerivAt_id x).pow 2).div_const 2).congr_deriv
          (by rw [id_eq]; ring)).ofReal_comp)
        (fun x _ ↦ hE_deriv x) (Continuous.intervalIntegrable (by fun_prop) (-1) 1) hE_int
      rw [hc_pull, show (((1 : ℝ) ^ 2 / 2 : ℝ) : ℂ) * E 1 -
        ((((-1 : ℝ) ^ 2 / 2 : ℝ) : ℂ) * E (-1)) = 0 by rw [hE1, hEm1]; norm_num,
        zero_sub, hI1] at h
      have hcsq : -(c ^ 2) = (k : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 := by
        dsimp [c]; simp only [neg_sq, mul_pow, Complex.I_sq]; ring
      have hdiv := (eq_div_iff hc).mpr (by rw [mul_comm, h])
      rw [hdiv, ← hcsq]; field_simp [hc]
    simp_rw [smul_eq_mul, hE_eq, mul_comm (E _) _]
    rw [Complex.real_smul, hI2]; push_cast; ring

private lemma hasSum_fourierCos_half_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ fourierCosCoeff n * Real.cos (n * Real.pi * x)) (x ^ 2 / 2) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let g : ℝ → ℂ := fun y ↦ ((y ^ 2 / 2 : ℝ) : ℂ)
  let F : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc 2 (-1) g, AddCircle.liftIoc_continuous (by norm_num [g]) (by fun_prop)⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff F k = if k = 0 then (1 / 6 : ℂ)
      else (-1 : ℂ) ^ k / ((k : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) := fun k ↦ by
    change fourierCoeff (AddCircle.liftIoc 2 (-1) g) k = _
    rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
    simpa [show (-1 : ℝ) + 2 = 1 by norm_num, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, g] using
      quadCircleCoeff_eval k
  have hsumm : Summable (fourierCoeff F) := by
    have hmaj : Summable fun n : ℕ ↦
        if n = 0 then (1 : ℝ) / 6 else 1 / ((n : ℝ) ^ 2 * Real.pi ^ 2) :=
      (summable_inv_pow_ite one_lt_two (1 / 6) (1 / Real.pi ^ 2)).congr fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn <;> [simp; (simp [hn]; ring)]
    have hbd : ∀ k : ℤ, ‖fourierCoeff F k‖ ≤
        if k.natAbs = 0 then (1 : ℝ) / 6 else 1 / ((k.natAbs : ℝ) ^ 2 * Real.pi ^ 2) := fun k ↦ by
      rw [hcoeff k]; rcases eq_or_ne k 0 with rfl | hk
      · norm_num
      · have hka : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Int.natAbs_ne_zero.mpr hk), norm_div, norm_zpow,
          norm_neg, norm_one, one_zpow, norm_mul, norm_pow, norm_pow, Complex.norm_intCast,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hka]
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨Summable.of_norm_bounded hmaj fun n ↦ by simpa using hbd (n : ℤ),
      Summable.of_norm_bounded hmaj fun n ↦ by simpa using hbd (-(n : ℤ))⟩
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm (x : AddCircle (2 : ℝ))
  have htsum := hpt.tsum_eq
  have hFx : F (x : AddCircle (2 : ℝ)) = ((x ^ 2 / 2 : ℝ) : ℂ) := by
    change AddCircle.liftIoc (2 : ℝ) (-1) g (x : AddCircle (2 : ℝ)) = g x
    rw [AddCircle.liftIoc_coe_apply]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hFx, tsum_int_eq_zero_add_tsum_pnat hpt.summable, add_assoc] at htsum
  have hpos : Summable fun n : ℕ+ ↦
      fourierCoeff F (n : ℤ) • fourier (T := (2 : ℝ)) (n : ℤ) (x : AddCircle (2 : ℝ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hpt.summable).1.comp_injective PNat.coe_injective
  have hneg : Summable fun n : ℕ+ ↦
      fourierCoeff F (-(n : ℤ)) • fourier (T := (2 : ℝ)) (-(n : ℤ)) (x : AddCircle (2 : ℝ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hpt.summable).2.comp_injective PNat.coe_injective
  rw [← hpos.tsum_add hneg] at htsum
  have hterm : ∀ n : ℕ, 0 < n →
      fourierCoeff F (n : ℤ) • fourier (T := (2 : ℝ)) (n : ℤ) (x : AddCircle (2 : ℝ)) +
        fourierCoeff F (-(n : ℤ)) • fourier (T := (2 : ℝ)) (-(n : ℤ)) (x : AddCircle (2 : ℝ)) =
      ((fourierCosCoeff n * Real.cos (n * Real.pi * x) : ℝ) : ℂ) := fun n hn ↦ by
    have hnz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
    rw [hcoeff (n : ℤ), hcoeff (-(n : ℤ)), ite_eq_right_iff.mpr fun h ↦ absurd h hnz,
      ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr hnz),
      show (-1 : ℂ) ^ (-(n : ℤ)) = (-1 : ℂ) ^ (n : ℕ) by
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one], zpow_natCast]
    simp only [smul_eq_mul, Int.cast_neg, Int.cast_natCast, neg_sq, fourier_coe_apply]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) / 2 =
        ((n * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * (Real.pi : ℂ) * Complex.I * -(n : ℂ) * (x : ℂ) / 2 =
        -((n * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← mul_add, ← Complex.two_cos, ← Complex.ofReal_cos, fourierCosCoeff_of_pos hn]
    push_cast; ring
  have h0_eq : fourierCoeff F 0 • fourier (T := (2 : ℝ)) 0 (x : AddCircle (2 : ℝ)) =
      ((fourierCosCoeff 0 * Real.cos ((0 : ℕ) * Real.pi * x) : ℝ) : ℂ) := by
    rw [hcoeff 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, fourier_zero, smul_eq_mul, mul_one,
      fourierCosCoeff_zero]; norm_num
  have hreal_summ : Summable fun n : ℕ ↦ fourierCosCoeff n * Real.cos (n * Real.pi * x) := by
    have hnorm : Summable fun n : ℕ ↦
        if n = 0 then (1 / 6 : ℝ) else 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) :=
      (summable_inv_pow_ite one_lt_two (1 / 6) (2 / Real.pi ^ 2)).congr fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn <;> [simp; (simp [hn]; ring)]
    refine Summable.of_norm_bounded hnorm fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Real.norm_eq_abs, fourierCosCoeff_zero]; norm_num
    · rw [Real.norm_eq_abs, abs_mul, abs_fourierCosCoeff_of_pos hn,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hc_summ : Summable fun n : ℕ ↦
      ((fourierCosCoeff n * Real.cos (n * Real.pi * x) : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable hreal_summ
  have hre : ∑' n : ℕ, ((fourierCosCoeff n * Real.cos (n * Real.pi * x) : ℝ) : ℂ) =
      ((x ^ 2 / 2 : ℝ) : ℂ) := by
    rw [hc_summ.tsum_eq_zero_add, ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
        ((fourierCosCoeff n * Real.cos (n * Real.pi * x) : ℝ) : ℂ)),
      ← h0_eq, ← tsum_congr fun n : ℕ+ ↦ hterm n n.pos]
    exact htsum
  have hsum_real : ∑' n : ℕ, fourierCosCoeff n * Real.cos (n * Real.pi * x) = x ^ 2 / 2 :=
    Complex.ofReal_injective (by rwa [Complex.ofReal_tsum])
  rw [← hsum_real]; exact hreal_summ.hasSum

/-! ## 4. Modal Duhamel Solutions for Constant Potentials ($\alpha = 1/2$) -/

private def modeEig (c : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * Real.pi ^ 2 + c

private def modeCoeffA (n : ℕ) : ℝ := if n = 0 then -(1 / 6 : ℝ) else -fourierCosCoeff n

private def modeCoeffB (c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 - c / 6 else -c * fourierCosCoeff n

private def modeForcing (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  modeCoeffA n * caputoDeriv (1 / 2) 0 witnessForcing t + modeCoeffB c n * witnessForcing t

private def modeForcingDeriv (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  modeCoeffA n * halfCaputoForcingDeriv t + modeCoeffB c n * witnessForcingDeriv t

private lemma modeForcing_eq_zero_of_nonpos (c : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    modeForcing c n t = 0 := by
  rw [modeForcing, caputoDeriv_witnessForcing_eq_zero_of_nonpos ht,
    witnessForcing_eq_zero_of_nonpos ht, mul_zero, mul_zero, add_zero]

private lemma modeForcingDeriv_eq_zero_of_nonpos (c : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    modeForcingDeriv c n t = 0 := by
  rw [modeForcingDeriv, halfCaputoForcingDeriv_eq_zero_of_nonpos ht,
    witnessForcingDeriv_eq_zero_of_nonpos ht, mul_zero, mul_zero, add_zero]

private lemma hasDerivAt_modeForcing (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (modeForcing c n) (modeForcingDeriv c n t) t :=
  ((hasDerivAt_caputoDeriv_witnessForcing t).const_mul (modeCoeffA n)).fun_add
    ((hasDerivAt_witnessForcing t).const_mul (modeCoeffB c n))

private lemma continuous_modeForcing (c : ℝ) (n : ℕ) : Continuous (modeForcing c n) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_modeForcing c n t).continuousAt

private lemma continuous_modeForcingDeriv (c : ℝ) (n : ℕ) : Continuous (modeForcingDeriv c n) :=
  (continuous_const.mul continuous_halfCaputoForcingDeriv).fun_add
    (continuous_const.mul continuous_witnessForcingDeriv)

private lemma halfCaputo_bounds_on (R : ℝ) :
    ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧
      (∀ t ≤ R, |caputoDeriv (1 / 2) 0 witnessForcing t| ≤ A₀ ∧ |witnessForcing t| ≤ A₀) ∧
      (∀ t ≤ R, |halfCaputoForcingDeriv t| ≤ A₁ ∧ |witnessForcingDeriv t| ≤ A₁) := by
  obtain ⟨M0a, _, h0a⟩ := compact_nonpos_bound
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_caputoDeriv_witnessForcing t).continuousAt)
    (fun _ h ↦ caputoDeriv_witnessForcing_eq_zero_of_nonpos h) R
  obtain ⟨M0b, _, h0b⟩ := compact_nonpos_bound continuous_witnessForcing
    (fun _ h ↦ witnessForcing_eq_zero_of_nonpos h) R
  obtain ⟨M1a, _, h1a⟩ := compact_nonpos_bound continuous_halfCaputoForcingDeriv
    (fun _ h ↦ halfCaputoForcingDeriv_eq_zero_of_nonpos h) R
  obtain ⟨M1b, _, h1b⟩ := compact_nonpos_bound continuous_witnessForcingDeriv
    (fun _ h ↦ witnessForcingDeriv_eq_zero_of_nonpos h) R
  exact ⟨max M0a M0b, max M1a M1b, by positivity, by positivity,
    fun t ht ↦ ⟨(h0a t ht).trans (le_max_left _ _), (h0b t ht).trans (le_max_right _ _)⟩,
    fun t ht ↦ ⟨(h1a t ht).trans (le_max_left _ _), (h1b t ht).trans (le_max_right _ _)⟩⟩

private def modeKernel (c : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  τ ^ (-(1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) (1 / 2) (-modeEig c n * τ ^ (1 / 2 : ℝ))

private def modeOneKernel (c : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  Real.mittagLefflerOne (1 / 2) (-modeEig c n * τ ^ (1 / 2 : ℝ))

private lemma modeOneKernel_zero (c : ℝ) (n : ℕ) : modeOneKernel c n 0 = 1 := by
  simp [modeOneKernel, Real.mittagLefflerOne_def, Real.mittagLeffler_zero]

private lemma continuousOn_modeOneKernel (c : ℝ) (n : ℕ) :
    ContinuousOn (modeOneKernel c n) (Ici 0) :=
  (Real.contDiff_mittagLefflerOne (by norm_num)).continuous.comp_continuousOn
    (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)))

private lemma hasDerivAt_modeOneKernel (c : ℝ) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (modeOneKernel c n) (-modeEig c n * modeKernel c n τ) τ := by
  refine (Real.hasDerivAt_mittagLefflerOne_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
    (-modeEig c n) hτ).congr_deriv ?_
  rw [modeKernel, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring

private lemma exists_abs_mittagLeffler_bounds :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      (∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLefflerOne (1 / 2) (-ξ)| ≤ C1) ∧
      (∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLeffler (1 / 2) (1 / 2) (-ξ)| ≤ C2) := by
  obtain ⟨C1, hC1, h1⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2) 1
  obtain ⟨C2, hC2, h2⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2) (1 / 2)
  refine ⟨C1, C2, hC1, hC2, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [Real.mittagLefflerOne_def]; exact (h1 ξ hξ).trans (div_le_self hC1.le (by linarith))
  · exact (h2 ξ hξ).trans (div_le_self hC2.le (by linarith))

private def modeSol (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo 0 t, modeKernel c n τ * modeForcing c n (t - τ)

private def modeSolDeriv (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo 0 t, modeKernel c n τ * modeForcingDeriv c n (t - τ)

private lemma modeSol_eq_zero_of_nonpos (c : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    modeSol c n t = 0 := by
  rw [modeSol, Ioo_eq_empty_of_le ht, setIntegral_empty]

private lemma abs_modeKernel_le {c : ℝ} (hc : 0 < c) (n : ℕ) {C2 : ℝ}
    (hML2 : ∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLeffler (1 / 2) (1 / 2) (-ξ)| ≤ C2)
    {τ : ℝ} (hτ : 0 < τ) : |modeKernel c n τ| ≤ C2 * τ ^ (-(1 / 2 : ℝ)) := by
  have hml := hML2 (modeEig c n * τ ^ (1 / 2 : ℝ))
    (mul_nonneg (by dsimp [modeEig]; positivity) (Real.rpow_nonneg hτ.le _))
  rw [← neg_mul] at hml
  rw [modeKernel, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _), mul_comm C2]
  exact mul_le_mul_of_nonneg_left hml (Real.rpow_pos_of_pos hτ _).le

private lemma measurable_modeKernel (c : ℝ) (n : ℕ) : Measurable (modeKernel c n) :=
  (measurable_id.pow_const _).mul
    ((Real.contDiff_mittagLeffler (by norm_num) (1 / 2)).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))).measurable

private lemma integrableOn_modeKernel {c : ℝ} (hc : 0 < c) (n : ℕ) (R : ℝ) :
    IntegrableOn (modeKernel c n) (Ioo 0 R) := by
  obtain ⟨_, C2, _, _, _, hML2⟩ := exists_abs_mittagLeffler_bounds
  refine ((integrableOn_rpow_neg_half_Ioo R).const_mul C2).mono'
    (measurable_modeKernel c n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [Real.norm_eq_abs]; exact abs_modeKernel_le hc n hML2 hτ.1

private lemma hasDerivAt_modeSol {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    HasDerivAt (modeSol c n) (modeSolDeriv c n t) t := by
  obtain ⟨_, C2, _, hC2, _, hML2⟩ := exists_abs_mittagLeffler_bounds
  exact hasDerivAt_rpow_half_conv hC2.le
    (fun R ↦ (integrableOn_modeKernel hc n R).aestronglyMeasurable)
    (fun _ hτ ↦ abs_modeKernel_le hc n hML2 hτ) (hasDerivAt_modeForcing c n)
    (continuous_modeForcingDeriv c n) (fun _ h ↦ modeForcing_eq_zero_of_nonpos c n h)
    (fun _ h ↦ modeForcingDeriv_eq_zero_of_nonpos c n h) t

private lemma modeEig_mul_modeSol_eq {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    modeEig c n * modeSol c n t =
      modeForcing c n t - ∫ τ in Ioo 0 t, modeOneKernel c n τ * modeForcingDeriv c n (t - τ) := by
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := t) (u := modeOneKernel c n) (v := fun τ ↦ modeForcing c n (t - τ))
    (u' := fun τ ↦ -modeEig c n * modeKernel c n τ) (v' := fun τ ↦ -modeForcingDeriv c n (t - τ))
    ((continuousOn_modeOneKernel c n).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
    ((continuous_modeForcing c n).comp (continuous_const.sub continuous_id)).continuousOn
    (fun τ hτ ↦ hasDerivAt_modeOneKernel c n (by rw [min_eq_left ht] at hτ; exact hτ.1))
    (fun τ _ ↦ by
      simpa [Function.comp_def] using (hasDerivAt_modeForcing c n (t - τ)).comp τ
        ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
      ((integrableOn_modeKernel hc n t).const_mul (-modeEig c n)))
    (((continuous_modeForcingDeriv c n).comp
      (continuous_const.sub continuous_id)).neg.intervalIntegrable 0 t)
  simp_rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    mul_neg, integral_neg] at h_ibp
  rw [sub_self, modeForcing_eq_zero_of_nonpos c n le_rfl, mul_zero, zero_sub,
    modeOneKernel_zero, sub_zero, one_mul,
    show (∫ τ in Ioo 0 t, (-modeEig c n * modeKernel c n τ) * modeForcing c n (t - τ)) =
        -modeEig c n * modeSol c n t by
      rw [show (fun τ ↦ (-modeEig c n * modeKernel c n τ) * modeForcing c n (t - τ)) =
          fun τ ↦ -modeEig c n * (modeKernel c n τ * modeForcing c n (t - τ)) from
            funext fun _ ↦ by ring,
        integral_const_mul]
      rfl] at h_ibp
  linarith

private lemma abs_mode_comb_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) {A f g : ℝ}
    (hf : |f| ≤ A) (hg : |g| ≤ A) :
    |modeCoeffA n * f + modeCoeffB c n * g| ≤
      2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((1 + c) * A) := by
  rw [modeCoeffA, modeCoeffB, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne',
    show -fourierCosCoeff n * f + (-c * fourierCosCoeff n) * g =
      -fourierCosCoeff n * (f + c * g) by ring,
    abs_mul, abs_neg, abs_fourierCosCoeff_of_pos hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |f + c * g| ≤ |f| + |c * g| := abs_add_le _ _
    _ ≤ A + c * A := add_le_add hf
        (by rw [abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left hg hc.le)
    _ = (1 + c) * A := by ring

private lemma modeSolDeriv_le_of_forcing_bound {c : ℝ} (hc : 0 < c) (n : ℕ) {C2 R M t : ℝ}
    (hC2 : 0 < C2) (hM : 0 ≤ M) (htR : t ≤ R)
    (hML2 : ∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLeffler (1 / 2) (1 / 2) (-ξ)| ≤ C2)
    (hbd : ∀ s ≤ R, |modeForcingDeriv c n s| ≤ M) :
    |modeSolDeriv c n t| ≤ 2 * C2 * M * (max R 0) ^ (1 / 2 : ℝ) := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [modeSolDeriv, Ioo_eq_empty_of_le ht0, setIntegral_empty, abs_zero]; positivity
  · have hki : IntegrableOn (fun τ ↦ ‖modeKernel c n τ * modeForcingDeriv c n (t - τ)‖)
        (Ioo 0 t) := by
      refine ((integrableOn_modeKernel hc n t).norm.const_mul M).mono'
        ((integrableOn_modeKernel hc n t).aestronglyMeasurable.mul
          ((continuous_modeForcingDeriv c n).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable).norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hbd (t - τ) (by linarith [hτ.1])) (abs_nonneg _)
    calc |modeSolDeriv c n t|
        ≤ ∫ τ in Ioo 0 t, ‖modeKernel c n τ * modeForcingDeriv c n (t - τ)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioo 0 t, (C2 * M) * τ ^ (-(1 / 2 : ℝ)) := by
          refine setIntegral_mono_on hki ((integrableOn_rpow_neg_half_Ioo t).const_mul (C2 * M))
            measurableSet_Ioo fun τ hτ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul,
            show C2 * M * τ ^ (-(1 / 2 : ℝ)) = (C2 * τ ^ (-(1 / 2 : ℝ))) * M by ring]
          exact mul_le_mul (abs_modeKernel_le hc n hML2 hτ.1) (hbd (t - τ) (by linarith [hτ.1]))
            (abs_nonneg _) (mul_nonneg hC2.le (Real.rpow_pos_of_pos hτ.1 _).le)
      _ = (C2 * M) * (2 * t ^ (1 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_rpow_neg_half_Ioo ht0.le]
      _ ≤ (C2 * M) * (2 * (max R 0) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ht0.le (htR.trans (le_max_left _ _)) (by norm_num))
            (by norm_num)) (mul_nonneg hC2.le hM)
      _ = 2 * C2 * M * (max R 0) ^ (1 / 2 : ℝ) := by ring

private lemma modeSol_bounds_on {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ B D₀ D : ℝ, 0 < B ∧ 0 < D₀ ∧ 0 < D ∧
      (∀ t ≤ R, |modeSolDeriv c 0 t| ≤ D₀) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ t ≤ R, |modeSol c n t| ≤ B / (n : ℝ) ^ 4) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ t ≤ R, |modeSolDeriv c n t| ≤ D / (n : ℝ) ^ 2) := by
  obtain ⟨A₀, A₁, hA₀, hA₁, hbd0, hbd1⟩ := halfCaputo_bounds_on R
  obtain ⟨C1, C2, hC1, hC2, hML1, hML2⟩ := exists_abs_mittagLeffler_bounds
  let K0 : ℝ := 2 / Real.pi ^ 2 * ((1 + c) * A₀ + C1 * max R 0 * ((1 + c) * A₁))
  let B : ℝ := K0 / Real.pi ^ 2
  let M₀ : ℝ := (1 / 6 + |1 - c / 6|) * A₁
  let D₀ : ℝ := 2 * C2 * M₀ * (max R 0) ^ (1 / 2 : ℝ) + 1
  let D : ℝ := 2 * C2 * (2 / Real.pi ^ 2 * ((1 + c) * A₁)) * (max R 0) ^ (1 / 2 : ℝ) + 1
  refine ⟨B, D₀, D, by dsimp [B, K0]; positivity, by dsimp [D₀, M₀]; positivity,
    by dsimp [D]; positivity, fun t htR ↦ ?_, fun n hn t htR ↦ ?_, fun n hn t htR ↦ ?_⟩
  · have h0 : ∀ s ≤ R, |modeForcingDeriv c 0 s| ≤ M₀ := fun s hs ↦ by
      rw [modeForcingDeriv, modeCoeffA, modeCoeffB]; simp only [↓reduceIte]
      calc |-(1 / 6 : ℝ) * halfCaputoForcingDeriv s + (1 - c / 6) * witnessForcingDeriv s|
          ≤ (1 / 6) * A₁ + |1 - c / 6| * A₁ := (abs_add_le _ _).trans <| add_le_add
            (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
                exact mul_le_mul_of_nonneg_left (hbd1 s hs).1 (by norm_num))
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd1 s hs).2 (abs_nonneg _))
        _ = M₀ := by dsimp [M₀]; ring
    exact (modeSolDeriv_le_of_forcing_bound hc 0 hC2 (by dsimp [M₀]; positivity) htR hML2 h0).trans
      (le_add_of_nonneg_right zero_le_one)
  · rcases le_or_gt t 0 with ht0 | ht0
    · rw [modeSol_eq_zero_of_nonpos c n ht0, abs_zero]; dsimp [B, K0]; positivity
    · have hf0 : |modeForcing c n t| ≤ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((1 + c) * A₀) :=
        abs_mode_comb_le hc hn (hbd0 t htR).1 (hbd0 t htR).2
      have heig_pos : 0 < modeEig c n := by dsimp [modeEig]; positivity
      have hmul : modeEig c n * |modeSol c n t| ≤ |modeForcing c n t| +
          ∫ τ in Ioo 0 t, ‖modeOneKernel c n τ * modeForcingDeriv c n (t - τ)‖ := by
        rw [← abs_of_pos heig_pos, ← abs_mul, modeEig_mul_modeSol_eq hc n ht0.le,
          ← Real.norm_eq_abs]
        refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_integral_le_integral_norm _))
        rw [Real.norm_eq_abs]
      have hint_bd : ∫ τ in Ioo 0 t, ‖modeOneKernel c n τ * modeForcingDeriv c n (t - τ)‖ ≤
          max R 0 * (C1 * (2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((1 + c) * A₁))) := by
        have hcon : ∫ τ in Ioo 0 t, ‖modeOneKernel c n τ * modeForcingDeriv c n (t - τ)‖ ≤
            ∫ _ in Ioo 0 t, C1 * (2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((1 + c) * A₁)) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun τ hτ ↦ ?_
          · exact ((((continuousOn_modeOneKernel c n).mono Icc_subset_Ici_self).mul
              ((continuous_modeForcingDeriv c n).comp
                (continuous_const.sub continuous_id)).continuousOn).congr_mono
              (fun _ _ ↦ rfl) Subset.rfl).norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          · rw [Real.norm_eq_abs, abs_mul]
            have hml := hML1 (modeEig c n * τ ^ (1 / 2 : ℝ))
              (mul_nonneg heig_pos.le (Real.rpow_nonneg hτ.1.le _))
            rw [← neg_mul] at hml
            exact mul_le_mul hml (abs_mode_comb_le hc hn (hbd1 _ (by linarith [hτ.1])).1
              (hbd1 _ (by linarith [hτ.1])).2) (abs_nonneg _) hC1.le
        rw [setIntegral_const, Real.volume_real_Ioo_of_le ht0.le, sub_zero, smul_eq_mul] at hcon
        exact hcon.trans (mul_le_mul_of_nonneg_right (htR.trans (le_max_left _ _)) (by positivity))
      have hnr : (n : ℝ) ^ 2 * Real.pi ^ 2 ≤ modeEig c n := by dsimp [modeEig]; linarith
      have hnpi : 0 < (n : ℝ) ^ 2 * Real.pi ^ 2 := by positivity
      have h2 : ((n : ℝ) ^ 2 * Real.pi ^ 2) * |modeSol c n t| ≤ K0 / (n : ℝ) ^ 2 :=
        calc ((n : ℝ) ^ 2 * Real.pi ^ 2) * |modeSol c n t|
            ≤ modeEig c n * |modeSol c n t| := mul_le_mul_of_nonneg_right hnr (abs_nonneg _)
          _ ≤ 2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((1 + c) * A₀) +
              max R 0 * (C1 * (2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((1 + c) * A₁))) :=
              hmul.trans (add_le_add hf0 hint_bd)
          _ = K0 / (n : ℝ) ^ 2 := by dsimp [K0]; ring
      calc |modeSol c n t| ≤ (K0 / (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 * Real.pi ^ 2) :=
            (le_div_iff₀ hnpi).mpr (by rw [mul_comm]; exact h2)
        _ = B / (n : ℝ) ^ 4 := by dsimp [B]; ring
  · have h1 := modeSolDeriv_le_of_forcing_bound hc n hC2 (by positivity) htR hML2
      (fun s hs ↦ abs_mode_comb_le hc hn (hbd1 s hs).1 (hbd1 s hs).2)
    rw [show 2 * C2 * (2 / ((n : ℝ) ^ 2 * Real.pi ^ 2) * ((1 + c) * A₁)) *
        (max R 0) ^ (1 / 2 : ℝ) =
      (2 * C2 * (2 / Real.pi ^ 2 * ((1 + c) * A₁)) * (max R 0) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ 2
      by ring] at h1
    dsimp [D]; rw [add_div]; exact h1.trans (le_add_of_nonneg_right (by positivity))

private lemma caputoDeriv_modeSol_add_eq {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv (1 / 2) 0 (modeSol c n) t + modeEig c n * modeSol c n t = modeForcing c n t := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let H : ℝ → ℝ → ℝ := fun s r ↦
    if r < s then (t - s) ^ (-(1 / 2 : ℝ)) * (modeKernel c n (s - r) * modeForcingDeriv c n r)
    else 0
  have hrow_s : ∀ s ∈ Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * modeSolDeriv c n s =
      ∫ r in Ioo 0 t, H s r := fun s hs ↦ by
    dsimp only [modeSolDeriv]
    rw [← setIntegral_Ioo_sub_mul hs.1.le (modeKernel c n) (modeForcingDeriv c n),
      ← integral_const_mul, ← setIntegral_Ioo_eq_of_le hs.2.le]
    · exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        dsimp [H]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h]
    · intro r hr hnot
      have hle : s ≤ r := by by_contra hlt; exact hnot ⟨hr.1, lt_of_not_ge hlt⟩
      dsimp [H]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle.not_gt
  obtain ⟨_, C2, _, hC2, _, hML2⟩ := exists_abs_mittagLeffler_bounds
  obtain ⟨M', hM'_pos, hbd⟩ := compact_nonpos_bound (continuous_modeForcingDeriv c n)
    (fun _ h ↦ modeForcingDeriv_eq_zero_of_nonpos c n h) t
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ.prod μ) :=
    Measurable.aestronglyMeasurable
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        (((measurable_const.sub measurable_fst).pow_const _).mul
          (((measurable_modeKernel c n).comp (measurable_fst.sub measurable_snd)).mul
            ((continuous_modeForcingDeriv c n).measurable.comp measurable_snd)))
        measurable_const)
  have hH_int_s : ∀ s ∈ Ioo 0 t, Integrable (H s) μ ∧
      ∫ r in Ioo 0 t, ‖H s r‖ ≤ (C2 * M' * (2 * t ^ (1 / 2 : ℝ))) * (t - s) ^ (-(1 / 2 : ℝ)) := by
    intro s hs
    have hmeas : AEStronglyMeasurable (H s) μ :=
      Measurable.aestronglyMeasurable (Measurable.ite (measurableSet_Iio (a := s))
        (measurable_const.mul (((measurable_modeKernel c n).comp
          (measurable_const.sub measurable_id)).mul
          (continuous_modeForcingDeriv c n).measurable)) measurable_const)
    let B : ℝ := C2 * M' * (t - s) ^ (-(1 / 2 : ℝ))
    let g : ℝ → ℝ := (Ioo 0 s).indicator fun r ↦ B * (s - r) ^ (-(1 / 2 : ℝ))
    have hg_int : Integrable g μ := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      dsimp [IntegrableOn, μ]
      rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]
      exact (integrableOn_rpow_neg_half_sub_Ioo hs.1.le).const_mul B
    have hpt_bd : ∀ᵐ r ∂μ, ‖H s r‖ ≤ g r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      by_cases hrs : r < s
      · rw [Real.norm_eq_abs]
        have hgr : g r = B * (s - r) ^ (-(1 / 2 : ℝ)) := by
          dsimp [g]; exact indicator_of_mem (show r ∈ Ioo 0 s from ⟨hr.1, hrs⟩) _
        rw [hgr]
        dsimp [H, B]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrs h, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)]
        calc (t - s) ^ (-(1 / 2 : ℝ)) * (|modeKernel c n (s - r)| * |modeForcingDeriv c n r|)
            ≤ (t - s) ^ (-(1 / 2 : ℝ)) * ((C2 * (s - r) ^ (-(1 / 2 : ℝ))) * M') :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (abs_modeKernel_le hc n hML2 (sub_pos.mpr hrs)) (hbd r hr.2.le)
                  (abs_nonneg _) (mul_nonneg hC2.le (Real.rpow_pos_of_pos (sub_pos.mpr hrs) _).le))
                (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
          _ = _ := by ring
      · have hgr0 : g r = 0 := by
          dsimp [g]; exact indicator_of_notMem (show r ∉ Ioo 0 s from fun h ↦ hrs h.2) _
        rw [Real.norm_eq_abs, hgr0]
        dsimp [H]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs, abs_zero]
    refine ⟨hg_int.mono' hmeas hpt_bd, ?_⟩
    calc ∫ r in Ioo 0 t, ‖H s r‖ ≤ ∫ r in Ioo 0 t, g r :=
          integral_mono_ae (hg_int.mono' hmeas hpt_bd).norm hg_int hpt_bd
      _ = ∫ r in Ioo 0 s, B * (s - r) ^ (-(1 / 2 : ℝ)) := by
          dsimp [g]
          rw [integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]
      _ = B * (2 * s ^ (1 / 2 : ℝ)) := by
          rw [integral_const_mul, setIntegral_Ioo_sub_left hs.1.le (fun u ↦ u ^ (-(1 / 2 : ℝ))),
            integral_rpow_neg_half_Ioo hs.1.le]
      _ ≤ (C2 * M' * (2 * t ^ (1 / 2 : ℝ))) * (t - s) ^ (-(1 / 2 : ℝ)) := by
          have hpos : 0 ≤ B := mul_nonneg (mul_nonneg hC2.le hM'_pos.le)
            (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
          calc B * (2 * s ^ (1 / 2 : ℝ)) ≤ B * (2 * t ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hs.1.le hs.2.le (by norm_num)) (by norm_num)) hpos
            _ = (C2 * M' * (2 * t ^ (1 / 2 : ℝ))) * (t - s) ^ (-(1 / 2 : ℝ)) := by dsimp [B]; ring
  have hH_prod_int : Integrable (Function.uncurry H) (μ.prod μ) := by
    rw [integrable_prod_iff hH_meas]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hH_int_s s hs).1, ?_⟩
    refine ((integrableOn_rpow_neg_half_sub_Ioo ht.le).const_mul
      (C2 * M' * (2 * t ^ (1 / 2 : ℝ)))).mono' hH_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hH_int_s s hs).2
  have hcol_r : ∀ r ∈ Ioo 0 t,
      (Real.Gamma (1 / 2))⁻¹ * ∫ s in Ioo 0 t, H s r =
        modeForcingDeriv c n r * modeOneKernel c n (t - r) := fun r hr ↦ by
    have hcongr : ∫ s in Ioo 0 t, H s r = modeForcingDeriv c n r *
        ∫ s in Ioo r t, (t - s) ^ (-(1 / 2 : ℝ)) * modeKernel c n (s - r) := by
      conv_rhs =>
        rw [← integral_const_mul,
          ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hr.1.le),
          ← integral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hrs : r < s
      · simp [H, hrs, hs.2]; ring
      · simp [H, hrs, show s ∉ Ioo r t from fun h ↦ hrs h.1]
    have hshift : ∫ s in Ioo r t, (t - s) ^ (-(1 / 2 : ℝ)) * modeKernel c n (s - r) =
        ∫ u in Ioo 0 (t - r), ((t - r) - u) ^ (-(1 / 2 : ℝ)) * modeKernel c n u := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sub_pos.mpr hr.2).le]
      simpa [zero_add, add_comm r, sub_add_cancel, add_sub_cancel_right, sub_sub] using
        (intervalIntegral.integral_comp_add_right
          (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * modeKernel c n (s - r))
          r (a := 0) (b := t - r)).symm
    have hrl : (Real.Gamma (1 / 2))⁻¹ *
        ∫ u in Ioo 0 (t - r), ((t - r) - u) ^ (-(1 / 2 : ℝ)) * modeKernel c n u =
        modeOneKernel c n (t - r) := by
      have hml := MeasureTheory.riemannLiouvilleIntegral_rpow_mul_mittagLeffler
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (-modeEig c n) (sub_pos.mpr hr.2)
      rw [riemannLiouvilleIntegral_def] at hml
      have heq : (∫ s in Ioo 0 (t - r), (((t - r) - s) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) •
            (s ^ (1 / 2 - 1 : ℝ) *
              Real.mittagLeffler (1 / 2) (1 / 2) (-modeEig c n * s ^ (1 / 2 : ℝ)))) =
          (Real.Gamma (1 / 2))⁻¹ *
            ∫ u in Ioo 0 (t - r), ((t - r) - u) ^ (-(1 / 2 : ℝ)) * modeKernel c n u := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [smul_eq_mul, modeKernel, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring
      rw [heq] at hml
      rw [hml, show (1 / 2 : ℝ) + 1 / 2 - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ← Real.mittagLefflerOne_def, modeOneKernel]
    rw [hcongr, hshift, mul_left_comm, hrl]
  have hcap_eq : caputoDeriv (1 / 2) 0 (modeSol c n) t =
      ∫ τ in Ioo 0 t, modeOneKernel c n τ * modeForcingDeriv c n (t - τ) :=
    calc caputoDeriv (1 / 2) 0 (modeSol c n) t
        = (Real.Gamma (1 / 2))⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * modeSolDeriv c n s :=
          caputoDeriv_half_eq (hasDerivAt_modeSol hc n) t
      _ = (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioo 0 t, ∫ s in Ioo 0 t, H s r := by
          rw [setIntegral_congr_fun measurableSet_Ioo hrow_s, integral_integral_swap hH_prod_int]
      _ = ∫ r in Ioo 0 t, (Real.Gamma (1 / 2))⁻¹ * ∫ s in Ioo 0 t, H s r :=
          (integral_const_mul _ _).symm
      _ = ∫ r in Ioo 0 t, modeForcingDeriv c n r * modeOneKernel c n (t - r) :=
          setIntegral_congr_fun measurableSet_Ioo hcol_r
      _ = ∫ τ in Ioo 0 t, modeOneKernel c n τ * modeForcingDeriv c n (t - τ) := by
          rw [setIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ mul_comm _ _),
            setIntegral_Ioo_sub_mul ht.le]
  rw [hcap_eq, modeEig_mul_modeSol_eq hc n ht.le]; ring

/-! ## 5. Explicit Classical Solutions for Constant Potentials ($\alpha = 1/2$) -/

private def directConstPotentialSol (c x t : ℝ) : ℝ :=
  (x ^ 2 / 2) * witnessForcing t + ∑' n : ℕ, modeSol c n t * Real.cos (n * Real.pi * x)

private def directConstPotentialSolX (c x t : ℝ) : ℝ :=
  x * witnessForcing t - ∑' n : ℕ, (n : ℝ) * Real.pi * modeSol c n t * Real.sin (n * Real.pi * x)

private def directConstPotentialSolXX (c x t : ℝ) : ℝ :=
  witnessForcing t -
    ∑' n : ℕ, (n : ℝ) ^ 2 * Real.pi ^ 2 * modeSol c n t * Real.cos (n * Real.pi * x)

private def directConstPotentialSolT (c x t : ℝ) : ℝ :=
  (x ^ 2 / 2) * witnessForcingDeriv t +
    ∑' n : ℕ, modeSolDeriv c n t * Real.cos (n * Real.pi * x)

private lemma summable_modeSol_mul_pow {c : ℝ} (hc : 0 < c) (t : ℝ) (k : ℕ) (hk : k ≤ 2) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * |modeSol c n t| := by
  obtain ⟨B, _, _, _, _, _, _, hbd, _⟩ := modeSol_bounds_on hc (max t 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_inv_pow_ite (p := 4 - k) (by omega) ((0 : ℝ) ^ k * |modeSol c 0 t|) B)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpow : (n : ℝ) ^ 4 = (n : ℝ) ^ k * (n : ℝ) ^ (4 - k) := by rw [← pow_add]; congr 1; omega
    calc (n : ℝ) ^ k * |modeSol c n t|
        ≤ (n : ℝ) ^ k * (B / (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (hbd n hn t (le_max_left t 0)) (by positivity)
      _ = B / (n : ℝ) ^ (4 - k) := by rw [hpow]; field_simp [hn0]

private lemma summable_modeSol_cos {c : ℝ} (hc : 0 < c) (t x : ℝ) :
    Summable fun n : ℕ ↦ modeSol c n t * Real.cos (n * Real.pi * x) :=
  (summable_modeSol_mul_pow hc t 0 (by norm_num)).of_norm_bounded fun n ↦ by
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma hasDerivAt_directConstPotentialSol_x {c : ℝ} (hc : 0 < c) (t x : ℝ) :
    HasDerivAt (fun y ↦ directConstPotentialSol c y t) (directConstPotentialSolX c x t) x := by
  obtain ⟨B, _, _, _, _, _, _, hbd, _⟩ := modeSol_bounds_on hc (max t 0)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Real.pi * B / (n : ℝ) ^ 3
  have hu : Summable u := summable_inv_pow_ite (p := 3) (by norm_num) 0 (Real.pi * B)
  have hsum_t : HasDerivAt (fun y ↦ ∑' n : ℕ, modeSol c n t * Real.cos (n * Real.pi * y))
      (∑' n : ℕ, -((n : ℝ) * Real.pi * modeSol c n t * Real.sin (n * Real.pi * x))) x := by
    refine hasDerivAt_tsum (g' := fun (n : ℕ) (y : ℝ) ↦
        -((n : ℝ) * Real.pi * modeSol c n t * Real.sin (n * Real.pi * y)))
      (y₀ := (0 : ℝ)) hu
      (fun n y ↦ (((Real.hasDerivAt_cos ((n : ℝ) * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul ((n : ℝ) * Real.pi))).const_mul (modeSol c n t)).congr_deriv
        (by ring))
      (fun n y ↦ ?_) (summable_modeSol_cos hc t 0) x
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]
    · rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos Real.pi_pos]
      dsimp [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans ?_
      rw [mul_one, show Real.pi * B / (n : ℝ) ^ 3 = (n : ℝ) * Real.pi * (B / (n : ℝ) ^ 4)
        from (by field_simp [hn0])]
      exact mul_le_mul_of_nonneg_left (hbd n hn t (le_max_left t 0)) (by positivity)
  have hbase : HasDerivAt (fun y : ℝ ↦ (y ^ 2 / 2) * witnessForcing t) (x * witnessForcing t) x :=
    ((((hasDerivAt_id x).pow 2).div_const 2).mul_const (witnessForcing t)).congr_deriv
      (by dsimp only [id_eq]; ring)
  simpa only [directConstPotentialSol, directConstPotentialSolX, tsum_neg, sub_eq_add_neg] using
    hbase.fun_add hsum_t

private lemma hasDerivAt_directConstPotentialSolX_x {c : ℝ} (hc : 0 < c) (t x : ℝ) :
    HasDerivAt (fun y ↦ directConstPotentialSolX c y t) (directConstPotentialSolXX c x t) x := by
  obtain ⟨B, _, _, _, _, _, _, hbd, _⟩ := modeSol_bounds_on hc (max t 0)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Real.pi ^ 2 * B / (n : ℝ) ^ 2
  have hu : Summable u := summable_inv_pow_ite (p := 2) (by norm_num) 0 (Real.pi ^ 2 * B)
  have hsum_t : HasDerivAt
      (fun y ↦ ∑' n : ℕ, (n : ℝ) * Real.pi * modeSol c n t * Real.sin (n * Real.pi * y))
      (∑' n : ℕ, (n : ℝ) ^ 2 * Real.pi ^ 2 * modeSol c n t * Real.cos (n * Real.pi * x)) x := by
    refine hasDerivAt_tsum (g' := fun (n : ℕ) (y : ℝ) ↦
        (n : ℝ) ^ 2 * Real.pi ^ 2 * modeSol c n t * Real.cos (n * Real.pi * y))
      (y₀ := (0 : ℝ)) hu
      (fun n y ↦ (((Real.hasDerivAt_sin ((n : ℝ) * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul ((n : ℝ) * Real.pi))).const_mul
        ((n : ℝ) * Real.pi * modeSol c n t)).congr_deriv (by ring))
      (fun n y ↦ ?_) ?_ x
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [u]
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (n : ℝ)), abs_of_pos (sq_pos_of_pos Real.pi_pos)]
        dsimp [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        refine (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans ?_
        rw [mul_one, show Real.pi ^ 2 * B / (n : ℝ) ^ 2 =
          (n : ℝ) ^ 2 * Real.pi ^ 2 * (B / (n : ℝ) ^ 4) from (by field_simp [hn0])]
        exact mul_le_mul_of_nonneg_left (hbd n hn t (le_max_left t 0)) (by positivity)
    · refine ((summable_modeSol_mul_pow hc t 1 (by norm_num)).mul_left Real.pi).of_norm_bounded
        fun n ↦ ?_
      rw [Real.norm_eq_abs, pow_one, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos Real.pi_pos]
      calc (n : ℝ) * Real.pi * |modeSol c n t| * |Real.sin (n * Real.pi * 0)|
          ≤ (n : ℝ) * Real.pi * |modeSol c n t| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = Real.pi * ((n : ℝ) * |modeSol c n t|) := by ring
  exact (((hasDerivAt_id x).mul_const (witnessForcing t)).congr_deriv (one_mul _)).fun_sub hsum_t

private lemma hasDerivAt_directConstPotentialSol_t {c : ℝ} (hc : 0 < c) (x t : ℝ) :
    HasDerivAt (fun s ↦ directConstPotentialSol c x s) (directConstPotentialSolT c x t) t := by
  let R : ℝ := max t 0 + 1
  have htR : t < R := lt_add_of_le_of_pos (le_max_left t 0) one_pos
  obtain ⟨_, D₀, D, _, _, _, hbd0, _, hbd1⟩ := modeSol_bounds_on hc R
  let u : ℕ → ℝ := fun n ↦ if n = 0 then D₀ else D / (n : ℝ) ^ 2
  have hu : Summable u := summable_inv_pow_ite (p := 2) (by norm_num) D₀ D
  have hsum_s : HasDerivAt (fun s ↦ ∑' n : ℕ, modeSol c n s * Real.cos (n * Real.pi * x))
      (∑' n : ℕ, modeSolDeriv c n t * Real.cos (n * Real.pi * x)) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g' := fun (n : ℕ) (τ : ℝ) ↦
        modeSolDeriv c n τ * Real.cos (n * Real.pi * x))
      hu isOpen_Iio isPreconnected_Iio
      (fun n τ _ ↦ (hasDerivAt_modeSol hc n τ).mul_const _) (fun n τ (hτ : τ < R) ↦ ?_)
      htR (summable_modeSol_cos hc t x) htR
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |modeSolDeriv c n τ| * |Real.cos (n * Real.pi * x)| ≤ |modeSolDeriv c n τ| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h1.trans (hbd0 τ hτ.le)
    · exact h1.trans (by dsimp [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
                         exact hbd1 n hn τ hτ.le)
  exact ((hasDerivAt_witnessForcing t).const_mul (x ^ 2 / 2)).fun_add hsum_s

private lemma caputoDeriv_directConstPotentialSol_eq {c : ℝ} (hc : 0 < c) (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - 1 / 2) 0 (deriv fun s ↦ directConstPotentialSol c x s) t ∧
      caputoDeriv (1 / 2) 0 (fun s ↦ directConstPotentialSol c x s) t =
        (x ^ 2 / 2) * caputoDeriv (1 / 2) 0 witnessForcing t +
          ∑' n : ℕ, caputoDeriv (1 / 2) 0 (modeSol c n) t * Real.cos (n * Real.pi * x) := by
  obtain ⟨_, D₀, D, _, _, _, hbd0, _, hbd1⟩ := modeSol_bounds_on hc t
  let u : ℕ → ℝ := fun n ↦ if n = 0 then D₀ else D / (n : ℝ) ^ 2
  have hu : Summable u := summable_inv_pow_ite (p := 2) (by norm_num) D₀ D
  have ht_int : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
    integrableOn_rpow_neg_half_sub_Ioo ht.le
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (t - s) ^ (-(1 / 2 : ℝ)) * (modeSolDeriv c n s * Real.cos (n * Real.pi * x))
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    ((measurable_const.sub measurable_id).pow_const _).mul
      (((show modeSolDeriv c n = deriv (modeSol c n) from
        funext fun s ↦ (hasDerivAt_modeSol hc n s).deriv.symm) ▸
        measurable_deriv _).mul measurable_const)
  have hF_bd_pt : ∀ n : ℕ, ∀ s ∈ Ioo 0 t, ‖F n s‖ ≤ u n * (t - s) ^ (-(1 / 2 : ℝ)) := by
    intro n s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), mul_comm (u n)]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_cos_le_one _)).trans ?_) (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hbd0 s hs.2.le
    · dsimp [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']; exact hbd1 n hn s hs.2.le
  have hF_bd : ∀ n, ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      ‖F n s‖ ≤ u n * (t - s) ^ (-(1 / 2 : ℝ)) := fun n ↦
    (ae_restrict_mem measurableSet_Ioo).mono (hF_bd_pt n)
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioo 0 t)) := fun n ↦
    (ht_int.const_mul (u n)).mono' (hF_meas n).aestronglyMeasurable (hF_bd n)
  have hF_sum : Summable fun n ↦ ∫ s in Ioo 0 t, ‖F n s‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hu.mul_right (2 * t ^ (1 / 2 : ℝ)))
    calc ∫ s in Ioo 0 t, ‖F n s‖ ≤ ∫ s in Ioo 0 t, u n * (t - s) ^ (-(1 / 2 : ℝ)) :=
          integral_mono_ae (hF_int n).norm (ht_int.const_mul (u n)) (hF_bd n)
      _ = u n * (2 * t ^ (1 / 2 : ℝ)) := by
          rw [integral_const_mul, setIntegral_Ioo_sub_left ht.le (fun u ↦ u ^ (-(1 / 2 : ℝ))),
            integral_rpow_neg_half_Ioo ht.le]
  have hterm1 : Integrable (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) *
      ((x ^ 2 / 2) * witnessForcingDeriv s)) (volume.restrict (Ioo 0 t)) := by
    obtain ⟨M1, _, hM1⟩ := compact_nonpos_bound continuous_witnessForcingDeriv
      (fun _ h ↦ witnessForcingDeriv_eq_zero_of_nonpos h) t
    refine (ht_int.const_mul ((x ^ 2 / 2) * M1)).mono'
      (((measurable_const.sub measurable_id).pow_const _).mul
        (measurable_const.mul continuous_witnessForcingDeriv.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2),
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), mul_comm ((x ^ 2 / 2) * M1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM1 s hs.2.le) (by positivity))
      (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
  have hterm2 : Integrable (fun s ↦ ∑' n : ℕ, F n s) (volume.restrict (Ioo 0 t)) := by
    refine (ht_int.const_mul (∑' n : ℕ, u n)).mono'
      (Measurable.tsum hF_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hns : Summable fun n : ℕ ↦ ‖F n s‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hF_bd_pt n s hs)
        (hu.mul_right ((t - s) ^ (-(1 / 2 : ℝ))))
    exact (norm_tsum_le_tsum_norm hns).trans <|
      (Summable.tsum_le_tsum (fun n ↦ hF_bd_pt n s hs) hns (hu.mul_right _)).trans_eq
        tsum_mul_right
  refine ⟨?_, ?_⟩
  · rw [riemannLiouvilleIntegrable_iff]
    have hder : deriv (fun s ↦ directConstPotentialSol c x s) = directConstPotentialSolT c x :=
      funext fun s ↦ (hasDerivAt_directConstPotentialSol_t hc x s).deriv
    have heq : (fun s ↦ ((t - s) ^ ((1 : ℝ) - 1 / 2 - 1) / Real.Gamma (1 - 1 / 2)) •
          deriv (fun r ↦ directConstPotentialSol c x r) s) =
        fun s ↦ (Real.Gamma (1 / 2))⁻¹ * ((t - s) ^ (-(1 / 2 : ℝ)) *
          ((x ^ 2 / 2) * witnessForcingDeriv s) + ∑' n : ℕ, F n s) := by
      ext s
      rw [hder, directConstPotentialSolT, smul_eq_mul,
        show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      simp only [F, mul_add, tsum_mul_left]
      ring
    rw [heq]
    exact (hterm1.add hterm2).const_mul (Real.Gamma (1 / 2))⁻¹
  · rw [caputoDeriv_half_eq (hasDerivAt_directConstPotentialSol_t hc x)]
    have heq_int : ∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * directConstPotentialSolT c x s =
        (∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * ((x ^ 2 / 2) * witnessForcingDeriv s)) +
          ∑' n : ℕ, ∫ s in Ioo 0 t, F n s := by
      have hcon : ∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * directConstPotentialSolT c x s =
          ∫ s in Ioo 0 t, ((t - s) ^ (-(1 / 2 : ℝ)) * ((x ^ 2 / 2) * witnessForcingDeriv s) +
            ∑' n : ℕ, F n s) :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          simp only [directConstPotentialSolT, F, mul_add, tsum_mul_left]
      rw [hcon, integral_add hterm1 hterm2, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    rw [heq_int, mul_add]
    congr 1
    · rw [caputoDeriv_half_eq hasDerivAt_witnessForcing,
        show (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * ((x ^ 2 / 2) * witnessForcingDeriv s)) =
          fun s ↦ (x ^ 2 / 2) * ((t - s) ^ (-(1 / 2 : ℝ)) * witnessForcingDeriv s) from
            funext fun _ ↦ by ring,
        integral_const_mul]; ring
    · rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [caputoDeriv_half_eq (hasDerivAt_modeSol hc n),
        show ∫ s in Ioo 0 t, F n s = (∫ s in Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) *
          modeSolDeriv c n s) * Real.cos (n * Real.pi * x) by
            rw [← integral_mul_const]
            exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp [F]; ring]
      ring

private lemma isDirectProblemSol_directConstPotentialSol {c : ℝ} (hc : 0 < c) :
    IsDirectProblemSol (1 / 2) (fun _ ↦ c) witnessForcing
      (directConstPotentialSol c) (directConstPotentialSolX c) (directConstPotentialSolXX c) := by
  refine ⟨fun t _ x _ ↦
      (hasDerivAt_directConstPotentialSol_x hc t x).continuousAt.continuousWithinAt,
    fun t _ x _ ↦ (hasDerivAt_directConstPotentialSol_x hc t x).hasDerivWithinAt,
    fun t _ x _ ↦ hasDerivAt_directConstPotentialSolX_x hc t x,
    fun x _ ↦ ⟨?_, fun s _ ↦
      (hasDerivAt_directConstPotentialSol_t hc x s).continuousAt.continuousWithinAt⟩,
    fun x hx t ht ↦ ?_, fun t _ ↦ ⟨?_, ?_⟩⟩
  · simp [directConstPotentialSol, witnessForcing_eq_zero_of_nonpos le_rfl,
      modeSol_eq_zero_of_nonpos c _ le_rfl]
  · refine ⟨(hasDerivAt_directConstPotentialSol_t hc x t).differentiableAt, ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
    obtain ⟨hrl, hcap⟩ := caputoDeriv_directConstPotentialSol_eq hc x ht
    refine ⟨hrl, ?_⟩
    rw [hcap]
    have hfour := hasSum_fourierCos_half_sq ⟨hx.1.le, hx.2.le⟩
    let W : ℝ := caputoDeriv (1 / 2) 0 witnessForcing t + c * witnessForcing t
    have hs1 : Summable fun n : ℕ ↦ (fourierCosCoeff n * Real.cos (n * Real.pi * x)) * W :=
      hfour.summable.mul_right W
    have hs_mf : Summable fun n : ℕ ↦ modeForcing c n t * Real.cos (n * Real.pi * x) := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_nat_add_iff 1).mpr hs1).neg.congr fun n ↦ by
        simp [modeForcing, modeCoeffA, modeCoeffB, W]; ring
    have hsum_w : (x ^ 2 / 2) * W - witnessForcing t =
        -(∑' n : ℕ, modeForcing c n t * Real.cos (n * Real.pi * x)) := by
      rw [← hfour.tsum_eq, ← tsum_mul_right, hs1.tsum_eq_zero_add, hs_mf.tsum_eq_zero_add,
        show ∑' n : ℕ, modeForcing c (n + 1) t * Real.cos ((n + 1 : ℕ) * Real.pi * x) =
          -(∑' n : ℕ, (fourierCosCoeff (n + 1) * Real.cos ((n + 1 : ℕ) * Real.pi * x)) * W) by
          rw [← tsum_neg]
          exact tsum_congr fun n ↦ by simp [modeForcing, modeCoeffA, modeCoeffB, W]; ring,
        fourierCosCoeff_zero]
      simp [modeForcing, modeCoeffA, modeCoeffB, W]; ring
    have hs_v0 := summable_modeSol_cos hc t x
    have hs_v2 : Summable fun n : ℕ ↦
        (n : ℝ) ^ 2 * Real.pi ^ 2 * modeSol c n t * Real.cos (n * Real.pi * x) :=
      ((summable_modeSol_mul_pow hc t 2 (by norm_num)).mul_left (Real.pi ^ 2)).of_norm_bounded
        fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ)),
            abs_of_pos (sq_pos_of_pos Real.pi_pos)]
          simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left
            (Real.abs_cos_le_one _)
            (by positivity : 0 ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 * |modeSol c n t|)
    have hsum_eig : Summable fun n : ℕ ↦
        modeEig c n * modeSol c n t * Real.cos (n * Real.pi * x) :=
      (hs_v2.add (hs_v0.mul_left c)).congr fun n ↦ by dsimp [modeEig]; ring
    have hs_cap : Summable fun n : ℕ ↦
        caputoDeriv (1 / 2) 0 (modeSol c n) t * Real.cos (n * Real.pi * x) :=
      (hs_mf.sub hsum_eig).congr fun n ↦ by rw [← caputoDeriv_modeSol_add_eq hc n ht]; ring
    have hsum_modes :
        (∑' n : ℕ, caputoDeriv (1 / 2) 0 (modeSol c n) t * Real.cos (n * Real.pi * x)) +
          (∑' n : ℕ, (n : ℝ) ^ 2 * Real.pi ^ 2 * modeSol c n t * Real.cos (n * Real.pi * x)) +
          c * (∑' n : ℕ, modeSol c n t * Real.cos (n * Real.pi * x)) =
        ∑' n : ℕ, modeForcing c n t * Real.cos (n * Real.pi * x) := by
      rw [← tsum_mul_left, ← hs_cap.tsum_add hs_v2,
        ← (hs_cap.add hs_v2).tsum_add (hs_v0.mul_left c)]
      exact tsum_congr fun n ↦ by rw [← caputoDeriv_modeSol_add_eq hc n ht]; dsimp [modeEig]; ring
    calc (x ^ 2 / 2) * caputoDeriv (1 / 2) 0 witnessForcing t +
          (∑' n : ℕ, caputoDeriv (1 / 2) 0 (modeSol c n) t * Real.cos (n * Real.pi * x)) -
          directConstPotentialSolXX c x t + c * directConstPotentialSol c x t
        = ((x ^ 2 / 2) * W - witnessForcing t) +
            ((∑' n : ℕ, caputoDeriv (1 / 2) 0 (modeSol c n) t * Real.cos (n * Real.pi * x)) +
              (∑' n : ℕ, (n : ℝ) ^ 2 * Real.pi ^ 2 * modeSol c n t * Real.cos (n * Real.pi * x)) +
              c * (∑' n : ℕ, modeSol c n t * Real.cos (n * Real.pi * x))) := by
          rw [directConstPotentialSolXX, directConstPotentialSol]; dsimp [W]; ring
      _ = 0 := by rw [hsum_w, hsum_modes, neg_add_cancel]
  · simp [directConstPotentialSolX]
  · simp [directConstPotentialSolX, Real.sin_nat_mul_pi]

private lemma satisfiesOverposedData_zero_directConstPotentialSol (c : ℝ) :
    SatisfiesOverposedData 1 0 (directConstPotentialSolX c) := fun t ht ↦ by
  rw [directConstPotentialSolX, witnessForcing_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht.not_ge]
  simp [Real.sin_nat_mul_pi]

/-! ## 6. Case-2 Refutation of Uniqueness and Non-Vacuity Witnesses -/

private lemma one_ne_two_ae_Ioc :
    ¬ (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ioc 0 1)] (fun _ : ℝ ↦ (2 : ℝ)) := by
  intro hae
  have hev : (volume.restrict (Ioc (0 : ℝ) 1)) {x : ℝ | (1 : ℝ) ≠ 2} = 0 := ae_iff.mp hae
  have huniv : {x : ℝ | (1 : ℝ) ≠ 2} = (univ : Set ℝ) := by ext x; simp
  rw [huniv, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc] at hev
  norm_num at hev

/-- General non-uniqueness under zero Neumann forcing $a \equiv 0$, $b \equiv 0$, for all
orders $\alpha \in (0, 1]$ and final times $T > 0$ (including $\alpha = 1$). -/
theorem nonuniqueness_of_zero_forcing {α T : ℝ} :
    0 < α → α ≤ 1 → 0 < T →
    ∃ (q₁ q₂ : ℝ → ℝ) (u₁ u₁_x u₁_xx u₂ u₂_x u₂_xx : ℝ → ℝ → ℝ),
      Measurable q₁ ∧ MemLp q₁ ⊤ (volume.restrict (Ioc 0 1)) ∧
      Measurable q₂ ∧ MemLp q₂ ⊤ (volume.restrict (Ioc 0 1)) ∧
      IsDirectProblemSol α q₁ 0 u₁ u₁_x u₁_xx ∧ SatisfiesOverposedData T 0 u₁_x ∧
      IsDirectProblemSol α q₂ 0 u₂ u₂_x u₂_xx ∧ SatisfiesOverposedData T 0 u₂_x ∧
      ¬ q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ := by
  rintro - - -
  have hz : ∀ q : ℝ → ℝ, IsDirectProblemSol α q 0 0 0 0 := fun q ↦ by
    refine ⟨fun _ _ ↦ continuousOn_const, fun _ _ x _ ↦ hasDerivWithinAt_const x _ 0,
      fun _ _ x _ ↦ hasDerivAt_const x 0, fun _ _ ↦ ⟨rfl, continuousOn_const⟩,
      fun x _ t _ ↦ ⟨differentiableAt_const (0 : ℝ), ?_⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    split_ifs
    · have hd : deriv (fun s : ℝ ↦ (0 : ℝ → ℝ → ℝ) x s) = 0 := by ext s; simp
      exact ⟨hd ▸ riemannLiouvilleIntegrable_zero (1 - α) 0 t,
        by simp [caputoDeriv_def, riemannLiouvilleIntegral_def]⟩
    · simpa using hasDerivAt_const t (0 : ℝ)
  exact ⟨fun _ ↦ 1, fun _ ↦ 2, 0, 0, 0, 0, 0, 0, measurable_const, memLp_top_const 1,
    measurable_const, memLp_top_const 2, hz _, fun _ _ ↦ rfl, hz _, fun _ _ ↦ rfl,
    one_ne_two_ae_Ioc⟩

private lemma witnessForcing_integrableOn_Ioc :
    IntegrableOn witnessForcing (Ioc (0 : ℝ) 1) :=
  continuous_witnessForcing.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma caputoBounded_witnessForcing : CaputoBounded (1 / 2) 1 witnessForcing := by
  refine ⟨continuous_witnessForcing.continuousOn,
    fun t _ ↦ (hasDerivAt_witnessForcing t).differentiableAt, ?_⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [riemannLiouvilleIntegrable_iff]
    obtain ⟨M1, _, hM1⟩ := compact_nonpos_bound continuous_witnessForcingDeriv
      (fun _ h ↦ witnessForcingDeriv_eq_zero_of_nonpos h) 1
    have hder : deriv witnessForcing = witnessForcingDeriv :=
      funext fun s ↦ (hasDerivAt_witnessForcing s).deriv
    have hG : 0 < Real.Gamma (1 - 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ ((t - s) ^ ((1 : ℝ) - 1 / 2 - 1) / Real.Gamma (1 - 1 / 2)) •
          deriv witnessForcing s) (volume.restrict (Ioo 0 t)) :=
      ((((measurable_const.sub measurable_id).pow_const _).div_const _).smul
        (hder ▸ continuous_witnessForcingDeriv.measurable)).aestronglyMeasurable
    refine ((integrableOn_rpow_neg_half_sub_Ioo ht.1.le).const_mul
      (M1 / Real.Gamma (1 - 1 / 2))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hder, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG]
    calc (t - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2) * |witnessForcingDeriv s|
        ≤ (t - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2) * M1 :=
          mul_le_mul_of_nonneg_left (hM1 s (hs.2.le.trans ht.2))
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
      _ = M1 / Real.Gamma (1 - 1 / 2) * (t - s) ^ (-(1 / 2 : ℝ)) := by ring
  · obtain ⟨A₀, _, _, _, hbd0, _⟩ := halfCaputo_bounds_on 1
    have hmeas : AEStronglyMeasurable (caputoDeriv (1 / 2) 0 witnessForcing)
        (volume.restrict (Ioc 0 1)) :=
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_caputoDeriv_witnessForcing t).continuousAt).aestronglyMeasurable
    refine memLp_top_of_bound hmeas A₀ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]; exact (hbd0 t ht.2).1

/-- Joint non-vacuity witness showing all standing hypotheses of `thm:uniquness` are
simultaneously satisfied on genuine canonical carriers with nontrivial forcing $a \not\equiv 0$.
-/
theorem thm_uniquness_nonvacuity :
    ∃ (α T : ℝ) (q a b : ℝ → ℝ) (u u_x u_xx : ℝ → ℝ → ℝ),
      0 < α ∧ α ≤ 1 ∧ 0 < T ∧
      Measurable q ∧ MemLp q ⊤ (volume.restrict (Ioc 0 1)) ∧
      ContDiff ℝ 2 a ∧ IntegrableOn a (Ioc 0 T) ∧ Function.support a ⊆ Icc 0 T ∧
      CaputoBounded α T a ∧ (∃ t₀ ∈ Ioo 0 T, a t₀ ≠ 0) ∧
      IsDirectProblemSol α q a u u_x u_xx ∧ SatisfiesOverposedData T b u_x :=
  ⟨1 / 2, 1, fun _ ↦ 1, witnessForcing, 0,
    directConstPotentialSol 1, directConstPotentialSolX 1, directConstPotentialSolXX 1,
    by norm_num, by norm_num, by norm_num, measurable_const, memLp_top_const 1,
    contDiff_witnessForcing, witnessForcing_integrableOn_Ioc, support_witnessForcing_subset,
    caputoBounded_witnessForcing, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, witnessForcing_pos_half.ne'⟩,
    isDirectProblemSol_directConstPotentialSol one_pos,
    satisfiesOverposedData_zero_directConstPotentialSol 1⟩

/-- Constructive Case-2 counterexample refuting `thm:uniquness` with smooth nontrivial forcing
$a(t) = t^3(1 - t)^3 \mathbf{1}_{[0, 1]}(t)$, $\alpha = 1/2$, $T = 1$, $b \equiv 0$, and distinct
constant potentials $q_1 \equiv 1$, $q_2 \equiv 2$. -/
theorem thm_uniquness_refuted :
    ∃ (α T : ℝ) (q₁ q₂ a b : ℝ → ℝ) (u₁ u₁_x u₁_xx u₂ u₂_x u₂_xx : ℝ → ℝ → ℝ),
      0 < α ∧ α ≤ 1 ∧ 0 < T ∧
      Measurable q₁ ∧ MemLp q₁ ⊤ (volume.restrict (Ioc 0 1)) ∧
      Measurable q₂ ∧ MemLp q₂ ⊤ (volume.restrict (Ioc 0 1)) ∧
      ContDiff ℝ 2 a ∧ IntegrableOn a (Ioc 0 T) ∧ Function.support a ⊆ Icc 0 T ∧
      CaputoBounded α T a ∧ (∃ t₀ ∈ Ioo 0 T, a t₀ ≠ 0) ∧
      IsDirectProblemSol α q₁ a u₁ u₁_x u₁_xx ∧ SatisfiesOverposedData T b u₁_x ∧
      IsDirectProblemSol α q₂ a u₂ u₂_x u₂_xx ∧ SatisfiesOverposedData T b u₂_x ∧
      ¬ q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂ :=
  ⟨1 / 2, 1, fun _ ↦ 1, fun _ ↦ 2, witnessForcing, 0,
    directConstPotentialSol 1, directConstPotentialSolX 1, directConstPotentialSolXX 1,
    directConstPotentialSol 2, directConstPotentialSolX 2, directConstPotentialSolXX 2,
    by norm_num, by norm_num, by norm_num,
    measurable_const, memLp_top_const 1, measurable_const, memLp_top_const 2,
    contDiff_witnessForcing, witnessForcing_integrableOn_Ioc, support_witnessForcing_subset,
    caputoBounded_witnessForcing, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, witnessForcing_pos_half.ne'⟩,
    isDirectProblemSol_directConstPotentialSol one_pos,
    satisfiesOverposedData_zero_directConstPotentialSol 1,
    isDirectProblemSol_directConstPotentialSol two_pos,
    satisfiesOverposedData_zero_directConstPotentialSol 2,
    one_ne_two_ae_Ioc⟩

/-- Formal refutation of `thm:uniquness` under all standing and local hypotheses (`pot_paper.tex`,
lines 358–363). -/
theorem not_thm_uniquness :
    ¬ (∀ (α T : ℝ), 0 < α → α ≤ 1 → 0 < T →
        ∀ (q₁ q₂ a b : ℝ → ℝ) (u₁ u₁_x u₁_xx u₂ u₂_x u₂_xx : ℝ → ℝ → ℝ),
          Measurable q₁ → MemLp q₁ ⊤ (volume.restrict (Ioc 0 1)) →
          Measurable q₂ → MemLp q₂ ⊤ (volume.restrict (Ioc 0 1)) →
          IntegrableOn a (Ioc 0 T) → Function.support a ⊆ Icc 0 T →
          CaputoBounded α T a → (∃ t₀ ∈ Ioo 0 T, a t₀ ≠ 0) →
          IsDirectProblemSol α q₁ a u₁ u₁_x u₁_xx → SatisfiesOverposedData T b u₁_x →
          IsDirectProblemSol α q₂ a u₂ u₂_x u₂_xx → SatisfiesOverposedData T b u₂_x →
          q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂) := by
  intro h
  obtain ⟨α, T, q₁, q₂, a, b, u₁, u₁_x, u₁_xx, u₂, u₂_x, u₂_xx,
    hα0, hα1, hT, hm1, hL1, hm2, hL2, _, hIa, hsupp, hCb, hnz, hs1, ho1, hs2, ho2, hne⟩ :=
    thm_uniquness_refuted
  exact hne (h α T hα0 hα1 hT q₁ q₂ a b u₁ u₁_x u₁_xx u₂ u₂_x u₂_xx
    hm1 hL1 hm2 hL2 hIa hsupp hCb hnz hs1 ho1 hs2 ho2)

/-- Formal refutation of `thm:uniquness` even when $a \in C^2(\mathbb{R})$ and $b \equiv 0$. -/
theorem not_thm_uniquness_smooth :
    ¬ (∀ (α T : ℝ), 0 < α → α ≤ 1 → 0 < T →
        ∀ (q₁ q₂ a b : ℝ → ℝ) (u₁ u₁_x u₁_xx u₂ u₂_x u₂_xx : ℝ → ℝ → ℝ),
          Measurable q₁ → MemLp q₁ ⊤ (volume.restrict (Ioc 0 1)) →
          Measurable q₂ → MemLp q₂ ⊤ (volume.restrict (Ioc 0 1)) →
          ContDiff ℝ 2 a → IntegrableOn a (Ioc 0 T) → Function.support a ⊆ Icc 0 T →
          CaputoBounded α T a → (∃ t₀ ∈ Ioo 0 T, a t₀ ≠ 0) →
          IsDirectProblemSol α q₁ a u₁ u₁_x u₁_xx → SatisfiesOverposedData T b u₁_x →
          IsDirectProblemSol α q₂ a u₂ u₂_x u₂_xx → SatisfiesOverposedData T b u₂_x →
          q₁ =ᵐ[volume.restrict (Ioc 0 1)] q₂) := by
  intro h
  obtain ⟨α, T, q₁, q₂, a, b, u₁, u₁_x, u₁_xx, u₂, u₂_x, u₂_xx,
    hα0, hα1, hT, hm1, hL1, hm2, hL2, hC2, hIa, hsupp, hCb, hnz, hs1, ho1, hs2, ho2, hne⟩ :=
    thm_uniquness_refuted
  exact hne (h α T hα0 hα1 hT q₁ q₂ a b u₁ u₁_x u₁_xx u₂ u₂_x u₂_xx
    hm1 hL1 hm2 hL2 hC2 hIa hsupp hCb hnz hs1 ho1 hs2 ho2)

end Papers.arxiv_1811_05971
