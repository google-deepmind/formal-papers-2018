module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_03055.FisherNumericStepConsts

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear ODE and Duhamel Identities for Cumulative SHAPE Moments

Derives the continuity, exact linear first-order differential equations, Duhamel integral
propagators, and 1D Fisher integrand derivative on `(sukosdLeftEndpoint, ∞)` for `sukosdM0`,
`sukosdD`, `sukosdN`, and `sukosdFisherIntegrand1D`, supporting
`Papers.arxiv_1801_03055.FisherNumericStep` and Section 5.2 (Eq. (7)) of Greenwood and Heitsch
(`arXiv:1801.03055v2`).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_1801_03055

section CumulativeMomentODEs

private lemma sukosdLambda_posO : 0 < sukosdLambda := by norm_num [sukosdLambda_def]
private lemma sukosdXi_posO : 0 < sukosdXi := by norm_num [sukosdXi_def]
private lemma sukosdSigma_posO : 0 < sukosdSigma := by norm_num [sukosdSigma_def]

private lemma pairedShapePDF_nonnegO (v : ℝ) : 0 ≤ pairedShapePDF v :=
  gevShapePDF_nonneg sukosdSigma_posO v

private lemma integrableOn_poly_exp_pairedShapePDF (t c0 c1 : ℝ) :
    IntegrableOn (fun v ↦ (c0 + c1 * v) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
  let B : ℝ := |c0| + |c1| * (|t| + |sukosdLeftEndpoint|)
  refine ((integrable_pairedShapePDF'.const_mul B).integrableOn).mono' ?_ ?_
  · rw [pairedShapePDF_def]
    exact (((by fun_prop : Measurable fun v : ℝ ↦ c0 + c1 * v).mul
      (Real.measurable_exp.comp (by fun_prop))).mul
      (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
    have hfp := pairedShapePDF_nonnegO v
    have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := by
      rw [abs_le]
      constructor <;> linarith [hv.1, hv.2, neg_abs_le t, le_abs_self t,
        neg_abs_le sukosdLeftEndpoint, le_abs_self sukosdLeftEndpoint]
    have hlin : |c0 + c1 * v| ≤ B := by
      dsimp only [B]
      calc |c0 + c1 * v| ≤ |c0| + |c1 * v| := abs_add_le _ _
        _ = |c0| + |c1| * |v| := by rw [abs_mul]
        _ ≤ |c0| + |c1| * (|t| + |sukosdLeftEndpoint|) := by gcongr
    have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg sukosdLambda_posO.le (sub_nonneg.mpr hv.2)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hfp]
    calc |c0 + c1 * v| * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v
        ≤ B * 1 * pairedShapePDF v := by gcongr
      _ = B * pairedShapePDF v := by ring

private lemma integrableOn_exp_pos_pairedShapePDF (t : ℝ) :
    IntegrableOn (fun v ↦ Real.exp (sukosdLambda * v) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
  have h := (integrableOn_exp_mul_pairedShapePDF' t).const_mul (Real.exp (sukosdLambda * t))
  refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun v _ ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma integrableOn_poly_exp_pos_pairedShapePDF (t c0 c1 : ℝ) :
    IntegrableOn (fun v ↦ (c0 + c1 * v) * Real.exp (sukosdLambda * v) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
  have h := (integrableOn_poly_exp_pairedShapePDF t c0 c1).const_mul (Real.exp (sukosdLambda * t))
  refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun v _ ↦ ?_)
  calc Real.exp (sukosdLambda * t) *
        ((c0 + c1 * v) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      = (c0 + c1 * v) * (Real.exp (sukosdLambda * t) * Real.exp (-(sukosdLambda * (t - v)))) *
          pairedShapePDF v := by ring
    _ = (c0 + c1 * v) * Real.exp (sukosdLambda * v) * pairedShapePDF v := by
          rw [← Real.exp_add]
          congr 3
          ring

private lemma hasDerivAt_Ioc_leftEndpoint_of_cont {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi sukosdLeftEndpoint))
    (hf_int : ∀ r : ℝ, IntegrableOn f (Set.Ioc sukosdLeftEndpoint r))
    {t : ℝ} (ht : sukosdLeftEndpoint < t) :
    HasDerivAt (fun r : ℝ ↦ ∫ v in Set.Ioc sukosdLeftEndpoint r, f v) (f t) t := by
  set a : ℝ := (sukosdLeftEndpoint + t) / 2
  have ha_gt : sukosdLeftEndpoint < a := by dsimp [a]; linarith
  have ha_lt : a < t := by dsimp [a]; linarith
  have hi_at : IntervalIntegrable f volume a t :=
    (hf_cont.mono fun (_ : ℝ) (hv : _ ∈ Set.Icc a t) ↦
      lt_of_lt_of_le ha_gt hv.1).intervalIntegrable_of_Icc ha_lt.le
  have hsm : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    hf_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hcont_t : ContinuousAt f t := hf_cont.continuousAt (isOpen_Ioi.mem_nhds ht)
  have hderiv_right := intervalIntegral.integral_hasDerivAt_right hi_at hsm hcont_t
  refine (hderiv_right.const_add (∫ v in Set.Ioc sukosdLeftEndpoint a, f v)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ha_lt, lt_add_one t⟩) fun r hr ↦ ?_)
  have har : a ≤ r := hr.1.le
  have hunion : Set.Ioc sukosdLeftEndpoint r = Set.Ioc sukosdLeftEndpoint a ∪ Set.Ioc a r :=
    (Set.Ioc_union_Ioc_eq_Ioc ha_gt.le har).symm
  have hdisj : Disjoint (Set.Ioc sukosdLeftEndpoint a) (Set.Ioc a r) := by
    rw [Set.disjoint_iff]
    intro v hv
    linarith [hv.1.2, hv.2.1]
  dsimp only
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    ((hf_int r).mono_set (Set.Ioc_subset_Ioc_right har))
    ((hf_int r).mono_set (Set.Ioc_subset_Ioc_left ha_gt.le)),
    intervalIntegral.integral_of_le har]

/-- Continuity of `pairedShapePDF` on `(sukosdLeftEndpoint, ∞)`. -/
theorem continuousOn_pairedShapePDF_Ioi :
    ContinuousOn pairedShapePDF (Set.Ioi sukosdLeftEndpoint) := by
  rw [pairedShapePDF_def, sukosdLeftEndpoint_def]
  exact continuousOn_gevShapePDF_Ioi sukosdXi_posO sukosdSigma_posO

/-- Continuity of `gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu` on
`(sukosdLeftEndpoint, ∞)`. -/
theorem continuousOn_pairedShapePDFDeriv_Ioi :
    ContinuousOn (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu) (Set.Ioi sukosdLeftEndpoint) :=
  fun _ hv ↦ (hasDerivAt_pairedShapePDFDeriv hv).continuousAt.continuousWithinAt

/-- Linear first-order ODE `M_0'(t) = f_p(t) - λ M_0(t)` for `t > sukosdLeftEndpoint`. -/
theorem hasDerivAt_sukosdM0 {t : ℝ} (ht : sukosdLeftEndpoint < t) :
    HasDerivAt sukosdM0 (pairedShapePDF t - sukosdLambda * sukosdM0 t) t := by
  let g0 : ℝ → ℝ := fun v ↦ Real.exp (sukosdLambda * v) * pairedShapePDF v
  have hg0_cont : ContinuousOn g0 (Set.Ioi sukosdLeftEndpoint) :=
    (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul continuousOn_pairedShapePDF_Ioi
  have hE0_d : HasDerivAt (fun r : ℝ ↦ ∫ v in Set.Ioc sukosdLeftEndpoint r, g0 v) (g0 t) t :=
    hasDerivAt_Ioc_leftEndpoint_of_cont hg0_cont integrableOn_exp_pos_pairedShapePDF ht
  have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(sukosdLambda * r)))
      (-(sukosdLambda * Real.exp (-(sukosdLambda * t)))) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(sukosdLambda * r)) (-sukosdLambda) t := by
      simpa using ((hasDerivAt_id t).const_mul sukosdLambda).fun_neg
    exact (h1.exp).congr_deriv (by ring)
  have hm0_eq : ∀ r : ℝ,
      Real.exp (-(sukosdLambda * r)) * (∫ v in Set.Ioc sukosdLeftEndpoint r, g0 v) =
        sukosdM0 r := by
    intro r
    rw [sukosdM0_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ?_
    dsimp only [g0]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ((hexp_d.mul hE0_d).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (hm0_eq r).symm)).congr_deriv ?_
  have hcancel : Real.exp (-(sukosdLambda * t)) * Real.exp (sukosdLambda * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    -(sukosdLambda * Real.exp (-(sukosdLambda * t))) *
        (∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v) +
        Real.exp (-(sukosdLambda * t)) * g0 t
        = -(sukosdLambda * (Real.exp (-(sukosdLambda * t)) *
            ∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v)) +
            (Real.exp (-(sukosdLambda * t)) * Real.exp (sukosdLambda * t)) *
              pairedShapePDF t := by dsimp [g0]; ring
    _ = pairedShapePDF t - sukosdLambda * sukosdM0 t := by
          rw [hm0_eq t, hcancel, one_mul]; ring

/-- Duhamel propagation identity for `sukosdM0` from `a` to `b` (`sukosdLeftEndpoint ≤ a ≤ b`). -/
theorem sukosdM0_duhamel {a b : ℝ} (ha : sukosdLeftEndpoint ≤ a) (hab : a ≤ b) :
    sukosdM0 b = Real.exp (-(sukosdLambda * (b - a))) * sukosdM0 a +
      ∫ s in (0 : ℝ)..(b - a),
        Real.exp (-(sukosdLambda * (b - a - s))) * pairedShapePDF (a + s) := by
  have hunion : Set.Ioc sukosdLeftEndpoint b = Set.Ioc sukosdLeftEndpoint a ∪ Set.Ioc a b :=
    (Set.Ioc_union_Ioc_eq_Ioc ha hab).symm
  have hdisj : Disjoint (Set.Ioc sukosdLeftEndpoint a) (Set.Ioc a b) := by
    rw [Set.disjoint_iff]
    intro v hv
    linarith [hv.1.2, hv.2.1]
  have hint_b := integrableOn_exp_mul_pairedShapePDF' b
  rw [sukosdM0_def, hunion, setIntegral_union hdisj measurableSet_Ioc
    (hint_b.mono_set (Set.Ioc_subset_Ioc_right hab))
    (hint_b.mono_set (Set.Ioc_subset_Ioc_left ha))]
  have hleft : (∫ v in Set.Ioc sukosdLeftEndpoint a,
      Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v) =
      Real.exp (-(sukosdLambda * (b - a))) * sukosdM0 a := by
    rw [sukosdM0_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hright : (∫ v in Set.Ioc a b, Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v) =
      ∫ s in (0 : ℝ)..(b - a),
        Real.exp (-(sukosdLambda * (b - a - s))) * pairedShapePDF (a + s) := by
    rw [← intervalIntegral.integral_of_le hab]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun v ↦ Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v) a
      (a := 0) (b := b - a)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 2
    ring
  rw [hleft, hright]

/-- Exact step propagator for `sukosdD` from `a` to `b` (`sukosdLeftEndpoint ≤ a ≤ b`). -/
theorem sukosdD_step_eq {a b : ℝ} (ha : sukosdLeftEndpoint ≤ a) (hab : a ≤ b) :
    sukosdD b = Real.exp (-(sukosdLambda * (b - a))) *
        (sukosdD a + (2 * sukosdLambda * (b - a)) * sukosdM0 a) +
      ∫ s in (0 : ℝ)..(b - a),
        (2 * sukosdLambda * b - 2 - 4 * sukosdLambda * a - 4 * sukosdLambda * s) *
          Real.exp (-(sukosdLambda * (b - a - s))) * pairedShapePDF (a + s) := by
  have hunion : Set.Ioc sukosdLeftEndpoint b = Set.Ioc sukosdLeftEndpoint a ∪ Set.Ioc a b :=
    (Set.Ioc_union_Ioc_eq_Ioc ha hab).symm
  have hdisj : Disjoint (Set.Ioc sukosdLeftEndpoint a) (Set.Ioc a b) := by
    rw [Set.disjoint_iff]
    intro v hv
    linarith [hv.1.2, hv.2.1]
  have hint_b : IntegrableOn (fun v ↦
      (4 * sukosdLambda * (b - v) - 2 - 2 * sukosdLambda * b) *
        Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint b) := by
    have h_eq : (fun v ↦ (4 * sukosdLambda * (b - v) - 2 - 2 * sukosdLambda * b) *
        Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v) =
        fun v ↦ (2 * sukosdLambda * b - 2 + (-4 * sukosdLambda) * v) *
          Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v := by
      ext v; ring
    rw [h_eq]
    exact integrableOn_poly_exp_pairedShapePDF b (2 * sukosdLambda * b - 2) (-4 * sukosdLambda)
  rw [sukosdD_def, hunion, setIntegral_union hdisj measurableSet_Ioc
    (hint_b.mono_set (Set.Ioc_subset_Ioc_right hab))
    (hint_b.mono_set (Set.Ioc_subset_Ioc_left ha))]
  have hleft : (∫ v in Set.Ioc sukosdLeftEndpoint a,
      (4 * sukosdLambda * (b - v) - 2 - 2 * sukosdLambda * b) *
        Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v) =
      Real.exp (-(sukosdLambda * (b - a))) *
        (sukosdD a + (2 * sukosdLambda * (b - a)) * sukosdM0 a) := by
    have hD_a : IntegrableOn (fun v ↦
        (4 * sukosdLambda * (a - v) - 2 - 2 * sukosdLambda * a) *
          Real.exp (-(sukosdLambda * (a - v))) * pairedShapePDF v)
        (Set.Ioc sukosdLeftEndpoint a) := by
      have h_eq : (fun v ↦ (4 * sukosdLambda * (a - v) - 2 - 2 * sukosdLambda * a) *
          Real.exp (-(sukosdLambda * (a - v))) * pairedShapePDF v) =
          fun v ↦ (2 * sukosdLambda * a - 2 + (-4 * sukosdLambda) * v) *
            Real.exp (-(sukosdLambda * (a - v))) * pairedShapePDF v := by
        ext v; ring
      rw [h_eq]
      exact integrableOn_poly_exp_pairedShapePDF a (2 * sukosdLambda * a - 2) (-4 * sukosdLambda)
    have hM_a := (integrableOn_exp_mul_pairedShapePDF' a).const_mul (2 * sukosdLambda * (b - a))
    rw [sukosdD_def, sukosdM0_def, ← integral_const_mul, ← integral_add hD_a hM_a,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    have hexp : Real.exp (-(sukosdLambda * (b - v))) =
        Real.exp (-(sukosdLambda * (b - a))) * Real.exp (-(sukosdLambda * (a - v))) := by
      rw [← Real.exp_add]; congr 2; ring
    rw [hexp]
    ring
  have hright : (∫ v in Set.Ioc a b,
      (4 * sukosdLambda * (b - v) - 2 - 2 * sukosdLambda * b) *
        Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v) =
      ∫ s in (0 : ℝ)..(b - a),
        (2 * sukosdLambda * b - 2 - 4 * sukosdLambda * a - 4 * sukosdLambda * s) *
          Real.exp (-(sukosdLambda * (b - a - s))) * pairedShapePDF (a + s) := by
    rw [← intervalIntegral.integral_of_le hab]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun v ↦ (4 * sukosdLambda * (b - v) - 2 - 2 * sukosdLambda * b) *
        Real.exp (-(sukosdLambda * (b - v))) * pairedShapePDF v) a (a := 0) (b := b - a)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h1 : 4 * sukosdLambda * (b - (a + s)) - 2 - 2 * sukosdLambda * b =
        2 * sukosdLambda * b - 2 - 4 * sukosdLambda * a - 4 * sukosdLambda * s := by ring
    have h2 : b - (a + s) = b - a - s := by ring
    rw [h1, h2]
  rw [hleft, hright]

/-- Linear first-order ODE `N'(t) = 2 t f_p'(t) + 2λ M_0(t) - λ N(t)` for
`t > sukosdLeftEndpoint`. -/
theorem hasDerivAt_sukosdN {t : ℝ} (ht : sukosdLeftEndpoint < t) :
    HasDerivAt sukosdN
      (2 * t * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu t +
        2 * sukosdLambda * sukosdM0 t - sukosdLambda * sukosdN t) t := by
  let g0 : ℝ → ℝ := fun v ↦ Real.exp (sukosdLambda * v) * pairedShapePDF v
  let g1 : ℝ → ℝ := fun v ↦ (2 + 4 * sukosdLambda * v) * Real.exp (sukosdLambda * v) *
    pairedShapePDF v
  have hg0_cont : ContinuousOn g0 (Set.Ioi sukosdLeftEndpoint) :=
    (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul continuousOn_pairedShapePDF_Ioi
  have hg1_cont : ContinuousOn g1 (Set.Ioi sukosdLeftEndpoint) :=
    ((by fun_prop : Continuous fun v : ℝ ↦ (2 + 4 * sukosdLambda * v) *
      Real.exp (sukosdLambda * v)).continuousOn).mul continuousOn_pairedShapePDF_Ioi
  have hE0_d : HasDerivAt (fun r : ℝ ↦ ∫ v in Set.Ioc sukosdLeftEndpoint r, g0 v) (g0 t) t :=
    hasDerivAt_Ioc_leftEndpoint_of_cont hg0_cont integrableOn_exp_pos_pairedShapePDF ht
  have hE1_d : HasDerivAt (fun r : ℝ ↦ ∫ v in Set.Ioc sukosdLeftEndpoint r, g1 v) (g1 t) t :=
    hasDerivAt_Ioc_leftEndpoint_of_cont hg1_cont
      (fun r ↦ integrableOn_poly_exp_pos_pairedShapePDF r 2 (4 * sukosdLambda)) ht
  have hD_eq : ∀ r : ℝ, Real.exp (-(sukosdLambda * r)) *
      (2 * sukosdLambda * r * (∫ v in Set.Ioc sukosdLeftEndpoint r, g0 v) -
        ∫ v in Set.Ioc sukosdLeftEndpoint r, g1 v) = sukosdD r := by
    intro r
    have hi0 := (integrableOn_exp_pos_pairedShapePDF r).const_mul (2 * sukosdLambda * r)
    have hi1 := integrableOn_poly_exp_pos_pairedShapePDF r 2 (4 * sukosdLambda)
    rw [sukosdD_def, ← integral_const_mul]
    dsimp only [g0, g1]
    rw [← integral_sub hi0 hi1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    have hexp : Real.exp (-(sukosdLambda * (r - v))) =
        Real.exp (-(sukosdLambda * r)) * Real.exp (sukosdLambda * v) := by
      rw [← Real.exp_add]; congr 2; ring
    rw [hexp]
    ring
  have hm0_eq : Real.exp (-(sukosdLambda * t)) * ∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v =
      sukosdM0 t := by
    rw [sukosdM0_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    dsimp only [g0]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hD_deriv : HasDerivAt sukosdD
      (-sukosdLambda * sukosdD t + 2 * sukosdLambda * sukosdM0 t -
        2 * pairedShapePDF t - 2 * sukosdLambda * t * pairedShapePDF t) t := by
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(sukosdLambda * r)))
        (-(sukosdLambda * Real.exp (-(sukosdLambda * t)))) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -(sukosdLambda * r)) (-sukosdLambda) t := by
        simpa using ((hasDerivAt_id t).const_mul sukosdLambda).fun_neg
      exact (h1.exp).congr_deriv (by ring)
    have hlin_d : HasDerivAt (fun r : ℝ ↦ 2 * sukosdLambda * r) (2 * sukosdLambda) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * sukosdLambda)
    have hinner_d := (hlin_d.mul hE0_d).sub hE1_d
    refine ((hexp_d.mul hinner_d).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (hD_eq r).symm)).congr_deriv ?_
    have hcancel : Real.exp (-(sukosdLambda * t)) * Real.exp (sukosdLambda * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hinner_eval : Real.exp (-(sukosdLambda * t)) *
        ((2 * sukosdLambda * (∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v) +
            2 * sukosdLambda * t * g0 t) - g1 t) =
        2 * sukosdLambda * sukosdM0 t - 2 * pairedShapePDF t -
          2 * sukosdLambda * t * pairedShapePDF t := by
      calc Real.exp (-(sukosdLambda * t)) *
            ((2 * sukosdLambda * (∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v) +
                2 * sukosdLambda * t * g0 t) - g1 t)
          = 2 * sukosdLambda * (Real.exp (-(sukosdLambda * t)) *
                ∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v) +
              (Real.exp (-(sukosdLambda * t)) * Real.exp (sukosdLambda * t)) *
                (2 * sukosdLambda * t * pairedShapePDF t -
                  (2 + 4 * sukosdLambda * t) * pairedShapePDF t) := by
              dsimp only [g0, g1]; ring
        _ = 2 * sukosdLambda * sukosdM0 t - 2 * pairedShapePDF t -
              2 * sukosdLambda * t * pairedShapePDF t := by
              rw [hm0_eq, hcancel, one_mul]; ring
    calc -(sukosdLambda * Real.exp (-(sukosdLambda * t))) *
          (2 * sukosdLambda * t * (∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v) -
            ∫ v in Set.Ioc sukosdLeftEndpoint t, g1 v) +
          Real.exp (-(sukosdLambda * t)) *
            ((2 * sukosdLambda * (∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v) +
                2 * sukosdLambda * t * g0 t) - g1 t)
        = -sukosdLambda * (Real.exp (-(sukosdLambda * t)) *
            (2 * sukosdLambda * t * (∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v) -
              ∫ v in Set.Ioc sukosdLeftEndpoint t, g1 v)) +
            Real.exp (-(sukosdLambda * t)) *
              ((2 * sukosdLambda * (∫ v in Set.Ioc sukosdLeftEndpoint t, g0 v) +
                  2 * sukosdLambda * t * g0 t) - g1 t) := by ring
      _ = -sukosdLambda * sukosdD t + 2 * sukosdLambda * sukosdM0 t -
            2 * pairedShapePDF t - 2 * sukosdLambda * t * pairedShapePDF t := by
            rw [hD_eq t, hinner_eval]; ring
  have hfp_d : HasDerivAt pairedShapePDF (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu t) t := by
    rw [pairedShapePDF_def]
    exact hasDerivAt_gevShapePDF_of_gt_leftEndpoint sukosdXi_posO sukosdSigma_posO
      (by rwa [← sukosdLeftEndpoint_def])
  have h2t_d : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  refine (((h2t_d.mul hfp_d).add hD_deriv).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (sukosdN_def r).symm)).congr_deriv ?_
  rw [sukosdN_def]
  ring

/-- Duhamel propagation identity for `sukosdN` from `a` to `b` (`sukosdLeftEndpoint < a ≤ b`). -/
theorem sukosdN_duhamel {a b : ℝ} (ha : sukosdLeftEndpoint < a) (hab : a ≤ b) :
    sukosdN b = Real.exp (-(sukosdLambda * (b - a))) * sukosdN a +
      ∫ s in (0 : ℝ)..(b - a),
        Real.exp (-(sukosdLambda * (b - a - s))) *
          (2 * (a + s) * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu (a + s) +
            2 * sukosdLambda * sukosdM0 (a + s)) := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (sukosdLambda * (a + s)) * sukosdN (a + s)
  let F' : ℝ → ℝ := fun s ↦ Real.exp (sukosdLambda * (a + s)) *
    (2 * (a + s) * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu (a + s) +
      2 * sukosdLambda * sukosdM0 (a + s))
  have hF_d : ∀ s ∈ Set.uIcc 0 (b - a), HasDerivAt F (F' s) s := by
    intro s hs
    rw [Set.uIcc_of_le (sub_nonneg.mpr hab)] at hs
    have has : sukosdLeftEndpoint < a + s := by linarith [ha, hs.1]
    have hlin : HasDerivAt (fun r : ℝ ↦ a + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add a
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (sukosdLambda * (a + r)))
        (sukosdLambda * Real.exp (sukosdLambda * (a + s))) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ sukosdLambda * (a + r)) sukosdLambda s := by
        simpa using hlin.const_mul sukosdLambda
      exact (h1.exp).congr_deriv (by ring)
    have hN : HasDerivAt (fun r : ℝ ↦ sukosdN (a + r))
        (2 * (a + s) * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu (a + s) +
          2 * sukosdLambda * sukosdM0 (a + s) - sukosdLambda * sukosdN (a + s)) s :=
      ((hasDerivAt_sukosdN has).comp s hlin).congr_deriv (by ring)
    refine (hexp.mul hN).congr_deriv ?_
    dsimp only [F']
    ring
  have hm0_cont : ContinuousOn sukosdM0 (Set.Ioi sukosdLeftEndpoint) := fun r hr ↦
    (hasDerivAt_sukosdM0 hr).continuousAt.continuousWithinAt
  have hF'_cont : ContinuousOn F' (Set.Icc 0 (b - a)) := by
    have hshift : ContinuousOn (fun s : ℝ ↦ a + s) (Set.Icc 0 (b - a)) := by fun_prop
    have hmem : ∀ s ∈ Set.Icc (0 : ℝ) (b - a), a + s ∈ Set.Ioi sukosdLeftEndpoint := fun s hs ↦ by
      change sukosdLeftEndpoint < a + s
      linarith [ha, hs.1]
    have h_exp : ContinuousOn (fun s : ℝ ↦ Real.exp (sukosdLambda * (a + s)))
        (Set.Icc 0 (b - a)) := by fun_prop
    have h_dfp : ContinuousOn (fun s ↦ gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu (a + s))
        (Set.Icc 0 (b - a)) := continuousOn_pairedShapePDFDeriv_Ioi.comp hshift hmem
    have h_m0 : ContinuousOn (fun s ↦ sukosdM0 (a + s)) (Set.Icc 0 (b - a)) :=
      hm0_cont.comp hshift hmem
    exact h_exp.mul (((by fun_prop : Continuous fun s : ℝ ↦ 2 * (a + s)).continuousOn.mul h_dfp).add
      (continuousOn_const.mul h_m0))
  have hint_F' : IntervalIntegrable F' volume 0 (b - a) :=
    hF'_cont.intervalIntegrable_of_Icc (sub_nonneg.mpr hab)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d hint_F'
  have hmul := congrArg (Real.exp (-(sukosdLambda * b)) * ·) hftc
  have hF_b : Real.exp (-(sukosdLambda * b)) * F (b - a) = sukosdN b := by
    dsimp only [F]
    rw [add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hF_0 : Real.exp (-(sukosdLambda * b)) * F 0 =
      Real.exp (-(sukosdLambda * (b - a))) * sukosdN a := by
    dsimp only [F]
    rw [add_zero, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h_int_eq : Real.exp (-(sukosdLambda * b)) * (∫ s in (0 : ℝ)..(b - a), F' s) =
      ∫ s in (0 : ℝ)..(b - a),
        Real.exp (-(sukosdLambda * (b - a - s))) *
          (2 * (a + s) * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu (a + s) +
            2 * sukosdLambda * sukosdM0 (a + s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [F']
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [mul_sub, hF_b, hF_0, h_int_eq] at hmul
  linarith

/-- Derivative of the 1D Fisher information integrand `sukosdFisherIntegrand1D` for
`t > sukosdLeftEndpoint`. -/
theorem hasDerivAt_sukosdFisherIntegrand1D {t : ℝ} (ht : sukosdLeftEndpoint < t) :
    HasDerivAt sukosdFisherIntegrand1D
      (sukosdLambda * (sukosdN t / sukosdM0 t) *
        (2 * (2 * t * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu t +
            2 * sukosdLambda * sukosdM0 t - sukosdLambda * sukosdN t) -
          (sukosdN t / sukosdM0 t) * (pairedShapePDF t - sukosdLambda * sukosdM0 t))) t := by
  have hm0_pos : 0 < sukosdM0 t := sukosdM0_pos_of_gt ht
  have hm0_d := hasDerivAt_sukosdM0 ht
  have hn_d := hasDerivAt_sukosdN ht
  have hnum_d : HasDerivAt (fun r ↦ sukosdLambda * sukosdN r ^ 2)
      (sukosdLambda * (2 * sukosdN t *
        (2 * t * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu t +
          2 * sukosdLambda * sukosdM0 t - sukosdLambda * sukosdN t))) t := by
    simpa [Nat.cast_ofNat, mul_assoc] using (hn_d.pow 2).const_mul sukosdLambda
  have hquot_d := hnum_d.div hm0_d hm0_pos.ne'
  refine (hquot_d.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds ht)
    fun r hr ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.div_apply]
    rw [sukosdFisherIntegrand1D_def]
    simp only [sukosdM0_pos_of_gt hr, ↓reduceIte]
  · have hm0_ne : sukosdM0 t ≠ 0 := hm0_pos.ne'
    field_simp [hm0_ne]

end CumulativeMomentODEs

end Papers.arxiv_1801_03055
