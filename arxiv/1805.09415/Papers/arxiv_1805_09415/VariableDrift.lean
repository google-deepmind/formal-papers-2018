module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kötzing, Martin S. Krejca,
   "First-Hitting Times Under Additive Drift", arXiv:1805.09415 (v1),
   https://arxiv.org/abs/1805.09415. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1805_09415.AdditiveDrift
public import Papers.arxiv_1805_09415.AdditiveExamples

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.StoppedValue

/-!
# Upper Variable Drift Theorems (Below Target and Hitting Target)

This module formalizes the unbounded upper variable drift theorems under standard Lean axioms,
covering both the below-target hitting time `inf {t | X_t < x_min}` (`x_min > 0`) and the
at-or-below-target hitting time `inf {t | X_t ≤ x_min}` (`x_min ≥ 0`). Both results are derived
from the general-filtration stopping-time upper additive drift theorem via the Rowe–Sudholt
integral potential transformation applied to the stopped process `stoppedProcess X T`.

## Main declarations

* `Papers.arxiv_1805_09415.varDrift_unbounded_of_adapted`: general-filtration unbounded upper
  variable drift theorem for dropping strictly below `xMin > 0`.
* `Papers.arxiv_1805_09415.varDrift_unbounded`: natural-filtration unbounded upper variable drift
  theorem for dropping strictly below `xMin > 0`.
* `Papers.arxiv_1805_09415.varDrift_unbounded_smallestInterval`: specialization of
  `varDrift_unbounded` to the smallest real interval containing `xMin` and all values `x ≥ xMin`
  attained up to the hitting time.
* `Papers.arxiv_1805_09415.varDrift_unbounded_hitting_of_adapted`: general-filtration unbounded
  upper variable drift theorem for hitting `(-∞, xMin]` (`xMin ≥ 0`).
* `Papers.arxiv_1805_09415.varDrift_unbounded_hitting`: natural-filtration unbounded upper
  variable drift theorem for hitting `(-∞, xMin]` (`xMin ≥ 0`).
* `Papers.arxiv_1805_09415.varDrift_unbounded_hitting_smallestInterval`: specialization of
  `varDrift_unbounded_hitting` to the smallest real interval containing `xMin` and all values
  `x ≥ xMin` attained up to the hitting time.
* `Papers.arxiv_1805_09415.jumpAcrossProcess` and
  `Papers.arxiv_1805_09415.varDrift_belowTarget_counterexample_without_xMin_mem`: Bernoulli
  sequence process witnessing the necessity of `xMin ∈ D` in the below-target theorem.
* `Papers.arxiv_1805_09415.asymptoteAboveZeroProcess` and
  `Papers.arxiv_1805_09415.varDrift_hittingTarget_counterexample_without_xMin_mem`: Bernoulli
  sequence process witnessing the necessity of `xMin ∈ D` in the hitting-target theorem.

## Source correspondence

* Section 4 (Variable Drift) — Variable drift via space rescaling.
* Theorem 9 (Section 4, Upper Variable Drift, Unbounded, Below Target) —
  `varDrift_unbounded_of_adapted`, `varDrift_unbounded`, and `varDrift_unbounded_smallestInterval`.
* Theorem 10 (Section 4, Upper Variable Drift, Unbounded, Hitting Target) —
  `varDrift_unbounded_hitting_of_adapted`, `varDrift_unbounded_hitting`, and
  `varDrift_unbounded_hitting_smallestInterval`.

## Implementation notes

In `arXiv:1805.09415v1`, Theorem 9 and Theorem 10 define `D` as the smallest real interval
containing all values `x ≥ x_min` taken by `X_t` (`t ≤ T`), without explicitly requiring
`x_min ∈ D`. When `X_t` jumps strictly across `x_min` without visiting `x_min` or approaches an
asymptote strictly above `x_min`, `[x_min, X_0]` is not contained in `D`; the formalized statements
include `x_min ∈ D`, and the necessity of `x_min ∈ D` is witnessed on `bernoulliSeqMeasure` in this
module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_1805_09415

/-! ### Measurability and Rowe–Sudholt potential helpers -/

private lemma measurableSet_of_ordConnected {S : Set ℝ} (hS : Set.OrdConnected S) :
    MeasurableSet S := by
  let L : Set ℝ := {x ∈ S | ∀ y ∈ S, x ≤ y}
  let U : Set ℝ := {x ∈ S | ∀ y ∈ S, y ≤ x}
  have hL : L.Subsingleton := fun x hx y hy ↦ le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hU : U.Subsingleton := fun x hx y hy ↦ le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hdecomp : S = interior S ∪ L ∪ U := by
    ext x
    simp only [Set.mem_union]
    refine ⟨fun hxS ↦ ?_, ?_⟩
    · by_cases hxL : x ∈ L
      · exact Or.inl (Or.inr hxL)
      · by_cases hxU : x ∈ U
        · exact Or.inr hxU
        · refine Or.inl (Or.inl ?_)
          simp only [L, Set.mem_ofPred_eq, hxS, true_and, not_forall, not_le] at hxL
          simp only [U, Set.mem_ofPred_eq, hxS, true_and, not_forall, not_le] at hxU
          rcases hxL with ⟨a, haS, hax⟩
          rcases hxU with ⟨b, hbS, hxb⟩
          exact mem_interior.mpr ⟨Set.Ioo a b,
            Set.Ioo_subset_Icc_self.trans (hS.out haS hbS), isOpen_Ioo, ⟨hax, hxb⟩⟩
    · rintro ((hx | hx) | hx)
      · exact interior_subset hx
      · exact hx.1
      · exact hx.1
  rw [hdecomp]
  exact (isOpen_interior.measurableSet.union hL.measurableSet).union hU.measurableSet

private lemma measurable_indicator_of_monotoneOn_ordConnected {S : Set ℝ}
    (hS : Set.OrdConnected S) {g : ℝ → ℝ} (hg : MonotoneOn g S) :
    Measurable (S.indicator g) := by
  refine measurable_of_Ici fun c ↦ ?_
  have hsub : {x ∈ S | c ≤ g x}.OrdConnected := by
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    have hzS : z ∈ S := hS.out hx.1 hy.1 hz
    exact ⟨hzS, hx.2.trans (hg hx.1 hzS hz.1)⟩
  have hpre : S.indicator g ⁻¹' Set.Ici c =
      {x ∈ S | c ≤ g x} ∪ if 0 ≥ c then Sᶜ else ∅ := by
    ext x
    by_cases hx : x ∈ S <;> by_cases hc : c ≤ 0 <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hc]
  rw [hpre]
  refine (measurableSet_of_ordConnected hsub).union ?_
  split_ifs
  · exact (measurableSet_of_ordConnected hS).compl
  · exact MeasurableSet.empty

private lemma intervalIntegrable_inv_drift {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    IntervalIntegrable (fun z ↦ 1 / h z) volume a b := by
  have hant : AntitoneOn (fun z ↦ 1 / h z) (Set.uIcc a b) := by
    intro u hu v hv huv
    have huD : u ∈ D := hD_ord.uIcc_subset ha hb hu
    have hvD : v ∈ D := hD_ord.uIcc_subset ha hb hv
    exact one_div_le_one_div_of_le (hh_pos u huD) (hh_mono huD hvD huv)
  exact hant.intervalIntegrable

private lemma div_le_integral_inv_drift_of_le {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    (b - a) / h b ≤ ∫ z in a..b, 1 / h z := by
  have hmono := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := 1 / h b))
    (intervalIntegrable_inv_drift hD_ord hh_mono hh_pos ha hb) fun z hz ↦ by
      have hzD : z ∈ D := hD_ord.out ha hb hz
      exact one_div_le_one_div_of_le (hh_pos z hzD) (hh_mono hzD hb hz.2)
  simpa [div_eq_mul_inv] using hmono

private lemma integral_inv_drift_le_div_of_le {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    ∫ z in a..b, 1 / h z ≤ (b - a) / h a := by
  have hmono := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_inv_drift hD_ord hh_mono hh_pos ha hb)
    (intervalIntegrable_const (c := 1 / h a)) fun z hz ↦ by
      have hzD : z ∈ D := hD_ord.out ha hb hz
      exact one_div_le_one_div_of_le (hh_pos a ha) (hh_mono ha hzD hz.1)
  simpa [div_eq_mul_inv] using hmono

private lemma div_le_integral_inv_drift {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    (x - y) / h x ≤ ∫ z in y..x, 1 / h z := by
  rcases le_total y x with hyx | hxy
  · exact div_le_integral_inv_drift_of_le hD_ord hh_mono hh_pos hy hx hyx
  · have hup := integral_inv_drift_le_div_of_le hD_ord hh_mono hh_pos hx hy hxy
    rw [intervalIntegral.integral_symm x y]
    linarith [show -(y - x) / h x = (x - y) / h x by ring,
      show -((y - x) / h x) = -(y - x) / h x by ring]

private lemma div_le_sub_integral_inv_drift {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    (x - y) / h x ≤ (∫ z in xMin..x, 1 / h z) - ∫ z in xMin..y, 1 / h z := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_drift hD_ord hh_mono hh_pos hxMin_mem hy)
    (intervalIntegrable_inv_drift hD_ord hh_mono hh_pos hy hx)
  have hdiff : (∫ z in xMin..x, 1 / h z) - (∫ z in xMin..y, 1 / h z) = ∫ z in y..x, 1 / h z := by
    linarith
  rw [hdiff]
  exact div_le_integral_inv_drift hD_ord hh_mono hh_pos hx hy

private def belowTargetPotential (D : Set ℝ) (xMin : ℝ) (h : ℝ → ℝ) : ℝ → ℝ :=
  (D ∩ Set.Ici xMin).indicator fun x ↦ xMin / h xMin + ∫ z in xMin..x, 1 / h z

private def hittingTargetPotential (D : Set ℝ) (xMin : ℝ) (h : ℝ → ℝ) : ℝ → ℝ :=
  (D ∩ Set.Ici xMin).indicator fun x ↦ ∫ z in xMin..x, 1 / h z

private lemma monotoneOn_integral_inv_drift {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x) :
    MonotoneOn (fun x ↦ ∫ z in xMin..x, 1 / h z) (D ∩ Set.Ici xMin) := by
  intro x hx y hy hxy
  have hsub := div_le_sub_integral_inv_drift hD_ord hxMin_mem hh_mono hh_pos hy.1 hx.1
  have hnn : 0 ≤ (y - x) / h y := div_nonneg (sub_nonneg.mpr hxy) (hh_pos y hy.1).le
  linarith

private lemma measurable_belowTargetPotential {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x) :
    Measurable (belowTargetPotential D xMin h) := by
  refine measurable_indicator_of_monotoneOn_ordConnected
    (hD_ord.inter Set.ordConnected_Ici) ?_
  intro x hx y hy hxy
  exact add_le_add_right
    (monotoneOn_integral_inv_drift hD_ord hxMin_mem hh_mono hh_pos hx hy hxy) _

private lemma measurable_hittingTargetPotential {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x) :
    Measurable (hittingTargetPotential D xMin h) :=
  measurable_indicator_of_monotoneOn_ordConnected (hD_ord.inter Set.ordConnected_Ici)
    (monotoneOn_integral_inv_drift hD_ord hxMin_mem hh_mono hh_pos)

private lemma belowTargetPotential_nonneg {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin : 0 < xMin) (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x) (x : ℝ) :
    0 ≤ belowTargetPotential D xMin h x := by
  unfold belowTargetPotential
  by_cases hx : x ∈ D ∩ Set.Ici xMin
  · rw [Set.indicator_of_mem hx]
    have h1 : 0 ≤ xMin / h xMin := div_nonneg hxMin.le (hh_pos xMin hxMin_mem).le
    have h2 : 0 ≤ ∫ z in xMin..x, 1 / h z :=
      (div_nonneg (sub_nonneg.mpr hx.2) (hh_pos x hx.1).le).trans
        (div_le_integral_inv_drift_of_le hD_ord hh_mono hh_pos hxMin_mem hx.1 hx.2)
    linarith
  · rw [Set.indicator_of_notMem hx]

private lemma belowTargetPotential_le_abs_div {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin : 0 < xMin) (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x) (x : ℝ) :
    belowTargetPotential D xMin h x ≤ |x| / h xMin := by
  have hh0 : 0 < h xMin := hh_pos xMin hxMin_mem
  unfold belowTargetPotential
  by_cases hx : x ∈ D ∩ Set.Ici xMin
  · rw [Set.indicator_of_mem hx]
    have hint := integral_inv_drift_le_div_of_le hD_ord hh_mono hh_pos hxMin_mem hx.1 hx.2
    have hx_pos : 0 ≤ x := hxMin.le.trans hx.2
    calc xMin / h xMin + ∫ z in xMin..x, 1 / h z
        ≤ xMin / h xMin + (x - xMin) / h xMin := by linarith
      _ = x / h xMin := by ring
      _ ≤ |x| / h xMin := by rw [abs_of_nonneg hx_pos]
  · rw [Set.indicator_of_notMem hx]
    exact div_nonneg (abs_nonneg x) hh0.le

private lemma belowTargetPotential_sub_ge {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin : 0 < xMin) (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    {x y : ℝ} (hxD : x ∈ D) (hx_ge : xMin ≤ x) (hy0 : 0 ≤ y) (hyD : xMin ≤ y → y ∈ D) :
    (x - y) / h x ≤ belowTargetPotential D xMin h x - belowTargetPotential D xMin h y := by
  have hx_mem : x ∈ D ∩ Set.Ici xMin := ⟨hxD, hx_ge⟩
  by_cases hy_ge : xMin ≤ y
  · have hy_mem : y ∈ D ∩ Set.Ici xMin := ⟨hyD hy_ge, hy_ge⟩
    unfold belowTargetPotential
    rw [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hy_mem]
    have hsub := div_le_sub_integral_inv_drift hD_ord hxMin_mem hh_mono hh_pos hxD (hyD hy_ge)
    linarith
  · have hy_not : y ∉ D ∩ Set.Ici xMin := fun hmem ↦ hy_ge hmem.2
    unfold belowTargetPotential
    rw [Set.indicator_of_mem hx_mem, Set.indicator_of_notMem hy_not, sub_zero]
    have h1 : xMin / h x ≤ xMin / h xMin :=
      div_le_div_of_nonneg_left hxMin.le (hh_pos xMin hxMin_mem)
        (hh_mono hxMin_mem hxD hx_ge)
    have h2 : (x - xMin) / h x ≤ ∫ z in xMin..x, 1 / h z :=
      div_le_integral_inv_drift_of_le hD_ord hh_mono hh_pos hxMin_mem hxD hx_ge
    have h3 : (x - y) / h x ≤ x / h x :=
      div_le_div_of_nonneg_right (sub_le_self x hy0) (hh_pos x hxD).le
    calc (x - y) / h x ≤ x / h x := h3
      _ = xMin / h x + (x - xMin) / h x := by ring
      _ ≤ xMin / h xMin + ∫ z in xMin..x, 1 / h z := add_le_add h1 h2

private lemma hittingTargetPotential_nonneg {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x) (x : ℝ) :
    0 ≤ hittingTargetPotential D xMin h x := by
  unfold hittingTargetPotential
  by_cases hx : x ∈ D ∩ Set.Ici xMin
  · rw [Set.indicator_of_mem hx]
    exact (div_nonneg (sub_nonneg.mpr hx.2) (hh_pos x hx.1).le).trans
      (div_le_integral_inv_drift_of_le hD_ord hh_mono hh_pos hxMin_mem hx.1 hx.2)
  · rw [Set.indicator_of_notMem hx]

private lemma hittingTargetPotential_le_abs_div {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin : 0 ≤ xMin) (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x) (x : ℝ) :
    hittingTargetPotential D xMin h x ≤ |x| / h xMin := by
  have hh0 : 0 < h xMin := hh_pos xMin hxMin_mem
  unfold hittingTargetPotential
  by_cases hx : x ∈ D ∩ Set.Ici xMin
  · rw [Set.indicator_of_mem hx]
    have hint := integral_inv_drift_le_div_of_le hD_ord hh_mono hh_pos hxMin_mem hx.1 hx.2
    have hx_nonneg : 0 ≤ x := hxMin.trans hx.2
    have hsub_le : (x - xMin) / h xMin ≤ |x| / h xMin := by
      rw [abs_of_nonneg hx_nonneg]
      exact div_le_div_of_nonneg_right (sub_le_self x hxMin) hh0.le
    exact hint.trans hsub_le
  · rw [Set.indicator_of_notMem hx]
    exact div_nonneg (abs_nonneg x) hh0.le

private lemma hittingTargetPotential_sub_ge {D : Set ℝ} (hD_ord : Set.OrdConnected D)
    {xMin : ℝ} (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    {x y : ℝ} (hxD : x ∈ D) (hx_ge : xMin ≤ x) (hyD : y ∈ D) (hy_ge : xMin ≤ y) :
    (x - y) / h x ≤ hittingTargetPotential D xMin h x - hittingTargetPotential D xMin h y := by
  have hx_mem : x ∈ D ∩ Set.Ici xMin := ⟨hxD, hx_ge⟩
  have hy_mem : y ∈ D ∩ Set.Ici xMin := ⟨hyD, hy_ge⟩
  unfold hittingTargetPotential
  rw [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hy_mem]
  exact div_le_sub_integral_inv_drift hD_ord hxMin_mem hh_mono hh_pos hxD hyD

/-! ### Stopping-time localization and shared potential reduction -/

private lemma varDrift_stoppingTime_of_potential {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    {xMin : ℝ} {D : Set ℝ} (hD_ord : Set.OrdConnected D) (hxMin_mem : xMin ∈ D)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_bound : ∀ x, g x ≤ |x| / h xMin)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      X t ω ∈ D ∧ xMin ≤ X t ω ∧ (X t ω - X (t + 1) ω) / h (X t ω) ≤ g (X t ω) - g (X (t + 1) ω))
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      h (X t ω) ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | ℱ 0] ω : EReal) ≤ (g (X 0 ω) : EReal) := by
  let X' : ℕ → Ω → ℝ := stoppedProcess X T
  have hX'_adap : StronglyAdapted ℱ X' :=
    hX.stoppedProcess_of_countable_range hT (Set.to_countable _)
  have hX'_int : ∀ t, Integrable (X' t) P :=
    integrable_stoppedProcess hT hX_int
  let Y : ℕ → Ω → ℝ := fun t ω ↦ g (X' t ω)
  have hY_adap : StronglyAdapted ℱ Y :=
    fun t ↦ (hg_meas.comp (hX'_adap t).measurable).stronglyMeasurable
  have hh0 : 0 < h xMin := hh_pos xMin hxMin_mem
  have hY_int : ∀ t, Integrable (Y t) P := fun t ↦ by
    refine ((hX'_int t).norm.const_mul (1 / h xMin)).mono'
      ((hY_adap t).mono (ℱ.le t)).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg (X' t ω)), Real.norm_eq_abs]
    calc g (X' t ω) ≤ |X' t ω| / h xMin := hg_bound (X' t ω)
      _ = 1 / h xMin * |X' t ω| := by ring
  have hY_nonneg : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) ≤ T ω → 0 ≤ Y t ω :=
    fun t ↦ ae_of_all P fun ω _ ↦ hg_nonneg (X' t ω)
  -- Measurable bounded weight `1 / h` restricted to `D ∩ [xMin, ∞)`
  let invH : ℝ → ℝ := (D ∩ Set.Ici xMin).indicator fun x ↦ 1 / h x
  have hinvH_meas : Measurable invH := by
    have hneg_mono : MonotoneOn (fun x ↦ -(1 / h x)) (D ∩ Set.Ici xMin) := by
      intro u hu v hv huv
      exact neg_le_neg (one_div_le_one_div_of_le (hh_pos u hu.1) (hh_mono hu.1 hv.1 huv))
    have hneg_meas := measurable_indicator_of_monotoneOn_ordConnected
      (hD_ord.inter Set.ordConnected_Ici) hneg_mono
    have heq : invH = fun x ↦ -(D ∩ Set.Ici xMin).indicator (fun z ↦ -(1 / h z)) x := by
      ext x
      by_cases hx : x ∈ D ∩ Set.Ici xMin <;>
        simp [invH, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    rw [heq]
    exact hneg_meas.neg
  have hinvH_norm : ∀ x, ‖invH x‖ ≤ 1 / h xMin := fun x ↦ by
    by_cases hx : x ∈ D ∩ Set.Ici xMin
    · have hpos : 0 < 1 / h x := one_div_pos.mpr (hh_pos x hx.1)
      simp only [invH, Set.indicator_of_mem hx, Real.norm_of_nonneg hpos.le]
      exact one_div_le_one_div_of_le hh0 (hh_mono hxMin_mem hx.1 hx.2)
    · simp only [invH, Set.indicator_of_notMem hx, norm_zero]
      exact (one_div_pos.mpr hh0).le
  have hY_drift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → 1 ≤ Y t ω - P[Y (t + 1) | ℱ t] ω := by
    intro t
    let A : Set Ω := {ω | (t : ℕ∞) < T ω}
    have hA_compl : A = {ω | T ω ≤ (t : ℕ∞)}ᶜ := by
      ext ω
      simp [A]
    have hA_meas : MeasurableSet[ℱ t] A := hA_compl ▸ (hT t).compl
    have hA_mΩ : MeasurableSet A := ℱ.le t _ hA_meas
    have hle_succ : ∀ ω ∈ A, ((t + 1 : ℕ) : ℕ∞) ≤ T ω := by
      intro ω hω
      change (t : ℕ∞) < T ω at hω
      cases hTw : T ω with
      | top => exact le_top
      | coe k =>
        rw [hTw] at hω
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hω))
    have hX'_eq_t : ∀ ω ∈ A, X' t ω = X t ω := fun ω hω ↦
      stoppedProcess_eq_of_le (le_of_lt hω)
    have hX'_eq_succ : ∀ ω ∈ A, X' (t + 1) ω = X (t + 1) ω := fun ω hω ↦
      stoppedProcess_eq_of_le (hle_succ ω hω)
    let W : Ω → ℝ := A.indicator fun ω ↦ invH (X t ω)
    have hW_smeas : StronglyMeasurable[ℱ t] W :=
      ((hinvH_meas.comp (hX t).measurable).stronglyMeasurable).indicator hA_meas
    have hW_bdd : ∀ ω, ‖W ω‖ ≤ 1 / h xMin := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simpa [W, Set.indicator_of_mem hω] using hinvH_norm (X t ω)
      · simp only [W, Set.indicator_of_notMem hω, norm_zero]
        exact (one_div_pos.mpr hh0).le
    let dX' : Ω → ℝ := X' t - X' (t + 1)
    let dY : Ω → ℝ := Y t - Y (t + 1)
    have hdX'_int : Integrable dX' P := (hX'_int t).sub (hX'_int (t + 1))
    have hdY_int : Integrable dY P := (hY_int t).sub (hY_int (t + 1))
    have hWdX'_int : Integrable (W * dX') P :=
      hdX'_int.bdd_mul (hW_smeas.mono (ℱ.le t)).aestronglyMeasurable (ae_of_all P hW_bdd)
    have hAdY_int : Integrable (A.indicator dY) P := hdY_int.indicator hA_mΩ
    have hdom : W * dX' ≤ᵐ[P] A.indicator dY := by
      filter_upwards [hstep t] with ω hω
      by_cases hAω : ω ∈ A
      · rcases hω hAω with ⟨hxD, hx_ge, hpot⟩
        have hmem : X t ω ∈ D ∩ Set.Ici xMin := ⟨hxD, hx_ge⟩
        simp only [Pi.mul_apply, Pi.sub_apply, W, dX', dY, Y, Set.indicator_of_mem hAω,
          hX'_eq_t ω hAω, hX'_eq_succ ω hAω, invH, Set.indicator_of_mem hmem]
        simpa [div_eq_mul_inv, mul_comm] using hpot
      · simp [W, Set.indicator_of_notMem hAω]
    have hce_mono : P[W * dX' | ℱ t] ≤ᵐ[P] P[A.indicator dY | ℱ t] :=
      condExp_mono hWdX'_int hAdY_int hdom
    have hce_lhs1 : P[W * dX' | ℱ t] =ᵐ[P] W * P[dX' | ℱ t] :=
      condExp_mul_of_stronglyMeasurable_left hW_smeas hWdX'_int hdX'_int
    have hce_dX' : P[dX' | ℱ t] =ᵐ[P] X' t - P[X' (t + 1) | ℱ t] := by
      simpa only [condExp_of_stronglyMeasurable (ℱ.le t) (hX'_adap t) (hX'_int t)] using
        condExp_sub (hX'_int t) (hX'_int (t + 1)) (ℱ t)
    have hce_rhs1 : P[A.indicator dY | ℱ t] =ᵐ[P] A.indicator P[dY | ℱ t] :=
      condExp_indicator hdY_int hA_meas
    have hce_dY : P[dY | ℱ t] =ᵐ[P] Y t - P[Y (t + 1) | ℱ t] := by
      simpa only [condExp_of_stronglyMeasurable (ℱ.le t) (hY_adap t) (hY_int t)] using
        condExp_sub (hY_int t) (hY_int (t + 1)) (ℱ t)
    have hInd_eq : A.indicator (X' (t + 1)) = A.indicator (X (t + 1)) := by
      ext ω
      by_cases hAω : ω ∈ A
      · simp [Set.indicator_of_mem hAω, hX'_eq_succ ω hAω]
      · simp [Set.indicator_of_notMem hAω]
    have hce_succ : A.indicator P[X' (t + 1) | ℱ t] =ᵐ[P] A.indicator P[X (t + 1) | ℱ t] := by
      calc A.indicator P[X' (t + 1) | ℱ t]
          =ᵐ[P] P[A.indicator (X' (t + 1)) | ℱ t] :=
            (condExp_indicator (hX'_int (t + 1)) hA_meas).symm
        _ = P[A.indicator (X (t + 1)) | ℱ t] := by rw [hInd_eq]
        _ =ᵐ[P] A.indicator P[X (t + 1) | ℱ t] :=
            condExp_indicator (hX_int (t + 1)) hA_meas
    filter_upwards [hstep t, hdrift t, hce_mono, hce_lhs1, hce_dX', hce_rhs1, hce_dY, hce_succ]
      with ω hst hdr hmono hlhs hdX hrhs hdY_eq hsucc hlt
    have hAω : ω ∈ A := hlt
    rcases hst hlt with ⟨hxD, hx_ge, _⟩
    have hmem : X t ω ∈ D ∩ Set.Ici xMin := ⟨hxD, hx_ge⟩
    have hpos_x : 0 < h (X t ω) := hh_pos (X t ω) hxD
    have hsucc_ω : P[X' (t + 1) | ℱ t] ω = P[X (t + 1) | ℱ t] ω := by
      simpa [Set.indicator_of_mem hAω] using hsucc
    have hW_ω : W ω = 1 / h (X t ω) := by
      simp [W, Set.indicator_of_mem hAω, invH, Set.indicator_of_mem hmem]
    have hlhs_ω : P[W * dX' | ℱ t] ω =
        (1 / h (X t ω)) * (X t ω - P[X (t + 1) | ℱ t] ω) := by
      rw [hlhs, Pi.mul_apply, hW_ω, hdX, Pi.sub_apply, hX'_eq_t ω hAω, hsucc_ω]
    have hrhs_ω : P[A.indicator dY | ℱ t] ω = Y t ω - P[Y (t + 1) | ℱ t] ω := by
      rw [hrhs, Set.indicator_of_mem hAω, hdY_eq, Pi.sub_apply]
    have hineq : (1 / h (X t ω)) * (X t ω - P[X (t + 1) | ℱ t] ω) ≤
        Y t ω - P[Y (t + 1) | ℱ t] ω := by
      linarith [hmono]
    have hdr_div : 1 ≤ (1 / h (X t ω)) * (X t ω - P[X (t + 1) | ℱ t] ω) := by
      have h1 : h (X t ω) / h (X t ω) ≤ (X t ω - P[X (t + 1) | ℱ t] ω) / h (X t ω) :=
        div_le_div_of_nonneg_right (hdr hlt) hpos_x.le
      rw [div_self hpos_x.ne'] at h1
      simpa [div_eq_mul_inv, mul_comm] using h1
    exact hdr_div.trans hineq
  have hadd := addDrift_unbounded_stoppingTime_of_adapted hY_adap hY_int hT hY_nonneg
    zero_lt_one hY_drift
  filter_upwards [hadd] with ω hω
  have h0_le : ((0 : ℕ) : ℕ∞) ≤ T ω := by simp
  have h0 : X' 0 ω = X 0 ω := stoppedProcess_eq_of_le h0_le
  simpa [Y, h0, div_one] using hω

private lemma natural_filtration_zero_eq_comap {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ t, StronglyMeasurable (X t)) :
    Filtration.natural X hX 0 = MeasurableSpace.comap (X 0) inferInstance := by
  simp [Filtration.natural]

/-! ### Upper variable drift, unbounded, below target -/

/-- General-filtration unbounded upper variable drift theorem for dropping strictly below
`xMin > 0`: if `X` is strongly adapted to `ℱ`, integrable at each step, nonnegative up to the
first time `T` that `X` enters `(-∞, xMin)`, takes values in an order-connected set `D` containing
`xMin` whenever `X_t ≥ xMin` (`t ≤ T`), starts with `X_0 ≥ xMin` a.s., and satisfies the one-step
drift bound `X_t - P[X_{t+1} | ℱ_t] ≥ h(X_t)` on `{t < T}` for a positive monotone `h` on `D`,
then `(P⁻[T | ℱ_0] ω : EReal) ≤ xMin / h xMin + ∫ z in xMin..X 0 ω, 1 / h z` almost surely. -/
theorem varDrift_unbounded_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 < xMin)
    {D : Set ℝ} (hD_ord : Set.OrdConnected D) (hxMin_mem : xMin ∈ D)
    (hD_range : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω → xMin ≤ X t ω → X t ω ∈ D)
    (hX0 : ∀ᵐ ω ∂P, xMin ≤ X 0 ω)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω → 0 ≤ X t ω)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iio xMin) 0 ω →
        h (X t ω) ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iio xMin) 0 ω') | ℱ 0] ω : EReal) ≤
        ((xMin / h xMin + ∫ z in xMin..X 0 ω, 1 / h z : ℝ) : EReal) := by
  let T : Ω → ℕ∞ := hittingAfter X (Set.Iio xMin) 0
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iio
  have hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      X t ω ∈ D ∧ xMin ≤ X t ω ∧
        (X t ω - X (t + 1) ω) / h (X t ω) ≤
          belowTargetPotential D xMin h (X t ω) - belowTargetPotential D xMin h (X (t + 1) ω) := by
    intro t
    filter_upwards [hD_range t, hD_range (t + 1), hnonneg (t + 1)] with ω hDt hDt1 hnn1 hlt
    have hx_ge : xMin ≤ X t ω := by
      by_contra hlt_x
      have hit_le : T ω ≤ (t : ℕ∞) :=
        hittingAfter_le_of_mem (Nat.zero_le t) (Set.mem_Iio.mpr (not_le.mp hlt_x))
      exact not_lt_of_ge hit_le hlt
    have hle_succ : ((t + 1 : ℕ) : ℕ∞) ≤ T ω := by
      cases hTw : T ω with
      | top => exact le_top
      | coe k =>
        rw [hTw] at hlt
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt))
    have hxD : X t ω ∈ D := hDt (le_of_lt hlt) hx_ge
    refine ⟨hxD, hx_ge, ?_⟩
    exact belowTargetPotential_sub_ge hD_ord hxMin hxMin_mem hh_mono hh_pos
      hxD hx_ge (hnn1 hle_succ) (hDt1 hle_succ)
  have hbound := varDrift_stoppingTime_of_potential hX hX_int hT hD_ord hxMin_mem hh_mono hh_pos
    (measurable_belowTargetPotential hD_ord hxMin_mem hh_mono hh_pos)
    (belowTargetPotential_nonneg hD_ord hxMin hxMin_mem hh_mono hh_pos)
    (belowTargetPotential_le_abs_div hD_ord hxMin hxMin_mem hh_mono hh_pos)
    hstep hdrift
  filter_upwards [hbound, hX0, hD_range 0] with ω hω hx0 hD0
  have h0_le : ((0 : ℕ) : ℕ∞) ≤ T ω := by simp
  have hmem0 : X 0 ω ∈ D ∩ Set.Ici xMin := ⟨hD0 h0_le hx0, hx0⟩
  have hg0 : belowTargetPotential D xMin h (X 0 ω) =
      xMin / h xMin + ∫ z in xMin..X 0 ω, 1 / h z :=
    Set.indicator_of_mem hmem0 _
  rw [hg0] at hω
  exact hω

/-- Unbounded upper variable drift theorem (below target) wrt the natural filtration of `X`,
with `xMin ∈ D` explicitly included so that the potential integral from `xMin` to `X 0 ω` is
well-defined across `[xMin, X 0 ω]`. -/
theorem varDrift_unbounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 < xMin)
    {D : Set ℝ} (hD_ord : Set.OrdConnected D) (hxMin_mem : xMin ∈ D)
    (hD_range : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω → xMin ≤ X t ω → X t ω ∈ D)
    (hX0 : ∀ᵐ ω ∂P, xMin ≤ X 0 ω)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω → 0 ≤ X t ω)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iio xMin) 0 ω →
        h (X t ω) ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iio xMin) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        ((xMin / h xMin + ∫ z in xMin..X 0 ω, 1 / h z : ℝ) : EReal) := by
  rw [← natural_filtration_zero_eq_comap hX]
  exact varDrift_unbounded_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hxMin
    hD_ord hxMin_mem hD_range hX0 hnonneg hh_mono hh_pos hdrift

/-- Specialization of `varDrift_unbounded` to the smallest real interval containing `xMin` and all
values `x ≥ xMin` attained by `X_t` for `t ≤ hittingAfter X (Set.Iio xMin) 0`. -/
theorem varDrift_unbounded_smallestInterval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 < xMin)
    (hX0 : ∀ᵐ ω ∂P, xMin ≤ X 0 ω)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω → 0 ≤ X t ω)
    {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (convexHull ℝ (insert xMin {x : ℝ | xMin ≤ x ∧
      ∃ (t : ℕ) (ω : Ω),
        (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω ∧ X t ω = x})))
    (hh_pos : ∀ x ∈ convexHull ℝ (insert xMin {x : ℝ | xMin ≤ x ∧
      ∃ (t : ℕ) (ω : Ω),
        (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω ∧ X t ω = x}), 0 < h x)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iio xMin) 0 ω →
        h (X t ω) ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iio xMin) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        ((xMin / h xMin + ∫ z in xMin..X 0 ω, 1 / h z : ℝ) : EReal) := by
  let S : Set ℝ := insert xMin {x : ℝ | xMin ≤ x ∧
    ∃ (t : ℕ) (ω : Ω), (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω ∧ X t ω = x}
  exact varDrift_unbounded hX hX_int hxMin (convex_convexHull ℝ S).ordConnected
    (subset_convexHull ℝ S (Set.mem_insert xMin _))
    (fun t ↦ ae_of_all P fun ω ht hx ↦
      subset_convexHull ℝ S (Set.mem_insert_of_mem xMin ⟨hx, t, ω, ht, rfl⟩))
    hX0 hnonneg hh_mono hh_pos hdrift

/-! ### Upper variable drift, unbounded, hitting target -/

/-- General-filtration unbounded upper variable drift theorem for hitting `(-∞, xMin]`
(`xMin ≥ 0`): if `X` is strongly adapted to `ℱ`, integrable at each step, satisfies `X_t ≥ xMin`
a.s. for `t ≤ T := hittingAfter X (Set.Iic xMin) 0`, takes values in an order-connected set `D`
containing `xMin`, and satisfies `X_t - P[X_{t+1} | ℱ_t] ≥ h(X_t)` on `{t < T}`, then
`(P⁻[T | ℱ_0] ω : EReal) ≤ ∫ z in xMin..X 0 ω, 1 / h z` almost surely. -/
theorem varDrift_unbounded_hitting_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 ≤ xMin)
    {D : Set ℝ} (hD_ord : Set.OrdConnected D) (hxMin_mem : xMin ∈ D)
    (hD_range : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω → xMin ≤ X t ω → X t ω ∈ D)
    (hge : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω → xMin ≤ X t ω)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic xMin) 0 ω →
        h (X t ω) ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic xMin) 0 ω') | ℱ 0] ω : EReal) ≤
        ((∫ z in xMin..X 0 ω, 1 / h z : ℝ) : EReal) := by
  let T : Ω → ℕ∞ := hittingAfter X (Set.Iic xMin) 0
  have hT : IsStoppingTime ℱ T := hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      X t ω ∈ D ∧ xMin ≤ X t ω ∧
        (X t ω - X (t + 1) ω) / h (X t ω) ≤
          hittingTargetPotential D xMin h (X t ω) -
            hittingTargetPotential D xMin h (X (t + 1) ω) := by
    intro t
    filter_upwards [hD_range t, hD_range (t + 1), hge t, hge (t + 1)]
      with ω hDt hDt1 hget hget1 hlt
    have hle_t : (t : ℕ∞) ≤ T ω := le_of_lt hlt
    have hle_succ : ((t + 1 : ℕ) : ℕ∞) ≤ T ω := by
      cases hTw : T ω with
      | top => exact le_top
      | coe k =>
        rw [hTw] at hlt
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt))
    have hx_ge : xMin ≤ X t ω := hget hle_t
    have hy_ge : xMin ≤ X (t + 1) ω := hget1 hle_succ
    have hxD : X t ω ∈ D := hDt hle_t hx_ge
    have hyD : X (t + 1) ω ∈ D := hDt1 hle_succ hy_ge
    exact ⟨hxD, hx_ge, hittingTargetPotential_sub_ge hD_ord hxMin_mem hh_mono hh_pos
      hxD hx_ge hyD hy_ge⟩
  have hbound := varDrift_stoppingTime_of_potential hX hX_int hT hD_ord hxMin_mem hh_mono hh_pos
    (measurable_hittingTargetPotential hD_ord hxMin_mem hh_mono hh_pos)
    (hittingTargetPotential_nonneg hD_ord hxMin_mem hh_mono hh_pos)
    (hittingTargetPotential_le_abs_div hD_ord hxMin hxMin_mem hh_mono hh_pos)
    hstep hdrift
  filter_upwards [hbound, hge 0, hD_range 0] with ω hω hge0 hD0
  have h0_le : ((0 : ℕ) : ℕ∞) ≤ T ω := by simp
  have hx0 : xMin ≤ X 0 ω := hge0 h0_le
  have hmem0 : X 0 ω ∈ D ∩ Set.Ici xMin := ⟨hD0 h0_le hx0, hx0⟩
  have hg0 : hittingTargetPotential D xMin h (X 0 ω) = ∫ z in xMin..X 0 ω, 1 / h z :=
    Set.indicator_of_mem hmem0 _
  rw [hg0] at hω
  exact hω

/-- Unbounded upper variable drift theorem (hitting target) wrt the natural filtration of `X`,
with `xMin ∈ D` explicitly included so that `[xMin, X 0 ω] ⊆ D`. -/
theorem varDrift_unbounded_hitting {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 ≤ xMin)
    {D : Set ℝ} (hD_ord : Set.OrdConnected D) (hxMin_mem : xMin ∈ D)
    (hD_range : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω → xMin ≤ X t ω → X t ω ∈ D)
    (hge : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω → xMin ≤ X t ω)
    {h : ℝ → ℝ} (hh_mono : MonotoneOn h D) (hh_pos : ∀ x ∈ D, 0 < h x)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic xMin) 0 ω →
        h (X t ω) ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic xMin) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        ((∫ z in xMin..X 0 ω, 1 / h z : ℝ) : EReal) := by
  rw [← natural_filtration_zero_eq_comap hX]
  exact varDrift_unbounded_hitting_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hxMin
    hD_ord hxMin_mem hD_range hge hh_mono hh_pos hdrift

/-- Specialization of `varDrift_unbounded_hitting` to the smallest real interval containing `xMin`
and all values `x ≥ xMin` attained by `X_t` for `t ≤ hittingAfter X (Set.Iic xMin) 0`. -/
theorem varDrift_unbounded_hitting_smallestInterval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 ≤ xMin)
    (hge : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω → xMin ≤ X t ω)
    {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (convexHull ℝ (insert xMin {x : ℝ | xMin ≤ x ∧
      ∃ (t : ℕ) (ω : Ω),
        (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω ∧ X t ω = x})))
    (hh_pos : ∀ x ∈ convexHull ℝ (insert xMin {x : ℝ | xMin ≤ x ∧
      ∃ (t : ℕ) (ω : Ω),
        (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω ∧ X t ω = x}), 0 < h x)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic xMin) 0 ω →
        h (X t ω) ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic xMin) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        ((∫ z in xMin..X 0 ω, 1 / h z : ℝ) : EReal) := by
  let S : Set ℝ := insert xMin {x : ℝ | xMin ≤ x ∧
    ∃ (t : ℕ) (ω : Ω), (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω ∧ X t ω = x}
  exact varDrift_unbounded_hitting hX hX_int hxMin (convex_convexHull ℝ S).ordConnected
    (subset_convexHull ℝ S (Set.mem_insert xMin _))
    (fun t ↦ ae_of_all P fun ω ht hx ↦
      subset_convexHull ℝ S (Set.mem_insert_of_mem xMin ⟨hx, t, ω, ht, rfl⟩))
    hge hh_mono hh_pos hdrift

/-! ### Genuine-carrier domain counterexamples (`xMin ∈ D` necessity) -/

/-- Process on `ℕ → Bool` starting at `2` and jumping at step `1` into `{0, 1 / 2}`, crossing
strictly below `xMin = 1` without visiting `1`. -/
def jumpAcrossProcess : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 2
  | t + 1, ω => if ω t then 0 else 1 / 2

/-- Unfolding identity for `jumpAcrossProcess`. -/
theorem jumpAcrossProcess_def (t : ℕ) (ω : ℕ → Bool) :
    jumpAcrossProcess t ω =
      match t with
      | 0 => 2
      | s + 1 => if ω s then 0 else 1 / 2 := by
  cases t <;> rfl

@[simp, grind =]
theorem jumpAcrossProcess_zero (ω : ℕ → Bool) : jumpAcrossProcess 0 ω = 2 := by
  rw [jumpAcrossProcess_def]

@[simp, grind =]
theorem jumpAcrossProcess_succ (t : ℕ) (ω : ℕ → Bool) :
    jumpAcrossProcess (t + 1) ω = if ω t then 0 else 1 / 2 := by
  rw [jumpAcrossProcess_def]

/-- Strong measurability of each step of `jumpAcrossProcess`. -/
theorem stronglyMeasurable_jumpAcrossProcess (t : ℕ) :
    StronglyMeasurable (jumpAcrossProcess t) := by
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ s =>
    have heq : jumpAcrossProcess (s + 1) =
        Set.piecewise {ω : ℕ → Bool | ω s = true} (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1 / 2) := by
      ext ω
      cases h : ω s <;> simp [Set.piecewise, h]
    rw [heq]
    exact (Measurable.piecewise (measurableSet_eq_fun (measurable_pi_apply s) measurable_const)
      measurable_const measurable_const).stronglyMeasurable

/-- Integrability of each step of `jumpAcrossProcess` under any finite measure. -/
theorem integrable_jumpAcrossProcess {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ] (t : ℕ) :
    Integrable (jumpAcrossProcess t) μ := by
  refine Integrable.of_bound (stronglyMeasurable_jumpAcrossProcess t).aestronglyMeasurable 2
    (ae_of_all μ fun ω ↦ ?_)
  cases t with
  | zero => norm_num
  | succ s =>
    simp only [jumpAcrossProcess_succ]
    split_ifs <;> norm_num

/-- Counterexample on `bernoulliSeqMeasure (1 / 2)` showing that if `xMin ∈ D` is omitted from
`varDrift_unbounded` and `D` is taken to be the smallest real interval containing all values
`x ≥ xMin` visited by `X_t` (`t ≤ T`), then `D = {2}` does not contain `xMin = 1`, all standing and
local hypotheses hold for `h z = if z < 2 then 10 else 1`, yet the variable drift bound fails. -/
theorem varDrift_belowTarget_counterexample_without_xMin_mem :
    let P : Measure (ℕ → Bool) := bernoulliSeqMeasure (1 / 2) (by norm_num)
    let D_raw : Set ℝ := convexHull ℝ {x : ℝ | (1 : ℝ) ≤ x ∧
      ∃ (t : ℕ) (ω : ℕ → Bool),
        (t : ℕ∞) ≤ hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω ∧
          jumpAcrossProcess t ω = x}
    let h : ℝ → ℝ := fun z ↦ if z < 2 then 10 else 1
    (∀ ω, hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω = 1) ∧
    (∀ ω, (1 : ℝ) ≤ jumpAcrossProcess 0 ω) ∧
    (∀ t ω, 0 ≤ jumpAcrossProcess t ω) ∧
    D_raw = {(2 : ℝ)} ∧
    (1 : ℝ) ∉ D_raw ∧
    MonotoneOn h D_raw ∧
    (∀ x ∈ D_raw, 0 < h x) ∧
    (∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω →
        h (jumpAcrossProcess t ω) ≤
          jumpAcrossProcess t ω -
            P[jumpAcrossProcess (t + 1) |
              Filtration.natural jumpAcrossProcess stronglyMeasurable_jumpAcrossProcess t] ω) ∧
    ¬ (∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω') |
          MeasurableSpace.comap (jumpAcrossProcess 0) inferInstance] ω : EReal) ≤
        ((1 / h 1 + ∫ z in (1 : ℝ)..jumpAcrossProcess 0 ω, 1 / h z : ℝ) : EReal)) := by
  intro P D_raw h
  have hhit : ∀ ω, hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω = 1 := fun ω ↦ by
    have hmem1 : jumpAcrossProcess 1 ω ∈ Set.Iio (1 : ℝ) := by
      simp only [jumpAcrossProcess_succ, Set.mem_Iio]; split_ifs <;> norm_num
    have hle1 : hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω ≤ (1 : ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le 1) hmem1
    have hnot0 :
        ¬ hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω ≤ ((0 : ℕ) : WithTop ℕ) := by
      intro hle0
      obtain ⟨j, hj, hj_lt⟩ := (hittingAfter_le_iff (i := 0)).mp hle0
      rcases le_antisymm hj.2 hj.1 with rfl
      simp only [jumpAcrossProcess_zero, Set.mem_Iio] at hj_lt
      linarith
    have hne_top : hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hle1
    lift hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω to ℕ using hne_top with k hk
    have hk1 : k ≤ 1 := WithTop.coe_le_coe.mp hle1
    have hk0 : ¬ k ≤ 0 := fun h0 ↦ hnot0 (WithTop.coe_le_coe.mpr h0)
    have hkeq : k = 1 := by omega
    simp [hkeq]
  have hS : {x : ℝ | (1 : ℝ) ≤ x ∧ ∃ (t : ℕ) (ω : ℕ → Bool),
      (t : ℕ∞) ≤ hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω ∧
        jumpAcrossProcess t ω = x} = {(2 : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ hx ▸ ⟨by norm_num, 0, fun _ ↦ false, by simpa using zero_le, rfl⟩⟩
    rintro ⟨hx1, t, ω, ht, rfl⟩
    rcases t with _ | t
    · rfl
    · have hlt1 : jumpAcrossProcess (t + 1) ω < 1 := by
        simp only [jumpAcrossProcess_succ]; split_ifs <;> norm_num
      linarith
  have hDraw : D_raw = {(2 : ℝ)} := by
    change convexHull ℝ _ = {(2 : ℝ)}; rw [hS, convexHull_singleton]
  refine ⟨hhit, fun _ ↦ by simp, ?_, hDraw, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω
    cases t with
    | zero => norm_num
    | succ s => simp only [jumpAcrossProcess_succ]; split_ifs <;> norm_num
  · rw [hDraw, Set.mem_singleton_iff]; norm_num
  · rw [hDraw]; intro x hx y hy _; rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  · intro x hx; rw [hDraw, Set.mem_singleton_iff] at hx; subst hx; simp [h]
  · intro t
    rcases t with _ | s
    · have hle_half : ∀ᵐ ω ∂P,
          P[jumpAcrossProcess 1 |
            Filtration.natural jumpAcrossProcess stronglyMeasurable_jumpAcrossProcess 0] ω ≤
              1 / 2 := by
        refine condExp_le_nonneg_const (by norm_num) (ae_of_all P fun ω ↦ ?_)
        simp only [jumpAcrossProcess_succ]; split_ifs <;> norm_num
      filter_upwards [hle_half] with ω hω _
      have hh2 : h (jumpAcrossProcess 0 ω) = 1 := by simp [h]
      rw [hh2, jumpAcrossProcess_zero]; linarith
    · refine ae_of_all P fun ω hlt ↦ ?_
      rw [hhit ω] at hlt
      exact False.elim (not_lt_of_ge
        (WithTop.coe_le_coe.mpr (Nat.le_add_left 1 s) : (1 : ℕ∞) ≤ (s + 1 : ℕ)) hlt)
  · intro hae
    have hm : MeasurableSpace.comap (jumpAcrossProcess 0) inferInstance ≤
        (inferInstance : MeasurableSpace (ℕ → Bool)) :=
      (stronglyMeasurable_jumpAcrossProcess 0).measurable.comap_le
    have hT_eq : (fun ω' : ℕ → Bool ↦
        ENat.toENNReal (hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω')) =
          fun _ ↦ (1 : ℝ≥0∞) := funext fun ω' ↦ by rw [hhit ω']; exact ENat.toENNReal_one
    have hcond : P⁻[fun ω' ↦
          ENat.toENNReal (hittingAfter jumpAcrossProcess (Set.Iio (1 : ℝ)) 0 ω') |
        MeasurableSpace.comap (jumpAcrossProcess 0) inferInstance] = fun _ ↦ (1 : ℝ≥0∞) := by
      rw [hT_eq]; exact condLExp_const hm P 1
    have hint_eq : ∫ z in (1 : ℝ)..2, 1 / h z = 1 / 10 := by
      have hcongr : ∫ z in (1 : ℝ)..2, 1 / h z = ∫ _ in (1 : ℝ)..2, (1 / 10 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun z hz ↦ by simp [h, hz.2]
      rw [hcongr, intervalIntegral.integral_const]; norm_num
    obtain ⟨ω, hω⟩ := hae.exists
    rw [hcond, jumpAcrossProcess_zero, hint_eq] at hω
    have hh1 : 1 / h 1 + (1 / 10 : ℝ) = 1 / 5 := by simp only [h]; norm_num
    have h1_ereal : ((1 : ℝ≥0∞) : EReal) = ((1 : ℝ) : EReal) := rfl
    rw [hh1, h1_ereal, EReal.coe_le_coe_iff] at hω
    norm_num at hω

/-- Process on `ℕ → Bool` starting at `2` and contracting strictly above `1` via `(x + 1) / 2`
(when `ω t = true`) or `(3 * x + 1) / 4` (when `ω t = false`), never reaching `xMin = 0`. -/
def asymptoteAboveZeroProcess : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 2
  | t + 1, ω =>
    if ω t then (asymptoteAboveZeroProcess t ω + 1) / 2
    else (3 * asymptoteAboveZeroProcess t ω + 1) / 4

/-- Unfolding identity for `asymptoteAboveZeroProcess`. -/
theorem asymptoteAboveZeroProcess_def (t : ℕ) (ω : ℕ → Bool) :
    asymptoteAboveZeroProcess t ω =
      match t with
      | 0 => 2
      | s + 1 =>
        if ω s then (asymptoteAboveZeroProcess s ω + 1) / 2
        else (3 * asymptoteAboveZeroProcess s ω + 1) / 4 := by
  cases t <;> rfl

@[simp, grind =]
theorem asymptoteAboveZeroProcess_zero (ω : ℕ → Bool) :
    asymptoteAboveZeroProcess 0 ω = 2 := by rw [asymptoteAboveZeroProcess_def]

@[simp, grind =]
theorem asymptoteAboveZeroProcess_succ (t : ℕ) (ω : ℕ → Bool) :
    asymptoteAboveZeroProcess (t + 1) ω =
      if ω t then (asymptoteAboveZeroProcess t ω + 1) / 2
      else (3 * asymptoteAboveZeroProcess t ω + 1) / 4 := by rw [asymptoteAboveZeroProcess_def]

private lemma asymptoteAboveZeroProcess_mem_Ioc (t : ℕ) (ω : ℕ → Bool) :
    1 < asymptoteAboveZeroProcess t ω ∧ asymptoteAboveZeroProcess t ω ≤ 2 := by
  induction t with
  | zero => simp
  | succ s ih =>
    simp only [asymptoteAboveZeroProcess_succ]; split_ifs <;> constructor <;> linarith [ih.1, ih.2]

private def asymptoteStep : ℝ × Bool → ℝ :=
  fun z ↦ if z.2 then (z.1 + 1) / 2 else (3 * z.1 + 1) / 4

private lemma measurable_asymptoteStep : Measurable asymptoteStep := by
  have heq : asymptoteStep = Set.piecewise {z : ℝ × Bool | z.2 = true}
      (fun z ↦ (z.1 + 1) / 2) (fun z ↦ (3 * z.1 + 1) / 4) := by
    ext ⟨x, b⟩; cases b <;> rfl
  rw [heq]
  exact Measurable.piecewise (measurable_snd (measurableSet_singleton true))
    (by fun_prop) (by fun_prop)

private lemma measurable_blockSigma_asymptoteAboveZeroProcess (t : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iio t)]
      (asymptoteAboveZeroProcess t) := by
  induction t with
  | zero =>
    rw [funext asymptoteAboveZeroProcess_zero]
    exact measurable_const
  | succ s ih =>
    have hXs :
        Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iio (s + 1))]
          (asymptoteAboveZeroProcess s) :=
      ih.mono (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Nat.le_succ s))) le_rfl
    have hωs :
        Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iio (s + 1))]
          (fun ω : ℕ → Bool ↦ ω s) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ω : ℕ → Bool) ↦ ω i) (Set.mem_Iio.mpr (Nat.lt_succ_self s))
    have heq : asymptoteAboveZeroProcess (s + 1) =
        fun ω ↦ asymptoteStep (asymptoteAboveZeroProcess s ω, ω s) :=
      funext fun ω ↦ by simp [asymptoteStep]
    rw [heq]
    exact measurable_asymptoteStep.comp (hXs.prodMk hωs)

/-- Strong measurability of each step of `asymptoteAboveZeroProcess`. -/
theorem stronglyMeasurable_asymptoteAboveZeroProcess (t : ℕ) :
    StronglyMeasurable (asymptoteAboveZeroProcess t) :=
  ((measurable_blockSigma_asymptoteAboveZeroProcess t).mono
    (TauCeti.Probability.blockSigma_le (Set.Iio t) fun i _ ↦ measurable_pi_apply i)
    le_rfl).stronglyMeasurable

/-- Integrability of each step of `asymptoteAboveZeroProcess` under any finite measure. -/
theorem integrable_asymptoteAboveZeroProcess {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ] (t : ℕ) :
    Integrable (asymptoteAboveZeroProcess t) μ := by
  refine Integrable.of_bound (stronglyMeasurable_asymptoteAboveZeroProcess t).aestronglyMeasurable 2
    (ae_of_all μ fun ω ↦ ?_)
  have hb := asymptoteAboveZeroProcess_mem_Ioc t ω
  rw [Real.norm_of_nonneg (by linarith [hb.1])]; exact hb.2

/-- Counterexample on `bernoulliSeqMeasure (1 / 2)` showing that if `xMin ∈ D` is omitted from
`varDrift_unbounded_hitting` and `D` is taken to be the smallest real interval containing all
values `x ≥ xMin` visited by `X_t` (`t ≤ T`), then `D = (1, 2]` is disjoint from `[0, 1]`, all
standing and local hypotheses hold for `h z = if 1 < z then 3 * (z - 1) / 8 else 1`, `1 / h` fails
to be interval-integrable on `0..2`, and the variable drift hitting-time bound fails (`⊤ ≤ r`). -/
theorem varDrift_hittingTarget_counterexample_without_xMin_mem :
    let P : Measure (ℕ → Bool) := bernoulliSeqMeasure (1 / 2) (by norm_num)
    let D_raw : Set ℝ := convexHull ℝ {x : ℝ | (0 : ℝ) ≤ x ∧
      ∃ (t : ℕ) (ω : ℕ → Bool),
        (t : ℕ∞) ≤ hittingAfter asymptoteAboveZeroProcess (Set.Iic (0 : ℝ)) 0 ω ∧
          asymptoteAboveZeroProcess t ω = x}
    let h : ℝ → ℝ := fun z ↦ if 1 < z then 3 * (z - 1) / 8 else 1
    (∀ t ω, 1 < asymptoteAboveZeroProcess t ω ∧ asymptoteAboveZeroProcess t ω ≤ 2) ∧
    (∀ ω, hittingAfter asymptoteAboveZeroProcess (Set.Iic (0 : ℝ)) 0 ω = ⊤) ∧
    (∀ t ω, (0 : ℝ) ≤ asymptoteAboveZeroProcess t ω) ∧
    D_raw = Set.Ioc 1 2 ∧
    (0 : ℝ) ∉ D_raw ∧
    Disjoint (Set.Icc 0 1) D_raw ∧
    MonotoneOn h D_raw ∧
    (∀ x ∈ D_raw, 0 < h x) ∧
    (∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter asymptoteAboveZeroProcess (Set.Iic (0 : ℝ)) 0 ω →
        h (asymptoteAboveZeroProcess t ω) ≤
          asymptoteAboveZeroProcess t ω -
            P[asymptoteAboveZeroProcess (t + 1) |
              Filtration.natural asymptoteAboveZeroProcess
                stronglyMeasurable_asymptoteAboveZeroProcess t] ω) ∧
    ¬ IntervalIntegrable (fun z ↦ 1 / h z) volume 0 2 ∧
    ¬ (∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter asymptoteAboveZeroProcess (Set.Iic (0 : ℝ)) 0 ω') |
          MeasurableSpace.comap (asymptoteAboveZeroProcess 0) inferInstance] ω : EReal) ≤
        ((∫ z in (0 : ℝ)..asymptoteAboveZeroProcess 0 ω, 1 / h z : ℝ) : EReal)) := by
  intro P D_raw h
  have hhit : ∀ ω, hittingAfter asymptoteAboveZeroProcess (Set.Iic (0 : ℝ)) 0 ω = ⊤ := fun ω ↦ by
    rw [hittingAfter_eq_top_iff]
    intro j _ hj; linarith [(asymptoteAboveZeroProcess_mem_Ioc j ω).1, Set.mem_Iic.mp hj]
  let S_raw : Set ℝ := {x : ℝ | (0 : ℝ) ≤ x ∧ ∃ (t : ℕ) (ω : ℕ → Bool),
    (t : ℕ∞) ≤ hittingAfter asymptoteAboveZeroProcess (Set.Iic (0 : ℝ)) 0 ω ∧
      asymptoteAboveZeroProcess t ω = x}
  have hall_true : ∀ t : ℕ, asymptoteAboveZeroProcess t (fun _ ↦ true) = 1 + (1 / 2 : ℝ) ^ t := by
    intro t; induction t with
    | zero => simp only [asymptoteAboveZeroProcess_zero, pow_zero]; norm_num
    | succ s ih => simp only [asymptoteAboveZeroProcess_succ, ↓reduceIte, ih]; ring
  have hmem_true : ∀ t : ℕ, 1 + (1 / 2 : ℝ) ^ t ∈ S_raw := fun t ↦
    ⟨by positivity, t, fun _ ↦ true, by rw [hhit]; exact le_top, hall_true t⟩
  have hDraw : D_raw = Set.Ioc 1 2 := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_Ioc 1 2)
      rintro x ⟨_, t, ω, _, rfl⟩; exact asymptoteAboveZeroProcess_mem_Ioc t ω
    · intro x hx
      obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx.1) (by norm_num : (1 / 2 : ℝ) < 1)
      have ha_mem : 1 + (1 / 2 : ℝ) ^ t ∈ D_raw := subset_convexHull ℝ S_raw (hmem_true t)
      have hb_mem : (2 : ℝ) ∈ D_raw := by
        convert subset_convexHull ℝ S_raw (hmem_true 0) using 1; norm_num
      exact (convex_convexHull ℝ S_raw).ordConnected.out ha_mem hb_mem ⟨by linarith, hx.2⟩
  refine ⟨asymptoteAboveZeroProcess_mem_Ioc, hhit,
    fun t ω ↦ by linarith [(asymptoteAboveZeroProcess_mem_Ioc t ω).1], hDraw, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hDraw]; simp
  · rw [hDraw]; exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  · rw [hDraw]; intro x hx y hy hxy; simp only [h, ite_eq_left hx.1, ite_eq_left hy.1]; linarith
  · intro x hx; rw [hDraw] at hx; simp only [h, ite_eq_left hx.1]; linarith [hx.1]
  · intro t
    let ℱ := Filtration.natural asymptoteAboveZeroProcess
      stronglyMeasurable_asymptoteAboveZeroProcess
    let Z : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
    have hZ_indep : iIndepFun Z P := by
      change iIndepFun Z (bernoulliSeqMeasure (1 / 2) _)
      rw [bernoulliSeqMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _
    have hℱ_le : ℱ t ≤ TauCeti.Probability.blockSigma Z (Set.Iio t) :=
      iSup₂_le fun j hj ↦ ((measurable_blockSigma_asymptoteAboveZeroProcess j).mono
        (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hj)) le_rfl).comap_le
    have hindep_blocks :
        Indep (TauCeti.Probability.blockSigma Z {t})
          (TauCeti.Probability.blockSigma Z (Set.Iio t)) P :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep (fun i ↦ measurable_pi_apply i)
        (Set.disjoint_singleton_left.mpr Set.self_notMem_Iio)
    have hindep : Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance)
        (ℱ t) P :=
      indep_of_indep_of_le hindep_blocks
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton t)).comap_le
        hℱ_le
    have hX_meas_ℱ : Measurable[ℱ t] (asymptoteAboveZeroProcess t) :=
      (Filtration.stronglyAdapted_natural
        stronglyMeasurable_asymptoteAboveZeroProcess t).measurable
    have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (ℱ.le t) hX_meas_ℱ (measurable_pi_apply t) hindep measurable_asymptoteStep.stronglyMeasurable
      (integrable_asymptoteAboveZeroProcess (t + 1))
    filter_upwards [hce] with ω hω _
    have hmap : P.map (fun ω' : ℕ → Bool ↦ ω' t) = ProbabilityTheory.bernoulliMeasure true false
        ⟨((1 / 2 : ℝ≥0) : ℝ), (1 / 2 : ℝ≥0).2, by norm_num⟩ :=
      bernoulliSeqMeasure_map_eval (1 / 2) (by norm_num) t
    have hint_eval : ∫ y, asymptoteStep (asymptoteAboveZeroProcess t ω, y)
          ∂(P.map (fun ω' : ℕ → Bool ↦ ω' t)) = (5 * asymptoteAboveZeroProcess t ω + 3) / 8 := by
      rw [hmap, ProbabilityTheory.integral_bernoulliMeasure]
      simp only [asymptoteStep, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; norm_num; ring
    have hgt1 : 1 < asymptoteAboveZeroProcess t ω := (asymptoteAboveZeroProcess_mem_Ioc t ω).1
    have hh_val : h (asymptoteAboveZeroProcess t ω) =
        3 * (asymptoteAboveZeroProcess t ω - 1) / 8 := by simp [h, hgt1]
    have hce_ω : P[asymptoteAboveZeroProcess (t + 1) | ℱ t] ω =
        (5 * asymptoteAboveZeroProcess t ω + 3) / 8 := hω.trans hint_eval
    rw [hh_val, hce_ω]; linarith
  · intro hint
    have h1_mem : (1 : ℝ) ∈ Set.uIcc (0 : ℝ) 2 := by
      rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
    have hmul : IntervalIntegrable (fun z ↦ (3 / 8 : ℝ) * (1 / h z)) volume 1 2 :=
      (((IntervalIntegrable.trans_iff h1_mem).mp hint).2).const_mul (3 / 8)
    have hinv : IntervalIntegrable (fun z : ℝ ↦ (z - 1)⁻¹) volume 1 2 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hmul ⊢
      refine hmul.congr_fun (fun z hz ↦ ?_) measurableSet_Ioc
      simp only [h, ite_eq_left hz.1]; field_simp [sub_ne_zero.mpr hz.1.ne']
    rw [intervalIntegrable_sub_inv_iff, Set.uIcc_of_le (by norm_num)] at hinv
    rcases hinv with heq | hnotmem
    · norm_num at heq
    · exact hnotmem ⟨le_rfl, by norm_num⟩
  · intro hae
    have hm : MeasurableSpace.comap (asymptoteAboveZeroProcess 0) inferInstance ≤
        (inferInstance : MeasurableSpace (ℕ → Bool)) :=
      (stronglyMeasurable_asymptoteAboveZeroProcess 0).measurable.comap_le
    have hT_eq : (fun ω' : ℕ → Bool ↦
        ENat.toENNReal (hittingAfter asymptoteAboveZeroProcess (Set.Iic (0 : ℝ)) 0 ω')) =
          fun _ ↦ (⊤ : ℝ≥0∞) := funext fun ω' ↦ by rw [hhit ω']; rfl
    have hcond : P⁻[fun ω' ↦
          ENat.toENNReal (hittingAfter asymptoteAboveZeroProcess (Set.Iic (0 : ℝ)) 0 ω') |
        MeasurableSpace.comap (asymptoteAboveZeroProcess 0) inferInstance] =
          fun _ ↦ (⊤ : ℝ≥0∞) := by rw [hT_eq]; exact condLExp_const hm P ⊤
    obtain ⟨ω, hω⟩ := hae.exists
    rw [hcond] at hω
    exact not_le_of_gt (EReal.coe_lt_top _) hω

end Papers.arxiv_1805_09415

end
