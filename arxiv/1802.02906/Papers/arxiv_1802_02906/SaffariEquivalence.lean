module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Improved results on the
   oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle",
   arXiv:1802.02906, https://arxiv.org/abs/1802.02906, DOI: https://doi.org/10.1090/proc/14490.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1802_02906.CircleMeans
public import Papers.arxiv_1802_02906.DyadicNodes

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Equivalence of $L^q$-Mean Asymptotics and Uniform Squared-Modulus Distribution

This module formalizes the `"Equivalently, we have ..."` clause of Saffari's Conjecture (Section 1,
Conjecture 1.1, `main.tex`, lines 124–135) of Tamás Erdélyi, *Improved results on the oscillation
of the modulus of the Rudin-Shapiro polynomials on the unit circle* (`arXiv:1802.02906`), proved
unconditionally from standard Lean axioms without invoking Rodgers's equidistribution theorem:
- **General Portmanteau / Weierstrass moment equivalence on $[0, 1]$**:
  `tendsto_rpow_average_iff_tendsto_volume_Icc` and non-tautology witnesses
  `not_tendsto_rpow_average_const_half`, `not_tendsto_volume_Icc_const_half`.
- **General polynomial $L^q$-mean vs. squared-modulus distribution on $K = \mathbb{R} /
  2\pi\mathbb{Z}$**: `circleLpNorm_isEquivalent_iff_tendsto_volume_addCircle` and
  `circleLqMean_isEquivalent_iff_tendsto_volume_addCircle`.
- **Specialization to Rudin–Shapiro polynomials $P_k$ and $Q_k$ (`main.tex`, lines 124–135)**:
  `volume_addCircle_rsModSqP_mem_eq_Q`, `conjecture_1_1_equiv_P`, `conjecture_1_1_equiv_Q`,
  `conjecture_1_1_equiv`, `conjecture_1_1_circleLqMean_equiv_P`,
  `conjecture_1_1_circleLqMean_equiv_Q`, and `conjecture_1_1_circleLqMean_equiv`.
-/

public section

noncomputable section

open scoped Polynomial Real ENNReal Asymptotics

namespace Papers.arxiv_1802_02906

open MeasureTheory Polynomial Set

local instance instFactTwoPiPosSaffariEquiv : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Portmanteau / Weierstrass Moment Equivalence on $[0, 1]$ -/

section MomentDistributionEquivalence

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def saffariTent (α β δ r : ℝ) : ℝ :=
  max 0 (min 1 (min ((r - (α - δ)) / δ) ((β + δ - r) / δ)))

private lemma continuous_saffariTent (α β δ : ℝ) : Continuous (saffariTent α β δ) := by
  rw [show saffariTent α β δ = fun r ↦
    max 0 (min 1 (min ((r - (α - δ)) / δ) ((β + δ - r) / δ))) from rfl]
  fun_prop

private lemma saffariTent_eq_one_of_mem_Icc {α β δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Icc α β) :
    saffariTent α β δ r = 1 := by
  rw [saffariTent, min_eq_left (le_min ((one_le_div hδ).mpr (by linarith [hr.1]))
    ((one_le_div hδ).mpr (by linarith [hr.2]))), max_eq_right zero_le_one]

private lemma saffariTent_eq_zero_of_notMem_Ioo {α β δ r : ℝ} (hδ : 0 < δ)
    (hr : r ∉ Ioo (α - δ) (β + δ)) : saffariTent α β δ r = 0 := by
  have hle : min ((r - (α - δ)) / δ) ((β + δ - r) / δ) ≤ 0 := by
    rcases le_or_gt r (α - δ) with h1 | h1
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (by linarith [not_lt.mp fun hlt ↦ hr ⟨h1, hlt⟩]) hδ.le)
  rw [saffariTent, max_eq_left ((min_le_right _ _).trans hle)]

private lemma integral_saffariTent_le {α β δ : ℝ} (hαβ : α ≤ β) (hδ : 0 < δ) :
    ∫ u in (0 : ℝ)..1, saffariTent α β δ u ≤ β - α + 2 * δ := by
  have hint1 : IntegrableOn (saffariTent α β δ) (Ioc 0 1) volume :=
    (continuous_saffariTent α β δ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn ((Icc (α - δ) (β + δ)).indicator fun _ ↦ (1 : ℝ)) (Ioc 0 1) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator isClosed_Icc.measurableSet
  calc ∫ u in (0 : ℝ)..1, saffariTent α β δ u
      = ∫ u in Ioc (0 : ℝ) 1, saffariTent α β δ u := intervalIntegral.integral_of_le zero_le_one
    _ ≤ ∫ u in Ioc (0 : ℝ) 1, (Icc (α - δ) (β + δ)).indicator (fun _ ↦ (1 : ℝ)) u :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun u _ ↦ by
          by_cases hu : u ∈ Icc (α - δ) (β + δ)
          · rw [indicator_of_mem hu]; exact max_le zero_le_one (min_le_left _ _)
          · rw [indicator_of_notMem hu]
            exact (saffariTent_eq_zero_of_notMem_Ioo hδ fun h ↦ hu (Ioo_subset_Icc_self h)).le
    _ = (volume (Ioc (0 : ℝ) 1 ∩ Icc (α - δ) (β + δ))).toReal := by
        rw [setIntegral_indicator isClosed_Icc.measurableSet, setIntegral_const, smul_eq_mul,
          mul_one, measureReal_def]
    _ ≤ (volume (Icc (α - δ) (β + δ))).toReal :=
        ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
          (measure_mono inter_subset_right)
    _ = β - α + 2 * δ := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

private lemma le_integral_saffariTent_inner {α β δ : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (hδ : 0 < δ) (hgap : 2 * δ < β - α) :
    β - α - 2 * δ ≤ ∫ u in (0 : ℝ)..1, saffariTent (α + δ) (β - δ) δ u := by
  have hsub : Icc (α + δ) (β - δ) ⊆ Ioc 0 1 := fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  calc β - α - 2 * δ
      = (volume (Icc (α + δ) (β - δ))).toReal := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    _ = ∫ u in Icc (α + δ) (β - δ), saffariTent (α + δ) (β - δ) δ u := by
        symm; rw [setIntegral_congr_fun isClosed_Icc.measurableSet fun u hu ↦
          saffariTent_eq_one_of_mem_Icc hδ hu, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]
    _ ≤ ∫ u in Ioc (0 : ℝ) 1, saffariTent (α + δ) (β - δ) δ u :=
        setIntegral_mono_set
          ((continuous_saffariTent (α + δ) (β - δ) δ).continuousOn.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _) hsub.eventuallySubset
    _ = ∫ u in (0 : ℝ)..1, saffariTent (α + δ) (β - δ) δ u :=
        (intervalIntegral.integral_of_le zero_le_one).symm

private lemma toReal_volume_Ico_eq_integral_ind {S : Set ℝ} (hS : MeasurableSet S) :
    (volume (Ico (0 : ℝ) (2 * Real.pi) ∩ S)).toReal =
      ∫ t in (0 : ℝ)..(2 * Real.pi), S.indicator (fun _ ↦ (1 : ℝ)) t := by
  have hae : Ico (0 : ℝ) (2 * Real.pi) ∩ S =ᵐ[volume] Ioc (0 : ℝ) (2 * Real.pi) ∩ S :=
    Ico_ae_eq_Ioc.inter Filter.EventuallyEqSet.rfl
  rw [measure_congr hae, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma intervalIntegrable_ind_Ioc {S : Set ℝ} (hS : MeasurableSet S) :
    IntervalIntegrable (S.indicator (fun _ ↦ (1 : ℝ))) volume 0 (2 * Real.pi) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hS)

private lemma tendsto_average_continuousOn_of_nat_moments {w : ℕ → ℝ → ℝ}
    (hw_cont : ∀ k, Continuous (w k)) (hw_mem : ∀ k t, w k t ∈ Icc (0 : ℝ) 1)
    (hmom : ∀ n : ℕ, Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (w k t) ^ n)
      Filter.atTop (nhds (((n : ℝ) + 1)⁻¹)))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    Filter.Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g (w k t))
      Filter.atTop (nhds (∫ s in (0 : ℝ)..1, g s)) := by
  have hpoly : ∀ p : ℝ[X], Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), p.eval (w k t))
      Filter.atTop (nhds (∫ s in (0 : ℝ)..1, p.eval s)) := fun p ↦ by
    have hlhs : ∀ k : ℕ, (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), p.eval (w k t) =
        ∑ i ∈ p.support, p.coeff i *
          ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (w k t) ^ i) := fun k ↦ by
      have hk_cont := hw_cont k
      rw [show (fun t : ℝ ↦ p.eval (w k t)) = fun t ↦ ∑ i ∈ p.support, p.coeff i * (w k t) ^ i from
          _root_.funext fun _ ↦ by rw [eval_eq_sum, sum_def],
        intervalIntegral.integral_finsetSum fun i _ ↦
          (by fun_prop : Continuous fun t ↦ p.coeff i * (w k t) ^ i).intervalIntegrable 0
            (2 * Real.pi), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
    have hrhs : ∫ s in (0 : ℝ)..1, p.eval s = ∑ i ∈ p.support, p.coeff i * ((i : ℝ) + 1)⁻¹ := by
      rw [show (fun s : ℝ ↦ p.eval s) = fun s ↦ ∑ i ∈ p.support, p.coeff i * s ^ i from
          _root_.funext fun _ ↦ by rw [eval_eq_sum, sum_def],
        intervalIntegral.integral_finsetSum fun i _ ↦
          (by fun_prop : Continuous fun s : ℝ ↦ p.coeff i * s ^ i).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero i), sub_zero, div_eq_mul_inv, one_mul]
    simp_rw [hlhs, hrhs]
    exact tendsto_finset_sum_real p.support fun i _ ↦ (hmom i).const_mul (p.coeff i)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpoly p) (ε / 3) (by positivity)
  have hg01 : IntervalIntegrable g volume 0 1 :=
    (hg.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hdiff_01 : |(∫ s in (0 : ℝ)..1, p.eval s) - ∫ s in (0 : ℝ)..1, g s| ≤ ε / 3 := by
    rw [← intervalIntegral.integral_sub (p.continuous.intervalIntegrable 0 1) hg01,
      ← Real.norm_eq_abs]
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (f := fun s ↦ p.eval s - g s) (C := ε / 3) fun s hs ↦ by
          rw [uIoc_of_le zero_le_one] at hs; rw [Real.norm_eq_abs]
          exact (hp s (Ioc_subset_Icc_self hs)).le
  refine ⟨N, fun k hk ↦ ?_⟩
  have hgw : IntervalIntegrable (fun t ↦ g (w k t)) volume 0 (2 * Real.pi) :=
    (hg.comp_continuous (hw_cont k) (hw_mem k)).intervalIntegrable 0 (2 * Real.pi)
  have hpw : IntervalIntegrable (fun t ↦ p.eval (w k t)) volume 0 (2 * Real.pi) :=
    (p.continuous.comp (hw_cont k)).intervalIntegrable 0 (2 * Real.pi)
  have hdiff_k : |(2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi), g (w k t)) -
      (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi), p.eval (w k t))| ≤ ε / 3 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hgw hpw, abs_mul,
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun t ↦ g (w k t) - p.eval (w k t)) (C := ε / 3) fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp (w k t) (hw_mem k t)).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (by field_simp [Real.two_pi_pos.ne'])
  have hmid := hN k hk; rw [Real.dist_eq] at hmid ⊢
  linarith [abs_sub_le ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g (w k t))
      (∫ s in (0 : ℝ)..1, p.eval s) (∫ s in (0 : ℝ)..1, g s),
    abs_sub_le ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g (w k t))
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), p.eval (w k t))
      (∫ s in (0 : ℝ)..1, p.eval s)]

private lemma tendsto_volume_Icc_of_continuousOn_average {w : ℕ → ℝ → ℝ}
    (hw_cont : ∀ k, Continuous (w k))
    (havg : ∀ {g : ℝ → ℝ}, Continuous g →
      Filter.Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g (w k t))
        Filter.atTop (nhds (∫ s in (0 : ℝ)..1, g s)))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (volume {t ∈ Ico (0 : ℝ) (2 * Real.pi) | w k t ∈ Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  have hmeas : ∀ k : ℕ, MeasurableSet {t : ℝ | w k t ∈ Icc α β} := fun k ↦
    (isClosed_Icc.preimage (hw_cont k)).measurableSet
  have ha_eq : ∀ k : ℕ, (volume {t ∈ Ico (0 : ℝ) (2 * Real.pi) | w k t ∈ Icc α β}).toReal =
      ∫ t in (0 : ℝ)..(2 * Real.pi), {t : ℝ | w k t ∈ Icc α β}.indicator (fun _ ↦ (1 : ℝ)) t :=
    fun k ↦ toReal_volume_Ico_eq_integral_ind (hmeas k)
  have hint_lim : ∀ {g : ℝ → ℝ}, Continuous g →
      Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), g (w k t))
        Filter.atTop (nhds (2 * Real.pi * ∫ s in (0 : ℝ)..1, g s)) := fun hg ↦
    ((havg hg).const_mul (2 * Real.pi)).congr fun _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (8 * Real.pi)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hε_δ : 2 * Real.pi * (2 * δ) = ε / 2 := by dsimp only [δ]; field_simp [Real.pi_pos.ne']; ring
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (hint_lim (continuous_saffariTent α β δ)) (ε / 2) (by positivity)
  have hupper : ∀ k ≥ N₁, (volume {t ∈ Ico (0 : ℝ) (2 * Real.pi) | w k t ∈ Icc α β}).toReal <
      2 * Real.pi * (β - α) + ε := fun k hk ↦ by
    rw [ha_eq k]
    have hmono : ∫ t in (0 : ℝ)..(2 * Real.pi),
          {t : ℝ | w k t ∈ Icc α β}.indicator (fun _ ↦ (1 : ℝ)) t ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), saffariTent α β δ (w k t) := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (intervalIntegrable_ind_Ioc (hmeas k))
        (((continuous_saffariTent α β δ).comp (hw_cont k)).intervalIntegrable 0 (2 * Real.pi))
        fun t _ ↦ ?_
      by_cases ht : w k t ∈ Icc α β
      · rw [indicator_of_mem (by exact ht)]; exact (saffariTent_eq_one_of_mem_Icc hδ ht).ge
      · rw [indicator_of_notMem (by exact ht)]; exact le_max_left _ _
    have hclose := hN₁ k hk; rw [Real.dist_eq, abs_lt] at hclose
    have hbd : 2 * Real.pi * ∫ s in (0 : ℝ)..1, saffariTent α β δ s ≤
        2 * Real.pi * (β - α) + ε / 2 :=
      (mul_le_mul_of_nonneg_left (integral_saffariTent_le hαβ hδ) Real.two_pi_pos.le).trans_eq
        (by rw [mul_add, hε_δ])
    linarith
  by_cases hsmall : 2 * Real.pi * (β - α) < ε
  · refine ⟨N₁, fun k hk ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := volume
        {t ∈ Ico (0 : ℝ) (2 * Real.pi) | w k t ∈ Icc α β})], by linarith [hupper k hk]⟩
  · have hgap : 2 * δ < β - α := by
      have hge : ε ≤ 2 * Real.pi * (β - α) := not_lt.mp hsmall
      have h2δ : 2 * δ = ε / (4 * Real.pi) := by dsimp only [δ]; ring
      have hlt : ε / (4 * Real.pi) < β - α := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      linarith
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (hint_lim (continuous_saffariTent (α + δ) (β - δ) δ)) (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
    have hmono : ∫ t in (0 : ℝ)..(2 * Real.pi), saffariTent (α + δ) (β - δ) δ (w k t) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          {t : ℝ | w k t ∈ Icc α β}.indicator (fun _ ↦ (1 : ℝ)) t := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (((continuous_saffariTent (α + δ) (β - δ) δ).comp
          (hw_cont k)).intervalIntegrable 0 (2 * Real.pi))
        (intervalIntegrable_ind_Ioc (hmeas k)) fun t _ ↦ ?_
      by_cases ht : w k t ∈ Icc α β
      · rw [indicator_of_mem (by exact ht)]; exact max_le zero_le_one (min_le_left _ _)
      · rw [indicator_of_notMem (by exact ht)]
        exact (saffariTent_eq_zero_of_notMem_Ioo hδ fun h ↦ by
          simp only [add_sub_cancel_right, sub_add_cancel] at h
          exact ht (Ioo_subset_Icc_self h)).le
    have hclose := hN₂ k ((le_max_right N₁ N₂).trans hk); rw [Real.dist_eq, abs_lt] at hclose
    have hbd : 2 * Real.pi * (β - α) - ε / 2 ≤
        2 * Real.pi * ∫ s in (0 : ℝ)..1, saffariTent (α + δ) (β - δ) δ s :=
      (show 2 * Real.pi * (β - α) - ε / 2 = 2 * Real.pi * (β - α - 2 * δ) by
        dsimp only [δ]; field_simp [Real.pi_pos.ne']; ring).trans_le
        (mul_le_mul_of_nonneg_left (le_integral_saffariTent_inner hα hβ hδ hgap) Real.two_pi_pos.le)
    exact ⟨by rw [ha_eq k]; linarith, by linarith [hupper k ((le_max_left N₁ N₂).trans hk)]⟩

private lemma rpow_tail_step_bounds {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 < p) :
    let a : ℕ → ℝ := fun j ↦ (j : ℝ) / (m : ℝ)
    let c : ℕ → ℝ := fun j ↦ (a (j + 1)) ^ p - (a j) ^ p
    (∑ j ∈ Finset.range m, (if j = 0 then 0 else c (j - 1)) * (1 - a j) ≤ (p + 1)⁻¹ ∧
      (p + 1)⁻¹ ≤ ∑ j ∈ Finset.range m, c j * (1 - a j) ∧
      (∑ j ∈ Finset.range m, c j * (1 - a j)) -
        (∑ j ∈ Finset.range m, (if j = 0 then 0 else c (j - 1)) * (1 - a j)) = 1 / (m : ℝ)) ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      (∑ j ∈ Finset.range m, (if j = 0 then 0 else c (j - 1)) *
          (Icc (a j) 1).indicator (fun _ ↦ (1 : ℝ)) x) ≤ x ^ p ∧
        x ^ p ≤ ∑ j ∈ Finset.range m, c j * (Icc (a j) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
  intro a c
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha0 : a 0 = 0 := by simp [a]
  have ham : a m = 1 := div_self hm_real.ne'
  have ha_mono : ∀ j : ℕ, a j < a (j + 1) := fun j ↦
    div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hm_real
  have ha_sub : ∀ j : ℕ, a (j + 1) - a j = 1 / (m : ℝ) := fun j ↦ by
    dsimp only [a]; push_cast; ring
  have ha_nn : ∀ j : ℕ, 0 ≤ a j := fun j ↦ div_nonneg (Nat.cast_nonneg j) hm_real.le
  have hsum_c : ∀ j : ℕ, ∑ i ∈ Finset.range j, c i = (a j) ^ p := fun j ↦ by
    rw [Finset.sum_range_sub (fun i ↦ (a i) ^ p) j, ha0, Real.zero_rpow hp.ne', sub_zero]
  have hteles : ∑ j ∈ Finset.range m, ((a (j + 1)) ^ p * (1 - a (j + 1)) -
      (a j) ^ p * (1 - a j)) = 0 := by
    rw [Finset.sum_range_sub (fun j ↦ (a j) ^ p * (1 - a j)) m, ham, sub_self, mul_zero,
      ha0, Real.zero_rpow hp.ne', zero_mul, sub_zero]
  have hU_val : ∑ j ∈ Finset.range m, c j * (1 - a j) =
      ∑ j ∈ Finset.range m, (a (j + 1)) ^ p * (1 / (m : ℝ)) := by
    have hident : ∑ j ∈ Finset.range m, c j * (1 - a j) =
        (∑ j ∈ Finset.range m, ((a (j + 1)) ^ p * (1 - a (j + 1)) - (a j) ^ p * (1 - a j))) +
          ∑ j ∈ Finset.range m, (a (j + 1)) ^ p * (a (j + 1) - a j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
    simp_rw [hident, hteles, zero_add, ha_sub]
  have hL_val : ∑ j ∈ Finset.range m, (if j = 0 then 0 else c (j - 1)) * (1 - a j) =
      ∑ j ∈ Finset.range m, (a j) ^ p * (1 / (m : ℝ)) := by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hshift : ∑ j ∈ Finset.range m, (if j = 0 then 0 else c (j - 1)) * (1 - a j) =
        ∑ j ∈ Finset.range m, c j * (1 - a (j + 1)) := by
      rw [hm_eq, Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero, show a (m - 1 + 1) = 1 by rw [← hm_eq, ham],
        sub_self, mul_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have hident : ∑ j ∈ Finset.range m, c j * (1 - a (j + 1)) =
        (∑ j ∈ Finset.range m, ((a (j + 1)) ^ p * (1 - a (j + 1)) - (a j) ^ p * (1 - a j))) +
          ∑ j ∈ Finset.range m, (a j) ^ p * (a (j + 1) - a j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
    simp_rw [hshift, hident, hteles, zero_add, ha_sub]
  have hriem_gap : (∑ j ∈ Finset.range m, (a (j + 1)) ^ p * (1 / (m : ℝ))) -
      (∑ j ∈ Finset.range m, (a j) ^ p * (1 / (m : ℝ))) = 1 / (m : ℝ) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← sub_mul, ← Finset.sum_mul]
    rw [Finset.sum_range_sub (fun j ↦ (a j) ^ p) m, ha0, Real.zero_rpow hp.ne', ham,
      Real.one_rpow, sub_zero, one_mul]
  have hint_rpow : (p + 1)⁻¹ = ∑ j ∈ Finset.range m, ∫ s in (a j)..(a (j + 1)), s ^ p := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
        (Real.continuous_rpow_const hp.le).intervalIntegrable _ _,
      ha0, ham, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p)), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero, one_div]
  refine ⟨by
    rw [hL_val, hU_val]; refine ⟨?_, ?_, hriem_gap⟩
    · rw [hint_rpow]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show (a j) ^ p * (1 / (m : ℝ)) = ∫ _s in (a j)..(a (j + 1)), (a j) ^ p by
        rw [intervalIntegral.integral_const, ha_sub j, smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on (ha_mono j).le intervalIntegrable_const
        ((Real.continuous_rpow_const hp.le).intervalIntegrable _ _) fun _ hs ↦
        Real.rpow_le_rpow (ha_nn j) hs.1 hp.le
    · rw [hint_rpow]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show (a (j + 1)) ^ p * (1 / (m : ℝ)) = ∫ _s in (a j)..(a (j + 1)), (a (j + 1)) ^ p by
        rw [intervalIntegral.integral_const, ha_sub j, smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on (ha_mono j).le
        ((Real.continuous_rpow_const hp.le).intervalIntegrable _ _) intervalIntegrable_const
        fun _ hs ↦ Real.rpow_le_rpow ((ha_nn j).trans hs.1) hs.2 hp.le, fun x hx ↦ ?_⟩
  let r : ℕ := min m (Nat.floor (x * (m : ℝ)) + 1)
  have hr_le_m : r ≤ m := min_le_left _ _
  have hr_pos : 1 ≤ r := le_min hm (Nat.succ_le_succ (Nat.zero_le _))
  have ha_le : a (r - 1) ≤ x := (div_le_iff₀ hm_real).mpr
    ((Nat.cast_le.mpr (by omega : r - 1 ≤ Nat.floor (x * (m : ℝ)))).trans
      (Nat.floor_le (mul_nonneg hx.1 hm_real.le)))
  have hx_le_ar : x ≤ a r := by
    rcases le_or_gt m (Nat.floor (x * (m : ℝ)) + 1) with hge | hlt
    · rw [show r = m from min_eq_left hge, ham]; exact hx.2
    · rw [show r = Nat.floor (x * (m : ℝ)) + 1 from min_eq_right hlt.le]
      exact (le_div_iff₀ hm_real).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
  have hmem : ∀ j ∈ Finset.range m, x ∈ Icc (a j) 1 ↔ j < r := fun j hj ↦ by
    have hj_lt : j < m := Finset.mem_range.mp hj
    simp only [mem_Icc, hx.2, and_true]
    exact ⟨fun haj ↦ by have := Nat.le_floor ((div_le_iff₀ hm_real).mp haj); omega,
      fun hjr ↦ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : j ≤ r - 1))
        hm_real.le).trans ha_le⟩
  have hsum_ind : ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.range m, f j * (Icc (a j) 1).indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ j ∈ Finset.range r, f j := fun f ↦ by
    rw [← Finset.sum_subset (Finset.range_mono hr_le_m) fun j hjm hjr ↦ by
      rw [indicator_of_notMem fun h ↦ hjr (Finset.mem_range.mpr ((hmem j hjm).mp h)), mul_zero]]
    exact Finset.sum_congr rfl fun j hjr ↦ by
      rw [indicator_of_mem ((hmem j (Finset.range_mono hr_le_m hjr)).mpr
        (Finset.mem_range.mp hjr)), mul_one]
  have hlo_eq : ∑ j ∈ Finset.range r, (if j = 0 then 0 else c (j - 1)) = (a (r - 1)) ^ p := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, hsum_c]
  rw [hsum_ind, hsum_ind, hlo_eq, hsum_c]
  exact ⟨Real.rpow_le_rpow (ha_nn _) ha_le hp.le, Real.rpow_le_rpow hx.1 hx_le_ar hp.le⟩

private lemma tendsto_rpow_average_of_volume_Icc {w : ℕ → ℝ → ℝ}
    (hw_cont : ∀ k, Continuous (w k)) (hw_mem : ∀ k t, w k t ∈ Icc (0 : ℝ) 1)
    (hw_dist : ∀ {α β : ℝ}, 0 ≤ α → α < β → β ≤ 1 →
      Filter.Tendsto (fun k : ℕ ↦ (volume {t ∈ Ico (0 : ℝ) (2 * Real.pi) | w k t ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α))))
    {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (w k t) ^ p)
      Filter.atTop (nhds ((p + 1)⁻¹)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hm_pos : 0 < m := by exact_mod_cast (by positivity : (0 : ℝ) < 4 / ε).trans hm
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hinv_m : (1 : ℝ) / (m : ℝ) < ε / 4 := by
    rw [div_lt_div_iff₀ hm_real (by norm_num : (0 : ℝ) < 4)]; linarith [(div_lt_iff₀ hε).mp hm]
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / (m : ℝ)
  let c : ℕ → ℝ := fun j ↦ (a (j + 1)) ^ p - (a j) ^ p
  let E : ℕ → ℕ → Set ℝ := fun k j ↦ {t : ℝ | w k t ∈ Icc (a j) 1}
  have hE_meas : ∀ k j, MeasurableSet (E k j) := fun k _ ↦
    (isClosed_Icc.preimage (hw_cont k)).measurableSet
  have hsum_lim : ∀ f : ℕ → ℝ, Filter.Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range m,
        f j * ((2 * Real.pi)⁻¹ * (volume (Ico (0 : ℝ) (2 * Real.pi) ∩ E k j)).toReal))
      Filter.atTop (nhds (∑ j ∈ Finset.range m, f j * (1 - a j))) := fun f ↦
    tendsto_finset_sum_real (Finset.range m) fun j hj ↦ by
      have hlt1 : a j < 1 := (div_lt_one hm_real).mpr (by exact_mod_cast Finset.mem_range.mp hj)
      have ht := (hw_dist (div_nonneg (Nat.cast_nonneg j) hm_real.le) hlt1 le_rfl).const_mul
        (2 * Real.pi)⁻¹
      rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at ht
      exact ht.const_mul (f j)
  obtain ⟨⟨hL_le, hU_ge, hgap⟩, hpt⟩ := rpow_tail_step_bounds hm_pos hp
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (hsum_lim fun j ↦ if j = 0 then 0 else c (j - 1)) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hsum_lim c) (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hint_sum : ∀ f : ℕ → ℝ,
      IntervalIntegrable (fun t ↦ ∑ j ∈ Finset.range m, f j * (E k j).indicator (fun _ ↦ (1 : ℝ)) t)
          volume 0 (2 * Real.pi) ∧
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (∑ j ∈ Finset.range m, f j * (E k j).indicator (fun _ ↦ (1 : ℝ)) t) =
        ∑ j ∈ Finset.range m, f j * ((2 * Real.pi)⁻¹ *
          (volume (Ico (0 : ℝ) (2 * Real.pi) ∩ E k j)).toReal) := fun f ↦ by
    refine ⟨(IntervalIntegrable.sum (Finset.range m) fun j _ ↦
        (intervalIntegrable_ind_Ioc (hE_meas k j)).const_mul (f j)).congr
        fun t _ ↦ Finset.sum_apply t _ _, ?_⟩
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦
      (intervalIntegrable_ind_Ioc (hE_meas k j)).const_mul (f j)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← toReal_volume_Ico_eq_integral_ind (hE_meas k j)]
    ring
  have hint_wp : IntervalIntegrable (fun t : ℝ ↦ (w k t) ^ p) volume 0 (2 * Real.pi) :=
    ((Real.continuous_rpow_const hp.le).comp (hw_cont k)).intervalIntegrable 0 (2 * Real.pi)
  have hle_lo : ∑ j ∈ Finset.range m, (if j = 0 then 0 else c (j - 1)) * ((2 * Real.pi)⁻¹ *
        (volume (Ico (0 : ℝ) (2 * Real.pi) ∩ E k j)).toReal) ≤
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (w k t) ^ p := by
    rw [← (hint_sum _).2]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hint_sum _).1 hint_wp fun t _ ↦ (hpt (w k t) (hw_mem k t)).1)
      (inv_nonneg.mpr Real.two_pi_pos.le)
  have hle_hi : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (w k t) ^ p ≤
      ∑ j ∈ Finset.range m, c j * ((2 * Real.pi)⁻¹ *
        (volume (Ico (0 : ℝ) (2 * Real.pi) ∩ E k j)).toReal) := by
    rw [← (hint_sum _).2]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      hint_wp (hint_sum _).1 fun t _ ↦ (hpt (w k t) (hw_mem k t)).2)
      (inv_nonneg.mpr Real.two_pi_pos.le)
  have hc1 := hN₁ k ((le_max_left N₁ N₂).trans hk); rw [Real.dist_eq, abs_lt] at hc1
  have hc2 := hN₂ k ((le_max_right N₁ N₂).trans hk); rw [Real.dist_eq, abs_lt] at hc2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **General Portmanteau / moment equivalence on `[0, 1]`**: for any sequence of continuous
functions $w_k : \mathbb{R} \to [0, 1]$, convergence of all positive real moments
$(2\pi)^{-1} \int_0^{2\pi} w_k(t)^{q/2}\,dt \to (q/2 + 1)^{-1}$ ($q > 0$) is equivalent to uniform
interval distribution $m(\{t \in [0, 2\pi) : w_k(t) \in [\alpha, \beta]\}) \to 2\pi(\beta - \alpha)$
for all $0 \le \alpha < \beta \le 1$. -/
theorem tendsto_rpow_average_iff_tendsto_volume_Icc {w : ℕ → ℝ → ℝ}
    (hw_cont : ∀ k, Continuous (w k)) (hw_mem : ∀ k t, w k t ∈ Icc (0 : ℝ) 1) :
    (∀ q : ℝ, 0 < q → Filter.Tendsto
        (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (w k t) ^ (q / 2))
        Filter.atTop (nhds ((q / 2 + 1)⁻¹))) ↔
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
        (fun k : ℕ ↦ (volume {t ∈ Ico (0 : ℝ) (2 * Real.pi) | w k t ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α)))) := by
  refine ⟨fun hmom α β hα hαβ hβ ↦ ?_, fun hdist q hq ↦
    tendsto_rpow_average_of_volume_Icc hw_cont hw_mem
      (fun hα hαβ hβ ↦ hdist _ _ hα hαβ hβ) (half_pos hq)⟩
  have hnat : ∀ n : ℕ, Filter.Tendsto
      (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (w k t) ^ n)
      Filter.atTop (nhds (((n : ℝ) + 1)⁻¹)) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        Nat.cast_zero, zero_add, inv_one, inv_mul_cancel₀ Real.two_pi_pos.ne']
      exact tendsto_const_nhds
    · have hq := hmom (2 * (n : ℝ)) (by positivity)
      rw [show 2 * (n : ℝ) / 2 = (n : ℝ) by ring] at hq
      exact hq.congr fun k ↦ by
        congr 1; exact intervalIntegral.integral_congr fun t _ ↦ Real.rpow_natCast (w k t) n
  exact tendsto_volume_Icc_of_continuousOn_average hw_cont
    (fun hg ↦ tendsto_average_continuousOn_of_nat_moments hw_cont hw_mem hnat hg.continuousOn)
    hα hαβ.le hβ

/-- Non-tautology witness on the constant sequence $w_k(t) = 1/2$: the positive-moment condition
fails (at $q = 4$, where $(1/2)^2 = 1/4 \ne 1/3$). -/
theorem not_tendsto_rpow_average_const_half :
    ¬ ∀ q : ℝ, 0 < q → Filter.Tendsto
        (fun _ : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ _t in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ)) ^ (q / 2))
        Filter.atTop (nhds ((q / 2 + 1)⁻¹)) := by
  intro h; have h4 := h 4 (by norm_num)
  have heval : (2 * Real.pi)⁻¹ *
      (∫ _t in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ)) ^ ((4 : ℝ) / 2)) = 1 / 4 := by
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]; norm_num
  rw [heval] at h4
  have heq : (1 / 4 : ℝ) = ((4 : ℝ) / 2 + 1)⁻¹ := tendsto_nhds_unique tendsto_const_nhds h4
  norm_num at heq

/-- By `tendsto_rpow_average_iff_tendsto_volume_Icc`, the constant sequence $w_k(t) = 1/2$ also
fails the uniform interval distribution condition on $[0, 1]$. -/
theorem not_tendsto_volume_Icc_const_half :
    ¬ ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
        (fun _ : ℕ ↦ (volume {t ∈ Ico (0 : ℝ) (2 * Real.pi) | (1 / 2 : ℝ) ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  rw [← tendsto_rpow_average_iff_tendsto_volume_Icc (fun _ ↦ continuous_const)
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)]
  exact not_tendsto_rpow_average_const_half

end MomentDistributionEquivalence

/-! ### Part 2: General Polynomial $L^q$-Mean vs. Squared-Modulus Distribution on $K$ -/

section GeneralPolynomialEquivalence

private lemma volume_addCircle_eq_volume_Ico_aux {A : Set (AddCircle (2 * Real.pi))}
    (hA : MeasurableSet A) :
    volume A = volume {t ∈ Ico (0 : ℝ) (2 * Real.pi) | (t : AddCircle (2 * Real.pi)) ∈ A} := by
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  rw [← hmp.measure_preimage hA.nullMeasurableSet,
    Measure.restrict_apply (AddCircle.measurable_mk' hA), zero_add, inter_comm]
  exact measure_congr
    (Filter.EventuallyEqSet.inter Ico_ae_eq_Ioc.symm Filter.EventuallyEqSet.rfl)

private lemma circleLpNorm_isEquivalent_iff_rpow_average_scale (p : ℕ → ℂ[X]) (S : ℕ → ℝ)
    (hS_pos : ∀ k, 0 < S k) {q : ℝ} (hq : 0 < q) :
    ((fun k : ℕ ↦ (p k).circleLpNorm q) ~[Filter.atTop] (fun k : ℕ ↦ S k / (q / 2 + 1) ^ q⁻¹)) ↔
      Filter.Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (‖(p k).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 / (S k) ^ 2) ^ (q / 2))
        Filter.atTop (nhds ((q / 2 + 1)⁻¹)) := by
  have havg_eq : ∀ k : ℕ, ((p k).circleLpNorm q / S k) ^ q =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (‖(p k).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 / (S k) ^ 2) ^ (q / 2) := fun k ↦ by
    have hSk := hS_pos k
    have hSq : (S k) ^ q = ((S k) ^ 2) ^ (q / 2) := by
      rw [← Real.rpow_natCast (S k) 2, ← Real.rpow_mul hSk.le]; congr 1; push_cast; ring
    rw [Real.div_rpow (circleLpNorm_nonneg _ _) hSk.le, circleLpNorm_rpow _ hq,
      Real.circleAverage_def, smul_eq_mul, hSq, mul_div_assoc, ← intervalIntegral.integral_div]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show circleMap 0 1 t = Complex.exp (Complex.I * (t : ℂ)) by
        simp [circleMap, mul_comm Complex.I], Real.div_rpow (sq_nonneg _) (sq_nonneg _),
      ← Real.rpow_natCast ‖(p k).eval _‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
      show (2 : ℝ) * (q / 2) = q by ring]
  have hpos_rhs : ∀ k : ℕ, S k / (q / 2 + 1) ^ q⁻¹ ≠ 0 := fun k ↦ by
    have hSk := hS_pos k; positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall hpos_rhs)]
  have hq2pos : 0 < q / 2 + 1 := by linarith
  have hdiv_iff : Filter.Tendsto ((fun k : ℕ ↦ (p k).circleLpNorm q) /
        fun k : ℕ ↦ S k / (q / 2 + 1) ^ q⁻¹) Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun k : ℕ ↦ (p k).circleLpNorm q / S k)
        Filter.atTop (nhds ((q / 2 + 1) ^ (-q⁻¹))) := by
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hmul := ht.mul_const ((q / 2 + 1) ^ (-q⁻¹)); rw [one_mul] at hmul
      exact hmul.congr fun _ ↦ by
        rw [Pi.div_apply, div_div_eq_mul_div, div_mul_eq_mul_div, mul_assoc,
          ← Real.rpow_add hq2pos, add_neg_cancel, Real.rpow_zero, mul_one]
    · have hmul := ht.mul_const ((q / 2 + 1) ^ q⁻¹)
      rw [← Real.rpow_add hq2pos, neg_add_cancel, Real.rpow_zero] at hmul
      exact hmul.congr fun _ ↦ by rw [Pi.div_apply, div_div_eq_mul_div, mul_div_right_comm]
  rw [hdiv_iff]; refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have hpow := ht.rpow_const (p := q) (Or.inr hq.le)
    rw [← Real.rpow_mul hq2pos.le, neg_mul, inv_mul_cancel₀ hq.ne', Real.rpow_neg_one] at hpow
    exact hpow.congr havg_eq
  · have hpow := ht.rpow_const (p := q⁻¹) (Or.inl (inv_ne_zero hq2pos.ne'))
    rw [Real.inv_rpow hq2pos.le, ← Real.rpow_neg hq2pos.le] at hpow
    exact hpow.congr fun k ↦ by
      rw [← havg_eq k,
        Real.rpow_rpow_inv (div_nonneg (circleLpNorm_nonneg _ _) (hS_pos k).le) hq.ne']

/-- **General polynomial $L^q$-mean to squared-modulus distribution equivalence on
$K = \mathbb{R} / 2\pi\mathbb{Z}$**: for any sequence of complex polynomials $p_k$ and positive
scales $S_k > 0$ satisfying $|p_k(z)| \le S_k$ on $|z| = 1$, asymptotic equivalence
$M_q(p_k) \sim S_k / (q / 2 + 1)^{1/q}$ ($\forall q > 0$) is equivalent to uniform distribution of
$|p_k(e^{ix}) / S_k|^2$ on $[0, 1]$ on `AddCircle (2 * Real.pi)`. -/
theorem circleLpNorm_isEquivalent_iff_tendsto_volume_addCircle (p : ℕ → ℂ[X]) (S : ℕ → ℝ)
    (hS_pos : ∀ k, 0 < S k) (h_bdd : ∀ k, ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖(p k).eval z‖ ≤ S k) :
    (∀ q : ℝ, 0 < q → (fun k : ℕ ↦ (p k).circleLpNorm q) ~[Filter.atTop]
        (fun k : ℕ ↦ S k / (q / 2 + 1) ^ q⁻¹)) ↔
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
        (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
          ‖(p k).toAddCircle x / (S k : ℂ)‖ ^ 2 ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α)))) := by
  let w : ℕ → ℝ → ℝ := fun k t ↦ ‖(p k).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 / (S k) ^ 2
  have hw_cont : ∀ k, Continuous (w k) := fun _ ↦ by dsimp only [w]; fun_prop
  have hw_mem : ∀ k t, w k t ∈ Icc (0 : ℝ) 1 := fun k t ↦ by
    have hz : Complex.exp (Complex.I * (t : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hsq : ‖(p k).eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 ≤ (S k) ^ 2 := by
      rw [← sq_abs ‖_‖, ← sq_abs (S k)]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_pos (hS_pos k)]; exact h_bdd k _ hz)
    exact ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), (div_le_one (sq_pos_of_pos (hS_pos k))).mpr hsq⟩
  have hvol_eq : ∀ α β k,
      volume {x : AddCircle (2 * Real.pi) | ‖(p k).toAddCircle x / (S k : ℂ)‖ ^ 2 ∈ Icc α β} =
        volume {t ∈ Ico (0 : ℝ) (2 * Real.pi) | w k t ∈ Icc α β} := fun α β k ↦ by
    have hmeas : MeasurableSet
        {x : AddCircle (2 * Real.pi) | ‖(p k).toAddCircle x / (S k : ℂ)‖ ^ 2 ∈ Icc α β} :=
      (isClosed_Icc.preimage (by fun_prop)).measurableSet
    rw [volume_addCircle_eq_volume_Ico_aux hmeas]; congr 1; ext t; simp only [mem_ofPred_eq]
    rw [toAddCircle_coe_eq_eval_exp, norm_div, Complex.norm_of_nonneg (hS_pos k).le, div_pow]
  simp_rw [hvol_eq, ← tendsto_rpow_average_iff_tendsto_volume_Icc hw_cont hw_mem]
  exact forall_congr' fun q ↦ imp_congr_right fun hq ↦
    circleLpNorm_isEquivalent_iff_rpow_average_scale p S hS_pos hq

/-- `circleLqMean` formulation of `circleLpNorm_isEquivalent_iff_tendsto_volume_addCircle` for
arbitrary unit-circle-bounded polynomial sequences. -/
theorem circleLqMean_isEquivalent_iff_tendsto_volume_addCircle (p : ℕ → ℂ[X]) (S : ℕ → ℝ)
    (hS_pos : ∀ k, 0 < S k) (h_bdd : ∀ k, ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖(p k).eval z‖ ≤ S k) :
    (∀ q : ℝ, 0 < q → (fun k : ℕ ↦ circleLqMean q (fun z ↦ (p k).eval z)) ~[Filter.atTop]
        (fun k : ℕ ↦ S k / (q / 2 + 1) ^ q⁻¹)) ↔
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
        (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
          ‖(p k).toAddCircle x / (S k : ℂ)‖ ^ 2 ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α)))) := by
  simp_rw [circleLqMean_polynomial_eval]
  exact circleLpNorm_isEquivalent_iff_tendsto_volume_addCircle p S hS_pos h_bdd

end GeneralPolynomialEquivalence

/-! ### Part 3: Specialization to Rudin–Shapiro Polynomials $P_k$ and $Q_k$ -/

section RudinShapiroEquivalence

private lemma sqrt_two_pow_succ_eq_rpow_aux (k : ℕ) :
    √((2 : ℝ) ^ (k + 1)) = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (k + 1),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring

private lemma rsModSqCircle_div_two_pow_eq_toAddCircle_sq (k : ℕ) (x : AddCircle (2 * Real.pi)) :
    rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) =
        ‖(rudinShapiroP k).toAddCircle x / (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 ∧
      rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) =
        ‖(rudinShapiroQ k).toAddCircle x / (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 :=
  QuotientAddGroup.induction_on x fun t ↦
    ⟨by rw [rsModSqPCircle_coe, rsModSqP_def, toAddCircle_coe_eq_eval_exp, norm_div,
          Complex.norm_of_nonneg (by positivity), div_pow, ← sqrt_two_pow_succ_eq_rpow_aux,
          Real.sq_sqrt (by positivity)],
     by rw [rsModSqQCircle_coe, rsModSqQ_def, toAddCircle_coe_eq_eval_exp, norm_div,
          Complex.norm_of_nonneg (by positivity), div_pow, ← sqrt_two_pow_succ_eq_rpow_aux,
          Real.sq_sqrt (by positivity)]⟩

private lemma norm_eval_rudinShapiro_le_rpow (k : ℕ) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖(rudinShapiroP k).eval z‖ ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) ∧
      ‖(rudinShapiroQ k).eval z‖ ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  have hsum := norm_eval_rudinShapiroP_sq_add_Q_sq (mem_sphere_zero_iff_norm.mp hz) k
  rw [← sqrt_two_pow_succ_eq_rpow_aux]
  exact ⟨Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖(rudinShapiroQ k).eval z‖]),
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖(rudinShapiroP k).eval z‖])⟩

/-- Exact finite-$k$ Haar shift symmetry on $K = \mathbb{R} / 2\pi\mathbb{Z}$: for every $k \in
\mathbb{N}$ and subset $A \subseteq \mathbb{R}$, the normalized squared-modulus preimages of $A$
under $P_k$ and $Q_k$ have identical measure. -/
theorem volume_addCircle_rsModSqP_mem_eq_Q (k : ℕ) (A : Set ℝ) :
    volume {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ A} =
      volume {x : AddCircle (2 * Real.pi) | rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ A} := by
  have hpre : {x : AddCircle (2 * Real.pi) | rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ A} =
      (fun x : AddCircle (2 * Real.pi) ↦ x + (Real.pi : AddCircle (2 * Real.pi))) ⁻¹'
        {x : AddCircle (2 * Real.pi) | rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ A} := by
    ext x; simp [rsModSqPCircle_add_pi]
  rw [hpre, measure_preimage_add_right]

/-- Equivalence between the $L^q$-mean asymptotic formulation and the uniform squared-modulus
distribution formulation of Saffari's conjecture for $P_k$. -/
theorem conjecture_1_1_equiv_P :
    (∀ q : ℝ, 0 < q → (fun k : ℕ ↦ (rudinShapiroP k).circleLpNorm q) ~[Filter.atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) ↔
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
        (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
          rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α)))) := by
  simp_rw [fun k x ↦ (rsModSqCircle_div_two_pow_eq_toAddCircle_sq k x).1]
  exact circleLpNorm_isEquivalent_iff_tendsto_volume_addCircle rudinShapiroP
    (fun k ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) (fun _ ↦ by positivity)
    (fun k _ hz ↦ (norm_eval_rudinShapiro_le_rpow k hz).1)

/-- Equivalence between the $L^q$-mean asymptotic formulation and the uniform squared-modulus
distribution formulation of Saffari's conjecture for $Q_k$. -/
theorem conjecture_1_1_equiv_Q :
    (∀ q : ℝ, 0 < q → (fun k : ℕ ↦ (rudinShapiroQ k).circleLpNorm q) ~[Filter.atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) ↔
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
        (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
          rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α)))) := by
  simp_rw [fun k x ↦ (rsModSqCircle_div_two_pow_eq_toAddCircle_sq k x).2]
  exact circleLpNorm_isEquivalent_iff_tendsto_volume_addCircle rudinShapiroQ
    (fun k ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) (fun _ ↦ by positivity)
    (fun k _ hz ↦ (norm_eval_rudinShapiro_le_rpow k hz).2)

/-- Joint equivalence between the $L^q$-mean asymptotic statement and the uniform squared-modulus
distribution statement of Saffari's conjecture for both $P_k$ and $Q_k$. -/
theorem conjecture_1_1_equiv :
    ((∀ q : ℝ, 0 < q → (fun k : ℕ ↦ (rudinShapiroP k).circleLpNorm q) ~[Filter.atTop]
          (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) ∧
      (∀ q : ℝ, 0 < q → (fun k : ℕ ↦ (rudinShapiroQ k).circleLpNorm q) ~[Filter.atTop]
          (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹))) ↔
    ((∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
          (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
            rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Icc α β}).toReal)
          Filter.atTop (nhds (2 * Real.pi * (β - α)))) ∧
      (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
          (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
            rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ Icc α β}).toReal)
          Filter.atTop (nhds (2 * Real.pi * (β - α))))) :=
  and_congr conjecture_1_1_equiv_P conjecture_1_1_equiv_Q

/-- Equivalence between the `circleLqMean` asymptotic formulation and the uniform squared-modulus
distribution formulation of Saffari's conjecture for $P_k$. -/
theorem conjecture_1_1_circleLqMean_equiv_P :
    (∀ q : ℝ, 0 < q →
      (fun k : ℕ ↦ circleLqMean q (fun z ↦ (rudinShapiroP k).eval z)) ~[Filter.atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) ↔
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
        (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
          rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α)))) := by
  simp_rw [circleLqMean_polynomial_eval]; exact conjecture_1_1_equiv_P

/-- Equivalence between the `circleLqMean` asymptotic formulation and the uniform squared-modulus
distribution formulation of Saffari's conjecture for $Q_k$. -/
theorem conjecture_1_1_circleLqMean_equiv_Q :
    (∀ q : ℝ, 0 < q →
      (fun k : ℕ ↦ circleLqMean q (fun z ↦ (rudinShapiroQ k).eval z)) ~[Filter.atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) ↔
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
        (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
          rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ Icc α β}).toReal)
        Filter.atTop (nhds (2 * Real.pi * (β - α)))) := by
  simp_rw [circleLqMean_polynomial_eval]; exact conjecture_1_1_equiv_Q

/-- Joint equivalence between the `circleLqMean` asymptotic statement ($M_q(P_k)$ and $M_q(Q_k)$)
and the uniform squared-modulus distribution statement of Saffari's conjecture on
`AddCircle (2 * Real.pi)`. -/
theorem conjecture_1_1_circleLqMean_equiv :
    ((∀ q : ℝ, 0 < q →
        (fun k : ℕ ↦ circleLqMean q (fun z ↦ (rudinShapiroP k).eval z)) ~[Filter.atTop]
          (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹)) ∧
      (∀ q : ℝ, 0 < q →
        (fun k : ℕ ↦ circleLqMean q (fun z ↦ (rudinShapiroQ k).eval z)) ~[Filter.atTop]
          (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (q / 2 + 1) ^ q⁻¹))) ↔
    ((∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
          (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
            rsModSqPCircle k x / (2 : ℝ) ^ (k + 1) ∈ Icc α β}).toReal)
          Filter.atTop (nhds (2 * Real.pi * (β - α)))) ∧
      (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → Filter.Tendsto
          (fun k : ℕ ↦ (volume {x : AddCircle (2 * Real.pi) |
            rsModSqQCircle k x / (2 : ℝ) ^ (k + 1) ∈ Icc α β}).toReal)
          Filter.atTop (nhds (2 * Real.pi * (β - α))))) :=
  and_congr conjecture_1_1_circleLqMean_equiv_P conjecture_1_1_circleLqMean_equiv_Q

end RudinShapiroEquivalence

end Papers.arxiv_1802_02906

end
