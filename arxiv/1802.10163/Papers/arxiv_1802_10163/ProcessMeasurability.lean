/-
Copyright (c) 2026 Niels Richard Hansen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measurability of stochastic processes in continuous time

Three standard facts on real-valued stochastic processes that are used for Proposition E.1 of
arXiv:1802.10163v2 and are not in Mathlib:

* a process with right-continuous sample paths and measurable coordinates is jointly
  measurable (`measurable_uncurry_of_rightContinuous`);
* the time integral of a jointly measurable process is measurable
  (`measurable_intervalIntegral_of_measurable_uncurry`);
* an adapted process with continuous sample paths is predictable
  (`isStronglyPredictable_of_continuous`), and predictability is preserved when the filtration
  is enlarged (`isStronglyPredictable_of_le`).

The first two are stated for a single `σ`-algebra on the sample space, so that they can be
applied to the `σ`-algebras of a filtration.
-/

namespace Papers.arxiv_1802_10163

public section

open MeasureTheory Filter
open scoped NNReal Topology

/-- A real-valued process indexed by `ℝ` with right-continuous sample paths, all of whose
coordinates are measurable, is jointly measurable. The process is the limit of the processes
obtained by evaluating it at the right endpoints of the dyadic intervals. -/
theorem measurable_uncurry_of_rightContinuous {Ω : Type*} [MeasurableSpace Ω] {u : ℝ → Ω → ℝ}
    (hu : ∀ s, Measurable (u s))
    (hrc : ∀ ω s, ContinuousWithinAt (fun r => u r ω) (Set.Ici s) s) :
    Measurable (Function.uncurry u) := by
  have h2 : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hr_gt : ∀ (n : ℕ) (s : ℝ), s < ((⌊s * 2 ^ n⌋ : ℝ) + 1) / 2 ^ n := by
    intro n s
    rw [lt_div_iff₀ (h2 n)]
    exact Int.lt_floor_add_one _
  have hr_le : ∀ (n : ℕ) (s : ℝ), ((⌊s * 2 ^ n⌋ : ℝ) + 1) / 2 ^ n ≤ s + (1 / 2) ^ n := by
    intro n s
    have e : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [div_le_iff₀ (h2 n), add_mul, e]
    linarith [Int.floor_le (s * 2 ^ n)]
  have hmeas : ∀ n : ℕ,
      Measurable fun p : ℝ × Ω => u (((⌊p.1 * 2 ^ n⌋ : ℝ) + 1) / 2 ^ n) p.2 := by
    intro n
    have h1 : Measurable fun q : ℤ × Ω => u (((q.1 : ℝ) + 1) / 2 ^ n) q.2 :=
      measurable_from_prod_countable_right fun k => hu (((k : ℝ) + 1) / 2 ^ n)
    have h3 : Measurable fun p : ℝ × Ω => ((⌊p.1 * 2 ^ n⌋ : ℤ), p.2) :=
      ((measurable_fst.mul_const _).floor).prodMk measurable_snd
    exact h1.comp h3
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨s, ω⟩ := p
  have hlim : Tendsto (fun n : ℕ => ((⌊s * 2 ^ n⌋ : ℝ) + 1) / 2 ^ n) atTop (𝓝[Set.Ici s] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hr_gt n s).le⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hr_gt n s).le) (fun n => hr_le n s)
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact (hrc ω s).tendsto.comp hlim

/-- Right-continuity of a path indexed by `ℝ≥0` is preserved by a continuous and monotone
change of time `ℝ → ℝ≥0`. -/
theorem continuousWithinAt_Ici_comp {u : ℝ≥0 → ℝ}
    (hrc : ∀ t, ContinuousWithinAt u (Set.Ici t) t) {φ : ℝ → ℝ≥0} (hφ : Continuous φ)
    (hmono : Monotone φ) (s : ℝ) : ContinuousWithinAt (fun r => u (φ r)) (Set.Ici s) s :=
  (hrc (φ s)).comp hφ.continuousWithinAt fun _ hr => hmono hr

/-- The time integral over `[0, b]` of a jointly measurable process is measurable. -/
theorem measurable_intervalIntegral_of_measurable_uncurry {Ω : Type*} [MeasurableSpace Ω]
    {k : ℝ → Ω → ℝ} (hk : Measurable (Function.uncurry k)) {b : ℝ} (hb : 0 ≤ b) :
    Measurable fun ω => ∫ s in (0 : ℝ)..b, k s ω := by
  simp only [intervalIntegral.integral_of_le hb]
  exact (hk.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Set.Ioc 0 b))).measurable

/-- The restriction of a jointly measurable process to a measurable set of sample points is
jointly measurable. -/
theorem measurable_uncurry_indicator {Ω : Type*} [MeasurableSpace Ω] {k : ℝ → Ω → ℝ}
    (hk : Measurable (Function.uncurry k)) {E : Set Ω} (hE : MeasurableSet E) :
    Measurable (Function.uncurry fun s => E.indicator (k s)) := by
  have h : (Function.uncurry fun s => E.indicator (k s)) =
      (Prod.snd ⁻¹' E).indicator (Function.uncurry k) := by
    ext ⟨s, ω⟩
    rfl
  rw [h]
  exact hk.indicator (measurable_snd hE)

/-- The left endpoint of the dyadic interval `(k / 2 ^ n, (k + 1) / 2 ^ n]` that contains `t`,
and `0` for `t = 0`. -/
private noncomputable def dyadicLeft (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈t * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ n

private theorem two_pow_pos (n : ℕ) : (0 : ℝ≥0) < 2 ^ n := by positivity

private theorem dyadicLeft_zero (n : ℕ) : dyadicLeft n 0 = 0 := by simp [dyadicLeft]

private theorem dyadicLeft_eq {n k : ℕ} {t : ℝ≥0}
    (ht : t ∈ Set.Ioc ((k : ℝ≥0) / 2 ^ n) (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) :
    dyadicLeft n t = (k : ℝ≥0) / 2 ^ n := by
  have h : ⌈t * 2 ^ n⌉₊ = k + 1 := by
    refine (Nat.ceil_eq_iff (Nat.add_one_ne_zero k)).2 ⟨?_, (le_div_iff₀ (two_pow_pos n)).1 ht.2⟩
    rw [Nat.add_sub_cancel]
    exact (div_lt_iff₀ (two_pow_pos n)).1 ht.1
  rw [dyadicLeft, h, Nat.add_sub_cancel]

private theorem exists_mem_dyadic (n : ℕ) {t : ℝ≥0} (ht : t ≠ 0) :
    ∃ k : ℕ, t ∈ Set.Ioc ((k : ℝ≥0) / 2 ^ n) (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) := by
  have hpos : 0 < t * 2 ^ n := mul_pos (pos_iff_ne_zero.2 ht) (two_pow_pos n)
  have hceil : ⌈t * 2 ^ n⌉₊ ≠ 0 := (Nat.ceil_pos.2 hpos).ne'
  refine ⟨⌈t * 2 ^ n⌉₊ - 1, ?_, ?_⟩
  · exact (div_lt_iff₀ (two_pow_pos n)).2 (Nat.lt_ceil.1 (Nat.sub_one_lt hceil))
  · refine (le_div_iff₀ (two_pow_pos n)).2 ?_
    rw [Nat.sub_one_add_one hceil]
    exact Nat.le_ceil _

private theorem dyadicLeft_le (n : ℕ) (t : ℝ≥0) : dyadicLeft n t ≤ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [dyadicLeft_zero]
  · obtain ⟨k, hk⟩ := exists_mem_dyadic n ht
    rw [dyadicLeft_eq hk]
    exact hk.1.le

private theorem le_dyadicLeft_add (n : ℕ) (t : ℝ≥0) : t ≤ dyadicLeft n t + 2⁻¹ ^ n := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact zero_le
  · obtain ⟨k, hk⟩ := exists_mem_dyadic n ht
    rw [dyadicLeft_eq hk]
    refine hk.2.trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one, add_div, inv_pow, one_div]

private theorem tendsto_dyadicLeft (t : ℝ≥0) :
    Tendsto (fun n => dyadicLeft n t) atTop (𝓝 t) := by
  have h2 : (2⁻¹ : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n => tsub_le_iff_right.2 (le_dyadicLeft_add n t)) (fun n => dyadicLeft_le n t)
  simpa using (tendsto_const_nhds (x := t)).sub (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2)

/-- A real-valued process indexed by `ℝ≥0` that is adapted to a filtration and has continuous
sample paths is predictable. The process is the limit of the predictable processes obtained by
evaluating it at the left endpoints of the dyadic intervals; only the left-continuity of the
paths is used. -/
theorem isStronglyPredictable_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : StronglyAdapted 𝓕 u)
    (hcont : ∀ ω, Continuous fun t => u t ω) : IsStronglyPredictable 𝓕 u := by
  have hmeas : ∀ n : ℕ,
      Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => u (dyadicLeft n p.1) p.2 := by
    intro n B hB
    have hset : (fun p : ℝ≥0 × Ω => u (dyadicLeft n p.1) p.2) ⁻¹' B =
        ({⊥} ×ˢ (u ⊥ ⁻¹' B)) ∪ ⋃ k : ℕ,
          Set.Ioc ((k : ℝ≥0) / 2 ^ n) (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ×ˢ
            (u ((k : ℝ≥0) / 2 ^ n) ⁻¹' B) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_iUnion]
      constructor
      · intro h
        rcases eq_or_ne t 0 with rfl | ht
        · left
          rw [dyadicLeft_zero] at h
          exact ⟨bot_eq_zero.symm, by rwa [bot_eq_zero]⟩
        · right
          obtain ⟨k, hk⟩ := exists_mem_dyadic n ht
          rw [dyadicLeft_eq hk] at h
          exact ⟨k, hk, h⟩
      · rintro (⟨ht, h⟩ | ⟨k, hk, h⟩)
        · rw [ht, bot_eq_zero, dyadicLeft_zero]
          rwa [bot_eq_zero] at h
        · rwa [dyadicLeft_eq hk]
    rw [hset]
    exact (measurableSet_predictable_singleton_bot_prod ((hu ⊥).measurable hB)).union
      (MeasurableSet.iUnion fun k =>
        measurableSet_predictable_Ioc_prod _ _ ((hu _).measurable hB))
  have hlim : Tendsto (fun (n : ℕ) (p : ℝ≥0 × Ω) => u (dyadicLeft n p.1) p.2) atTop
      (𝓝 (Function.uncurry u)) :=
    tendsto_pi_nhds.2 fun p => ((hcont p.2).tendsto p.1).comp (tendsto_dyadicLeft p.1)
  exact (@measurable_of_tendsto_metrizable (ℝ≥0 × Ω) ℝ 𝓕.predictable _ _ _ _ _ _ hmeas
    hlim).stronglyMeasurable

/-- The predictable `σ`-algebra is monotone in the filtration. -/
theorem predictable_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓗 𝓖 : Filtration ℝ≥0 mΩ}
    (h : 𝓗 ≤ 𝓖) : 𝓗.predictable ≤ 𝓖.predictable := by
  refine MeasurableSpace.generateFrom_mono (Set.union_subset_union ?_ ?_)
  · rintro s ⟨A, hA, rfl⟩
    exact ⟨A, h ⊥ A hA, rfl⟩
  · rintro s ⟨i, A, hA, rfl⟩
    exact ⟨i, A, h i A hA, rfl⟩

/-- A process that is predictable with respect to a filtration is predictable with respect to
every larger filtration. -/
theorem isStronglyPredictable_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓗 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓗 ≤ 𝓖) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable 𝓗 u) : IsStronglyPredictable 𝓖 u :=
  StronglyMeasurable.mono hu (predictable_mono h)

end

end Papers.arxiv_1802_10163
