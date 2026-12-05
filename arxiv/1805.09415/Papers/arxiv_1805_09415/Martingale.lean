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

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime

import Mathlib.Basic.Real.ENatENNReal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Moments.Azuma

/-!
# Preliminaries, Martingale Theorems, and Convergence Lemma

This module formalizes the foundational probability and martingale results used in the additive
drift analysis of Kötzing and Krejca (`arXiv:1805.09415v1`):

1. **Filtration, stopping-time, and conditional Lebesgue expectation preliminaries**:
   identification of `Filtration.natural X hX 0` with `MeasurableSpace.comap (X 0) inferInstance`,
   stopping-time measurability for first-hitting times of `(-∞, a]` and `(-∞, a)`, the law of
   total expectation for `condLExp` given `X 0`, and monotone convergence for `condLExp`.
2. **Optional stopping under integrable stopping time and bounded conditional step differences**:
   Grimmett–Stirzaker `L¹`-dominated optional stopping in localized (`ℱ 0`-measurable event `A`),
   general-filtration (`StronglyAdapted ℱ X`), and natural-filtration forms for both
   supermartingales and submartingales up to `T`.
3. **Azuma–Hoeffding concentration inequality**: exponential upper-tail bound for discrete-time
   processes with positive drift and bounded one-step differences, in general-filtration and
   natural-filtration forms.
4. **Discrete distribution and expectation convergence lemma**: equality of limiting point
   probabilities on `ℕ` under one-sided pointwise dominance and the resulting Fatou/limit bound on
   expected values.

## Main declarations

* `Papers.arxiv_1805_09415.natural_zero_eq_comap`: at time `0`, the natural filtration of `X`
  equals `MeasurableSpace.comap (X 0) inferInstance`.
* `Papers.arxiv_1805_09415.isStoppingTime_hittingAfter_Iic`,
  `Papers.arxiv_1805_09415.isStoppingTime_hittingAfter_Iio`,
  `Papers.arxiv_1805_09415.isStoppingTime_natural_hittingAfter_Iic`,
  `Papers.arxiv_1805_09415.isStoppingTime_natural_hittingAfter_Iio`: stopping-time properties of
  first-hitting times of `Set.Iic a` and `Set.Iio a`.
* `Papers.arxiv_1805_09415.lintegral_condLExp_comap`,
  `Papers.arxiv_1805_09415.condLExp_iSup`: law of total expectation and monotone convergence for
  `MeasureTheory.condLExp`.
* `Papers.arxiv_1805_09415.integrableOn_stoppedValue_of_adapted`,
  `Papers.arxiv_1805_09415.setIntegral_stoppedValue_le_of_adapted`,
  `Papers.arxiv_1805_09415.setIntegral_stoppedValue_ge_of_adapted`: localized optional stopping
  on an `ℱ 0`-measurable set `A` with `∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤`.
* `Papers.arxiv_1805_09415.optional_stopping_integrable_of_adapted`,
  `Papers.arxiv_1805_09415.optional_stopping_supermartingale_of_adapted`,
  `Papers.arxiv_1805_09415.optional_stopping_submartingale_of_adapted`,
  `Papers.arxiv_1805_09415.optional_stopping_of_adapted`,
  `Papers.arxiv_1805_09415.optional_stopping_integrable`,
  `Papers.arxiv_1805_09415.optional_stopping_supermartingale`,
  `Papers.arxiv_1805_09415.optional_stopping_submartingale`,
  `Papers.arxiv_1805_09415.optional_stopping`: optional stopping theorems in general-filtration
  and natural-filtration forms.
* `Papers.arxiv_1805_09415.azuma_hoeffding_of_adapted`,
  `Papers.arxiv_1805_09415.azuma_hoeffding`: Azuma–Hoeffding concentration inequality for
  supermartingale-drift processes.
* `Papers.arxiv_1805_09415.convergence_lemma_prob_eq`,
  `Papers.arxiv_1805_09415.convergence_lemma_liminf`,
  `Papers.arxiv_1805_09415.convergence_lemma`: discrete point-mass equality and expectation
  bound for `ℕ`-valued random variables.

## Source correspondence

* Section 2 (Preliminaries) in `ElegantDrift_simplified.tex`: `natural_zero_eq_comap`,
  `isStoppingTime_hittingAfter_Iic`, `isStoppingTime_hittingAfter_Iio`,
  `isStoppingTime_natural_hittingAfter_Iic`, `isStoppingTime_natural_hittingAfter_Iio`,
  `lintegral_condLExp_comap`, `condLExp_iSup`.
* Theorem 1 (Section 2, Optional Stopping Theorem, parts 1 and 2) in `ElegantDrift_simplified.tex`:
  `integrableOn_stoppedValue_of_adapted`, `setIntegral_stoppedValue_le_of_adapted`,
  `setIntegral_stoppedValue_ge_of_adapted`, `optional_stopping_integrable_of_adapted`,
  `optional_stopping_supermartingale_of_adapted`, `optional_stopping_submartingale_of_adapted`,
  `optional_stopping_of_adapted`, `optional_stopping_integrable`,
  `optional_stopping_supermartingale`, `optional_stopping_submartingale`, `optional_stopping`.
* Theorem 2 (Section 2, Azuma–Hoeffding) in `ElegantDrift_simplified.tex`:
  `azuma_hoeffding_of_adapted`, `azuma_hoeffding`.
* Lemma 14 (Appendix A.1, Convergence Lemma) in `ElegantDrift_simplified.tex`:
  `convergence_lemma_prob_eq`, `convergence_lemma_liminf`, `convergence_lemma`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_1805_09415

/-! ### Private truncated stopping-time helpers -/

private noncomputable def minStoppingTime {Ω : Type*} (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) : ℕ :=
  (min (τ ω) (n : ℕ∞)).toNat

private lemma minStoppingTime_zero {Ω : Type*} (τ : Ω → ℕ∞) (ω : Ω) :
    minStoppingTime τ 0 ω = 0 := by
  simp [minStoppingTime]

private lemma coe_minStoppingTime {Ω : Type*} (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    (minStoppingTime τ n ω : ℕ∞) = min (τ ω) (n : ℕ∞) := by
  unfold minStoppingTime
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_right _ _))

private lemma minStoppingTime_of_le {Ω : Type*} {τ : Ω → ℕ∞} {n : ℕ} {ω : Ω}
    (h : τ ω ≤ (n : ℕ∞)) : minStoppingTime τ n ω = (τ ω).toNat := by
  rw [minStoppingTime, min_eq_left h]

private lemma minStoppingTime_of_ge {Ω : Type*} {τ : Ω → ℕ∞} {n : ℕ} {ω : Ω}
    (h : (n : ℕ∞) ≤ τ ω) : minStoppingTime τ n ω = n := by
  rw [minStoppingTime, min_eq_right h, ENat.toNat_natCast]

private lemma iSup_coe_minStoppingTime {Ω : Type*} (τ : Ω → ℕ∞) (ω : Ω) :
    (⨆ n : ℕ, (minStoppingTime τ n ω : ℝ≥0∞)) = (τ ω : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    have hle : ((minStoppingTime τ n ω : ℕ∞) : ℝ≥0∞) ≤ (τ ω : ℝ≥0∞) :=
      ENat.toENNReal_mono (by rw [coe_minStoppingTime]; exact min_le_left _ _)
    simpa only [ENat.toENNReal_coe] using hle
  · cases hτ : τ ω with
    | top =>
      rw [ENat.toENNReal_top, top_le_iff, eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ha.ne
      have hmin : minStoppingTime τ n ω = n := by
        rw [minStoppingTime, hτ, min_eq_right le_top, ENat.toNat_natCast]
      exact hn.le.trans (le_iSup_of_le n (by simp [hmin]))
    | coe k =>
      have hmin : minStoppingTime τ k ω = k := by
        rw [minStoppingTime, hτ, min_self, ENat.toNat_natCast]
      exact le_iSup_of_le k (by simp [hmin])

private lemma stoppedValue_minStoppingTime {Ω β : Type*} (u : ℕ → Ω → β) (τ : Ω → ℕ∞) (n : ℕ)
    (ω : Ω) :
    stoppedValue u (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω = u (minStoppingTime τ n ω) ω :=
  rfl

private lemma isStoppingTime_minStoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) := by
  have heq : (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) = fun ω ↦ min (τ ω) (n : ℕ∞) := by
    ext ω; exact coe_minStoppingTime τ n ω
  exact heq ▸ hτ.min_const n

private lemma measurable_minStoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    Measurable (minStoppingTime τ n) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : minStoppingTime τ n ⁻¹' {k} = {ω | (minStoppingTime τ n ω : ℕ∞) = (k : ℕ∞)} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ENat.natCast_inj]
  rw [hpre]
  exact ℱ.le k _ ((isStoppingTime_minStoppingTime hτ n).measurableSet_eq_of_countable k)

private lemma measurable_toENNReal_stoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun ω ↦ (τ ω : ℝ≥0∞)) := by
  have hsup : (fun ω ↦ (τ ω : ℝ≥0∞)) = fun ω ↦ ⨆ n : ℕ, (minStoppingTime τ n ω : ℝ≥0∞) := by
    ext ω; exact (iSup_coe_minStoppingTime τ ω).symm
  rw [hsup]
  exact Measurable.iSup fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp (measurable_minStoppingTime hτ n)

/-! ### Preliminaries: natural filtration, hitting times, and conditional Lebesgue expectation -/

/-- At time `0`, the natural filtration of a discrete-time real-valued process `X` coincides with
the `σ`-algebra generated by `X 0`. -/
@[simp]
theorem natural_zero_eq_comap {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ t, StronglyMeasurable (X t)) :
    Filtration.natural X hX 0 = MeasurableSpace.comap (X 0) inferInstance := by
  change (⨆ j ≤ 0, MeasurableSpace.comap (X j) inferInstance) =
    MeasurableSpace.comap (X 0) inferInstance
  exact le_antisymm
    (iSup₂_le fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; exact le_rfl)
    (le_iSup₂_of_le 0 le_rfl le_rfl)

/-- For any real-valued process `X` strongly adapted to `ℱ`, the first-hitting time of `(-∞, a]`
from time `0` is an `ℱ`-stopping time. -/
theorem isStoppingTime_hittingAfter_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (a : ℝ) :
    IsStoppingTime ℱ (hittingAfter X (Set.Iic a) 0) :=
  hX.adapted.isStoppingTime_hittingAfter measurableSet_Iic

/-- For any real-valued process `X` strongly adapted to `ℱ`, the first-hitting time of `(-∞, a)`
from time `0` is an `ℱ`-stopping time. -/
theorem isStoppingTime_hittingAfter_Iio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (a : ℝ) :
    IsStoppingTime ℱ (hittingAfter X (Set.Iio a) 0) :=
  hX.adapted.isStoppingTime_hittingAfter measurableSet_Iio

/-- The first-hitting time of `(-∞, a]` from time `0` is a stopping time with respect to the
natural filtration of `X`. -/
theorem isStoppingTime_natural_hittingAfter_Iic {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ t, StronglyMeasurable (X t)) (a : ℝ) :
    IsStoppingTime (Filtration.natural X hX) (hittingAfter X (Set.Iic a) 0) :=
  isStoppingTime_hittingAfter_Iic (Filtration.stronglyAdapted_natural hX) a

/-- The first-hitting time of `(-∞, a)` from time `0` is a stopping time with respect to the
natural filtration of `X`. -/
theorem isStoppingTime_natural_hittingAfter_Iio {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ t, StronglyMeasurable (X t)) (a : ℝ) :
    IsStoppingTime (Filtration.natural X hX) (hittingAfter X (Set.Iio a) 0) :=
  isStoppingTime_hittingAfter_Iio (Filtration.stronglyAdapted_natural hX) a

/-- Law of total expectation for conditional Lebesgue expectation given a strongly measurable real
random variable `X₀`: `∫⁻ ω, P⁻[Z | comap X₀] ω ∂P = ∫⁻ ω, Z ω ∂P`. -/
theorem lintegral_condLExp_comap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable X₀) (Z : Ω → ℝ≥0∞) :
    ∫⁻ ω, P⁻[Z | MeasurableSpace.comap X₀ inferInstance] ω ∂P = ∫⁻ ω, Z ω ∂P := by
  have hm : MeasurableSpace.comap X₀ inferInstance ≤ ‹MeasurableSpace Ω› :=
    hX₀.measurable.comap_le
  exact lintegral_condLExp hm P Z

/-- Monotone convergence for conditional Lebesgue expectation: if `f : ℕ → Ω → ℝ≥0∞` is a monotone
sequence of measurable functions and `hm : m ≤ mΩ` on a probability space, then
`P⁻[fun ω ↦ ⨆ n, f n ω | m] =ᵐ[P] fun ω ↦ ⨆ n, P⁻[f n | m] ω`. -/
theorem condLExp_iSup {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hmono : Monotone f) :
    P⁻[fun ω ↦ ⨆ n, f n ω | m] =ᵐ[P] fun ω ↦ ⨆ n, P⁻[f n | m] ω := by
  refine (ae_eq_condLExp hm P (fun ω ↦ ⨆ n, f n ω)
    (Measurable.iSup fun n ↦ measurable_condLExp m P (f n)) fun s hs ↦ ?_).symm
  have hstep : ∀ n, ∀ᵐ ω ∂P.restrict s, P⁻[f n | m] ω ≤ P⁻[f (n + 1) | m] ω := fun n ↦
    ae_restrict_of_ae (condLExp_mono (Eventually.of_forall (hmono (Nat.le_succ n))))
  calc ∫⁻ ω in s, (⨆ n, P⁻[f n | m] ω) ∂P
      = ⨆ n, ∫⁻ ω in s, P⁻[f n | m] ω ∂P :=
        lintegral_iSup_ae (fun n ↦ measurable_condLExp' m P (f n)) hstep
    _ = ⨆ n, ∫⁻ ω in s, f n ω ∂P := by
        simp_rw [setLIntegral_condLExp hm P _ hs]
    _ = ∫⁻ ω in s, (⨆ n, f n ω) ∂P :=
        (lintegral_iSup hf hmono).symm

/-! ### Optional stopping theorem under integrable stopping time and bounded conditional steps -/

/-- Pointwise tail-indicator identity for an extended-natural value: `(k : ℝ≥0∞)` equals the sum of
indicators of `{t < k}` over `t : ℕ`. -/
private lemma tsum_indicator_lt_eq_toENNReal {Ω : Type*} (T : Ω → ℕ∞) (ω : Ω) :
    (∑' t : ℕ, ({ω' | (t : ℕ∞) < T ω'}.indicator (1 : Ω → ℝ≥0∞) ω)) = (T ω : ℝ≥0∞) := by
  cases hT : T ω with
  | top =>
    have hind : ∀ t : ℕ, ({ω' | (t : ℕ∞) < T ω'}.indicator (1 : Ω → ℝ≥0∞) ω) = 1 := fun t ↦ by
      rw [Set.indicator_of_mem]
      · rfl
      · simp [hT]
    simp_rw [hind]
    rw [ENat.toENNReal_top]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | coe k =>
    rw [tsum_eq_sum (s := Finset.range k)]
    · have hmem : ∀ t ∈ Finset.range k,
          ({ω' | (t : ℕ∞) < T ω'}.indicator (1 : Ω → ℝ≥0∞) ω) = 1 := fun t ht ↦ by
        rw [Set.indicator_of_mem]
        · rfl
        · simp only [Set.mem_ofPred_eq, hT]
          exact_mod_cast Finset.mem_range.mp ht
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ENat.toENNReal_coe]
    · intro t ht
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq, hT, not_lt]
      exact_mod_cast le_of_not_gt (Finset.mem_range.not.mp ht)

/-- On any `ℱ 0`-measurable set `A`, the series of tail measures `P (A ∩ {t < T})` equals the set
Lebesgue integral `∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P`. -/
private lemma tsum_measure_inter_lt_eq_setLIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    (∑' t : ℕ, P (A ∩ {ω | (t : ℕ∞) < T ω})) = ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P := by
  have hA_m : MeasurableSet A := ℱ.le 0 A hA
  have hmeas_lt : ∀ t : ℕ, MeasurableSet {ω | (t : ℕ∞) < T ω} := fun t ↦ by
    have hcompl : {ω | (t : ℕ∞) < T ω} = {ω | T ω ≤ (t : ℕ∞)}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hcompl]
    exact (ℱ.le t _ (hT t)).compl
  have hmeas_inter : ∀ t : ℕ, MeasurableSet (A ∩ {ω | (t : ℕ∞) < T ω}) := fun t ↦
    hA_m.inter (hmeas_lt t)
  have hpt : ∀ ω : Ω,
      (∑' t : ℕ, (A ∩ {ω' | (t : ℕ∞) < T ω'}).indicator (1 : Ω → ℝ≥0∞) ω) =
        A.indicator (fun ω' ↦ (T ω' : ℝ≥0∞)) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, ← tsum_indicator_lt_eq_toENNReal T ω]
      refine tsum_congr fun t ↦ ?_
      by_cases ht : (t : ℕ∞) < T ω
      · have hmem1 : ω ∈ A ∩ {ω' | (t : ℕ∞) < T ω'} := ⟨hω, ht⟩
        have hmem2 : ω ∈ {ω' | (t : ℕ∞) < T ω'} := ht
        rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
      · have hnot1 : ω ∉ A ∩ {ω' | (t : ℕ∞) < T ω'} := fun h ↦ ht h.2
        have hnot2 : ω ∉ {ω' | (t : ℕ∞) < T ω'} := ht
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    · rw [Set.indicator_of_notMem hω]
      have hnot : ∀ t : ℕ, ω ∉ A ∩ {ω' | (t : ℕ∞) < T ω'} := fun _ h ↦ hω h.1
      simp_rw [Set.indicator_of_notMem (hnot _), tsum_zero]
  calc ∑' t : ℕ, P (A ∩ {ω | (t : ℕ∞) < T ω})
      = ∑' t : ℕ, ∫⁻ ω, (A ∩ {ω' | (t : ℕ∞) < T ω'}).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
        refine tsum_congr fun t ↦ ?_
        rw [lintegral_indicator_one (hmeas_inter t)]
    _ = ∫⁻ ω, ∑' t : ℕ, (A ∩ {ω' | (t : ℕ∞) < T ω'}).indicator (1 : Ω → ℝ≥0∞) ω ∂P :=
        (lintegral_tsum fun t ↦ (measurable_one.indicator (hmeas_inter t)).aemeasurable).symm
    _ = ∫⁻ ω, A.indicator (fun ω' ↦ (T ω' : ℝ≥0∞)) ω ∂P := lintegral_congr hpt
    _ = ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P := lintegral_indicator hA_m _

/-- Exact telescoping identity for the stopped process at the finite truncation
`minStoppingTime T n`. -/
private lemma sub_minStoppingTime_eq_sum_indicator {Ω : Type*} (X : ℕ → Ω → ℝ) (T : Ω → ℕ∞)
    (n : ℕ) (ω : Ω) :
    X (minStoppingTime T n ω) ω - X 0 ω =
      ∑ t ∈ Finset.range n,
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun ω' ↦ X (t + 1) ω' - X t ω') ω := by
  induction n with
  | zero => simp [minStoppingTime_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases hlt : (n : ℕ∞) < T ω
    · have hle_succ : ((n + 1 : ℕ) : ℕ∞) ≤ T ω := Order.add_one_le_of_lt hlt
      have hmin_n : minStoppingTime T n ω = n := minStoppingTime_of_ge hlt.le
      have hmin_succ : minStoppingTime T (n + 1) ω = n + 1 := minStoppingTime_of_ge hle_succ
      have hmem : ω ∈ {ω' | (n : ℕ∞) < T ω'} := hlt
      rw [hmin_n, hmin_succ, Set.indicator_of_mem hmem]
      ring
    · have hle_n : T ω ≤ (n : ℕ∞) := not_lt.mp hlt
      have hle_succ : T ω ≤ ((n + 1 : ℕ) : ℕ∞) :=
        hle_n.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ n))
      have hnot : ω ∉ {ω' | (n : ℕ∞) < T ω'} := hlt
      rw [minStoppingTime_of_le hle_n, minStoppingTime_of_le hle_succ,
        Set.indicator_of_notMem hnot, add_zero]

/-- `ℱ t`-measurability of the localized continuation event `A ∩ {ω | (t : ℕ∞) < T ω}`. -/
private lemma measurableSet_inter_lt_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (t : ℕ) :
    MeasurableSet[ℱ t] (A ∩ {ω | (t : ℕ∞) < T ω}) := by
  have hcompl : {ω | (t : ℕ∞) < T ω} = {ω | T ω ≤ (t : ℕ∞)}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl]
  exact (ℱ.mono (Nat.zero_le t) A hA).inter (hT t).compl

/-- Core `L¹`-domination and dominated convergence helper for `stoppedValue X T` restricted to an
`ℱ 0`-measurable set `A` with `∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤`. -/
private lemma integrableOn_and_tendsto_setIntegral_stoppedValue {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (hTA : ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, ω ∈ A → (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c) :
    IntegrableOn (stoppedValue X T) A P ∧
      Tendsto (fun n : ℕ ↦
          ∫ ω in A, stoppedValue X (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞)) ω ∂P)
        atTop (𝓝 (∫ ω in A, stoppedValue X T ω ∂P)) := by
  have hA_m : MeasurableSet A := ℱ.le 0 A hA
  let E : ℕ → Set Ω := fun t ↦ A ∩ {ω | (t : ℕ∞) < T ω}
  have hE_Ft : ∀ t, MeasurableSet[ℱ t] (E t) :=
    measurableSet_inter_lt_stoppingTime hT hA
  have hE_m : ∀ t, MeasurableSet (E t) := fun t ↦ ℱ.le t _ (hE_Ft t)
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦ ((hX t).mono (ℱ.le t)).measurable
  let g : ℕ → Ω → ℝ≥0∞ := fun t ↦
    (E t).indicator (fun ω ↦ ENNReal.ofReal |X (t + 1) ω - X t ω|)
  have hg_meas : ∀ t, Measurable (g t) := fun t ↦
    ((continuous_abs.measurable.comp ((hX_meas (t + 1)).sub (hX_meas t))).ennreal_ofReal).indicator
      (hE_m t)
  let S : Ω → ℝ≥0∞ := fun ω ↦ ∑' t : ℕ, g t ω
  have hS_meas : Measurable S := by
    simp_rw [S, ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun t _ ↦ hg_meas t
  have hg_lintegral : ∀ t : ℕ, ∫⁻ ω, g t ω ∂P ≤ ENNReal.ofReal c * P (E t) := fun t ↦ by
    have hdiff_int : Integrable (fun ω ↦ |X (t + 1) ω - X t ω|) P :=
      ((hX_int (t + 1)).sub (hX_int t)).abs
    have hind_eq : g t = fun ω ↦
        ENNReal.ofReal ((E t).indicator (fun ω' ↦ |X (t + 1) ω' - X t ω'|) ω) := by
      ext ω
      by_cases hω : ω ∈ E t
      · simp [g, Set.indicator_of_mem hω]
      · simp [g, Set.indicator_of_notMem hω]
    rw [hind_eq, ← ofReal_integral_eq_lintegral_ofReal (hdiff_int.indicator (hE_m t))
      (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω),
      integral_indicator (hE_m t), ← setIntegral_condExp (ℱ.le t) hdiff_int (hE_Ft t)]
    have hcond_le : ∀ᵐ ω ∂P.restrict (E t),
        P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c := by
      rw [ae_restrict_iff' (hE_m t)]
      filter_upwards [hstep t] with ω hω hmem
      exact hω hmem.1 hmem.2
    have hint_le : ∫ ω in E t, P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ∂P ≤
        c * P.real (E t) := by
      calc ∫ ω in E t, P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ∂P
          ≤ ∫ _ in E t, c ∂P :=
            setIntegral_mono_ae_restrict integrable_condExp.integrableOn
              (integrableOn_const (measure_ne_top P _)) hcond_le
        _ = c * P.real (E t) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc ENNReal.ofReal (∫ ω in E t, P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ∂P)
        ≤ ENNReal.ofReal (c * P.real (E t)) := ENNReal.ofReal_le_ofReal hint_le
      _ = ENNReal.ofReal c * ENNReal.ofReal (P.real (E t)) := ENNReal.ofReal_mul hc
      _ = ENNReal.ofReal c * P (E t) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P (E t))]
  have hS_lt_top : ∫⁻ ω, S ω ∂P < ⊤ := by
    calc ∫⁻ ω, S ω ∂P
        = ∑' t : ℕ, ∫⁻ ω, g t ω ∂P :=
          lintegral_tsum fun t ↦ (hg_meas t).aemeasurable
      _ ≤ ∑' t : ℕ, ENNReal.ofReal c * P (E t) := tsum_le_tsum hg_lintegral
      _ = ENNReal.ofReal c * ∑' t : ℕ, P (E t) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal c * ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P := by
          rw [tsum_measure_inter_lt_eq_setLIntegral hT hA]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTA
  have hS_ae_lt : ∀ᵐ ω ∂P, S ω < ⊤ := ae_lt_top hS_meas hS_lt_top.ne
  have hS_int : Integrable (fun ω ↦ (S ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hS_meas.aemeasurable hS_lt_top.ne
  let Z : Ω → ℝ := fun ω ↦ A.indicator (fun ω' ↦ |X 0 ω'|) ω + (S ω).toReal
  have hZ_int : Integrable Z P := ((hX_int 0).abs.indicator hA_m).add hS_int
  let F : ℕ → Ω → ℝ := fun n ↦
    A.indicator (stoppedValue X (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞)))
  have hF_int : ∀ n : ℕ, Integrable (F n) P := fun n ↦
    (integrable_stoppedValue ℕ (isStoppingTime_minStoppingTime hT n) hX_int fun ω ↦ by
      rw [coe_minStoppingTime]; exact min_le_right _ _).indicator hA_m
  have hF_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ Z ω := fun n ↦ by
    filter_upwards [hS_ae_lt] with ω hSω
    by_cases hωA : ω ∈ A
    · simp only [F, Z, Set.indicator_of_mem hωA, stoppedValue_minStoppingTime, Real.norm_eq_abs]
      have htel : X (minStoppingTime T n ω) ω = X 0 ω + ∑ t ∈ Finset.range n,
          {ω' | (t : ℕ∞) < T ω'}.indicator (fun ω' ↦ X (t + 1) ω' - X t ω') ω := by
        linarith [sub_minStoppingTime_eq_sum_indicator X T n ω]
      have hsum_le_S :
          ENNReal.ofReal (∑ t ∈ Finset.range n,
              {ω' | (t : ℕ∞) < T ω'}.indicator (fun ω' ↦ |X (t + 1) ω' - X t ω'|) ω) ≤ S ω := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun t _ ↦
          Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω)]
        refine (sum_le_tsum (Finset.range n)).trans_eq ?_
        refine tsum_congr fun t ↦ ?_
        by_cases ht : (t : ℕ∞) < T ω
        · have hmem1 : ω ∈ {ω' | (t : ℕ∞) < T ω'} := ht
          have hmem2 : ω ∈ E t := ⟨hωA, ht⟩
          rw [Set.indicator_of_mem hmem1]
          dsimp only [g]
          rw [Set.indicator_of_mem hmem2]
        · have hnot1 : ω ∉ {ω' | (t : ℕ∞) < T ω'} := ht
          have hnot2 : ω ∉ E t := fun h ↦ ht h.2
          rw [Set.indicator_of_notMem hnot1, ENNReal.ofReal_zero]
          dsimp only [g]
          rw [Set.indicator_of_notMem hnot2]
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range n,
          {ω' | (t : ℕ∞) < T ω'}.indicator (fun ω' ↦ |X (t + 1) ω' - X t ω'|) ω :=
        Finset.sum_nonneg fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω
      have hsum_real : ∑ t ∈ Finset.range n,
          {ω' | (t : ℕ∞) < T ω'}.indicator (fun ω' ↦ |X (t + 1) ω' - X t ω'|) ω ≤
            (S ω).toReal := by
        have hto := ENNReal.toReal_mono hSω.ne hsum_le_S
        rwa [ENNReal.toReal_ofReal hsum_nn] at hto
      have habs_tel : |X (minStoppingTime T n ω) ω| ≤ |X 0 ω| + ∑ t ∈ Finset.range n,
          {ω' | (t : ℕ∞) < T ω'}.indicator (fun ω' ↦ |X (t + 1) ω' - X t ω'|) ω := by
        rw [htel]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        by_cases ht : (t : ℕ∞) < T ω
        · have hmem : ω ∈ {ω' | (t : ℕ∞) < T ω'} := ht
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        · have hnot : ω ∉ {ω' | (t : ℕ∞) < T ω'} := ht
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, abs_zero]
      linarith
    · simp only [F, Z, Set.indicator_of_notMem hωA, norm_zero, zero_add]
      exact ENNReal.toReal_nonneg
  have hT_ae_lt : ∀ᵐ ω ∂P, ω ∈ A → T ω < ⊤ := by
    rw [← ae_restrict_iff' hA_m]
    filter_upwards [ae_lt_top (measurable_toENNReal_stoppingTime hT) hTA.ne] with ω hω
    exact ENat.toENNReal_lt_top.mp hω
  have hF_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 (A.indicator (stoppedValue X T) ω)) := by
    filter_upwards [hT_ae_lt] with ω hω
    by_cases hωA : ω ∈ A
    · have hfin : T ω < ⊤ := hω hωA
      lift T ω to ℕ using hfin.ne with k hk
      refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ ?_
      have hmin : minStoppingTime T n ω = k := by
        rw [minStoppingTime_of_le (by rw [← hk]; exact ENat.natCast_le_natCast.mpr hn), ← hk,
          ENat.toNat_natCast]
      have hsv : stoppedValue X T ω = X k ω := by
        change X (T ω).untopA ω = X k ω
        rw [← hk]
        rfl
      simp only [F, Set.indicator_of_mem hωA, stoppedValue_minStoppingTime, hmin, hsv]
    · simp [F, Set.indicator_of_notMem hωA]
  have haesm_lim : AEStronglyMeasurable (A.indicator (stoppedValue X T)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hF_int n).aestronglyMeasurable) hF_tendsto
  have hlim_bound : ∀ᵐ ω ∂P, ‖A.indicator (stoppedValue X T) ω‖ ≤ Z ω := by
    filter_upwards [hF_tendsto, ae_all_iff.mpr hF_bound] with ω htend hb
    exact le_of_tendsto (htend.norm) (Eventually.of_forall hb)
  have hint_ind : Integrable (A.indicator (stoppedValue X T)) P :=
    hZ_int.mono' haesm_lim hlim_bound
  have htend_int :
      Tendsto (fun n : ℕ ↦ ∫ ω, F n ω ∂P) atTop
        (𝓝 (∫ ω, A.indicator (stoppedValue X T) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence Z (fun n ↦ (hF_int n).aestronglyMeasurable)
      hZ_int hF_bound hF_tendsto
  simp_rw [F, integral_indicator hA_m] at htend_int
  exact ⟨(integrable_indicator_iff hA_m).mp hint_ind, htend_int⟩

/-- Finite-horizon identity for the localized expectation of `stoppedValue X (minStoppingTime T n)`
on an `ℱ 0`-measurable set `A`. -/
private lemma setIntegral_stoppedValue_minStoppingTime_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (n : ℕ) :
    ∫ ω in A, stoppedValue X (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞)) ω ∂P =
      ∫ ω in A, X 0 ω ∂P + ∑ t ∈ Finset.range n,
        ∫ ω in A ∩ {ω' | (t : ℕ∞) < T ω'}, (P[X (t + 1) | ℱ t] ω - X t ω) ∂P := by
  have hA_m : MeasurableSet A := ℱ.le 0 A hA
  let E : ℕ → Set Ω := fun t ↦ A ∩ {ω | (t : ℕ∞) < T ω}
  have hE_Ft : ∀ t, MeasurableSet[ℱ t] (E t) := measurableSet_inter_lt_stoppingTime hT hA
  have hE_m : ∀ t, MeasurableSet (E t) := fun t ↦ ℱ.le t _ (hE_Ft t)
  have hpt : A.indicator (stoppedValue X (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞))) =
      fun ω ↦ A.indicator (X 0) ω +
        ∑ t ∈ Finset.range n, (E t).indicator (fun ω' ↦ X (t + 1) ω' - X t ω') ω := by
    ext ω
    by_cases hωA : ω ∈ A
    · simp only [Set.indicator_of_mem hωA, stoppedValue_minStoppingTime]
      have htel := sub_minStoppingTime_eq_sum_indicator X T n ω
      have hsum_eq :
          (∑ t ∈ Finset.range n,
              {ω' | (t : ℕ∞) < T ω'}.indicator (fun ω' ↦ X (t + 1) ω' - X t ω') ω) =
            ∑ t ∈ Finset.range n, (E t).indicator (fun ω' ↦ X (t + 1) ω' - X t ω') ω := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : (t : ℕ∞) < T ω
        · have hmem1 : ω ∈ {ω' | (t : ℕ∞) < T ω'} := ht
          have hmem2 : ω ∈ E t := ⟨hωA, ht⟩
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
        · have hnot1 : ω ∉ {ω' | (t : ℕ∞) < T ω'} := ht
          have hnot2 : ω ∉ E t := fun h ↦ ht h.2
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      linarith
    · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA, zero_add]
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnot : ω ∉ E t := fun h ↦ hωA h.1
      exact Set.indicator_of_notMem hnot _
  have hint_term : ∀ t : ℕ,
      Integrable ((E t).indicator (fun ω' ↦ X (t + 1) ω' - X t ω')) P := fun t ↦
    ((hX_int (t + 1)).sub (hX_int t)).indicator (hE_m t)
  have hint_sum : Integrable (fun ω ↦
      ∑ t ∈ Finset.range n, (E t).indicator (fun ω' ↦ X (t + 1) ω' - X t ω') ω) P :=
    integrable_finsetSum _ fun t _ ↦ hint_term t
  rw [← integral_indicator hA_m, hpt, integral_add ((hX_int 0).indicator hA_m) hint_sum,
    integral_indicator hA_m, integral_finsetSum _ fun t _ ↦ hint_term t]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_indicator (hE_m t),
    integral_sub (hX_int (t + 1)).integrableOn (hX_int t).integrableOn,
    ← setIntegral_condExp (ℱ.le t) (hX_int (t + 1)) (hE_Ft t),
    ← integral_sub integrable_condExp.integrableOn (hX_int t).integrableOn]

/-- Localized integrability of `stoppedValue X T` on an `ℱ 0`-measurable set `A` with
`∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤` under bounded conditional step differences. -/
theorem integrableOn_stoppedValue_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (hTA : ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, ω ∈ A → (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c) :
    IntegrableOn (stoppedValue X T) A P :=
  (integrableOn_and_tendsto_setIntegral_stoppedValue hX hX_int hT hA hTA hc hstep).1

/-- Localized supermartingale optional stopping inequality on an `ℱ 0`-measurable set `A` with
`∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤`. -/
theorem setIntegral_stoppedValue_le_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (hTA : ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, ω ∈ A → (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, ω ∈ A → (t : ℕ∞) < T ω →
      0 ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∫ ω in A, stoppedValue X T ω ∂P ≤ ∫ ω in A, X 0 ω ∂P := by
  have htend :=
    (integrableOn_and_tendsto_setIntegral_stoppedValue hX hX_int hT hA hTA hc hstep).2
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  rw [setIntegral_stoppedValue_minStoppingTime_eq hX_int hT hA n]
  have hsum_le : ∑ t ∈ Finset.range n,
      ∫ ω in A ∩ {ω' | (t : ℕ∞) < T ω'}, (P[X (t + 1) | ℱ t] ω - X t ω) ∂P ≤ 0 := by
    refine Finset.sum_nonpos fun t _ ↦ ?_
    have hE_m : MeasurableSet (A ∩ {ω' | (t : ℕ∞) < T ω'}) :=
      ℱ.le t _ (measurableSet_inter_lt_stoppingTime hT hA t)
    refine setIntegral_nonpos_ae hE_m ?_
    filter_upwards [hdrift t] with ω hω hmem
    linarith [hω hmem.1 hmem.2]
  linarith

/-- Localized submartingale optional stopping inequality on an `ℱ 0`-measurable set `A` with
`∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤`. -/
theorem setIntegral_stoppedValue_ge_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (hTA : ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, ω ∈ A → (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, ω ∈ A → (t : ℕ∞) < T ω →
      X t ω - P[X (t + 1) | ℱ t] ω ≤ 0) :
    ∫ ω in A, X 0 ω ∂P ≤ ∫ ω in A, stoppedValue X T ω ∂P := by
  have htend :=
    (integrableOn_and_tendsto_setIntegral_stoppedValue hX hX_int hT hA hTA hc hstep).2
  refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  rw [setIntegral_stoppedValue_minStoppingTime_eq hX_int hT hA n]
  have hsum_ge : 0 ≤ ∑ t ∈ Finset.range n,
      ∫ ω in A ∩ {ω' | (t : ℕ∞) < T ω'}, (P[X (t + 1) | ℱ t] ω - X t ω) ∂P := by
    refine Finset.sum_nonneg fun t _ ↦ ?_
    have hE_m : MeasurableSet (A ∩ {ω' | (t : ℕ∞) < T ω'}) :=
      ℱ.le t _ (measurableSet_inter_lt_stoppingTime hT hA t)
    refine setIntegral_nonneg_ae hE_m ?_
    filter_upwards [hdrift t] with ω hω hmem
    linarith [hω hmem.1 hmem.2]
  linarith

/-- Integrability of `stoppedValue X T` for a strongly adapted integrable process `X` at an
integrable stopping time `T` with bounded conditional absolute step differences. -/
theorem optional_stopping_integrable_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) (hT_fin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c) :
    Integrable (stoppedValue X T) P := by
  rw [← integrableOn_univ]
  refine integrableOn_stoppedValue_of_adapted hX hX_int hT MeasurableSet.univ
    (by simpa only [setLIntegral_univ] using hT_fin) hc fun t ↦ ?_
  filter_upwards [hstep t] with ω hω _ ht using hω ht

/-- Supermartingale optional stopping theorem for a general filtration `ℱ`: under `E[T] < ∞`,
bounded conditional absolute steps up to `T`, and nonnegative drift up to `T`,
`∫ ω, stoppedValue X T ω ∂P ≤ ∫ ω, X 0 ω ∂P`. -/
theorem optional_stopping_supermartingale_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) (hT_fin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → 0 ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∫ ω, stoppedValue X T ω ∂P ≤ ∫ ω, X 0 ω ∂P := by
  simpa only [setIntegral_univ] using
    setIntegral_stoppedValue_le_of_adapted hX hX_int hT MeasurableSet.univ
      (by simpa only [setLIntegral_univ] using hT_fin) hc
      (fun t ↦ by filter_upwards [hstep t] with ω hω _ ht using hω ht)
      (fun t ↦ by filter_upwards [hdrift t] with ω hω _ ht using hω ht)

/-- Submartingale optional stopping theorem for a general filtration `ℱ`: under `E[T] < ∞`,
bounded conditional absolute steps up to `T`, and nonpositive drift up to `T`,
`∫ ω, X 0 ω ∂P ≤ ∫ ω, stoppedValue X T ω ∂P`. -/
theorem optional_stopping_submartingale_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) (hT_fin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → X t ω - P[X (t + 1) | ℱ t] ω ≤ 0) :
    ∫ ω, X 0 ω ∂P ≤ ∫ ω, stoppedValue X T ω ∂P := by
  simpa only [setIntegral_univ] using
    setIntegral_stoppedValue_ge_of_adapted hX hX_int hT MeasurableSet.univ
      (by simpa only [setLIntegral_univ] using hT_fin) hc
      (fun t ↦ by filter_upwards [hstep t] with ω hω _ ht using hω ht)
      (fun t ↦ by filter_upwards [hdrift t] with ω hω _ ht using hω ht)

/-- Combined supermartingale and submartingale optional stopping theorem for a general filtration
`ℱ` under integrable stopping time `T` and bounded conditional absolute step differences. -/
theorem optional_stopping_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) (hT_fin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c) :
    ((∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → 0 ≤ X t ω - P[X (t + 1) | ℱ t] ω) →
        ∫ ω, stoppedValue X T ω ∂P ≤ ∫ ω, X 0 ω ∂P) ∧
      ((∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → X t ω - P[X (t + 1) | ℱ t] ω ≤ 0) →
        ∫ ω, X 0 ω ∂P ≤ ∫ ω, stoppedValue X T ω ∂P) :=
  ⟨optional_stopping_supermartingale_of_adapted hX hX_int hT hT_fin hc hstep,
    optional_stopping_submartingale_of_adapted hX hX_int hT hT_fin hc hstep⟩

/-- Integrability of `stoppedValue X T` with respect to the natural filtration of `X` under
`∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤` and bounded conditional absolute step differences up to `T`. -/
theorem optional_stopping_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime (Filtration.natural X hX) T)
    (hT_fin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | Filtration.natural X hX t] ω ≤ c) :
    Integrable (stoppedValue X T) P :=
  optional_stopping_integrable_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hT
    hT_fin hc hstep

/-- Supermartingale optional stopping theorem with respect to the natural filtration of `X`: if
`∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤`, conditional absolute step differences are bounded by `c` before `T`,
and the drift `X t - P[X (t + 1) | Filtration.natural X hX t]` is nonnegative before `T`, then
`∫ ω, stoppedValue X T ω ∂P ≤ ∫ ω, X 0 ω ∂P`. -/
theorem optional_stopping_supermartingale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime (Filtration.natural X hX) T)
    (hT_fin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | Filtration.natural X hX t] ω ≤ c)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      0 ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) :
    ∫ ω, stoppedValue X T ω ∂P ≤ ∫ ω, X 0 ω ∂P :=
  optional_stopping_supermartingale_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hT
    hT_fin hc hstep hdrift

/-- Submartingale optional stopping theorem with respect to the natural filtration of `X`: if
`∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤`, conditional absolute step differences are bounded by `c` before `T`,
and the drift `X t - P[X (t + 1) | Filtration.natural X hX t]` is nonpositive before `T`, then
`∫ ω, X 0 ω ∂P ≤ ∫ ω, stoppedValue X T ω ∂P`. -/
theorem optional_stopping_submartingale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime (Filtration.natural X hX) T)
    (hT_fin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | Filtration.natural X hX t] ω ≤ c)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      X t ω - P[X (t + 1) | Filtration.natural X hX t] ω ≤ 0) :
    ∫ ω, X 0 ω ∂P ≤ ∫ ω, stoppedValue X T ω ∂P :=
  optional_stopping_submartingale_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hT
    hT_fin hc hstep hdrift

/-- Optional stopping theorem with respect to the natural filtration of `X`, bundling both the
supermartingale and submartingale conclusions under integrable stopping time `T` and bounded
conditional absolute step differences before `T`. -/
theorem optional_stopping {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime (Filtration.natural X hX) T)
    (hT_fin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | Filtration.natural X hX t] ω ≤ c) :
    ((∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
        0 ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) →
      ∫ ω, stoppedValue X T ω ∂P ≤ ∫ ω, X 0 ω ∂P) ∧
    ((∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
        X t ω - P[X (t + 1) | Filtration.natural X hX t] ω ≤ 0) →
      ∫ ω, X 0 ω ∂P ≤ ∫ ω, stoppedValue X T ω ∂P) :=
  optional_stopping_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hT hT_fin hc hstep

/-! ### Azuma–Hoeffding concentration inequality -/

private lemma azuma_chord_eval_le_exp_add_sq {a b y : ℝ} (hab : a < b) (hy : y ∈ Set.Icc a b)
    (r : ℝ) :
    (b * Real.exp (r * a) - a * Real.exp (r * b)) / (b - a) +
        (Real.exp (r * b) - Real.exp (r * a)) / (b - a) * y ≤
      Real.exp (r * y + r ^ 2 * (b - a) ^ 2 / 8) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hchord := TauCeti.Probability.chord_le_exp (sub_nonpos.mpr hy.1) (sub_nonneg.mpr hy.2)
    (sub_lt_sub_right hab y) r
  rw [show (b - y) - (a - y) = b - a by ring] at hchord
  rw [show ((‖b - a‖₊ / 2) ^ 2 : ℝ) * r ^ 2 / 2 = r ^ 2 * (b - a) ^ 2 / 8 by
    rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos hba]; ring] at hchord
  have h1 : Real.exp (r * y) * Real.exp (r * (a - y)) = Real.exp (r * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (r * y) * Real.exp (r * (b - y)) = Real.exp (r * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac : (b * Real.exp (r * a) - a * Real.exp (r * b)) / (b - a) +
      (Real.exp (r * b) - Real.exp (r * a)) / (b - a) * y =
      Real.exp (r * y) *
        (((b - y) * Real.exp (r * (a - y)) - (a - y) * Real.exp (r * (b - y))) / (b - a)) := by
    rw [← h1, ← h2]; field_simp [hba.ne']; ring
  rw [hfac, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hchord (Real.exp_pos _).le

private lemma azuma_condExp_exp_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {D : Ω → ℝ} {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) (hD_int : Integrable D P) (hbound : ∀ᵐ ω ∂P, |D ω| ≤ c)
    (hdrift : P[D | m] ≤ᵐ[P] fun _ ↦ (0 : ℝ)) :
    P[fun ω ↦ Real.exp (lam * D ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  have hab : -c < c := by linarith
  have hIcc : ∀ᵐ ω ∂P, D ω ∈ Set.Icc (-c) c := hbound.mono fun _ hω ↦ abs_le.mp hω
  have hint_exp : Integrable (fun ω ↦ Real.exp (lam * D ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hD_int.aestronglyMeasurable.const_mul lam))
      (Real.exp (lam * c))
      (hIcc.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hω.2 hlam)
  have hlo : (fun _ ↦ -c) ≤ᵐ[P] P[D | m] := by
    simpa [condExp_const hm] using
      condExp_mono (m := m) (integrable_const (-c)) hD_int (hIcc.mono fun _ hω ↦ hω.1)
  have hhi : P[D | m] ≤ᵐ[P] fun _ ↦ c := by
    simpa [condExp_const hm] using
      condExp_mono (m := m) hD_int (integrable_const c) (hIcc.mono fun _ hω ↦ hω.2)
  let c₀ : ℝ := (c * Real.exp (lam * -c) - -c * Real.exp (lam * c)) / (c - -c)
  let c₁ : ℝ := (Real.exp (lam * c) - Real.exp (lam * -c)) / (c - -c)
  have h1 := condExp_mono (m := m) hint_exp ((integrable_const c₀).add (hD_int.const_mul c₁))
    (hIcc.mono fun _ hω ↦ Real.exp_mul_le_add_mul hab hω lam)
  have h2 := condExp_add (integrable_const c₀) (hD_int.const_mul c₁) m
  rw [condExp_const hm c₀] at h2
  filter_upwards [h1, h2, condExp_smul (m := m) (μ := P) c₁ D, hlo, hhi, hdrift] with
    ω h1 h2 h3 hlo hhi hdr
  have h3' : P[fun x ↦ c₁ * D x | m] ω = c₁ * P[D | m] ω := h3
  have hch := azuma_chord_eval_le_exp_add_sq hab ⟨hlo, hhi⟩ lam
  refine ((h1.trans_eq (by rw [h2, Pi.add_apply, h3'])).trans hch).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam hdr,
    show lam ^ 2 * (c - -c) ^ 2 / 8 = lam ^ 2 * c ^ 2 / 2 by ring]

private lemma azuma_abs_sub_le_of_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℝ}
    (hstep : ∀ k : ℕ, ∀ᵐ ω ∂P, |X (k + 1) ω - X k ω| ≤ c) (n : ℕ) :
    ∀ᵐ ω ∂P, |X n ω - X 0 ω| ≤ (n : ℝ) * c := by
  induction n with
  | zero => exact Eventually.of_forall fun ω ↦ by simp
  | succ n ih =>
    filter_upwards [ih, hstep n] with ω hω hstep_n
    have htri : |X (n + 1) ω - X 0 ω| ≤ |X (n + 1) ω - X n ω| + |X n ω - X 0 ω| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (X (n + 1) ω - X n ω) (X n ω - X 0 ω)
    push_cast
    linarith

private lemma azuma_integral_exp_mul_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam)
    (hstep : ∀ k : ℕ, ∀ᵐ ω ∂P, |X (k + 1) ω - X k ω| ≤ c)
    (hdrift : ∀ k : ℕ, ∀ᵐ ω ∂P, 0 ≤ X k ω - P[X (k + 1) | ℱ k] ω) (n : ℕ) :
    ∫ ω, Real.exp (lam * (X n ω - X 0 ω)) ∂P ≤
      Real.exp ((n : ℝ) * (lam ^ 2 * c ^ 2 / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Y : Ω → ℝ := fun ω ↦ Real.exp (lam * (X n ω - X 0 ω))
    let Z : Ω → ℝ := fun ω ↦ Real.exp (lam * (X (n + 1) ω - X n ω))
    have hprod : ∀ ω, Real.exp (lam * (X (n + 1) ω - X 0 ω)) = Y ω * Z ω := fun ω ↦ by
      simp only [Y, Z, ← Real.exp_add]; congr 1; ring
    have hY_meas : StronglyMeasurable[ℱ n] Y :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((hX n).sub ((hX 0).mono (ℱ.mono (Nat.zero_le n)))).const_mul lam)
    have hZ_meas : StronglyMeasurable[ℱ (n + 1)] Z :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((hX (n + 1)).sub ((hX n).mono (ℱ.mono (Nat.le_succ n)))).const_mul lam)
    have hY_bdd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ Real.exp (lam * ((n : ℝ) * c)) :=
      (azuma_abs_sub_le_of_step hstep n).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam
    have hZ_bdd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ Real.exp (lam * c) :=
      (hstep n).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam
    have hY_int : Integrable Y P :=
      Integrable.of_bound (hY_meas.mono (ℱ.le n)).aestronglyMeasurable _ hY_bdd
    have hZ_int : Integrable Z P :=
      Integrable.of_bound (hZ_meas.mono (ℱ.le (n + 1))).aestronglyMeasurable _ hZ_bdd
    have hYZ_int : Integrable (fun ω ↦ Y ω * Z ω) P :=
      Integrable.of_bound
        ((hY_meas.mono (ℱ.le n)).aestronglyMeasurable.mul
          (hZ_meas.mono (ℱ.le (n + 1))).aestronglyMeasurable)
        (Real.exp (lam * ((n : ℝ) * c)) * Real.exp (lam * c))
        (by
          filter_upwards [hY_bdd, hZ_bdd] with ω hYω hZω
          rw [norm_mul]
          exact mul_le_mul hYω hZω (norm_nonneg _) (Real.exp_pos _).le)
    have hD_drift : P[fun ω ↦ X (n + 1) ω - X n ω | ℱ n] ≤ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hself := condExp_of_stronglyMeasurable (ℱ.le n) (hX n) (hX_int n)
      filter_upwards [condExp_sub (hX_int (n + 1)) (hX_int n) (ℱ n), hdrift n] with ω hsub hdr
      have hsub' : P[fun ω ↦ X (n + 1) ω - X n ω | ℱ n] ω =
          P[X (n + 1) | ℱ n] ω - P[X n | ℱ n] ω := hsub
      rw [hsub', hself]
      linarith
    have hstep_ce : P[Z | ℱ n] ≤ᵐ[P] fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 2) :=
      azuma_condExp_exp_mul_le (ℱ.le n) hc hlam ((hX_int (n + 1)).sub (hX_int n))
        (hstep n) hD_drift
    have hpull : P[fun ω ↦ Y ω * Z ω | ℱ n] =ᵐ[P] fun ω ↦ Y ω * P[Z | ℱ n] ω :=
      condExp_mul_of_stronglyMeasurable_left hY_meas hYZ_int hZ_int
    calc ∫ ω, Real.exp (lam * (X (n + 1) ω - X 0 ω)) ∂P
        = ∫ ω, Y ω * Z ω ∂P := by simp_rw [hprod]
      _ = ∫ ω, P[fun ω ↦ Y ω * Z ω | ℱ n] ω ∂P := (integral_condExp (ℱ.le n)).symm
      _ = ∫ ω, Y ω * P[Z | ℱ n] ω ∂P := integral_congr_ae hpull
      _ ≤ ∫ ω, Y ω * Real.exp (lam ^ 2 * c ^ 2 / 2) ∂P :=
          integral_mono_ae (integrable_condExp.congr hpull) (hY_int.mul_const _)
            (hstep_ce.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le)
      _ = (∫ ω, Y ω ∂P) * Real.exp (lam ^ 2 * c ^ 2 / 2) := integral_mul_const _ _
      _ ≤ Real.exp ((n : ℝ) * (lam ^ 2 * c ^ 2 / 2)) * Real.exp (lam ^ 2 * c ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * (lam ^ 2 * c ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Azuma–Hoeffding upper-tail inequality for a process `X` strongly adapted to `ℱ` with
nonnegative drift and step differences strictly bounded by `c > 0`. -/
theorem azuma_hoeffding_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {c : ℝ} (hc : 0 < c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, |X t ω - X (t + 1) ω| < c)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, 0 ≤ X t ω - P[X (t + 1) | ℱ t] ω)
    (t : ℕ) {r : ℝ} (hr : 0 < r) :
    P.real {ω | r ≤ X t ω - X 0 ω} ≤
      Real.exp (-r ^ 2 / (2 * (t : ℝ) * c ^ 2)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hempty : {ω | r ≤ X 0 ω - X 0 ω} = ∅ := by
      ext ω
      simp only [sub_self, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hr
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hbound : ∀ k : ℕ, ∀ᵐ ω ∂P, |X (k + 1) ω - X k ω| ≤ c :=
      fun k ↦ (hstep k).mono fun _ hω ↦ by rw [abs_sub_comm]; exact hω.le
    set V : ℝ := (t : ℝ) * c ^ 2
    have hV_pos : 0 < V := mul_pos (Nat.cast_pos.mpr ht) (sq_pos_of_pos hc)
    set lam : ℝ := r / V
    have hlam : 0 ≤ lam := div_nonneg hr.le hV_pos.le
    have hdiff_meas : StronglyMeasurable[ℱ t] (fun ω ↦ X t ω - X 0 ω) :=
      (hX t).sub ((hX 0).mono (ℱ.mono (Nat.zero_le t)))
    have hint : Integrable (fun ω ↦ Real.exp (lam * (X t ω - X 0 ω))) P :=
      Integrable.of_bound
        ((Real.continuous_exp.comp_stronglyMeasurable (hdiff_meas.const_mul lam)).mono
          (ℱ.le t)).aestronglyMeasurable
        (Real.exp (lam * ((t : ℝ) * c)))
        ((azuma_abs_sub_le_of_step hbound t).mono fun _ hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hint (Real.exp (lam * r))
    have hsub : {ω | r ≤ X t ω - X 0 ω} ⊆
        {ω | Real.exp (lam * r) ≤ Real.exp (lam * (X t ω - X 0 ω))} := fun _ hω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
    have hmeas_le : Real.exp (lam * r) * P.real {ω | r ≤ X t ω - X 0 ω} ≤
        Real.exp ((t : ℝ) * (lam ^ 2 * c ^ 2 / 2)) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmarkov.trans (azuma_integral_exp_mul_sub_le hX hX_int hc hlam hbound hdrift t))
    have hdiv : P.real {ω | r ≤ X t ω - X 0 ω} ≤
        Real.exp ((t : ℝ) * (lam ^ 2 * c ^ 2 / 2) - lam * r) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmeas_le
    refine hdiv.trans_eq ?_
    congr 1
    dsimp only [lam, V]
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp [ht_ne, hc_ne]
    ring

/-- Azuma–Hoeffding upper-tail inequality with respect to the natural filtration of `X`: if
`|X t - X (t + 1)| < c` almost surely for `c > 0` and `X` has nonnegative drift at every step,
then `P.real {ω | r ≤ X t ω - X 0 ω} ≤ Real.exp (-r ^ 2 / (2 * t * c ^ 2))` for all `t : ℕ` and
`r > 0`. -/
theorem azuma_hoeffding {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {c : ℝ} (hc : 0 < c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P, |X t ω - X (t + 1) ω| < c)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      0 ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω)
    (t : ℕ) {r : ℝ} (hr : 0 < r) :
    P.real {ω | r ≤ X t ω - X 0 ω} ≤
      Real.exp (-r ^ 2 / (2 * (t : ℝ) * c ^ 2)) :=
  azuma_hoeffding_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hc hstep hdrift t hr

/-! ### Appendix convergence lemma for natural-valued random variables -/

/-- Exact decomposition of the Lebesgue expectation of a measurable `ℕ`-valued random variable into
its weighted point-mass series `∑' x : ℕ, (x : ℝ≥0∞) * P {ω | Y ω = x}`. -/
private lemma lintegral_natCast_eq_tsum_mul_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℕ} (hY : Measurable Y) :
    ∫⁻ ω, (Y ω : ℝ≥0∞) ∂P = ∑' x : ℕ, (x : ℝ≥0∞) * P {ω | Y ω = x} := by
  have hmeas_eq : ∀ x : ℕ, MeasurableSet {ω | Y ω = x} :=
    fun x ↦ hY (measurableSet_singleton x)
  have hpt : ∀ ω : Ω, (Y ω : ℝ≥0∞) =
      ∑' x : ℕ, ({ω' | Y ω' = x}.indicator (fun _ ↦ (x : ℝ≥0∞)) ω) := fun ω ↦ by
    rw [tsum_eq_single (Y ω)]
    · simp [Set.indicator_of_mem]
    · intro x hx
      exact Set.indicator_of_notMem (Ne.symm hx) _
  calc ∫⁻ ω, (Y ω : ℝ≥0∞) ∂P
      = ∫⁻ ω, ∑' x : ℕ, ({ω' | Y ω' = x}.indicator (fun _ ↦ (x : ℝ≥0∞)) ω) ∂P :=
        lintegral_congr hpt
    _ = ∑' x : ℕ, ∫⁻ ω, ({ω' | Y ω' = x}.indicator (fun _ ↦ (x : ℝ≥0∞)) ω) ∂P :=
        lintegral_tsum fun x ↦ (measurable_const.indicator (hmeas_eq x)).aemeasurable
    _ = ∑' x : ℕ, (x : ℝ≥0∞) * P {ω | Y ω = x} := by
        refine tsum_congr fun x ↦ ?_
        rw [lintegral_indicator (hmeas_eq x), setLIntegral_const]

/-- For a measurable `ℕ`-valued random variable `Y`, the finite partial sum of point-mass real
probabilities over `Finset.range k` equals `P.real {ω | Y ω < k}`. -/
private lemma sum_range_measureReal_eq_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℕ} (hY : Measurable Y) (k : ℕ) :
    ∑ x ∈ Finset.range k, P.real {ω | Y ω = x} = P.real {ω | Y ω < k} := by
  have hset : {ω | Y ω < k} = ⋃ x ∈ Finset.range k, {ω | Y ω = x} := by
    ext ω; simp [Finset.mem_range]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ) (fun x ↦ {ω | Y ω = x}) :=
    fun x _ y _ hxy ↦ Set.disjoint_left.mpr fun _ hx hy ↦ hxy (hx.symm.trans hy)
  rw [hset, measureReal_biUnion_finset hdisj (fun x _ ↦ hY (measurableSet_singleton x))]

/-- If a sequence of `ℕ`-valued random variables `X_seq n` has converging point-mass probabilities
`P.real {X_seq n = x} → p x` and `P.real {X = x} ≤ p x` for every `x : ℕ`, then
`P.real {X = x} = p x` for every `x : ℕ`. -/
theorem convergence_lemma_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X)
    {X_seq : ℕ → Ω → ℕ} (hX_seq : ∀ n, Measurable (X_seq n))
    {p : ℕ → ℝ} (hp : ∀ x : ℕ, Tendsto (fun n ↦ P.real {ω | X_seq n ω = x}) atTop (𝓝 (p x)))
    (hle : ∀ x : ℕ, P.real {ω | X ω = x} ≤ p x) :
    ∀ x : ℕ, P.real {ω | X ω = x} = p x := by
  have hsum_p_le : ∀ k : ℕ, ∑ x ∈ Finset.range k, p x ≤ 1 := fun k ↦ by
    have htend_sum : Tendsto (fun n ↦ ∑ x ∈ Finset.range k, P.real {ω | X_seq n ω = x})
        atTop (𝓝 (∑ x ∈ Finset.range k, p x)) := by
      induction k with
      | zero => simp
      | succ j ih =>
        simpa only [Finset.sum_range_succ] using ih.add (hp j)
    refine le_of_tendsto htend_sum (Eventually.of_forall fun n ↦ ?_)
    rw [sum_range_measureReal_eq_lt (hX_seq n) k]
    exact measureReal_le_one
  have hmono_lt : Monotone (fun k : ℕ ↦ {ω | X ω < k}) :=
    fun j k hjk _ hω ↦ lt_of_lt_of_le hω hjk
  have hiUnion_lt : (⋃ k : ℕ, {ω | X ω < k}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨X ω + 1, Nat.lt_succ_self (X ω)⟩
  have htend_enn : Tendsto (fun k : ℕ ↦ P {ω | X ω < k}) atTop (𝓝 (P Set.univ)) := by
    rw [← hiUnion_lt]
    exact tendsto_measure_iUnion_atTop hmono_lt
  have htend_X_sum :
      Tendsto (fun k : ℕ ↦ ∑ x ∈ Finset.range k, P.real {ω | X ω = x}) atTop (𝓝 1) := by
    have htend_real :=
      (ENNReal.continuousAt_toReal (measure_ne_top P Set.univ)).tendsto.comp htend_enn
    rw [measure_univ, ENNReal.toReal_one] at htend_real
    refine htend_real.congr fun k ↦ ?_
    exact (sum_range_measureReal_eq_lt hX k).symm
  intro x₀
  refine le_antisymm (hle x₀) ?_
  have htend_shift : Tendsto
      (fun k : ℕ ↦ (p x₀ - P.real {ω | X ω = x₀}) +
        ∑ x ∈ Finset.range k, P.real {ω | X ω = x})
      atTop (𝓝 ((p x₀ - P.real {ω | X ω = x₀}) + 1)) :=
    tendsto_const_nhds.add htend_X_sum
  have hshift_le : (p x₀ - P.real {ω | X ω = x₀}) + 1 ≤ 1 := by
    refine le_of_tendsto htend_shift (eventually_atTop.mpr ⟨x₀ + 1, fun k hk ↦ ?_⟩)
    have hx₀_mem : x₀ ∈ Finset.range k := Finset.mem_range.mpr hk
    have hX_split := Finset.add_sum_erase (Finset.range k)
      (fun x ↦ P.real {ω | X ω = x}) hx₀_mem
    have hp_split := Finset.add_sum_erase (Finset.range k) p hx₀_mem
    have herase_le : ∑ x ∈ (Finset.range k).erase x₀, P.real {ω | X ω = x} ≤
        ∑ x ∈ (Finset.range k).erase x₀, p x :=
      Finset.sum_le_sum fun x _ ↦ hle x
    linarith [hsum_p_le k]
  linarith

/-- Liminf expectation bound for `ℕ`-valued random variables: if
`P {X = x} ≤ liminf (P {X_seq n = x})` for every `x : ℕ`, then
`∫⁻ ω, (X ω : ℝ≥0∞) ∂P ≤ liminf (∫⁻ ω, (X_seq n ω : ℝ≥0∞) ∂P)`. -/
theorem convergence_lemma_liminf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X)
    {X_seq : ℕ → Ω → ℕ} (hX_seq : ∀ n, Measurable (X_seq n))
    (hle : ∀ x : ℕ, P {ω | X ω = x} ≤ Filter.liminf (fun n ↦ P {ω | X_seq n ω = x}) atTop) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ∂P ≤
      Filter.liminf (fun n ↦ ∫⁻ ω, (X_seq n ω : ℝ≥0∞) ∂P) atTop := by
  rw [lintegral_natCast_eq_tsum_mul_prob hX]
  have hseq_eq : (fun n ↦ ∫⁻ ω, (X_seq n ω : ℝ≥0∞) ∂P) =
      fun n ↦ ∑' x : ℕ, (x : ℝ≥0∞) * P {ω | X_seq n ω = x} := by
    ext n; exact lintegral_natCast_eq_tsum_mul_prob (hX_seq n)
  rw [hseq_eq]
  have hterm_le : ∀ x : ℕ, (x : ℝ≥0∞) * P {ω | X ω = x} ≤
      Filter.liminf (fun n ↦ (x : ℝ≥0∞) * P {ω | X_seq n ω = x}) atTop := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_zero : (x : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hx
      have hx_top : (x : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top x
      rw [le_liminf_iff]
      intro y hy
      have hdiv_lt : y / (x : ℝ≥0∞) < Filter.liminf (fun n ↦ P {ω | X_seq n ω = x}) atTop := by
        refine lt_of_lt_of_le ?_ (hle x)
        rwa [ENNReal.div_lt_iff (Or.inl hx_zero) (Or.inl hx_top), mul_comm]
      filter_upwards [eventually_lt_of_lt_liminf hdiv_lt] with n hn
      rwa [mul_comm, ← ENNReal.div_lt_iff (Or.inl hx_zero) (Or.inl hx_top)]
  calc ∑' x : ℕ, (x : ℝ≥0∞) * P {ω | X ω = x}
      ≤ ∑' x : ℕ, Filter.liminf (fun n ↦ (x : ℝ≥0∞) * P {ω | X_seq n ω = x}) atTop :=
        tsum_le_tsum hterm_le
    _ = ∫⁻ x : ℕ, Filter.liminf (fun n ↦ (x : ℝ≥0∞) * P {ω | X_seq n ω = x}) atTop
          ∂Measure.count := (lintegral_count _).symm
    _ ≤ Filter.liminf
          (fun n ↦ ∫⁻ x : ℕ, (x : ℝ≥0∞) * P {ω | X_seq n ω = x} ∂Measure.count) atTop :=
        lintegral_liminf_le fun n ↦ measurable_of_countable _
    _ = Filter.liminf (fun n ↦ ∑' x : ℕ, (x : ℝ≥0∞) * P {ω | X_seq n ω = x}) atTop := by
        simp_rw [lintegral_count]

/-- Convergence lemma for `ℕ`-valued random variables: if `P.real {X_seq n = x} → p x` with
`P.real {X = x} ≤ p x` for every `x : ℕ` and `∫⁻ (X_seq n) ∂P → eLim`, then
`∫⁻ ω, (X ω : ℝ≥0∞) ∂P ≤ eLim`. -/
theorem convergence_lemma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X)
    {X_seq : ℕ → Ω → ℕ} (hX_seq : ∀ n, Measurable (X_seq n))
    {p : ℕ → ℝ} (hp : ∀ x : ℕ, Tendsto (fun n ↦ P.real {ω | X_seq n ω = x}) atTop (𝓝 (p x)))
    (hle : ∀ x : ℕ, P.real {ω | X ω = x} ≤ p x)
    {eLim : ℝ≥0∞} (hE : Tendsto (fun n ↦ ∫⁻ ω, (X_seq n ω : ℝ≥0∞) ∂P) atTop (𝓝 eLim)) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ∂P ≤ eLim := by
  have heq : ∀ x : ℕ, P.real {ω | X ω = x} = p x :=
    convergence_lemma_prob_eq hX hX_seq hp hle
  have hliminf_prob : ∀ x : ℕ,
      P {ω | X ω = x} ≤ Filter.liminf (fun n ↦ P {ω | X_seq n ω = x}) atTop := fun x ↦ by
    have htend_enn :
        Tendsto (fun n ↦ P {ω | X_seq n ω = x}) atTop (𝓝 (ENNReal.ofReal (p x))) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto (p x)).comp (hp x)
      refine hcomp.congr fun n ↦ ?_
      exact ENNReal.ofReal_toReal (measure_ne_top P _)
    rw [htend_enn.liminf_eq, ← heq x, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact (convergence_lemma_liminf hX hX_seq hliminf_prob).trans_eq hE.liminf_eq

end Papers.arxiv_1805_09415

end
