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

public import Papers.arxiv_1805_09415.Martingale

import Mathlib.Basic.Real.ENatENNReal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Upper and Lower Additive Drift Theorems

This module formalizes the additive drift theorems of Kötzing and Krejca (`arXiv:1805.09415v1`)
for discrete-time real-valued stochastic processes under standard Lean axioms:

1. **General-filtration upper additive drift**: conditional hitting-time expectation bound
   `P⁻[T | ℱ 0] ≤ X 0 / δ` a.e. in `EReal` for any `ℱ`-stopping time `T` whenever `X t ≥ 0` up to
   `T` and `X t - P[X (t + 1) | ℱ t] ≥ δ > 0` before `T`, together with the unconditional Lebesgue
   expectation bound and almost-sure finiteness of `T`.
2. **Natural-filtration upper additive drift theorems**: the unbounded additive drift theorem, the
   bounded step-size additive drift theorem (proved via optional stopping), and the bounded
   state-space additive drift theorem.
3. **Lower additive drift theorem and exact equality**: conditional hitting-time lower bound
   `X 0 / δ ≤ P⁻[T | ℱ 0]` a.e. in `EReal` under `X t - P[X (t + 1) | ℱ t] ≤ δ` and bounded
   conditional expected step width `P[|X (t + 1) - X t| | ℱ t] ≤ c` before `T`, in both
   general-filtration and natural-filtration forms, together with the exact equality when drift is
   tightly equal to `δ`.

## Main declarations

* `Papers.arxiv_1805_09415.addDrift_unbounded_stoppingTime_of_adapted`: general-filtration
  conditional upper additive drift theorem for an arbitrary `ℱ`-stopping time `T`.
* `Papers.arxiv_1805_09415.addDrift_unbounded_of_adapted`,
  `Papers.arxiv_1805_09415.addDrift_lintegral_le_of_adapted`,
  `Papers.arxiv_1805_09415.addDrift_ae_lt_top_of_adapted`: specialization to the hitting time of
  `(-∞, 0]`, unconditional Lebesgue expectation bound, and almost-sure finiteness.
* `Papers.arxiv_1805_09415.addDrift_boundedSteps_of_adapted`,
  `Papers.arxiv_1805_09415.addDrift_bounded_of_adapted`: general-filtration upper additive drift
  under bounded step width and bounded state space.
* `Papers.arxiv_1805_09415.addDrift_unbounded`,
  `Papers.arxiv_1805_09415.addDrift_boundedSteps`,
  `Papers.arxiv_1805_09415.addDrift_bounded`: natural-filtration upper additive drift theorems
  conditioned on `X 0`.
* `Papers.arxiv_1805_09415.addDrift_lowerBound_expectedBoundedSteps_of_adapted`,
  `Papers.arxiv_1805_09415.addDrift_lowerBound_expectedBoundedSteps`: lower additive drift
  theorems under bounded conditional expected step width.
* `Papers.arxiv_1805_09415.addDrift_eq_of_exact_drift_of_adapted`,
  `Papers.arxiv_1805_09415.addDrift_eq_of_exact_drift`: exact conditional hitting-time equality
  under constant expected drift `δ`.

## Source correspondence

* Section 3 (Additive Drift) in `ElegantDrift_simplified.tex`: `addDrift_eq_of_exact_drift`,
  `addDrift_eq_of_exact_drift_of_adapted`.
* Theorem 3 (Section 3.1, Upper Additive Drift, Bounded) in `ElegantDrift_simplified.tex`:
  `addDrift_bounded`, `addDrift_bounded_of_adapted`.
* Theorem 4 (Section 3.1, Upper Additive Drift, Bounded Steps) in `ElegantDrift_simplified.tex`:
  `addDrift_boundedSteps`, `addDrift_boundedSteps_of_adapted`.
* Theorem 5 (Section 3.1, Upper Additive Drift, Unbounded) in `ElegantDrift_simplified.tex`:
  `addDrift_unbounded`, `addDrift_unbounded_of_adapted`,
  `addDrift_unbounded_stoppingTime_of_adapted`, `addDrift_lintegral_le_of_adapted`,
  `addDrift_ae_lt_top_of_adapted`.
* Section 3.2 and Theorem 7 (Lower Additive Drift) in `ElegantDrift_simplified.tex`:
  `addDrift_lowerBound_expectedBoundedSteps`, `addDrift_lowerBound_expectedBoundedSteps_of_adapted`.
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

private lemma minStoppingTime_le {Ω : Type*} (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    minStoppingTime τ n ω ≤ n := by
  rw [← ENat.natCast_le_natCast, coe_minStoppingTime]; exact min_le_right _ _

private lemma minStoppingTime_mono {Ω : Type*} (τ : Ω → ℕ∞) (ω : Ω) :
    Monotone (fun n ↦ minStoppingTime τ n ω) := fun _ _ hmn ↦ by
  rw [← ENat.natCast_le_natCast, coe_minStoppingTime, coe_minStoppingTime]
  exact min_le_min le_rfl (ENat.natCast_le_natCast.mpr hmn)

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

private lemma integrable_minStoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} [IsFiniteMeasure μ] {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    Integrable (fun ω ↦ (minStoppingTime τ n ω : ℝ)) μ := by
  refine Integrable.of_bound
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_minStoppingTime hτ n)).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast minStoppingTime_le τ n ω

/-! ### Private helpers for truncation telescoping and trimmed set-integral bounds -/

/-- Pointwise telescoping identity for `X (minStoppingTime T n ω) ω - X 0 ω`. -/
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
      have hmem : ω ∈ {ω' | (n : ℕ∞) < T ω'} := hlt
      rw [minStoppingTime_of_ge hlt.le, minStoppingTime_of_ge hle_succ,
        Set.indicator_of_mem hmem]
      ring
    · have hle_n : T ω ≤ (n : ℕ∞) := not_lt.mp hlt
      have hle_succ : T ω ≤ ((n + 1 : ℕ) : ℕ∞) :=
        hle_n.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ n))
      have hnot : ω ∉ {ω' | (n : ℕ∞) < T ω'} := hlt
      rw [minStoppingTime_of_le hle_n, minStoppingTime_of_le hle_succ,
        Set.indicator_of_notMem hnot, add_zero]

/-- Pointwise indicator-sum decomposition of `(minStoppingTime T n ω : ℝ)`. -/
private lemma minStoppingTime_cast_eq_sum_indicator {Ω : Type*} (T : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    (minStoppingTime T n ω : ℝ) =
      ∑ t ∈ Finset.range n, {ω' | (t : ℕ∞) < T ω'}.indicator (1 : Ω → ℝ) ω := by
  induction n with
  | zero => simp [minStoppingTime_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases hlt : (n : ℕ∞) < T ω
    · have hle_succ : ((n + 1 : ℕ) : ℕ∞) ≤ T ω := Order.add_one_le_of_lt hlt
      have hmem : ω ∈ {ω' | (n : ℕ∞) < T ω'} := hlt
      rw [minStoppingTime_of_ge hlt.le, minStoppingTime_of_ge hle_succ,
        Set.indicator_of_mem hmem, Pi.one_apply, Nat.cast_add, Nat.cast_one]
    · have hle_n : T ω ≤ (n : ℕ∞) := not_lt.mp hlt
      have hle_succ : T ω ≤ ((n + 1 : ℕ) : ℕ∞) :=
        hle_n.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ n))
      have hnot : ω ∉ {ω' | (n : ℕ∞) < T ω'} := hlt
      rw [minStoppingTime_of_le hle_n, minStoppingTime_of_le hle_succ,
        Set.indicator_of_notMem hnot, add_zero]

/-- Set-integral identity for `(minStoppingTime T n ω : ℝ)` on an `ℱ 0`-measurable set `A`. -/
private lemma setIntegral_minStoppingTime_eq_sum_measureReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (n : ℕ) :
    ∫ ω in A, (minStoppingTime T n ω : ℝ) ∂P =
      ∑ t ∈ Finset.range n, P.real (A ∩ {ω | (t : ℕ∞) < T ω}) := by
  have hA_m : MeasurableSet A := ℱ.le 0 A hA
  let E : ℕ → Set Ω := fun t ↦ A ∩ {ω | (t : ℕ∞) < T ω}
  have hE_m : ∀ t, MeasurableSet (E t) := fun t ↦
    ℱ.le t _ ((ℱ.mono (Nat.zero_le t) A hA).inter (hT.measurableSet_gt t))
  have hpt : A.indicator (fun ω ↦ (minStoppingTime T n ω : ℝ)) =
      fun ω ↦ ∑ t ∈ Finset.range n, (E t).indicator (1 : Ω → ℝ) ω := by
    ext ω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, minStoppingTime_cast_eq_sum_indicator]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : (t : ℕ∞) < T ω
      · have h1 : ω ∈ {ω' | (t : ℕ∞) < T ω'} := ht
        have h2 : ω ∈ E t := ⟨hωA, ht⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : ω ∉ {ω' | (t : ℕ∞) < T ω'} := ht
        have h2 : ω ∉ E t := fun h ↦ ht h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · rw [Set.indicator_of_notMem hωA]
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnot : ω ∉ E t := fun h ↦ hωA h.1
      exact Set.indicator_of_notMem hnot _
  have hint_term : ∀ t : ℕ, Integrable ((E t).indicator (1 : Ω → ℝ)) P := fun t ↦
    (integrable_const (1 : ℝ)).indicator (hE_m t)
  rw [← integral_indicator hA_m, hpt, integral_finsetSum _ fun t _ ↦ hint_term t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_indicator (hE_m t)]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- Finite-horizon expectation identity for `stoppedValue X (minStoppingTime T n)` on an
`ℱ 0`-measurable set `A`. -/
private lemma setIntegral_stoppedValue_minStoppingTime_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (n : ℕ) :
    ∫ ω in A, stoppedValue X (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞)) ω ∂P =
      ∫ ω in A, X 0 ω ∂P + ∑ t ∈ Finset.range n,
        ∫ ω in A ∩ {ω' | (t : ℕ∞) < T ω'}, (P[X (t + 1) | ℱ t] ω - X t ω) ∂P := by
  have hA_m : MeasurableSet A := ℱ.le 0 A hA
  let E : ℕ → Set Ω := fun t ↦ A ∩ {ω | (t : ℕ∞) < T ω}
  have hE_Ft : ∀ t, MeasurableSet[ℱ t] (E t) := fun t ↦
    (ℱ.mono (Nat.zero_le t) A hA).inter (hT.measurableSet_gt t)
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

/-- Deduction of `P⁻[T | ℱ 0] ≤ᵐ[P] ENNReal.ofReal ∘ g` from set Lebesgue-integral inequalities
on all `ℱ 0`-measurable sets. -/
private lemma condLExp_le_ofReal_of_forall_setLIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {T : Ω → ℕ∞} {g : Ω → ℝ} (hg_meas : Measurable[ℱ 0] g)
    (h_int : ∀ A : Set Ω, MeasurableSet[ℱ 0] A →
      ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂P) :
    P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | ℱ 0] ≤ᵐ[P] fun ω ↦ ENNReal.ofReal (g ω) := by
  refine ae_le_of_ae_le_trim (hm := ℱ.le 0) ?_
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := P.trim (ℱ.le 0))
    (measurable_condLExp (ℱ 0) P _) fun A hA _ ↦ ?_
  rw [setLIntegral_trim (ℱ.le 0) (measurable_condLExp (ℱ 0) P _) hA,
    setLIntegral_trim (ℱ.le 0) hg_meas.ennreal_ofReal hA,
    setLIntegral_condLExp (ℱ.le 0) P _ hA]
  exact h_int A hA

/-- Lift `P⁻[T | m] ≤ᵐ[P] ENNReal.ofReal ∘ g` with `0 ≤ᵐ[P] g` to an `EReal` inequality a.e. -/
private lemma ae_ereal_condLExp_le_of_le_ofReal {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : Ω → ℕ∞} {g : Ω → ℝ}
    (h_le : P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | m] ≤ᵐ[P] fun ω ↦ ENNReal.ofReal (g ω))
    (hg_nn : 0 ≤ᵐ[P] g) :
    ∀ᵐ ω ∂P, (P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | m] ω : EReal) ≤ (g ω : EReal) := by
  filter_upwards [h_le, hg_nn] with ω hω hnn
  have hnn' : 0 ≤ g ω := hnn
  have h1 : (P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | m] ω : EReal) ≤
      (ENNReal.ofReal (g ω) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr hω
  have h2 : (ENNReal.ofReal (g ω) : EReal) = (g ω : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn']
  exact h2 ▸ h1

/-- Transfer an a.e. constant upper bound on an `m`-measurable set `E` to `P[f | m]` on `E`. -/
private lemma condExp_le_const_of_ae_mem {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω}
    (hE : MeasurableSet[m] E) {f : Ω → ℝ} (hf : Integrable f P) {a : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ᵐ ω ∂P, ω ∈ E → f ω ≤ a) :
    ∀ᵐ ω ∂P, ω ∈ E → P[f | m] ω ≤ a := by
  have hE_m : MeasurableSet E := hm E hE
  have h_ind_le : E.indicator f ≤ᵐ[P] fun _ ↦ a := by
    filter_upwards [hfa] with ω hω
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem]; exact hω hmem
    · rw [Set.indicator_of_notMem hmem]; exact ha
  have hmono : P[E.indicator f | m] ≤ᵐ[P] P[fun _ ↦ a | m] :=
    condExp_mono (hf.indicator hE_m) (integrable_const a) h_ind_le
  have hconst : P[fun _ ↦ a | m] = fun _ ↦ a := condExp_const hm a
  have hind : P[E.indicator f | m] =ᵐ[P] E.indicator (P[f | m]) :=
    condExp_indicator hf hE
  filter_upwards [hmono, hind] with ω hmω hiω hmem
  rw [hconst] at hmω
  have h1 : E.indicator (P[f | m]) ω = P[f | m] ω := Set.indicator_of_mem hmem (P[f | m])
  linarith [hiω ▸ hmω]

/-- Core `ℝ≥0∞`-valued conditional expectation bound for general-filtration upper additive drift. -/
private lemma addDrift_condLExp_le_ofReal_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) ≤ T ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → δ ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | ℱ 0] ≤ᵐ[P] fun ω ↦ ENNReal.ofReal (X 0 ω / δ) := by
  have hnonneg_all : ∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ T ω → 0 ≤ X t ω := ae_all_iff.mpr hnonneg
  have hX0_nn : 0 ≤ᵐ[P] X 0 := by
    filter_upwards [hnonneg_all] with ω hω
    exact hω 0 bot_le
  refine condLExp_le_ofReal_of_forall_setLIntegral_le ((hX 0).measurable.div_const δ)
    fun A hA ↦ ?_
  have hA_m : MeasurableSet A := ℱ.le 0 A hA
  have h_trunc : ∀ n : ℕ,
      ∫⁻ ω in A, (minStoppingTime T n ω : ℝ≥0∞) ∂P ≤
        ∫⁻ ω in A, ENNReal.ofReal (X 0 ω / δ) ∂P := fun n ↦ by
    have h_eq := setIntegral_stoppedValue_minStoppingTime_eq hX_int hT hA n
    have h_sum_le : ∑ t ∈ Finset.range n,
        ∫ ω in A ∩ {ω' | (t : ℕ∞) < T ω'}, (P[X (t + 1) | ℱ t] ω - X t ω) ∂P ≤
          (-δ) * ∫ ω in A, (minStoppingTime T n ω : ℝ) ∂P := by
      rw [setIntegral_minStoppingTime_eq_sum_measureReal hT hA n, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hE_m : MeasurableSet (A ∩ {ω' | (t : ℕ∞) < T ω'}) :=
        ℱ.le t _ ((ℱ.mono (Nat.zero_le t) A hA).inter (hT.measurableSet_gt t))
      have hint_term : IntegrableOn (fun ω ↦ P[X (t + 1) | ℱ t] ω - X t ω)
          (A ∩ {ω' | (t : ℕ∞) < T ω'}) P :=
        (integrable_condExp.sub (hX_int t)).integrableOn
      have h_le_neg :
          ∀ᵐ ω ∂P.restrict (A ∩ {ω' | (t : ℕ∞) < T ω'}),
            P[X (t + 1) | ℱ t] ω - X t ω ≤ -δ := by
        rw [ae_restrict_iff' hE_m]
        filter_upwards [hdrift t] with ω hω hmem
        linarith [hω hmem.2]
      calc ∫ ω in A ∩ {ω' | (t : ℕ∞) < T ω'}, (P[X (t + 1) | ℱ t] ω - X t ω) ∂P
          ≤ ∫ _ in A ∩ {ω' | (t : ℕ∞) < T ω'}, (-δ) ∂P :=
            setIntegral_mono_ae_restrict hint_term
              (integrableOn_const (measure_ne_top P _)) h_le_neg
        _ = (-δ) * P.real (A ∩ {ω' | (t : ℕ∞) < T ω'}) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h_stop_nn :
        0 ≤ ∫ ω in A, stoppedValue X (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞)) ω ∂P := by
      refine setIntegral_nonneg_ae hA_m ?_
      filter_upwards [hnonneg_all] with ω hω _
      rw [stoppedValue_minStoppingTime]
      exact hω (minStoppingTime T n ω) (by rw [coe_minStoppingTime]; exact min_le_left _ _)
    have h_mul_le : δ * ∫ ω in A, (minStoppingTime T n ω : ℝ) ∂P ≤ ∫ ω in A, X 0 ω ∂P := by
      linarith
    have h_real_le :
        ∫ ω in A, (minStoppingTime T n ω : ℝ) ∂P ≤ ∫ ω in A, X 0 ω / δ ∂P := by
      rw [integral_div, le_div_iff₀' hδ]
      exact h_mul_le
    have h_lhs :
        ∫⁻ ω in A, (minStoppingTime T n ω : ℝ≥0∞) ∂P =
          ENNReal.ofReal (∫ ω in A, (minStoppingTime T n ω : ℝ) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_minStoppingTime hT n).integrableOn
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact lintegral_congr fun ω ↦ (ENNReal.ofReal_natCast _).symm
    have h_rhs :
        ENNReal.ofReal (∫ ω in A, X 0 ω / δ ∂P) =
          ∫⁻ ω in A, ENNReal.ofReal (X 0 ω / δ) ∂P :=
      ofReal_integral_eq_lintegral_ofReal ((hX_int 0).div_const δ).integrableOn
        (ae_restrict_of_ae (by
          filter_upwards [hX0_nn] with ω hω
          exact div_nonneg hω hδ.le))
    rw [h_lhs, ← h_rhs]
    exact ENNReal.ofReal_le_ofReal h_real_le
  have hmeas_min : ∀ n : ℕ, Measurable (fun ω ↦ (minStoppingTime T n ω : ℝ≥0∞)) := fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp (measurable_minStoppingTime hT n)
  have hmono_min : Monotone (fun n ω ↦ (minStoppingTime T n ω : ℝ≥0∞)) := fun m n hmn ω ↦
    Nat.cast_le.mpr (minStoppingTime_mono T ω hmn)
  calc ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P
      = ∫⁻ ω in A, ⨆ n : ℕ, (minStoppingTime T n ω : ℝ≥0∞) ∂P :=
        lintegral_congr fun ω ↦ (iSup_coe_minStoppingTime T ω).symm
    _ = ⨆ n : ℕ, ∫⁻ ω in A, (minStoppingTime T n ω : ℝ≥0∞) ∂P :=
        lintegral_iSup hmeas_min hmono_min
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal (X 0 ω / δ) ∂P := iSup_le h_trunc

/-! ### General-filtration upper additive drift theorems -/

/-- General-filtration stopping-time upper additive drift theorem: if `X` is strongly adapted to
`ℱ` and integrable at every step, `T` is an `ℱ`-stopping time with `X t ≥ 0` a.e. for `t ≤ T`,
and the one-step conditional drift satisfies `X t - P[X (t + 1) | ℱ t] ≥ δ > 0` a.e. on
`{t < T}`, then `(P⁻[T | ℱ 0] ω : EReal) ≤ (X 0 ω / δ : EReal)` almost surely. -/
theorem addDrift_unbounded_stoppingTime_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) ≤ T ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → δ ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | ℱ 0] ω : EReal) ≤ (X 0 ω / δ : EReal) := by
  have hX0_nn : 0 ≤ᵐ[P] fun ω ↦ X 0 ω / δ := by
    filter_upwards [hnonneg 0] with ω hω
    exact div_nonneg (hω bot_le) hδ.le
  exact ae_ereal_condLExp_le_of_le_ofReal
    (addDrift_condLExp_le_ofReal_of_adapted hX hX_int hT hnonneg hδ hdrift) hX0_nn

/-- General-filtration upper additive drift theorem specialized to the first hitting time of
`(-∞, 0]`. -/
theorem addDrift_unbounded_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        δ ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') | ℱ 0] ω : EReal) ≤
        (X 0 ω / δ : EReal) :=
  addDrift_unbounded_stoppingTime_of_adapted hX hX_int
    (isStoppingTime_hittingAfter_Iic hX 0) hnonneg hδ hdrift

/-- Unconditional Lebesgue expectation bound under general-filtration upper additive drift:
`∫⁻ ω, (T ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal ((∫ ω, X 0 ω ∂P) / δ)`. -/
theorem addDrift_lintegral_le_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) ≤ T ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → δ ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal ((∫ ω, X 0 ω ∂P) / δ) := by
  have hX0_nn : 0 ≤ᵐ[P] fun ω ↦ X 0 ω / δ := by
    filter_upwards [hnonneg 0] with ω hω
    exact div_nonneg (hω bot_le) hδ.le
  calc ∫⁻ ω, (T ω : ℝ≥0∞) ∂P
      = ∫⁻ ω, P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | ℱ 0] ω ∂P :=
        (lintegral_condLExp (ℱ.le 0) P _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (X 0 ω / δ) ∂P :=
        lintegral_mono_ae
          (addDrift_condLExp_le_ofReal_of_adapted hX hX_int hT hnonneg hδ hdrift)
    _ = ENNReal.ofReal (∫ ω, X 0 ω / δ ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal ((hX_int 0).div_const δ) hX0_nn).symm
    _ = ENNReal.ofReal ((∫ ω, X 0 ω ∂P) / δ) := by rw [integral_div]

/-- Almost-sure finiteness of `T` under general-filtration upper additive drift. -/
theorem addDrift_ae_lt_top_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) ≤ T ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω → δ ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂P, T ω < ⊤ := by
  have hfin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P ≠ ⊤ :=
    ((addDrift_lintegral_le_of_adapted hX hX_int hT hnonneg hδ hdrift).trans_lt
      ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_lt_top (measurable_toENNReal_stoppingTime hT) hfin] with ω hω
  exact ENat.toENNReal_lt_top.mp hω

/-- General-filtration upper additive drift theorem with bounded one-step differences, proved via
optional stopping on `Y t ω = X t ω + δ * t`. -/
theorem addDrift_boundedSteps_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        δ ≤ X t ω - P[X (t + 1) | ℱ t] ω)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω → |X (t + 1) ω - X t ω| ≤ c) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') | ℱ 0] ω : EReal) ≤
        (X 0 ω / δ : EReal) := by
  let T : Ω → ℕ∞ := hittingAfter X (Set.Iic 0) 0
  have hT : IsStoppingTime ℱ T := isStoppingTime_hittingAfter_Iic hX 0
  have hT_lint : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P < ⊤ :=
    (addDrift_lintegral_le_of_adapted hX hX_int hT hnonneg hδ hdrift).trans_lt
      ENNReal.ofReal_lt_top
  have hT_ae : ∀ᵐ ω ∂P, T ω < ⊤ :=
    addDrift_ae_lt_top_of_adapted hX hX_int hT hnonneg hδ hdrift
  have hnonneg_all : ∀ᵐ ω ∂P, ∀ t : ℕ, (t : ℕ∞) ≤ T ω → 0 ≤ X t ω :=
    ae_all_iff.mpr hnonneg
  have hX0_nn : 0 ≤ᵐ[P] X 0 := by
    filter_upwards [hnonneg_all] with ω hω
    exact hω 0 bot_le
  let Y : ℕ → Ω → ℝ := fun t ω ↦ X t ω + δ * (t : ℝ)
  have hY : StronglyAdapted ℱ Y := fun t ↦ (hX t).add stronglyMeasurable_const
  have hY_int : ∀ t, Integrable (Y t) P := fun t ↦ (hX_int t).add (integrable_const _)
  have hcδ : 0 ≤ c + δ := add_nonneg hc hδ.le
  have hY_step : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |Y (t + 1) ω' - Y t ω'| | ℱ t] ω ≤ c + δ := fun t ↦ by
    refine condExp_le_const_of_ae_mem (ℱ.le t) (hT.measurableSet_gt t)
      ((hY_int (t + 1)).sub (hY_int t)).abs hcδ ?_
    filter_upwards [hstep t] with ω hω ht
    have hdiff_eq : Y (t + 1) ω - Y t ω = (X (t + 1) ω - X t ω) + δ := by
      simp only [Y, Nat.cast_add, Nat.cast_one]
      ring
    calc |Y (t + 1) ω - Y t ω|
        = |(X (t + 1) ω - X t ω) + δ| := by rw [hdiff_eq]
      _ ≤ |X (t + 1) ω - X t ω| + |δ| := abs_add_le _ _
      _ = |X (t + 1) ω - X t ω| + δ := by rw [abs_of_pos hδ]
      _ ≤ c + δ := add_le_add (hω ht) le_rfl
  have hY_drift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      0 ≤ Y t ω - P[Y (t + 1) | ℱ t] ω := fun t ↦ by
    have hcond : P[Y (t + 1) | ℱ t] =ᵐ[P]
        fun ω ↦ P[X (t + 1) | ℱ t] ω + δ * ((t + 1 : ℕ) : ℝ) := by
      refine (condExp_add (hX_int (t + 1)) (integrable_const _) (ℱ t)).trans ?_
      filter_upwards with ω
      simp [condExp_const (ℱ.le t)]
    filter_upwards [hcond, hdrift t] with ω hcω hdω ht
    have hle := hdω ht
    have hY_eq : Y t ω - P[Y (t + 1) | ℱ t] ω = X t ω - P[X (t + 1) | ℱ t] ω - δ := by
      rw [hcω]
      simp only [Y, Nat.cast_add, Nat.cast_one]
      ring
    linarith
  have hfT_int : Integrable (fun ω ↦ (T ω : ℝ≥0∞).toReal) P :=
    integrable_toReal_of_lintegral_ne_top (measurable_toENNReal_stoppingTime hT).aemeasurable
      hT_lint.ne
  refine ae_ereal_condLExp_le_of_le_ofReal ?_ ?_
  · refine condLExp_le_ofReal_of_forall_setLIntegral_le ((hX 0).measurable.div_const δ)
      fun A hA ↦ ?_
    have hA_m : MeasurableSet A := ℱ.le 0 A hA
    have hTA : ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤ :=
      (setLIntegral_le_lintegral A _).trans_lt hT_lint
    have h_ost := setIntegral_stoppedValue_le_of_adapted hY hY_int hT hA hTA hcδ
      (fun t ↦ by filter_upwards [hY_step t] with ω hω _ ht using hω ht)
      (fun t ↦ by filter_upwards [hY_drift t] with ω hω _ ht using hω ht)
    have hY0_eq : ∫ ω in A, Y 0 ω ∂P = ∫ ω in A, X 0 ω ∂P := by
      refine setIntegral_congr_fun hA_m fun ω _ ↦ ?_
      simp [Y]
    have h_stop_int : IntegrableOn (stoppedValue Y T) A P :=
      integrableOn_stoppedValue_of_adapted hY hY_int hT hA hTA hcδ
        fun t ↦ by filter_upwards [hY_step t] with ω hω _ ht using hω ht
    have h_low :
        ∫ ω in A, δ * (T ω : ℝ≥0∞).toReal ∂P ≤ ∫ ω in A, stoppedValue Y T ω ∂P := by
      refine setIntegral_mono_ae_restrict (hfT_int.const_mul δ).integrableOn h_stop_int ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [hT_ae, hnonneg_all] with ω hfin hnn
      lift T ω to ℕ using hfin.ne with k hk
      have hXk : 0 ≤ X k ω := hnn k le_rfl
      have hstop : stoppedValue Y T ω = X k ω + δ * (k : ℝ) := by
        change Y (T ω).untopA ω = X k ω + δ * (k : ℝ)
        rw [← hk]
        rfl
      rw [hstop]
      simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]
      linarith
    have h_mul_le : δ * ∫ ω in A, (T ω : ℝ≥0∞).toReal ∂P ≤ ∫ ω in A, X 0 ω ∂P := by
      have h1 : δ * ∫ ω in A, (T ω : ℝ≥0∞).toReal ∂P =
          ∫ ω in A, δ * (T ω : ℝ≥0∞).toReal ∂P :=
        (integral_const_mul δ _).symm
      linarith [h_low, h_ost, hY0_eq]
    have h_real_le : ∫ ω in A, (T ω : ℝ≥0∞).toReal ∂P ≤ ∫ ω in A, X 0 ω / δ ∂P := by
      rw [integral_div, le_div_iff₀' hδ]
      exact h_mul_le
    have h_lhs :
        ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω in A, (T ω : ℝ≥0∞).toReal ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfT_int.integrableOn
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      refine setLIntegral_congr_fun_ae hA_m ?_
      filter_upwards [hT_ae] with ω hfin _
      have hne : (T ω : ℝ≥0∞) ≠ ⊤ := (ENat.toENNReal_lt_top.mpr hfin).ne
      exact (ENNReal.ofReal_toReal hne).symm
    have h_rhs :
        ENNReal.ofReal (∫ ω in A, X 0 ω / δ ∂P) = ∫⁻ ω in A, ENNReal.ofReal (X 0 ω * δ⁻¹) ∂P := by
      simp_rw [← div_eq_mul_inv]
      exact ofReal_integral_eq_lintegral_ofReal ((hX_int 0).div_const δ).integrableOn
        (ae_restrict_of_ae (by
          filter_upwards [hX0_nn] with ω hω
          exact div_nonneg hω hδ.le))
    rw [h_lhs, ← h_rhs]
    exact ENNReal.ofReal_le_ofReal h_real_le
  · filter_upwards [hX0_nn] with ω hω
    exact div_nonneg hω hδ.le

/-- General-filtration upper additive drift theorem for processes bounded above by `c ≥ 0` before
hitting `(-∞, 0]`. -/
theorem addDrift_bounded_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        δ ≤ X t ω - P[X (t + 1) | ℱ t] ω)
    {c : ℝ} (hc : 0 ≤ c)
    (hbdd : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω → X t ω ≤ c) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') | ℱ 0] ω : EReal) ≤
        (X 0 ω / δ : EReal) := by
  refine addDrift_boundedSteps_of_adapted hX hX_int hnonneg hδ hdrift hc fun t ↦ ?_
  filter_upwards [hnonneg t, hnonneg (t + 1), hbdd t, hbdd (t + 1)] with ω hnn0 hnn1 hbd0 hbd1 ht
  have hxt_nn : 0 ≤ X t ω := hnn0 ht.le
  have hxt_le : X t ω ≤ c := hbd0 ht
  have hsucc_le : ((t + 1 : ℕ) : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω :=
    Order.add_one_le_of_lt ht
  have hxt1_nn : 0 ≤ X (t + 1) ω := hnn1 hsucc_le
  have hxt1_le : X (t + 1) ω ≤ c := by
    by_cases hlt1 : ((t + 1 : ℕ) : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω
    · exact hbd1 hlt1
    · have heq1 : hittingAfter X (Set.Iic 0) 0 ω = ((t + 1 : ℕ) : ℕ∞) :=
        le_antisymm (not_lt.mp hlt1) hsucc_le
      have hne : hittingAfter X (Set.Iic 0) 0 ω ≠ ⊤ := by
        rw [heq1]
        exact ENat.natCast_ne_top (t + 1)
      have hmem : X (hittingAfter X (Set.Iic 0) 0 ω).untopA ω ≤ 0 :=
        hittingAfter_mem_set_of_ne_top hne
      have huntop : (hittingAfter X (Set.Iic 0) 0 ω).untopA = t + 1 := by
        rw [heq1]
        rfl
      rw [huntop] at hmem
      exact hmem.trans hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Natural-filtration upper additive drift theorems -/

/-- Unbounded upper additive drift theorem: if `X t ≥ 0` a.e. for `t ≤ T` and the one-step
conditional drift given the natural filtration satisfies
`X t - P[X (t + 1) | Filtration.natural X hX t] ≥ δ > 0` a.e. on `{t < T}`, then
`(P⁻[T | comap (X 0)] ω : EReal) ≤ (X 0 ω / δ : EReal)` almost surely. -/
theorem addDrift_unbounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        δ ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        (X 0 ω / δ : EReal) := by
  rw [← natural_zero_eq_comap X hX]
  exact addDrift_unbounded_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hnonneg hδ
    hdrift

/-- Bounded step-size upper additive drift theorem: if `X t ≥ 0` a.e. for `t ≤ T`, the one-step
conditional drift is at least `δ > 0` a.e. on `{t < T}`, and `|X (t + 1) - X t| ≤ c` a.e. on
`{t < T}` for some `c ≥ 0`, then `(P⁻[T | comap (X 0)] ω : EReal) ≤ (X 0 ω / δ : EReal)` almost
surely. -/
theorem addDrift_boundedSteps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        δ ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω → |X (t + 1) ω - X t ω| ≤ c) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        (X 0 ω / δ : EReal) := by
  rw [← natural_zero_eq_comap X hX]
  exact addDrift_boundedSteps_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hnonneg hδ
    hdrift hc hstep

/-- Bounded state-space upper additive drift theorem: if `0 ≤ X t` a.e. for `t ≤ T`, `X t ≤ c`
a.e. for `t < T` with `c ≥ 0`, and the one-step conditional drift is at least `δ > 0` a.e. on
`{t < T}`, then `(P⁻[T | comap (X 0)] ω : EReal) ≤ (X 0 ω / δ : EReal)` almost surely. -/
theorem addDrift_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        δ ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω)
    {c : ℝ} (hc : 0 ≤ c)
    (hbdd : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω → X t ω ≤ c) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        (X 0 ω / δ : EReal) := by
  rw [← natural_zero_eq_comap X hX]
  exact addDrift_bounded_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hnonneg hδ
    hdrift hc hbdd

/-! ### Lower additive drift theorem and exact drift equality -/

/-- General-filtration lower additive drift theorem with bounded expected step width: if
`X t - P[X (t + 1) | ℱ t] ≤ δ` and `P[|X (t + 1) - X t| | ℱ t] ≤ c` a.e. on `{t < T}` where
`T = hittingAfter X (Set.Iic 0) 0`, then `(X 0 ω / δ : EReal) ≤ (P⁻[T | ℱ 0] ω : EReal)` almost
surely. -/
theorem addDrift_lowerBound_expectedBoundedSteps_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        X t ω - P[X (t + 1) | ℱ t] ω ≤ δ)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c) :
    ∀ᵐ ω ∂P,
      (X 0 ω / δ : EReal) ≤
        (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') | ℱ 0] ω : EReal) := by
  let T : Ω → ℕ∞ := hittingAfter X (Set.Iic 0) 0
  have hT : IsStoppingTime ℱ T := isStoppingTime_hittingAfter_Iic hX 0
  let Z : Ω → ℝ≥0∞ := P⁻[fun ω' ↦ (T ω' : ℝ≥0∞) | ℱ 0]
  have hZ_meas : Measurable[ℱ 0] Z := measurable_condLExp (ℱ 0) P _
  have hZ_meas' : Measurable Z := measurable_condLExp' (ℱ 0) P _
  let B : ℕ → Set Ω := fun M ↦ {ω | Z ω ≤ (M : ℝ≥0∞)}
  have hBm : ∀ M : ℕ, MeasurableSet[ℱ 0] (B M) := fun M ↦ hZ_meas measurableSet_Iic
  have hBm_m : ∀ M : ℕ, MeasurableSet (B M) := fun M ↦ ℱ.le 0 _ (hBm M)
  let Y : ℕ → Ω → ℝ := fun t ω ↦ X t ω + δ * (t : ℝ)
  have hY : StronglyAdapted ℱ Y := fun t ↦ (hX t).add stronglyMeasurable_const
  have hY_int : ∀ t, Integrable (Y t) P := fun t ↦ (hX_int t).add (integrable_const _)
  have hcδ : 0 ≤ c + δ := add_nonneg hc hδ.le
  have hY_step : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      P[fun ω' ↦ |Y (t + 1) ω' - Y t ω'| | ℱ t] ω ≤ c + δ := fun t ↦ by
    have hpt : ∀ ω' : Ω, |Y (t + 1) ω' - Y t ω'| ≤ |X (t + 1) ω' - X t ω'| + δ := fun ω' ↦ by
      have hdiff : Y (t + 1) ω' - Y t ω' = (X (t + 1) ω' - X t ω') + δ := by
        simp only [Y, Nat.cast_add, Nat.cast_one]
        ring
      calc |Y (t + 1) ω' - Y t ω'|
          = |(X (t + 1) ω' - X t ω') + δ| := by rw [hdiff]
        _ ≤ |X (t + 1) ω' - X t ω'| + |δ| := abs_add_le _ _
        _ = |X (t + 1) ω' - X t ω'| + δ := by rw [abs_of_pos hδ]
    have hmono :
        P[fun ω' ↦ |Y (t + 1) ω' - Y t ω'| | ℱ t] ≤ᵐ[P]
          P[fun ω' ↦ |X (t + 1) ω' - X t ω'| + δ | ℱ t] :=
      condExp_mono ((hY_int (t + 1)).sub (hY_int t)).abs
        (((hX_int (t + 1)).sub (hX_int t)).abs.add (integrable_const δ))
        (Eventually.of_forall hpt)
    have hadd :
        P[fun ω' ↦ |X (t + 1) ω' - X t ω'| + δ | ℱ t] =ᵐ[P]
          fun ω ↦ P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω + δ := by
      refine (condExp_add ((hX_int (t + 1)).sub (hX_int t)).abs
        (integrable_const δ) (ℱ t)).trans ?_
      filter_upwards with ω
      simp [condExp_const (ℱ.le t)]
    filter_upwards [hmono, hadd, hstep t] with ω hmω haω hsω ht
    have h1 : P[fun ω' ↦ |Y (t + 1) ω' - Y t ω'| | ℱ t] ω ≤
        P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω + δ := by
      linarith [hmω, haω]
    exact h1.trans (add_le_add (hsω ht) le_rfl)
  have hY_drift : ∀ t : ℕ, ∀ᵐ ω ∂P, (t : ℕ∞) < T ω →
      Y t ω - P[Y (t + 1) | ℱ t] ω ≤ 0 := fun t ↦ by
    have hcond : P[Y (t + 1) | ℱ t] =ᵐ[P]
        fun ω ↦ P[X (t + 1) | ℱ t] ω + δ * ((t + 1 : ℕ) : ℝ) := by
      refine (condExp_add (hX_int (t + 1)) (integrable_const _) (ℱ t)).trans ?_
      filter_upwards with ω
      simp [condExp_const (ℱ.le t)]
    filter_upwards [hcond, hdrift t] with ω hcω hdω ht
    have hle := hdω ht
    have hY_eq : Y t ω - P[Y (t + 1) | ℱ t] ω = X t ω - P[X (t + 1) | ℱ t] ω - δ := by
      rw [hcω]
      simp only [Y, Nat.cast_add, Nat.cast_one]
      ring
    linarith
  have hB_ae : ∀ M : ℕ, ∀ᵐ ω ∂P, ω ∈ B M → X 0 ω / δ ≤ (Z ω).toReal := fun M ↦ by
    let g : Ω → ℝ := (B M).indicator (fun ω ↦ (Z ω).toReal - X 0 ω / δ)
    have hg_sm : StronglyMeasurable[ℱ 0] g :=
      (hZ_meas.ennreal_toReal.sub ((hX 0).measurable.div_const δ)).stronglyMeasurable.indicator
        (hBm M)
    have hZ_ind_int : Integrable ((B M).indicator (fun ω ↦ (Z ω).toReal)) P := by
      refine Integrable.of_bound
        ((hZ_meas'.ennreal_toReal.stronglyMeasurable).indicator (hBm_m M)).aestronglyMeasurable
        (M : ℝ) (Eventually.of_forall fun ω ↦ ?_)
      by_cases hωB : ω ∈ B M
      · rw [Set.indicator_of_mem hωB, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have hle := ENNReal.toReal_mono (ENNReal.natCast_ne_top M) hωB
        rwa [ENNReal.toReal_natCast] at hle
      · rw [Set.indicator_of_notMem hωB, norm_zero]
        exact Nat.cast_nonneg M
    have hg_int : Integrable g P := by
      have hg_eq : g = (B M).indicator (fun ω ↦ (Z ω).toReal) -
          (B M).indicator (fun ω ↦ X 0 ω / δ) := by
        ext ω
        simp [g, Set.indicator_sub]
      rw [hg_eq]
      exact hZ_ind_int.sub (((hX_int 0).div_const δ).indicator (hBm_m M))
    have hg_trim := Integrable.trim (ℱ.le 0) hg_int hg_sm
    have hg_ae_trim : 0 ≤ᵐ[P.trim (ℱ.le 0)] g := by
      refine ae_nonneg_of_forall_setIntegral_nonneg hg_trim fun s hs _ ↦ ?_
      rw [← setIntegral_trim (ℱ.le 0) hg_sm hs]
      let A := s ∩ B M
      have hA : MeasurableSet[ℱ 0] A := hs.inter (hBm M)
      have hA_m : MeasurableSet A := ℱ.le 0 A hA
      have hAB : A ⊆ B M := Set.inter_subset_right
      have hTA_le : ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P ≤ (M : ℝ≥0∞) := by
        rw [← setLIntegral_condLExp (ℱ.le 0) P _ hA]
        calc ∫⁻ ω in A, Z ω ∂P
            ≤ ∫⁻ _ in A, (M : ℝ≥0∞) ∂P :=
              setLIntegral_mono measurable_const fun ω hωA ↦ hAB hωA
          _ = (M : ℝ≥0∞) * P A := setLIntegral_const A (M : ℝ≥0∞)
          _ ≤ (M : ℝ≥0∞) * 1 := by gcongr; exact prob_le_one
          _ = (M : ℝ≥0∞) := mul_one _
      have hTA : ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P < ⊤ :=
        hTA_le.trans_lt (ENNReal.natCast_lt_top M)
      have h_ost := setIntegral_stoppedValue_ge_of_adapted hY hY_int hT hA hTA hcδ
        (fun t ↦ by filter_upwards [hY_step t] with ω hω _ ht using hω ht)
        (fun t ↦ by filter_upwards [hY_drift t] with ω hω _ ht using hω ht)
      have hY0_eq : ∫ ω in A, Y 0 ω ∂P = ∫ ω in A, X 0 ω ∂P := by
        refine setIntegral_congr_fun hA_m fun ω _ ↦ ?_
        simp [Y]
      have h_stop_int : IntegrableOn (stoppedValue Y T) A P :=
        integrableOn_stoppedValue_of_adapted hY hY_int hT hA hTA hcδ
          fun t ↦ by filter_upwards [hY_step t] with ω hω _ ht using hω ht
      have hT_meas_enn : Measurable (fun ω ↦ (T ω : ℝ≥0∞)) :=
        measurable_toENNReal_stoppingTime hT
      have hfT_intA : IntegrableOn (fun ω ↦ (T ω : ℝ≥0∞).toReal) A P := by
        refine ⟨hT_meas_enn.ennreal_toReal.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        calc ∫⁻ ω in A, ‖(T ω : ℝ≥0∞).toReal‖ₑ ∂P
            = ∫⁻ ω in A, ENNReal.ofReal (T ω : ℝ≥0∞).toReal ∂P := by
              refine lintegral_congr fun ω ↦ ?_
              exact Real.eNorm_eq_ofReal ENNReal.toReal_nonneg
          _ ≤ ∫⁻ ω in A, (T ω : ℝ≥0∞) ∂P :=
              setLIntegral_mono hT_meas_enn fun ω _ ↦ ENNReal.ofReal_toReal_le
          _ < ⊤ := hTA
      have hT_ae_A : ∀ᵐ ω ∂P.restrict A, T ω < ⊤ := by
        filter_upwards [ae_lt_top hT_meas_enn hTA.ne] with ω hω
        exact ENat.toENNReal_lt_top.mp hω
      have h_up :
          ∫ ω in A, stoppedValue Y T ω ∂P ≤ ∫ ω in A, δ * (T ω : ℝ≥0∞).toReal ∂P := by
        refine setIntegral_mono_ae_restrict h_stop_int (hfT_intA.const_mul δ) ?_
        filter_upwards [hT_ae_A] with ω hfin
        lift T ω to ℕ using hfin.ne with k hk
        have hXk : X k ω ≤ 0 := by
          have hne : T ω ≠ ⊤ := by rw [← hk]; exact ENat.natCast_ne_top k
          have hmem : X (T ω).untopA ω ≤ 0 := hittingAfter_mem_set_of_ne_top hne
          have huntop : (T ω).untopA = k := by rw [← hk]; rfl
          rwa [huntop] at hmem
        have hstop : stoppedValue Y T ω = X k ω + δ * (k : ℝ) := by
          change Y (T ω).untopA ω = X k ω + δ * (k : ℝ)
          rw [← hk]
          rfl
        rw [hstop]
        simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]
        linarith
      have h_eq_toReal :
          ∫ ω in A, (T ω : ℝ≥0∞).toReal ∂P = ∫ ω in A, (Z ω).toReal ∂P := by
        have hZ_ae_A : ∀ᵐ ω ∂P.restrict A, Z ω < ⊤ := by
          rw [ae_restrict_iff' hA_m]
          refine Eventually.of_forall fun ω hωA ↦ ?_
          exact (hAB hωA).trans_lt (ENNReal.natCast_lt_top M)
        rw [integral_toReal hT_meas_enn.aemeasurable (ae_lt_top hT_meas_enn hTA.ne),
          integral_toReal hZ_meas'.aemeasurable hZ_ae_A,
          setLIntegral_condLExp (ℱ.le 0) P _ hA]
      have h_mul_le : ∫ ω in A, X 0 ω ∂P ≤ δ * ∫ ω in A, (Z ω).toReal ∂P := by
        calc ∫ ω in A, X 0 ω ∂P
            = ∫ ω in A, Y 0 ω ∂P := hY0_eq.symm
          _ ≤ ∫ ω in A, stoppedValue Y T ω ∂P := h_ost
          _ ≤ ∫ ω in A, δ * (T ω : ℝ≥0∞).toReal ∂P := h_up
          _ = δ * ∫ ω in A, (T ω : ℝ≥0∞).toReal ∂P := integral_const_mul δ _
          _ = δ * ∫ ω in A, (Z ω).toReal ∂P := by rw [h_eq_toReal]
      have h_div_le : ∫ ω in A, X 0 ω / δ ∂P ≤ ∫ ω in A, (Z ω).toReal ∂P := by
        rw [integral_div, div_le_iff₀' hδ]
        exact h_mul_le
      have hZ_intA : IntegrableOn (fun ω ↦ (Z ω).toReal) A P := by
        have heq : EqOn (fun ω ↦ (Z ω).toReal) ((B M).indicator (fun ω ↦ (Z ω).toReal)) A :=
          fun ω hωA ↦ (Set.indicator_of_mem (hAB hωA) (fun ω ↦ (Z ω).toReal)).symm
        exact hZ_ind_int.integrableOn.congr_fun heq.symm hA_m
      have h_ind_eq :
          ∫ ω in s, g ω ∂P = ∫ ω in A, ((Z ω).toReal - X 0 ω / δ) ∂P := by
        rw [setIntegral_indicator (hBm_m M)]
      rw [h_ind_eq, integral_sub hZ_intA ((hX_int 0).div_const δ).integrableOn, sub_nonneg]
      exact h_div_le
    have hg_ae : ∀ᵐ ω ∂P, 0 ≤ g ω := ae_le_of_ae_le_trim hg_ae_trim
    filter_upwards [hg_ae] with ω hω hωB
    dsimp only [g] at hω
    rw [Set.indicator_of_mem hωB] at hω
    linarith
  have hB_all : ∀ᵐ ω ∂P, ∀ M : ℕ, ω ∈ B M → X 0 ω / δ ≤ (Z ω).toReal :=
    ae_all_iff.mpr hB_ae
  filter_upwards [hB_all] with ω hω
  by_cases htop : Z ω = ⊤
  · change (X 0 ω / δ : EReal) ≤ (Z ω : EReal)
    rw [htop, EReal.coe_ennreal_top]
    exact le_top
  · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt htop
    have hle : X 0 ω / δ ≤ (Z ω).toReal := hω M hM.le
    change (X 0 ω / δ : EReal) ≤ (Z ω : EReal)
    calc (X 0 ω / δ : EReal)
        ≤ ((Z ω).toReal : EReal) := EReal.coe_le_coe hle
      _ = (Z ω : EReal) := EReal.coe_ennreal_toReal htop

/-- Lower additive drift theorem with bounded expected step width on the natural filtration:
if `X t - P[X (t + 1) | Filtration.natural X hX t] ≤ δ` and
`P[|X (t + 1) - X t| | Filtration.natural X hX t] ≤ c` a.e. on `{t < T}` where
`T = hittingAfter X (Set.Iic 0) 0`, then `(X 0 ω / δ : EReal) ≤ (P⁻[T | comap (X 0)] ω : EReal)`
almost surely. -/
theorem addDrift_lowerBound_expectedBoundedSteps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        X t ω - P[X (t + 1) | Filtration.natural X hX t] ω ≤ δ)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | Filtration.natural X hX t] ω ≤ c) :
    ∀ᵐ ω ∂P,
      (X 0 ω / δ : EReal) ≤
        (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') |
            MeasurableSpace.comap (X 0) inferInstance] ω : EReal) := by
  rw [← natural_zero_eq_comap X hX]
  exact addDrift_lowerBound_expectedBoundedSteps_of_adapted
    (Filtration.stronglyAdapted_natural hX) hX_int hδ hdrift hc hstep

/-- Exact conditional hitting-time equality for a general filtration `ℱ`: when `X t ≥ 0` a.e. for
`t ≤ T`, the one-step conditional drift equals `δ > 0` a.e. for `t < T`, and the conditional
expected absolute step width is bounded by `c ≥ 0` for `t < T`, then
`(P⁻[T | ℱ 0] ω : EReal) = (X 0 ω / δ : EReal)` almost surely. -/
theorem addDrift_eq_of_exact_drift_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        X t ω - P[X (t + 1) | ℱ t] ω = δ)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | ℱ t] ω ≤ c) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') | ℱ 0] ω : EReal) =
        (X 0 ω / δ : EReal) := by
  have hup := addDrift_unbounded_of_adapted hX hX_int hnonneg hδ
    fun t ↦ by filter_upwards [hdrift t] with ω hω ht; exact (hω ht).ge
  have hlo := addDrift_lowerBound_expectedBoundedSteps_of_adapted hX hX_int hδ
    (fun t ↦ by filter_upwards [hdrift t] with ω hω ht; exact (hω ht).le) hc hstep
  filter_upwards [hup, hlo] with ω hu hl
  exact le_antisymm hu hl

/-- Exact conditional hitting-time equality on the natural filtration: when `X t ≥ 0` a.e. for
`t ≤ T`, `X t - P[X (t + 1) | Filtration.natural X hX t] = δ > 0` a.e. for `t < T`, and
`P[|X (t + 1) - X t| | Filtration.natural X hX t] ≤ c` a.e. for `t < T` (`c ≥ 0`), then
`(P⁻[T | comap (X 0)] ω : EReal) = (X 0 ω / δ : EReal)` almost surely. -/
theorem addDrift_eq_of_exact_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic 0) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        X t ω - P[X (t + 1) | Filtration.natural X hX t] ω = δ)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
        P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | Filtration.natural X hX t] ω ≤ c) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic (0 : ℝ)) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) =
        (X 0 ω / δ : EReal) := by
  rw [← natural_zero_eq_comap X hX]
  exact addDrift_eq_of_exact_drift_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int
    hnonneg hδ hdrift hc hstep

end Papers.arxiv_1805_09415

end
