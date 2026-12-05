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

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Necessity Examples for Upper and Lower Additive Drift

This module formalizes the two counterexamples from Section 3 of Timo Kötzing and Martin S. Krejca,
*First-Hitting Times Under Additive Drift* (`arXiv:1805.09415v1`), under standard Lean axioms,
showing that the nonnegativity hypothesis in the upper additive drift theorem and the bounded
expected step-size hypothesis in the lower additive drift theorem cannot be omitted.

Both processes are constructed on the canonical infinite i.i.d. Bernoulli sequence space
`ℕ → Bool` equipped with `bernoulliSeqMeasure p hp`.

## Main declarations

* `Papers.arxiv_1805_09415.bernoulliSeqMeasure`: infinite product measure on `ℕ → Bool` with
  per-coordinate `true`-probability `p`.
* `Papers.arxiv_1805_09415.negOvershootProcess`: process starting at `1` that stays at `1` with
  probability `1 - 1 / n` and jumps to `-n + 1` with probability `1 / n`, overshooting `0` into the
  negative reals.
* `Papers.arxiv_1805_09415.negOvershootProcess_drift`,
  `Papers.arxiv_1805_09415.negOvershootProcess_tail`,
  `Papers.arxiv_1805_09415.negOvershootProcess_lintegral_hitting`,
  `Papers.arxiv_1805_09415.negOvershootProcess_condLExp_hitting`,
  `Papers.arxiv_1805_09415.negOvershootProcess_condLExp_gt_ratio`: unit pre-hitting pointwise
  drift together with geometric hitting-time expectation `n > 1 = X_0 / 1`.
* `Papers.arxiv_1805_09415.doublingEscapeProcess`: process starting at `2` that jumps to `0` with
  probability `1 / 2` and moves to `2 X_t - 2 δ` with probability `1 / 2` for `δ ∈ (0, 1)`.
* `Papers.arxiv_1805_09415.doublingEscapeProcess_hitting_singleton_eq_Iic`,
  `Papers.arxiv_1805_09415.doublingEscapeProcess_drift`,
  `Papers.arxiv_1805_09415.doublingEscapeProcess_tail`,
  `Papers.arxiv_1805_09415.doublingEscapeProcess_lintegral_hitting`,
  `Papers.arxiv_1805_09415.doublingEscapeProcess_condLExp_hitting`,
  `Papers.arxiv_1805_09415.doublingEscapeProcess_condLExp_lt_ratio`,
  `Papers.arxiv_1805_09415.doublingEscapeProcess_unbounded_expected_step`: exact pointwise drift
  `δ` and unbounded conditional expected step size together with hitting-time expectation
  `2 < 2 / δ = X_0 / δ`.

## Source correspondence

* Example 6 (Section 3.1) ↔
  `negOvershootProcess`, `negOvershootProcess_drift`, `negOvershootProcess_tail`,
  `negOvershootProcess_lintegral_hitting`, `negOvershootProcess_condLExp_hitting`,
  `negOvershootProcess_condLExp_gt_ratio`.
* Example 8 (Section 3.2) ↔
  `doublingEscapeProcess`, `doublingEscapeProcess_hitting_singleton_eq_Iic`,
  `doublingEscapeProcess_drift`, `doublingEscapeProcess_tail`,
  `doublingEscapeProcess_lintegral_hitting`, `doublingEscapeProcess_condLExp_hitting`,
  `doublingEscapeProcess_condLExp_lt_ratio`, `doublingEscapeProcess_unbounded_expected_step`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_1805_09415

/-! ### Infinite i.i.d. Bernoulli sequence space and Markov step helpers -/

/-- Infinite i.i.d. Bernoulli sequence measure on `ℕ → Bool` where each coordinate takes value
`true` with probability `p` and `false` with probability `1 - p`. -/
noncomputable def bernoulliSeqMeasure (p : ℝ≥0) (hp : p ≤ 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, mod_cast hp⟩

/-- Unfolding identity for `bernoulliSeqMeasure`. -/
theorem bernoulliSeqMeasure_def (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliSeqMeasure p hp =
      Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, mod_cast hp⟩ := by
  rfl

instance isProbabilityMeasure_bernoulliSeqMeasure (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (bernoulliSeqMeasure p hp) := by
  rw [bernoulliSeqMeasure_def]
  infer_instance

/-- Each coordinate projection under `bernoulliSeqMeasure p hp` has the Bernoulli law with
parameter `p`. -/
@[simp]
theorem bernoulliSeqMeasure_map_eval (p : ℝ≥0) (hp : p ≤ 1) (t : ℕ) :
    (bernoulliSeqMeasure p hp).map (fun ω ↦ ω t) =
      ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, mod_cast hp⟩ := by
  rw [bernoulliSeqMeasure_def]
  exact Measure.infinitePi_map_eval _ t

private lemma bernoulliSeqMeasure_all_false_lt (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    bernoulliSeqMeasure p hp {ω | ∀ s < k, ω s = false} =
      ENNReal.ofReal (1 - (p : ℝ)) ^ k := by
  have hset : {ω : ℕ → Bool | ∀ s < k, ω s = false} =
      (↑(Finset.range k) : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by
    ext ω
    simp
  rw [hset, bernoulliSeqMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  have hcoord :
      ProbabilityTheory.bernoulliMeasure true false ⟨(p : ℝ), p.2, mod_cast hp⟩ {false} =
        ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
    simp [unitInterval.symm, ENNReal.coe_nnreal_eq]
  simp [hcoord]

private lemma bernoulliSeqMeasure_real_all_false_lt (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    (bernoulliSeqMeasure p hp).real {ω | ∀ s < k, ω s = false} = (1 - (p : ℝ)) ^ k := by
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (mod_cast hp)
  rw [measureReal_def, bernoulliSeqMeasure_all_false_lt, ← ENNReal.ofReal_pow h1p,
    ENNReal.toReal_ofReal (pow_nonneg h1p k)]

private lemma measurable_ite_bool {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z : ℝ × Bool ↦ if z.2 then f z.1 else g z.1 := by
  have heq : (fun z : ℝ × Bool ↦ if z.2 then f z.1 else g z.1) =
      Set.piecewise {z : ℝ × Bool | z.2 = true} (fun z ↦ f z.1) (fun z ↦ g z.1) := by
    ext ⟨x, b⟩
    cases b <;> rfl
  rw [heq]
  exact Measurable.piecewise (measurable_snd (measurableSet_singleton true))
    (hf.comp measurable_fst) (hg.comp measurable_fst)

private lemma measurable_blockSigma_of_step {X : ℕ → (ℕ → Bool) → ℝ} (x₀ : ℝ)
    {step : ℝ × Bool → ℝ} (hstep : Measurable step) (h0 : ∀ ω, X 0 ω = x₀)
    (hsucc : ∀ t ω, X (t + 1) ω = step (X t ω, ω t)) (t : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iio t)] (X t) := by
  induction t with
  | zero =>
    have hX0 : X 0 = fun _ ↦ x₀ := funext h0
    rw [hX0]
    exact measurable_const
  | succ t ih =>
    have hXt :
        Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iio (t + 1))]
          (X t) :=
      ih.mono (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Nat.le_succ t))) le_rfl
    have hωt :
        Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iio (t + 1))]
          (fun ω : ℕ → Bool ↦ ω t) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ω : ℕ → Bool) ↦ ω i) (Set.mem_Iio.mpr (Nat.lt_succ_self t))
    have hXsucc : X (t + 1) = fun ω ↦ step (X t ω, ω t) := funext (hsucc t)
    rw [hXsucc]
    exact hstep.comp (hXt.prodMk hωt)

private lemma indep_coord_natural_of_step {X : ℕ → (ℕ → Bool) → ℝ} (x₀ : ℝ)
    {step : ℝ × Bool → ℝ} (hstep : Measurable step) (h0 : ∀ ω, X 0 ω = x₀)
    (hsucc : ∀ t ω, X (t + 1) ω = step (X t ω, ω t))
    (hX : ∀ t, StronglyMeasurable (X t)) (p : ℝ≥0) (hp : p ≤ 1) (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance)
      (Filtration.natural X hX t) (bernoulliSeqMeasure p hp) := by
  let Z : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
  have hZ_indep : iIndepFun Z (bernoulliSeqMeasure p hp) := by
    rw [bernoulliSeqMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have hblocks :
      Indep (TauCeti.Probability.blockSigma Z {t})
        (TauCeti.Probability.blockSigma Z (Set.Iio t)) (bernoulliSeqMeasure p hp) :=
    TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep (fun i ↦ measurable_pi_apply i)
      (Set.disjoint_singleton_left.mpr (lt_irrefl t))
  have hleft :
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance ≤
        TauCeti.Probability.blockSigma Z {t} :=
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton t)).comap_le
  have hright : Filtration.natural X hX t ≤ TauCeti.Probability.blockSigma Z (Set.Iio t) := by
    refine iSup₂_le fun j hjt ↦ ?_
    exact ((measurable_blockSigma_of_step x₀ hstep h0 hsucc j).mono
      (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hjt)) le_rfl).comap_le
  exact indep_of_indep_of_le hblocks hleft hright

private lemma condExp_comp_step_bernoulliSeqMeasure {X : ℕ → (ℕ → Bool) → ℝ} (x₀ : ℝ)
    {step g : ℝ × Bool → ℝ} (hstep : Measurable step) (hg : Measurable g)
    (h0 : ∀ ω, X 0 ω = x₀) (hsucc : ∀ t ω, X (t + 1) ω = step (X t ω, ω t))
    (hX : ∀ t, StronglyMeasurable (X t)) (p : ℝ≥0) (hp : p ≤ 1) (t : ℕ)
    (hint : Integrable (fun ω ↦ g (X t ω, ω t)) (bernoulliSeqMeasure p hp)) :
    (bernoulliSeqMeasure p hp)[fun ω ↦ g (X t ω, ω t) | Filtration.natural X hX t]
      =ᵐ[bernoulliSeqMeasure p hp]
        fun ω ↦ (p : ℝ) * g (X t ω, true) + (1 - (p : ℝ)) * g (X t ω, false) := by
  let P := bernoulliSeqMeasure p hp
  let ℱ := Filtration.natural X hX
  have hXt : Measurable[ℱ t] (X t) := (Filtration.stronglyAdapted_natural hX t).measurable
  have hindep := indep_coord_natural_of_step x₀ hstep h0 hsucc hX p hp t
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t) hXt (measurable_pi_apply t) hindep hg.stronglyMeasurable hint
  filter_upwards [hce] with ω hω
  rw [hω, bernoulliSeqMeasure_map_eval, ProbabilityTheory.integral_bernoulliMeasure]
  simp [smul_eq_mul]

private lemma enat_toENNReal_eq_tsum_ite (x : ℕ∞) :
    ENat.toENNReal x = ∑' k : ℕ, if (k : ℕ∞) < x then (1 : ℝ≥0∞) else 0 := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe m =>
    have hfin : ∑' k : ℕ, (if (k : ℕ∞) < (m : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        ∑ k ∈ Finset.range m, (1 : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range m)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [Finset.mem_range.mp hk]
      · intro k hk
        simp [Finset.mem_range.not.mp hk]
    rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ENat.toENNReal_coe]

private lemma lintegral_enat_eq_tsum_Ioi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → WithTop ℕ) (hT : ∀ k : ℕ, MeasurableSet {ω | (k : WithTop ℕ) < T ω}) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂P = ∑' k : ℕ, P {ω | (k : WithTop ℕ) < T ω} := by
  have hpt : (fun ω ↦ ENat.toENNReal (T ω)) =
      fun ω ↦ ∑' k : ℕ, ({ω' | (k : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) ω := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    exact enat_toENNReal_eq_tsum_ite (T ω)
  rw [hpt, lintegral_tsum fun k ↦ (measurable_const.indicator (hT k)).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator (hT k), setLIntegral_const, one_mul]

private lemma comap_const_eq_bot {Ω α : Type*} [MeasurableSpace α] (c : α) :
    MeasurableSpace.comap (fun _ : Ω ↦ c) inferInstance = (⊥ : MeasurableSpace Ω) := by
  rw [eq_bot_iff]
  rintro s ⟨t, _, rfl⟩
  by_cases hc : c ∈ t
  · have huniv : (fun _ : Ω ↦ c) ⁻¹' t = Set.univ := Set.ext fun _ ↦ by simp [hc]
    rw [huniv]
    exact @MeasurableSet.univ Ω ⊥
  · have hempty : (fun _ : Ω ↦ c) ⁻¹' t = ∅ := Set.ext fun _ ↦ by simp [hc]
    rw [hempty]
    exact @MeasurableSet.empty Ω ⊥

/-! ### Necessity of nonnegativity for upper additive drift -/

/-- Random process starting at `1` that jumps to `-n + 1` upon the first `true` coordinate and
remains at `1` otherwise. -/
def negOvershootProcess (n : ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ ↦ 1
  | t + 1 => fun ω ↦ if ω t then -n + 1 else negOvershootProcess n t ω

/-- Unfolding identity for `negOvershootProcess`. -/
theorem negOvershootProcess_def (n : ℝ) :
    negOvershootProcess n =
      Nat.rec (fun _ ↦ 1) (fun t Xt ω ↦ if ω t then -n + 1 else Xt ω) := by
  ext t ω
  induction t with
  | zero => rfl
  | succ t ih => simp [negOvershootProcess, ih]

/-- Initial value of `negOvershootProcess`. -/
@[simp, grind =]
theorem negOvershootProcess_zero (n : ℝ) (ω : ℕ → Bool) :
    negOvershootProcess n 0 ω = 1 := by
  rfl

/-- One-step recursion of `negOvershootProcess`. -/
@[simp, grind =]
theorem negOvershootProcess_succ (n : ℝ) (t : ℕ) (ω : ℕ → Bool) :
    negOvershootProcess n (t + 1) ω = if ω t then -n + 1 else negOvershootProcess n t ω := by
  rfl

private lemma negOvershootProcess_eq_ite (n : ℝ) (t : ℕ) (ω : ℕ → Bool) :
    negOvershootProcess n t ω = if ∀ s < t, ω s = false then 1 else -n + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [negOvershootProcess_succ, ih]
    cases hω : ω t
    · have hall : (∀ s < t + 1, ω s = false) ↔ (∀ s < t, ω s = false) := by
        constructor
        · exact fun h s hst ↦ h s (Nat.lt_succ_of_lt hst)
        · intro h s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact h s hlt
          · exact hω
      change (if false = true then -n + 1 else if ∀ s < t, ω s = false then 1 else -n + 1) =
        if ∀ s < t + 1, ω s = false then 1 else -n + 1
      rw [ite_eq_right (by decide)]
      by_cases ht : ∀ s < t, ω s = false
      · rw [ite_eq_left ht, ite_eq_left (hall.mpr ht)]
      · rw [ite_eq_right ht, ite_eq_right (mt hall.mp ht)]
    · have hnot : ¬ ∀ s < t + 1, ω s = false := fun h ↦ by
        have := h t (Nat.lt_succ_self t)
        rw [hω] at this
        exact Bool.noConfusion this
      change (if true = true then -n + 1 else if ∀ s < t, ω s = false then 1 else -n + 1) =
        if ∀ s < t + 1, ω s = false then 1 else -n + 1
      rw [ite_eq_left rfl, ite_eq_right hnot]

/-- Strong measurability of `negOvershootProcess` at each time step. -/
theorem stronglyMeasurable_negOvershootProcess (n : ℝ) (t : ℕ) :
    StronglyMeasurable (negOvershootProcess n t) := by
  have hstep : Measurable fun z : ℝ × Bool ↦ if z.2 then -n + 1 else z.1 :=
    measurable_ite_bool measurable_const measurable_id
  exact ((measurable_blockSigma_of_step 1 hstep (negOvershootProcess_zero n)
    (negOvershootProcess_succ n) t).mono
    (TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i) le_rfl).stronglyMeasurable

/-- Integrability of `negOvershootProcess` at each time step under any finite measure. -/
theorem integrable_negOvershootProcess (n : ℝ) (t : ℕ)
    {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ] :
    Integrable (negOvershootProcess n t) μ := by
  refine Integrable.of_bound (stronglyMeasurable_negOvershootProcess n t).aestronglyMeasurable
    (max 1 |-n + 1|) (ae_of_all _ fun ω ↦ ?_)
  rw [negOvershootProcess_eq_ite]
  split_ifs
  · simp
  · simp [Real.norm_eq_abs]

private lemma lt_hittingAfter_negOvershootProcess_iff {n : ℝ} (hn : 1 < n) (k : ℕ)
    (ω : ℕ → Bool) :
    (k : WithTop ℕ) < hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω ↔
      ∀ s < k, ω s = false := by
  rw [← not_le, Nat.cast_withTop, hittingAfter_le_iff]
  simp only [Set.mem_Icc, zero_le, true_and, Set.mem_Iic, not_exists, not_and, not_le]
  constructor
  · intro h s hsk
    have hk := h k le_rfl
    rw [negOvershootProcess_eq_ite] at hk
    split_ifs at hk with hall
    · exact hall s hsk
    · linarith
  · intro hall j hjk
    have hj : ∀ s < j, ω s = false := fun s hsj ↦ hall s (hsj.trans_le hjk)
    rw [negOvershootProcess_eq_ite, ite_eq_left hj]
    exact zero_lt_one

/-- Pre-hitting unit drift of `negOvershootProcess`: on `{(t : WithTop ℕ) < T}`, the conditional
drift with respect to the natural filtration equals `1` almost surely. -/
theorem negOvershootProcess_drift {n : ℝ} (hn : 1 < n) (t : ℕ) :
    let P := bernoulliSeqMeasure ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
      (div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le))
    ∀ᵐ ω ∂P, (t : WithTop ℕ) < hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω →
      negOvershootProcess n t ω -
        P[negOvershootProcess n (t + 1) |
          Filtration.natural (negOvershootProcess n)
            (stronglyMeasurable_negOvershootProcess n) t] ω = 1 := by
  dsimp only
  let p : ℝ≥0 := ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
  have hp : p ≤ 1 := div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le)
  have hp_coe : (p : ℝ) = 1 / n := rfl
  have hstep : Measurable fun z : ℝ × Bool ↦ if z.2 then -n + 1 else z.1 :=
    measurable_ite_bool measurable_const measurable_id
  have hce := condExp_comp_step_bernoulliSeqMeasure 1 hstep hstep (negOvershootProcess_zero n)
    (negOvershootProcess_succ n) (stronglyMeasurable_negOvershootProcess n) p hp t
    (integrable_negOvershootProcess n (t + 1))
  have hn0 : n ≠ 0 := by linarith
  filter_upwards [hce] with ω hω hlt
  have hall : ∀ s < t, ω s = false := (lt_hittingAfter_negOvershootProcess_iff hn t ω).mp hlt
  have hXt : negOvershootProcess n t ω = 1 := by
    rw [negOvershootProcess_eq_ite, ite_eq_left hall]
  change negOvershootProcess n t ω -
      (bernoulliSeqMeasure p hp)[fun w ↦ if w t then -n + 1 else negOvershootProcess n t w |
        Filtration.natural (negOvershootProcess n)
          (stronglyMeasurable_negOvershootProcess n) t] ω = 1
  rw [hω, hXt, hp_coe]
  simp only [↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

/-- Geometric tail law of the hitting time of `Set.Iic 0` for `negOvershootProcess`. -/
theorem negOvershootProcess_tail {n : ℝ} (hn : 1 < n) (k : ℕ) :
    (bernoulliSeqMeasure ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
      (div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le))).real
        {ω | (k : WithTop ℕ) < hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω} =
      (1 - 1 / n) ^ k := by
  let p : ℝ≥0 := ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
  have hp : p ≤ 1 := div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le)
  have hset : {ω | (k : WithTop ℕ) < hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω} =
      {ω | ∀ s < k, ω s = false} :=
    Set.ext fun ω ↦ lt_hittingAfter_negOvershootProcess_iff hn k ω
  exact (congrArg (bernoulliSeqMeasure p hp).real hset).trans
    (bernoulliSeqMeasure_real_all_false_lt p hp k)

/-- Expected first-hitting time of `Set.Iic 0` for `negOvershootProcess` equals `n`. -/
theorem negOvershootProcess_lintegral_hitting {n : ℝ} (hn : 1 < n) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω)
      ∂bernoulliSeqMeasure ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
        (div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le)) =
      ENNReal.ofReal n := by
  let p : ℝ≥0 := ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
  have hp : p ≤ 1 := div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le)
  have hp_coe : (p : ℝ) = 1 / n := rfl
  have hset (k : ℕ) :
      {ω | (k : WithTop ℕ) < hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω} =
        {ω | ∀ s < k, ω s = false} :=
    Set.ext fun ω ↦ lt_hittingAfter_negOvershootProcess_iff hn k ω
  have hmeas (k : ℕ) :
      MeasurableSet
        {ω | (k : WithTop ℕ) < hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω} := by
    rw [hset]
    have hpi : {ω : ℕ → Bool | ∀ s < k, ω s = false} =
        (↑(Finset.range k) : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by
      ext ω
      simp
    rw [hpi]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _
  rw [lintegral_enat_eq_tsum_Ioi (bernoulliSeqMeasure p hp) _ hmeas]
  have hterm (k : ℕ) :
      bernoulliSeqMeasure p hp
        {ω | (k : WithTop ℕ) < hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω} =
        ENNReal.ofReal (1 - 1 / n) ^ k := by
    rw [hset, bernoulliSeqMeasure_all_false_lt, hp_coe]
  simp_rw [hterm, ENNReal.tsum_geometric]
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hdiv_le : 1 / n ≤ 1 := div_le_one_of_le₀ hn.le hn_pos.le
  have hsub : 1 - ENNReal.ofReal (1 - 1 / n) = ENNReal.ofReal (1 / n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hdiv_le)]
    ring_nf
  rw [hsub, one_div, ENNReal.ofReal_inv_of_pos hn_pos, inv_inv]

/-- Conditional Lebesgue expectation of the hitting time given `X_0` equals `n` almost surely. -/
theorem negOvershootProcess_condLExp_hitting {n : ℝ} (hn : 1 < n) :
    let P := bernoulliSeqMeasure ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
      (div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le))
    P⁻[fun ω ↦ ENat.toENNReal (hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω) |
      MeasurableSpace.comap (negOvershootProcess n 0) inferInstance] =ᵐ[P]
        fun _ ↦ ENNReal.ofReal n := by
  let p : ℝ≥0 := ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
  have hp : p ≤ 1 := div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le)
  change (bernoulliSeqMeasure p hp)⁻[
      fun ω ↦ ENat.toENNReal (hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 ω) |
      MeasurableSpace.comap (negOvershootProcess n 0) inferInstance] =ᵐ[bernoulliSeqMeasure p hp]
        fun _ ↦ ENNReal.ofReal n
  have hbot : MeasurableSpace.comap (negOvershootProcess n 0) inferInstance = ⊥ :=
    comap_const_eq_bot 1
  rw [hbot, condLExp_bot]
  exact Filter.EventuallyEq.of_eq
    (congrArg (Function.const (ℕ → Bool)) (negOvershootProcess_lintegral_hitting hn))

/-- The conditional expected hitting time `n` strictly exceeds the upper additive drift bound
`X_0 / 1 = 1` whenever `1 < n`. -/
theorem negOvershootProcess_condLExp_gt_ratio {n : ℝ} (hn : 1 < n) (ω : ℕ → Bool) :
    (((negOvershootProcess n 0 ω / 1 : ℝ) : EReal) < (ENNReal.ofReal n : EReal)) ∧
      (let P := bernoulliSeqMeasure ⟨1 / n, one_div_nonneg.mpr (zero_le_one.trans hn.le)⟩
          (div_le_one_of_le₀ hn.le (zero_le_one.trans hn.le))
        ∀ᵐ ω' ∂P, ((negOvershootProcess n 0 ω' / 1 : ℝ) : EReal) <
          (P⁻[fun w ↦ ENat.toENNReal (hittingAfter (negOvershootProcess n) (Set.Iic 0) 0 w) |
            MeasurableSpace.comap (negOvershootProcess n 0) inferInstance] ω' : EReal)) := by
  have hlt : ((1 : ℝ) : EReal) < (ENNReal.ofReal n : EReal) := by
    have hn0 : 0 ≤ n := zero_le_one.trans hn.le
    have hcoe : (ENNReal.ofReal n : EReal) = (n : EReal) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hn0]
      rfl
    rw [hcoe]
    exact EReal.coe_lt_coe_iff.mpr hn
  refine ⟨by simpa using hlt, ?_⟩
  dsimp only
  filter_upwards [negOvershootProcess_condLExp_hitting hn] with ω' hω'
  rw [hω', negOvershootProcess_zero, div_one]
  exact hlt

/-! ### Necessity of bounded expected step size for lower additive drift -/

/-- Random process starting at `2` that jumps to `0` with probability `1 / 2` and otherwise moves
to `2 X_t - 2 δ`. -/
def doublingEscapeProcess (δ : ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ ↦ 2
  | t + 1 => fun ω ↦ if ω t then 0 else 2 * doublingEscapeProcess δ t ω - 2 * δ

/-- Unfolding identity for `doublingEscapeProcess`. -/
theorem doublingEscapeProcess_def (δ : ℝ) :
    doublingEscapeProcess δ =
      Nat.rec (fun _ ↦ 2) (fun t Xt ω ↦ if ω t then 0 else 2 * Xt ω - 2 * δ) := by
  ext t ω
  induction t with
  | zero => rfl
  | succ t ih => simp [doublingEscapeProcess, ih]

/-- Initial value of `doublingEscapeProcess`. -/
@[simp, grind =]
theorem doublingEscapeProcess_zero (δ : ℝ) (ω : ℕ → Bool) :
    doublingEscapeProcess δ 0 ω = 2 := by
  rfl

/-- One-step recursion of `doublingEscapeProcess`. -/
@[simp, grind =]
theorem doublingEscapeProcess_succ (δ : ℝ) (t : ℕ) (ω : ℕ → Bool) :
    doublingEscapeProcess δ (t + 1) ω =
      if ω t then 0 else 2 * doublingEscapeProcess δ t ω - 2 * δ := by
  rfl

private lemma doublingEscapeProcess_eq_of_all_false (δ : ℝ) {t : ℕ} {ω : ℕ → Bool}
    (h : ∀ s < t, ω s = false) :
    doublingEscapeProcess δ t ω = 2 * δ + 2 ^ (t + 1) * (1 - δ) := by
  induction t with
  | zero =>
    simp
    ring
  | succ t ih =>
    have ht : ω t = false := h t (Nat.lt_succ_self t)
    have hall : ∀ s < t, ω s = false := fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    rw [doublingEscapeProcess_succ, ht]
    simp only [Bool.false_eq_true, ↓reduceIte, ih hall]
    ring

private lemma two_le_doublingEscapeProcess_of_all_false {δ : ℝ} (hδ1 : δ < 1) {t : ℕ}
    {ω : ℕ → Bool} (h : ∀ s < t, ω s = false) :
    2 ≤ doublingEscapeProcess δ t ω := by
  rw [doublingEscapeProcess_eq_of_all_false δ h]
  have hpow : (2 : ℝ) ≤ 2 ^ (t + 1) := by
    have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ (t + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le t))
    simpa using h1
  nlinarith

/-- Strong measurability of `doublingEscapeProcess` at each time step. -/
theorem stronglyMeasurable_doublingEscapeProcess (δ : ℝ) (t : ℕ) :
    StronglyMeasurable (doublingEscapeProcess δ t) := by
  have hstep : Measurable fun z : ℝ × Bool ↦ if z.2 then 0 else 2 * z.1 - 2 * δ :=
    measurable_ite_bool measurable_const ((measurable_id.const_mul 2).sub_const (2 * δ))
  exact ((measurable_blockSigma_of_step 2 hstep (doublingEscapeProcess_zero δ)
    (doublingEscapeProcess_succ δ) t).mono
    (TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i) le_rfl).stronglyMeasurable

/-- Integrability of `doublingEscapeProcess` at each time step under any finite measure. -/
theorem integrable_doublingEscapeProcess (δ : ℝ) (t : ℕ)
    {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ] :
    Integrable (doublingEscapeProcess δ t) μ := by
  induction t with
  | zero => exact integrable_const 2
  | succ t ih =>
    have heq : doublingEscapeProcess δ (t + 1) =
        Set.indicator ((fun ω : ℕ → Bool ↦ ω t) ⁻¹' {false})
          (fun ω ↦ 2 * doublingEscapeProcess δ t ω - 2 * δ) := by
      ext ω
      cases hω : ω t <;> simp [doublingEscapeProcess_succ, hω]
    rw [heq]
    exact ((ih.const_mul 2).sub (integrable_const (2 * δ))).indicator
      (measurable_pi_apply t (measurableSet_singleton false))

/-- Because `doublingEscapeProcess δ` stays at least `2` prior to the first `true` coordinate and
hits `0` exactly at that transition, first entrance into `{0}` coincides with first entrance into
`Set.Iic 0`. -/
theorem doublingEscapeProcess_hitting_singleton_eq_Iic {δ : ℝ} (hδ1 : δ < 1) :
    hittingAfter (doublingEscapeProcess δ) {0} 0 =
      hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 := by
  ext ω
  refine le_antisymm ?_
    (hittingAfter_apply_anti (doublingEscapeProcess δ) 0 ω (Set.singleton_subset_iff.mpr le_rfl))
  by_cases htop : hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω = ⊤
  · simp [htop]
  · have hmem :
        doublingEscapeProcess δ (hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω).untopA ω ≤
          0 :=
      hittingAfter_mem_set_of_ne_top htop
    lift hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω to ℕ using htop with j hj
    change doublingEscapeProcess δ j ω ≤ 0 at hmem
    have hex : ∃ s < j, ω s = true := by
      by_contra! hall
      have hall' : ∀ s < j, ω s = false := fun s hs ↦ Bool.eq_false_iff.mpr (hall s hs)
      have hge := two_le_doublingEscapeProcess_of_all_false hδ1 hall'
      linarith
    obtain ⟨s, hsj, hωs⟩ := hex
    have h0 : doublingEscapeProcess δ (s + 1) ω ∈ ({0} : Set ℝ) := by
      simp [doublingEscapeProcess_succ, hωs]
    have hle1 : hittingAfter (doublingEscapeProcess δ) {0} 0 ω ≤ ((s + 1 : ℕ) : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le _) h0
    exact hle1.trans (WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hsj))

private lemma lt_hittingAfter_doublingEscapeProcess_iff {δ : ℝ} (hδ1 : δ < 1) (k : ℕ)
    (ω : ℕ → Bool) :
    (k : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω ↔
      ∀ s < k, ω s = false := by
  rw [← not_le, Nat.cast_withTop, hittingAfter_le_iff]
  simp only [Set.mem_Icc, zero_le, true_and, Set.mem_Iic, not_exists, not_and, not_le]
  constructor
  · intro h s hsk
    by_contra hne
    have htrue : ω s = true := Bool.eq_true_of_not_eq_false hne
    have h0 : doublingEscapeProcess δ (s + 1) ω = 0 := by
      simp [doublingEscapeProcess_succ, htrue]
    have hpos := h (s + 1) (Nat.succ_le_of_lt hsk)
    linarith
  · intro hall j hjk
    have hj : ∀ s < j, ω s = false := fun s hsj ↦ hall s (hsj.trans_le hjk)
    have hge := two_le_doublingEscapeProcess_of_all_false hδ1 hj
    linarith

/-- Exact global additive drift `δ` of `doublingEscapeProcess` at every time step. -/
theorem doublingEscapeProcess_drift (δ : ℝ) (t : ℕ) :
    let P := bernoulliSeqMeasure (1 / 2) (div_le_one_of_le₀ one_le_two zero_le_two)
    ∀ᵐ ω ∂P,
      doublingEscapeProcess δ t ω -
        P[doublingEscapeProcess δ (t + 1) |
          Filtration.natural (doublingEscapeProcess δ)
            (stronglyMeasurable_doublingEscapeProcess δ) t] ω = δ := by
  dsimp only
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := div_le_one_of_le₀ one_le_two zero_le_two
  have hstep : Measurable fun z : ℝ × Bool ↦ if z.2 then 0 else 2 * z.1 - 2 * δ :=
    measurable_ite_bool measurable_const ((measurable_id.const_mul 2).sub_const (2 * δ))
  have hce := condExp_comp_step_bernoulliSeqMeasure 2 hstep hstep (doublingEscapeProcess_zero δ)
    (doublingEscapeProcess_succ δ) (stronglyMeasurable_doublingEscapeProcess δ) (1 / 2) hp t
    (integrable_doublingEscapeProcess δ (t + 1))
  filter_upwards [hce] with ω hω
  change doublingEscapeProcess δ t ω -
      (bernoulliSeqMeasure (1 / 2) hp)[
        fun w ↦ if w t then 0 else 2 * doublingEscapeProcess δ t w - 2 * δ |
        Filtration.natural (doublingEscapeProcess δ)
          (stronglyMeasurable_doublingEscapeProcess δ) t] ω = δ
  rw [hω]
  push_cast
  simp only [↓reduceIte]
  ring

/-- Geometric tail law of the hitting time of `Set.Iic 0` for `doublingEscapeProcess`. -/
theorem doublingEscapeProcess_tail {δ : ℝ} (hδ1 : δ < 1) (k : ℕ) :
    (bernoulliSeqMeasure (1 / 2) (div_le_one_of_le₀ one_le_two zero_le_two)).real
      {ω | (k : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω} =
        (1 / 2 : ℝ) ^ k := by
  have hset : {ω | (k : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω} =
      {ω | ∀ s < k, ω s = false} :=
    Set.ext fun ω ↦ lt_hittingAfter_doublingEscapeProcess_iff hδ1 k ω
  rw [hset, bernoulliSeqMeasure_real_all_false_lt]
  push_cast
  norm_num

/-- Expected first-hitting time of `Set.Iic 0` for `doublingEscapeProcess` equals `2`. -/
theorem doublingEscapeProcess_lintegral_hitting {δ : ℝ} (hδ1 : δ < 1) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω)
      ∂bernoulliSeqMeasure (1 / 2) (div_le_one_of_le₀ one_le_two zero_le_two) = 2 := by
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := div_le_one_of_le₀ one_le_two zero_le_two
  have hset (k : ℕ) :
      {ω | (k : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω} =
        {ω | ∀ s < k, ω s = false} :=
    Set.ext fun ω ↦ lt_hittingAfter_doublingEscapeProcess_iff hδ1 k ω
  have hmeas (k : ℕ) :
      MeasurableSet
        {ω | (k : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω} := by
    rw [hset]
    have hpi : {ω : ℕ → Bool | ∀ s < k, ω s = false} =
        (↑(Finset.range k) : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by
      ext ω
      simp
    rw [hpi]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _
  rw [lintegral_enat_eq_tsum_Ioi (bernoulliSeqMeasure (1 / 2) hp) _ hmeas]
  have hterm (k : ℕ) :
      bernoulliSeqMeasure (1 / 2) hp
        {ω | (k : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω} =
        (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [hset, bernoulliSeqMeasure_all_false_lt]
    congr 1
    push_cast
    norm_num
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  simp_rw [hterm]
  exact ENNReal.tsum_geometric_two

/-- Conditional Lebesgue expectation of the hitting time given `X_0` equals `2` almost surely. -/
theorem doublingEscapeProcess_condLExp_hitting {δ : ℝ} (hδ1 : δ < 1) :
    let P := bernoulliSeqMeasure (1 / 2) (div_le_one_of_le₀ one_le_two zero_le_two)
    P⁻[fun ω ↦ ENat.toENNReal (hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω) |
      MeasurableSpace.comap (doublingEscapeProcess δ 0) inferInstance] =ᵐ[P] fun _ ↦ 2 := by
  dsimp only
  have hbot : MeasurableSpace.comap (doublingEscapeProcess δ 0) inferInstance = ⊥ :=
    comap_const_eq_bot 2
  rw [hbot, condLExp_bot, doublingEscapeProcess_lintegral_hitting hδ1]

/-- For `δ ∈ (0, 1)`, the hitting-time expectation `2` is strictly smaller than the lower additive
drift bound `X_0 / δ = 2 / δ`. -/
theorem doublingEscapeProcess_condLExp_lt_ratio {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : ℕ → Bool) :
    ((2 : EReal) < ((doublingEscapeProcess δ 0 ω / δ : ℝ) : EReal)) ∧
      (let P := bernoulliSeqMeasure (1 / 2) (div_le_one_of_le₀ one_le_two zero_le_two)
        ∀ᵐ ω' ∂P,
          (P⁻[fun w ↦ ENat.toENNReal (hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 w) |
            MeasurableSpace.comap (doublingEscapeProcess δ 0) inferInstance] ω' : EReal) <
              ((doublingEscapeProcess δ 0 ω' / δ : ℝ) : EReal)) := by
  have hreal : (2 : ℝ) < 2 / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlt : (2 : EReal) < ((2 / δ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hreal
  refine ⟨by simpa using hlt, ?_⟩
  dsimp only
  filter_upwards [doublingEscapeProcess_condLExp_hitting hδ1] with ω' hω'
  rw [hω', doublingEscapeProcess_zero]
  exact hlt

/-- On the pre-hitting event `{(t : WithTop ℕ) < T}`, the conditional expected step size of
`doublingEscapeProcess δ` grows exponentially as `δ + 2 ^ (t + 1) * (1 - δ)`, so no uniform bound
`c` holds across all `t < T`. -/
theorem doublingEscapeProcess_unbounded_expected_step {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let P := bernoulliSeqMeasure (1 / 2) (div_le_one_of_le₀ one_le_two zero_le_two)
    (∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω →
        P[fun w ↦ |doublingEscapeProcess δ (t + 1) w - doublingEscapeProcess δ t w| |
          Filtration.natural (doublingEscapeProcess δ)
            (stronglyMeasurable_doublingEscapeProcess δ) t] ω =
          δ + 2 ^ (t + 1) * (1 - δ)) ∧
      ¬ ∃ c : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂P,
        (t : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω →
          P[fun w ↦ |doublingEscapeProcess δ (t + 1) w - doublingEscapeProcess δ t w| |
            Filtration.natural (doublingEscapeProcess δ)
              (stronglyMeasurable_doublingEscapeProcess δ) t] ω ≤ c := by
  dsimp only
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := div_le_one_of_le₀ one_le_two zero_le_two
  let P := bernoulliSeqMeasure (1 / 2) hp
  have hstep : Measurable fun z : ℝ × Bool ↦ if z.2 then 0 else 2 * z.1 - 2 * δ :=
    measurable_ite_bool measurable_const ((measurable_id.const_mul 2).sub_const (2 * δ))
  have hg : Measurable fun z : ℝ × Bool ↦ |(if z.2 then 0 else 2 * z.1 - 2 * δ) - z.1| :=
    (hstep.sub measurable_fst).norm
  have hformula : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω →
        P[fun w ↦ |doublingEscapeProcess δ (t + 1) w - doublingEscapeProcess δ t w| |
          Filtration.natural (doublingEscapeProcess δ)
            (stronglyMeasurable_doublingEscapeProcess δ) t] ω =
          δ + 2 ^ (t + 1) * (1 - δ) := by
    intro t
    have hint : Integrable
        (fun w ↦ |(if w t then 0 else 2 * doublingEscapeProcess δ t w - 2 * δ) -
          doublingEscapeProcess δ t w|) P :=
      ((integrable_doublingEscapeProcess δ (t + 1)).sub (integrable_doublingEscapeProcess δ t)).norm
    have hce := condExp_comp_step_bernoulliSeqMeasure 2 hstep hg (doublingEscapeProcess_zero δ)
      (doublingEscapeProcess_succ δ) (stronglyMeasurable_doublingEscapeProcess δ) (1 / 2) hp t hint
    filter_upwards [hce] with ω hω hlt
    have hall : ∀ s < t, ω s = false := (lt_hittingAfter_doublingEscapeProcess_iff hδ1 t ω).mp hlt
    have hXt := doublingEscapeProcess_eq_of_all_false δ hall
    change P[fun w ↦ |(if w t then 0 else 2 * doublingEscapeProcess δ t w - 2 * δ) -
        doublingEscapeProcess δ t w| |
      Filtration.natural (doublingEscapeProcess δ)
        (stronglyMeasurable_doublingEscapeProcess δ) t] ω = δ + 2 ^ (t + 1) * (1 - δ)
    rw [hω, hXt]
    push_cast
    simp only [↓reduceIte]
    have hpos1 : 0 ≤ 2 * δ + 2 ^ (t + 1) * (1 - δ) := by positivity
    have hpos2 : 0 ≤ 2 * (2 * δ + 2 ^ (t + 1) * (1 - δ)) - 2 * δ -
        (2 * δ + 2 ^ (t + 1) * (1 - δ)) := by
      have hsub : 0 ≤ 1 - δ := by linarith
      have hexp : 2 * (2 * δ + 2 ^ (t + 1) * (1 - δ)) - 2 * δ -
          (2 * δ + 2 ^ (t + 1) * (1 - δ)) = 2 ^ (t + 1) * (1 - δ) := by ring
      rw [hexp]
      positivity
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hpos2]
    ring
  refine ⟨hformula, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, c < δ + 2 ^ (t + 1) * (1 - δ) := by
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    obtain ⟨m, hm⟩ := exists_nat_gt ((c - δ) / (1 - δ))
    refine ⟨m, ?_⟩
    have hm2 : (m : ℝ) < 2 ^ (m + 1) := by
      exact_mod_cast (Nat.lt_succ_self m).trans_le (Nat.le_of_lt (Nat.lt_two_pow_self))
    have hdiv : (c - δ) / (1 - δ) < 2 ^ (m + 1) := hm.trans hm2
    have := (div_lt_iff₀ h1δ).mp hdiv
    linarith
  have hae :
      ∀ᵐ ω ∂P, ¬ (t : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω := by
    filter_upwards [hformula t, hc t] with ω h1 h2 hlt
    linarith [h1 hlt, h2 hlt]
  have hzero :
      P {ω | (t : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω} = 0 :=
    measure_mono_null (fun _ hω ↦ not_not.mpr hω) (ae_iff.mp hae)
  have hreal_zero :
      P.real {ω | (t : WithTop ℕ) < hittingAfter (doublingEscapeProcess δ) (Set.Iic 0) 0 ω} = 0 :=
    by simp [measureReal_def, hzero]
  rw [doublingEscapeProcess_tail hδ1 t] at hreal_zero
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
  linarith

end Papers.arxiv_1805_09415
