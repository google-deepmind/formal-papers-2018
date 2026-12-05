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

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1805_09415.VariableDrift

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Upper Multiplicative Drift Corollaries, Tightness Example, and Stochastic Witnesses

This module formalizes Section 5 of Kötzing and Krejca (`arXiv:1805.09415v1`) in Lean with standard
axioms, together with genuine stochastic processes on the infinite Bernoulli sequence space that
witness joint satisfiability of the additive, variable, and multiplicative drift theorems under a
non-constant random initial state:

1. **Upper multiplicative drift (below target and hitting target)**: general-filtration and
   natural-filtration conditional hitting-time bounds deduced from the unbounded upper variable
   drift theorems with linear drift rate `h(x) = δ * x` on `[xMin, ∞)`.
2. **Deterministic multiplicative decay and asymptotic `Θ`-tightness**: the deterministic process
   `X_t = (1 - δ)^t * x₀` (`δ ∈ (0, 1)`, `x₀ > 1`), its exact hitting time
   `⌊-ln(x₀) / ln(1 - δ)⌋ + 1` of `(-∞, 1)`, two-sided real bounds, the three asymptotic `=Θ[atTop]`
   identities as `x₀ → ∞`, and explicit non-asymptotic bounds when `δ ≤ 1 - η` is bounded away
   from `1`.
3. **Non-constant stochastic drift witnesses**: genuinely random Markov processes on
   `(ℕ → Bool, bernoulliSeqMeasure (1 / 2) _)` whose initial `σ`-algebra `σ(X_0)` is strictly
   nontrivial (`⊥ < σ(X_0) < ⊤`) and which simultaneously satisfy all hypotheses of the bounded,
   bounded-step, unbounded, and lower additive drift theorems as well as the variable and
   multiplicative drift theorems.

## Main declarations

* `Papers.arxiv_1805_09415.multiDrift_unbounded_of_adapted`,
  `Papers.arxiv_1805_09415.multiDrift_unbounded`: general-filtration and natural-filtration
  unbounded upper multiplicative drift corollaries for dropping strictly below `xMin > 0`.
* `Papers.arxiv_1805_09415.multiDrift_unbounded_hitting_of_adapted`,
  `Papers.arxiv_1805_09415.multiDrift_unbounded_hitting`: general-filtration and
  natural-filtration unbounded upper multiplicative drift corollaries for hitting `(-∞, xMin]`
  (`xMin > 0`).
* `Papers.arxiv_1805_09415.detMultiDecayProcess`,
  `Papers.arxiv_1805_09415.detMultiDecayHittingSteps`: deterministic multiplicative decay process
  `X_t = (1 - δ)^t * x₀` and its step count `⌊-ln(x₀) / ln(1 - δ)⌋ + 1` to drop below `1`.
* `Papers.arxiv_1805_09415.detMultiDecayProcess_drift`,
  `Papers.arxiv_1805_09415.detMultiDecayProcess_hittingAfter_eq`,
  `Papers.arxiv_1805_09415.detMultiDecayHittingSteps_bounds`: exact multiplicative drift
  `δ * X_t`, exact first-hitting time of `Set.Iio 1`, and two-sided real logarithm bounds.
* `Papers.arxiv_1805_09415.detMultiDecayHittingSteps_isTheta_neg_logb`,
  `Papers.arxiv_1805_09415.detMultiDecayHittingSteps_isTheta_neg_log_div_log`,
  `Papers.arxiv_1805_09415.detMultiDecayHittingSteps_isTheta_log_div_delta`,
  `Papers.arxiv_1805_09415.detMultiDecayHittingSteps_uniform_bounds_of_le_one_sub`: asymptotic
  `=Θ[atTop]` characterizations and explicit uniform bounds when `δ ≤ 1 - η`.
* `Papers.arxiv_1805_09415.randomInitHalvingProcess`,
  `Papers.arxiv_1805_09415.exists_nonconstant_stochastic_drift_witness`: non-constant random-init
  stochastic process jointly witnessing `addDrift_unbounded`, `addDrift_bounded`,
  `addDrift_boundedSteps`, `addDrift_lowerBound_expectedBoundedSteps`, `varDrift_unbounded`, and
  `multiDrift_unbounded`.
* `Papers.arxiv_1805_09415.randomInitHittingTargetProcess`,
  `Papers.arxiv_1805_09415.exists_nonconstant_stochastic_hitting_drift_witness`: non-constant
  random-init stochastic process jointly witnessing `varDrift_unbounded_hitting` and
  `multiDrift_unbounded_hitting`.

## Source correspondence

* Section 5 (Multiplicative Drift) in `ElegantDrift_simplified.tex` — Multiplicative drift section.
* Corollary 11 (Section 5, Upper Multiplicative Drift, Unbounded, Below Target) —
  `multiDrift_unbounded_of_adapted`, `multiDrift_unbounded`.
* Corollary 12 (Section 5, Upper Multiplicative Drift, Unbounded, Hitting Target) —
  `multiDrift_unbounded_hitting_of_adapted`, `multiDrift_unbounded_hitting`.
* Example 13 (Section 5, Multiplicative Drift tightness example) — `detMultiDecayProcess`,
  `detMultiDecayHittingSteps`, `detMultiDecayProcess_drift`,
  `detMultiDecayProcess_hittingAfter_eq`, `detMultiDecayHittingSteps_bounds`,
  `detMultiDecayHittingSteps_isTheta_neg_logb`, `detMultiDecayHittingSteps_isTheta_neg_log_div_log`,
  `detMultiDecayHittingSteps_isTheta_log_div_delta`,
  `detMultiDecayHittingSteps_uniform_bounds_of_le_one_sub`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_1805_09415

/-! ### Upper multiplicative drift (below target and hitting target) -/

/-- Evaluation of the variable-drift potential integral `∫ z in xMin..x, 1 / (δ * z)` for
`0 < xMin`, `0 < x`, and arbitrary `δ : ℝ`. -/
private lemma integral_one_div_mul_eq_log_div {xMin x δ : ℝ} (hxMin : 0 < xMin) (hx : 0 < x) :
    (∫ z in xMin..x, 1 / (δ * z)) = Real.log (x / xMin) / δ := by
  have hfun : (fun z : ℝ ↦ 1 / (δ * z)) = fun z : ℝ ↦ δ⁻¹ * (1 / z) := funext fun _ ↦ by ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_one_div_of_pos hxMin hx]
  ring

/-- General-filtration unbounded upper multiplicative drift corollary for dropping strictly below
`xMin > 0`: if `X` is strongly adapted to `ℱ`, integrable at each step, satisfies `X_0 ≥ xMin` a.s.
and `X_t ≥ 0` a.s. for `t ≤ T := hittingAfter X (Set.Iio xMin) 0`, and has one-step conditional
drift `X_t - P[X_{t+1} | ℱ_t] ≥ δ * X_t` (`δ > 0`) on `{t < T}`, then
`(P⁻[T | ℱ_0] ω : EReal) ≤ (1 + Real.log (X 0 ω / xMin)) / δ` almost surely. -/
theorem multiDrift_unbounded_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 < xMin)
    (hX0 : ∀ᵐ ω ∂P, xMin ≤ X 0 ω)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iio xMin) 0 ω →
        δ * X t ω ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iio xMin) 0 ω') | ℱ 0] ω : EReal) ≤
        (((1 + Real.log (X 0 ω / xMin)) / δ : ℝ) : EReal) := by
  have hvar := varDrift_unbounded_of_adapted hX hX_int hxMin
    (D := Set.Ici xMin) Set.ordConnected_Ici (Set.mem_Ici.mpr le_rfl)
    (fun _ ↦ ae_of_all P fun _ _ hx ↦ hx) hX0 hnonneg
    (h := fun x ↦ δ * x) (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hδ.le)
    (fun x hx ↦ mul_pos hδ (hxMin.trans_le hx)) hdrift
  filter_upwards [hvar, hX0] with ω hω hx0
  have hx0_pos : 0 < X 0 ω := hxMin.trans_le hx0
  have hxMin_ne : xMin ≠ 0 := hxMin.ne'
  have hpot : xMin / (δ * xMin) + (∫ z in xMin..X 0 ω, 1 / (δ * z)) =
      (1 + Real.log (X 0 ω / xMin)) / δ := by
    rw [integral_one_div_mul_eq_log_div hxMin hx0_pos]
    field_simp
  rwa [hpot] at hω

/-- Unbounded upper multiplicative drift corollary (below target) with respect to the natural
filtration of `X`: if `X_0 ≥ xMin > 0` a.s., `X_t ≥ 0` a.s. up to
`T := hittingAfter X (Set.Iio xMin) 0`, and `X_t - P[X_{t+1} | Filtration.natural X hX t] ≥ δ * X_t`
(`δ > 0`) a.s. on `{t < T}`, then
`(P⁻[T | comap (X 0)] ω : EReal) ≤ (1 + Real.log (X 0 ω / xMin)) / δ` almost surely. -/
theorem multiDrift_unbounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 < xMin)
    (hX0 : ∀ᵐ ω ∂P, xMin ≤ X 0 ω)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iio xMin) 0 ω → 0 ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iio xMin) 0 ω →
        δ * X t ω ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iio xMin) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        (((1 + Real.log (X 0 ω / xMin)) / δ : ℝ) : EReal) := by
  rw [← natural_zero_eq_comap X hX]
  exact multiDrift_unbounded_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hxMin
    hX0 hnonneg hδ hdrift

/-- General-filtration unbounded upper multiplicative drift corollary for hitting `(-∞, xMin]`
(`xMin > 0`): if `X` is strongly adapted to `ℱ`, integrable at each step, satisfies `X_t ≥ xMin`
a.s. for `t ≤ T := hittingAfter X (Set.Iic xMin) 0`, and has one-step conditional drift
`X_t - P[X_{t+1} | ℱ_t] ≥ δ * X_t` (`δ > 0`) on `{t < T}`, then
`(P⁻[T | ℱ_0] ω : EReal) ≤ Real.log (X 0 ω / xMin) / δ` almost surely. -/
theorem multiDrift_unbounded_hitting_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 < xMin)
    (hge : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω → xMin ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic xMin) 0 ω →
        δ * X t ω ≤ X t ω - P[X (t + 1) | ℱ t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic xMin) 0 ω') | ℱ 0] ω : EReal) ≤
        ((Real.log (X 0 ω / xMin) / δ : ℝ) : EReal) := by
  have hvar := varDrift_unbounded_hitting_of_adapted hX hX_int hxMin.le
    (D := Set.Ici xMin) Set.ordConnected_Ici (Set.mem_Ici.mpr le_rfl)
    (fun _ ↦ ae_of_all P fun _ _ hx ↦ hx) hge
    (h := fun x ↦ δ * x) (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hδ.le)
    (fun x hx ↦ mul_pos hδ (hxMin.trans_le hx)) hdrift
  filter_upwards [hvar, hge 0] with ω hω hge0
  have hx0_pos : 0 < X 0 ω := hxMin.trans_le (hge0 bot_le)
  rwa [integral_one_div_mul_eq_log_div hxMin hx0_pos] at hω

/-- Unbounded upper multiplicative drift corollary (hitting target) with respect to the natural
filtration of `X`: if `X_t ≥ xMin > 0` a.s. up to `T := hittingAfter X (Set.Iic xMin) 0` and
`X_t - P[X_{t+1} | Filtration.natural X hX t] ≥ δ * X_t` (`δ > 0`) a.s. on `{t < T}`, then
`(P⁻[T | comap (X 0)] ω : EReal) ≤ Real.log (X 0 ω / xMin) / δ` almost surely. -/
theorem multiDrift_unbounded_hitting {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_int : ∀ t, Integrable (X t) P)
    {xMin : ℝ} (hxMin : 0 < xMin)
    (hge : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter X (Set.Iic xMin) 0 ω → xMin ≤ X t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter X (Set.Iic xMin) 0 ω →
        δ * X t ω ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) :
    ∀ᵐ ω ∂P,
      (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic xMin) 0 ω') |
          MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
        ((Real.log (X 0 ω / xMin) / δ : ℝ) : EReal) := by
  rw [← natural_zero_eq_comap X hX]
  exact multiDrift_unbounded_hitting_of_adapted (Filtration.stronglyAdapted_natural hX) hX_int hxMin
    hge hδ hdrift

/-! ### Deterministic multiplicative decay and asymptotic `Θ`-tightness -/

/-- Deterministic multiplicative decay process starting at `x₀` and multiplying by `1 - δ` at each
time step: `X_t(ω) = (1 - δ)^t * x₀`. -/
def detMultiDecayProcess {Ω : Type*} (δ x₀ : ℝ) : ℕ → Ω → ℝ :=
  fun t _ ↦ (1 - δ) ^ t * x₀

/-- Unfolding identity for `detMultiDecayProcess`. -/
theorem detMultiDecayProcess_def {Ω : Type*} (δ x₀ : ℝ) :
    detMultiDecayProcess (Ω := Ω) δ x₀ = fun t _ ↦ (1 - δ) ^ t * x₀ := by
  rfl

/-- Pointwise evaluation of `detMultiDecayProcess`. -/
@[simp, grind =]
theorem detMultiDecayProcess_apply {Ω : Type*} (δ x₀ : ℝ) (t : ℕ) (ω : Ω) :
    detMultiDecayProcess δ x₀ t ω = (1 - δ) ^ t * x₀ := by
  rfl

/-- One-step deterministic recurrence `X_{t+1} = (1 - δ) * X_t` for `detMultiDecayProcess`. -/
theorem detMultiDecayProcess_succ {Ω : Type*} (δ x₀ : ℝ) (t : ℕ) (ω : Ω) :
    detMultiDecayProcess δ x₀ (t + 1) ω = (1 - δ) * detMultiDecayProcess δ x₀ t ω := by
  simp only [detMultiDecayProcess_apply, pow_succ']
  ring

/-- Strong measurability of `detMultiDecayProcess` at each time step. -/
theorem stronglyMeasurable_detMultiDecayProcess {Ω : Type*} [MeasurableSpace Ω]
    (δ x₀ : ℝ) (t : ℕ) :
    StronglyMeasurable (detMultiDecayProcess (Ω := Ω) δ x₀ t) :=
  stronglyMeasurable_const

/-- Integrability of `detMultiDecayProcess` at each time step under any finite measure. -/
theorem integrable_detMultiDecayProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (δ x₀ : ℝ) (t : ℕ) :
    Integrable (detMultiDecayProcess δ x₀ t) P :=
  integrable_const _

/-- Exact number of steps `⌊-ln(x₀) / ln(1 - δ)⌋ + 1` required for `(1 - δ)^t * x₀` (`δ ∈ (0, 1)`,
`x₀ > 1`) to drop strictly below `1`. -/
def detMultiDecayHittingSteps (δ x₀ : ℝ) : ℕ :=
  Nat.floor (-Real.log x₀ / Real.log (1 - δ)) + 1

/-- Unfolding identity for `detMultiDecayHittingSteps`. -/
theorem detMultiDecayHittingSteps_def (δ x₀ : ℝ) :
    detMultiDecayHittingSteps δ x₀ = Nat.floor (-Real.log x₀ / Real.log (1 - δ)) + 1 := by
  rfl

/-- Under any probability measure `P`, the one-step drift of `detMultiDecayProcess δ x₀` with
respect to its natural filtration equals `δ * detMultiDecayProcess δ x₀ t ω` identically. -/
theorem detMultiDecayProcess_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (δ x₀ : ℝ) (t : ℕ) (ω : Ω) :
    detMultiDecayProcess δ x₀ t ω -
      P[detMultiDecayProcess δ x₀ (t + 1) |
        Filtration.natural (detMultiDecayProcess δ x₀)
          (stronglyMeasurable_detMultiDecayProcess δ x₀) t] ω =
      δ * detMultiDecayProcess δ x₀ t ω := by
  let ℱ := Filtration.natural (detMultiDecayProcess (Ω := Ω) δ x₀)
    (stronglyMeasurable_detMultiDecayProcess δ x₀)
  have hconst : P[detMultiDecayProcess δ x₀ (t + 1) | ℱ t] =
      fun _ ↦ (1 - δ) ^ (t + 1) * x₀ :=
    condExp_const (ℱ.le t) ((1 - δ) ^ (t + 1) * x₀)
  change detMultiDecayProcess δ x₀ t ω - P[detMultiDecayProcess δ x₀ (t + 1) | ℱ t] ω =
    δ * detMultiDecayProcess δ x₀ t ω
  rw [hconst, detMultiDecayProcess_apply, pow_succ']
  ring

/-- Characterization of `(1 - δ)^t * x₀ < 1` via `-Real.log x₀ / Real.log (1 - δ) < t` for
`δ ∈ (0, 1)` and `x₀ > 0`. -/
private lemma detMultiDecay_lt_one_iff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x₀ : ℝ}
    (hx₀ : 0 < x₀) (t : ℕ) :
    (1 - δ) ^ t * x₀ < 1 ↔ -Real.log x₀ / Real.log (1 - δ) < (t : ℝ) := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1δ_lt : 1 - δ < 1 := sub_lt_self 1 hδ0
  have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg h1δ_pos h1δ_lt
  have hpow_pos : 0 < (1 - δ) ^ t := pow_pos h1δ_pos t
  rw [← Real.log_lt_log_iff (mul_pos hpow_pos hx₀) zero_lt_one, Real.log_one,
    Real.log_mul hpow_pos.ne' hx₀.ne', Real.log_pow, div_lt_iff_of_neg hlog_neg]
  constructor <;> intro h <;> linarith

/-- Two-sided real logarithm bounds on `detMultiDecayHittingSteps δ x₀` when `δ ∈ (0, 1)` and
`1 < x₀`: `-ln(x₀) / ln(1 - δ) < detMultiDecayHittingSteps δ x₀ ≤ -ln(x₀) / ln(1 - δ) + 1`. -/
theorem detMultiDecayHittingSteps_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {x₀ : ℝ} (hx₀ : 1 < x₀) :
    -Real.log x₀ / Real.log (1 - δ) < (detMultiDecayHittingSteps δ x₀ : ℝ) ∧
      (detMultiDecayHittingSteps δ x₀ : ℝ) ≤ -Real.log x₀ / Real.log (1 - δ) + 1 := by
  have hlog_x0 : 0 < Real.log x₀ := Real.log_pos hx₀
  have hlog_1δ : Real.log (1 - δ) < 0 := Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0)
  have hq_pos : 0 < -Real.log x₀ / Real.log (1 - δ) :=
    div_pos_of_neg_of_neg (neg_neg_of_pos hlog_x0) hlog_1δ
  rw [detMultiDecayHittingSteps_def, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _, add_le_add (Nat.floor_le hq_pos.le) le_rfl⟩

/-- For `δ ∈ (0, 1)` and `1 < x₀`, the first time `detMultiDecayProcess δ x₀` drops strictly below
`1` equals `(detMultiDecayHittingSteps δ x₀ : ℕ∞)` for every sample point `ω`. -/
theorem detMultiDecayProcess_hittingAfter_eq {Ω : Type*} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {x₀ : ℝ} (hx₀ : 1 < x₀) (ω : Ω) :
    hittingAfter (detMultiDecayProcess (Ω := Ω) δ x₀) (Set.Iio 1) 0 ω =
      (detMultiDecayHittingSteps δ x₀ : ℕ∞) := by
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans hx₀
  have hbounds := detMultiDecayHittingSteps_bounds hδ0 hδ1 hx₀
  have hmem : detMultiDecayProcess (Ω := Ω) δ x₀ (detMultiDecayHittingSteps δ x₀) ω ∈ Set.Iio 1 :=
    (detMultiDecay_lt_one_iff hδ0 hδ1 hx₀_pos _).mpr hbounds.1
  have hle : hittingAfter (detMultiDecayProcess (Ω := Ω) δ x₀) (Set.Iio 1) 0 ω ≤
      (detMultiDecayHittingSteps δ x₀ : ℕ∞) :=
    hittingAfter_le_of_mem (Nat.zero_le _) hmem
  refine le_antisymm hle ?_
  by_contra hlt
  have hlt' : hittingAfter (detMultiDecayProcess (Ω := Ω) δ x₀) (Set.Iio 1) 0 ω <
      (detMultiDecayHittingSteps δ x₀ : ℕ∞) := not_le.mp hlt
  have hne_top : hittingAfter (detMultiDecayProcess (Ω := Ω) δ x₀) (Set.Iio 1) 0 ω ≠ ⊤ :=
    (hlt'.trans_le le_top).ne_top
  have hm : detMultiDecayProcess (Ω := Ω) δ x₀
      (hittingAfter (detMultiDecayProcess (Ω := Ω) δ x₀) (Set.Iio 1) 0 ω).untopA ω ∈
      Set.Iio (1 : ℝ) := hittingAfter_mem_set_of_ne_top hne_top
  lift hittingAfter (detMultiDecayProcess (Ω := Ω) δ x₀) (Set.Iio 1) 0 ω to ℕ
    using hne_top with k
  have hk_lt : k < detMultiDecayHittingSteps δ x₀ := WithTop.coe_lt_coe.mp hlt'
  change detMultiDecayProcess (Ω := Ω) δ x₀ k ω < 1 at hm
  have hq_lt_k : -Real.log x₀ / Real.log (1 - δ) < (k : ℝ) :=
    (detMultiDecay_lt_one_iff hδ0 hδ1 hx₀_pos k).mp hm
  have hk_le_floor : k ≤ Nat.floor (-Real.log x₀ / Real.log (1 - δ)) :=
    Nat.le_of_lt_succ (by simpa [detMultiDecayHittingSteps_def] using hk_lt)
  have hlog_x0 : 0 < Real.log x₀ := Real.log_pos hx₀
  have hlog_1δ : Real.log (1 - δ) < 0 := Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0)
  have hq_nn : 0 ≤ -Real.log x₀ / Real.log (1 - δ) :=
    (div_pos_of_neg_of_neg (neg_neg_of_pos hlog_x0) hlog_1δ).le
  have hk_le_q : (k : ℝ) ≤ -Real.log x₀ / Real.log (1 - δ) :=
    (Nat.cast_le.mpr hk_le_floor).trans (Nat.floor_le hq_nn)
  linarith

/-- For fixed `δ ∈ (0, 1)`, the hitting step count `detMultiDecayHittingSteps δ x₀` is
asymptotically `Θ(-ln(x₀) / ln(1 - δ))` as `x₀ → ∞`. -/
theorem detMultiDecayHittingSteps_isTheta_neg_log_div_log {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun x₀ : ℝ ↦ (detMultiDecayHittingSteps δ x₀ : ℝ)) =Θ[atTop]
      (fun x₀ : ℝ ↦ -Real.log x₀ / Real.log (1 - δ)) := by
  have hlog_1δ : Real.log (1 - δ) < 0 := Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0)
  have hc_pos : 0 < -Real.log (1 - δ) := neg_pos.mpr hlog_1δ
  let M : ℝ := max 2 (Real.exp (-Real.log (1 - δ)))
  have hev : ∀ᶠ x₀ : ℝ in atTop,
      1 ≤ -Real.log x₀ / Real.log (1 - δ) ∧
        -Real.log x₀ / Real.log (1 - δ) < (detMultiDecayHittingSteps δ x₀ : ℝ) ∧
        (detMultiDecayHittingSteps δ x₀ : ℝ) ≤ 2 * (-Real.log x₀ / Real.log (1 - δ)) := by
    filter_upwards [eventually_ge_atTop M] with x₀ hx₀
    have hx₀_gt1 : 1 < x₀ := by
      have h2 : (2 : ℝ) ≤ x₀ := (le_max_left _ _).trans hx₀
      linarith
    have hexp_le : Real.exp (-Real.log (1 - δ)) ≤ x₀ := (le_max_right _ _).trans hx₀
    have hlog_ge : -Real.log (1 - δ) ≤ Real.log x₀ := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h
    have hq_eq : -Real.log x₀ / Real.log (1 - δ) = Real.log x₀ / (-Real.log (1 - δ)) := by
      rw [div_neg, neg_div]
    have hq_ge1 : 1 ≤ -Real.log x₀ / Real.log (1 - δ) := by
      rw [hq_eq, one_le_div hc_pos]
      exact hlog_ge
    obtain ⟨hlt, hle⟩ := detMultiDecayHittingSteps_bounds hδ0 hδ1 hx₀_gt1
    exact ⟨hq_ge1, hlt, by linarith⟩
  refine ⟨IsBigO.of_bound 2 ?_, IsBigO.of_bound 1 ?_⟩
  · filter_upwards [hev] with x₀ ⟨hq1, hlt, hle2⟩
    have hq_nn : 0 ≤ -Real.log x₀ / Real.log (1 - δ) := zero_le_one.trans hq1
    have hsteps_nn : 0 ≤ (detMultiDecayHittingSteps δ x₀ : ℝ) := hq_nn.trans hlt.le
    rw [Real.norm_of_nonneg hsteps_nn, Real.norm_of_nonneg hq_nn]
    exact hle2
  · filter_upwards [hev] with x₀ ⟨hq1, hlt, _⟩
    have hq_nn : 0 ≤ -Real.log x₀ / Real.log (1 - δ) := zero_le_one.trans hq1
    have hsteps_nn : 0 ≤ (detMultiDecayHittingSteps δ x₀ : ℝ) := hq_nn.trans hlt.le
    rw [Real.norm_of_nonneg hq_nn, Real.norm_of_nonneg hsteps_nn, one_mul]
    exact hlt.le

/-- For fixed `δ ∈ (0, 1)`, the hitting step count `detMultiDecayHittingSteps δ x₀` is
asymptotically `Θ(-log_{1 - δ}(x₀))` as `x₀ → ∞`. -/
theorem detMultiDecayHittingSteps_isTheta_neg_logb {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun x₀ : ℝ ↦ (detMultiDecayHittingSteps δ x₀ : ℝ)) =Θ[atTop]
      (fun x₀ : ℝ ↦ -Real.logb (1 - δ) x₀) := by
  have heq : (fun x₀ : ℝ ↦ -Real.log x₀ / Real.log (1 - δ)) =
      fun x₀ : ℝ ↦ -Real.logb (1 - δ) x₀ := by
    ext x₀
    rw [Real.logb, neg_div]
  exact heq ▸ detMultiDecayHittingSteps_isTheta_neg_log_div_log hδ0 hδ1

/-- For fixed `δ ∈ (0, 1)`, the hitting step count `detMultiDecayHittingSteps δ x₀` is
asymptotically `Θ(ln(x₀) / δ)` as `x₀ → ∞`. -/
theorem detMultiDecayHittingSteps_isTheta_log_div_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun x₀ : ℝ ↦ (detMultiDecayHittingSteps δ x₀ : ℝ)) =Θ[atTop]
      (fun x₀ : ℝ ↦ Real.log x₀ / δ) := by
  have hlog_1δ : Real.log (1 - δ) < 0 := Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0)
  have hc_pos : 0 < -δ / Real.log (1 - δ) :=
    div_pos_of_neg_of_neg (neg_neg_of_pos hδ0) hlog_1δ
  have hc_inv_pos : 0 < (-δ / Real.log (1 - δ))⁻¹ := inv_pos.mpr hc_pos
  have hratio : (fun x₀ : ℝ ↦ -Real.log x₀ / Real.log (1 - δ)) =Θ[atTop]
      (fun x₀ : ℝ ↦ Real.log x₀ / δ) := by
    have hmul : ∀ x₀ : ℝ,
        -Real.log x₀ / Real.log (1 - δ) = (-δ / Real.log (1 - δ)) * (Real.log x₀ / δ) := by
      intro x₀
      have hδ_ne : δ ≠ 0 := hδ0.ne'
      have hlog_ne : Real.log (1 - δ) ≠ 0 := hlog_1δ.ne
      field_simp
    refine ⟨IsBigO.of_bound (-δ / Real.log (1 - δ)) (Eventually.of_forall fun x₀ ↦ ?_),
      IsBigO.of_bound (-δ / Real.log (1 - δ))⁻¹ (Eventually.of_forall fun x₀ ↦ ?_)⟩
    · rw [hmul x₀, norm_mul, Real.norm_of_nonneg hc_pos.le]
    · rw [hmul x₀, norm_mul, Real.norm_of_nonneg hc_pos.le, ← mul_assoc,
        inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact (detMultiDecayHittingSteps_isTheta_neg_log_div_log hδ0 hδ1).trans hratio

/-- Uniform non-asymptotic bounds when `δ ∈ (0, 1 - η]` (`η > 0`) is bounded away from `1`:
for all `x₀ ≥ exp 1`,
`(η / δ) * ln(x₀) ≤ detMultiDecayHittingSteps δ x₀ ≤ (2 / δ) * ln(x₀)`. -/
theorem detMultiDecayHittingSteps_uniform_bounds_of_le_one_sub {δ η : ℝ}
    (hδ0 : 0 < δ) (hη : 0 < η) (hδη : δ ≤ 1 - η) {x₀ : ℝ} (hx₀ : Real.exp 1 ≤ x₀) :
    (η / δ) * Real.log x₀ ≤ (detMultiDecayHittingSteps δ x₀ : ℝ) ∧
      (detMultiDecayHittingSteps δ x₀ : ℝ) ≤ (2 / δ) * Real.log x₀ := by
  have hη_le_1δ : η ≤ 1 - δ := by linarith
  have h1δ_pos : 0 < 1 - δ := hη.trans_le hη_le_1δ
  have hδ1 : δ < 1 := sub_pos.mp h1δ_pos
  have hx₀_gt1 : 1 < x₀ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx₀
  have hlog_x0_ge1 : 1 ≤ Real.log x₀ := by
    have h := Real.log_le_log (Real.exp_pos 1) hx₀
    rwa [Real.log_exp] at h
  have hlog_x0_nn : 0 ≤ Real.log x₀ := zero_le_one.trans hlog_x0_ge1
  obtain ⟨hlt, hle⟩ := detMultiDecayHittingSteps_bounds hδ0 hδ1 hx₀_gt1
  have hq_eq : -Real.log x₀ / Real.log (1 - δ) = Real.log x₀ / (-Real.log (1 - δ)) := by
    rw [div_neg, neg_div]
  have hneg_log_ge_δ : δ ≤ -Real.log (1 - δ) := by
    have hexp : 1 - δ ≤ Real.exp (-δ) := by
      have h := Real.add_one_le_exp (-δ)
      linarith
    have hlog := Real.log_le_log h1δ_pos hexp
    rw [Real.log_exp] at hlog
    linarith
  have hneg_log_le : -Real.log (1 - δ) ≤ δ / η := by
    have hinv_eq : (1 - δ)⁻¹ = δ / (1 - δ) + 1 := by
      have hne : 1 - δ ≠ 0 := h1δ_pos.ne'
      field_simp
      ring
    have hexp : (1 - δ)⁻¹ ≤ Real.exp (δ / (1 - δ)) := by
      rw [hinv_eq]
      exact Real.add_one_le_exp _
    have hlog := Real.log_le_log (inv_pos.mpr h1δ_pos) hexp
    rw [Real.log_inv, Real.log_exp] at hlog
    exact hlog.trans (div_le_div_of_nonneg_left hδ0.le hη hη_le_1δ)
  have hneg_log_pos : 0 < -Real.log (1 - δ) := hδ0.trans_le hneg_log_ge_δ
  refine ⟨?_, ?_⟩
  · have hdiv_ge : Real.log x₀ / (δ / η) ≤ Real.log x₀ / (-Real.log (1 - δ)) :=
      div_le_div_of_nonneg_left hlog_x0_nn hneg_log_pos hneg_log_le
    have hrewrite : Real.log x₀ / (δ / η) = (η / δ) * Real.log x₀ := by
      have hδ_ne : δ ≠ 0 := hδ0.ne'
      have hη_ne : η ≠ 0 := hη.ne'
      field_simp
    linarith [hq_eq, hlt, hdiv_ge, hrewrite]
  · have hdiv_le : Real.log x₀ / (-Real.log (1 - δ)) ≤ Real.log x₀ / δ :=
      div_le_div_of_nonneg_left hlog_x0_nn hδ0 hneg_log_ge_δ
    have hone_le : 1 ≤ Real.log x₀ / δ := by
      rw [one_le_div hδ0]
      linarith
    have htwo : Real.log x₀ / δ + Real.log x₀ / δ = (2 / δ) * Real.log x₀ := by ring
    linarith [hq_eq, hle, hdiv_le, hone_le, htwo]

/-! ### Non-degenerate intended-domain stochastic witnesses on `bernoulliSeqMeasure (1 / 2)` -/

/-- Measurability helper for a Markov chain `X` on `ℕ → Bool` whose initial value `X 0 ω` uses
`ω 0` and whose transition `X (t + 1) ω = step (X t ω, ω (t + 1))` uses `ω (t + 1)`. -/
private lemma measurable_blockSigma_Iic_of_randomInit_step {X : ℕ → (ℕ → Bool) → ℝ}
    {init : Bool → ℝ} (hinit : Measurable init) {step : ℝ × Bool → ℝ} (hstep : Measurable step)
    (h0 : ∀ ω, X 0 ω = init (ω 0)) (hsucc : ∀ t ω, X (t + 1) ω = step (X t ω, ω (t + 1)))
    (t : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iic t)] (X t) := by
  induction t with
  | zero =>
    have hω0 :
        Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iic 0)]
          (fun ω : ℕ → Bool ↦ ω 0) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ω : ℕ → Bool) ↦ ω i) (Set.mem_Iic.mpr le_rfl)
    have hX0 : X 0 = fun ω ↦ init (ω 0) := funext h0
    rw [hX0]
    exact hinit.comp hω0
  | succ t ih =>
    have hXt :
        Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iic (t + 1))]
          (X t) :=
      ih.mono (TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ t))) le_rfl
    have hωt1 :
        Measurable[TauCeti.Probability.blockSigma (fun i (ω : ℕ → Bool) ↦ ω i) (Set.Iic (t + 1))]
          (fun ω : ℕ → Bool ↦ ω (t + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ω : ℕ → Bool) ↦ ω i) (Set.mem_Iic.mpr le_rfl)
    have hXsucc : X (t + 1) = fun ω ↦ step (X t ω, ω (t + 1)) := funext (hsucc t)
    rw [hXsucc]
    exact hstep.comp (hXt.prodMk hωt1)

/-- Conditional expectation formula for `g(X_t, ω_{t+1})` given `Filtration.natural X hX t` under
`bernoulliSeqMeasure (1 / 2) hp`. -/
private lemma condExp_comp_randomInit_step_half {X : ℕ → (ℕ → Bool) → ℝ}
    {init : Bool → ℝ} (hinit : Measurable init) {step g : ℝ × Bool → ℝ}
    (hstep : Measurable step) (hg : Measurable g)
    (h0 : ∀ ω, X 0 ω = init (ω 0)) (hsucc : ∀ t ω, X (t + 1) ω = step (X t ω, ω (t + 1)))
    (hX : ∀ t, StronglyMeasurable (X t)) (hp : (1 / 2 : ℝ≥0) ≤ 1) (t : ℕ)
    (hint : Integrable (fun ω ↦ g (X t ω, ω (t + 1))) (bernoulliSeqMeasure (1 / 2) hp)) :
    (bernoulliSeqMeasure (1 / 2) hp)[fun ω ↦ g (X t ω, ω (t + 1)) | Filtration.natural X hX t]
      =ᵐ[bernoulliSeqMeasure (1 / 2) hp]
        fun ω ↦ (1 / 2 : ℝ) * g (X t ω, true) + (1 / 2 : ℝ) * g (X t ω, false) := by
  let ℱ := Filtration.natural X hX
  let Z : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
  have hZ_indep : iIndepFun Z (bernoulliSeqMeasure (1 / 2) hp) := by
    rw [bernoulliSeqMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have hblocks :
      Indep (TauCeti.Probability.blockSigma Z {t + 1})
        (TauCeti.Probability.blockSigma Z (Set.Iic t)) (bernoulliSeqMeasure (1 / 2) hp) :=
    TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep (fun i ↦ measurable_pi_apply i)
      (Set.disjoint_singleton_left.mpr fun hmem ↦ Nat.not_succ_le_self t hmem)
  have hleft :
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance ≤
        TauCeti.Probability.blockSigma Z {t + 1} :=
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Z) (Set.mem_singleton (t + 1))).comap_le
  have hright : ℱ t ≤ TauCeti.Probability.blockSigma Z (Set.Iic t) := by
    refine iSup₂_le fun j hjt ↦ ?_
    exact ((measurable_blockSigma_Iic_of_randomInit_step hinit hstep h0 hsucc j).mono
      (TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr hjt)) le_rfl).comap_le
  have hindep : Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance)
      (ℱ t) (bernoulliSeqMeasure (1 / 2) hp) := indep_of_indep_of_le hblocks hleft hright
  have hXt : Measurable[ℱ t] (X t) := (Filtration.stronglyAdapted_natural hX t).measurable
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t) hXt (measurable_pi_apply (t + 1)) hindep hg.stronglyMeasurable hint
  filter_upwards [hce] with ω hω
  rw [hω, bernoulliSeqMeasure_map_eval, ProbabilityTheory.integral_bernoulliMeasure]
  push_cast
  norm_num

/-- Measurability helper for thresholded Boolean transitions on `ℝ × Bool`. -/
private lemma measurable_piecewise_Iic_bool (c a : ℝ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z : ℝ × Bool ↦ if z.1 ≤ c then a else if z.2 then f z.1 else g z.1 := by
  have hf' : Measurable fun x : ℝ ↦ if x ≤ c then a else f x := by
    have heq : (fun x : ℝ ↦ if x ≤ c then a else f x) = Set.piecewise (Set.Iic c) (fun _ ↦ a) f :=
      funext fun x ↦ by simp [Set.piecewise]
    rw [heq]
    exact Measurable.piecewise measurableSet_Iic measurable_const hf
  have hg' : Measurable fun x : ℝ ↦ if x ≤ c then a else g x := by
    have heq : (fun x : ℝ ↦ if x ≤ c then a else g x) = Set.piecewise (Set.Iic c) (fun _ ↦ a) g :=
      funext fun x ↦ by simp [Set.piecewise]
    rw [heq]
    exact Measurable.piecewise measurableSet_Iic measurable_const hg
  have heq : (fun z : ℝ × Bool ↦ if z.1 ≤ c then a else if z.2 then f z.1 else g z.1) =
      Set.piecewise {z : ℝ × Bool | z.2 = true}
        (fun z ↦ if z.1 ≤ c then a else f z.1) (fun z ↦ if z.1 ≤ c then a else g z.1) := by
    ext ⟨x, b⟩
    cases b <;> simp [Set.piecewise]
  rw [heq]
  exact Measurable.piecewise (measurable_snd (measurableSet_singleton true))
    (hf'.comp measurable_fst) (hg'.comp measurable_fst)

/-- Probability of `{ω | ω 0 = b}` under `bernoulliSeqMeasure (1 / 2) hp`. -/
private lemma bernoulliSeqMeasure_half_coord_zero_eq (hp : (1 / 2 : ℝ≥0) ≤ 1) (b : Bool) :
    bernoulliSeqMeasure (1 / 2) hp {ω : ℕ → Bool | ω 0 = b} = 1 / 2 := by
  have hpre : {ω : ℕ → Bool | ω 0 = b} = (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {b} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
    bernoulliSeqMeasure_map_eval]
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
    simp only [unitInterval.symm, ENNReal.coe_nnreal_eq]
    norm_num
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
    simp [ENNReal.coe_nnreal_eq]

private lemma bernoulliSeqMeasure_half_ite_zero_eq (hp : (1 / 2 : ℝ≥0) ≤ 1) {a b : ℝ}
    (hab : a ≠ b) :
    bernoulliSeqMeasure (1 / 2) hp {ω : ℕ → Bool | (if ω 0 then a else b) = a} = 1 / 2 ∧
      bernoulliSeqMeasure (1 / 2) hp {ω : ℕ → Bool | (if ω 0 then a else b) = b} = 1 / 2 := by
  have h1 : {ω : ℕ → Bool | (if ω 0 then a else b) = a} = {ω | ω 0 = true} := by
    ext ω; cases h : ω 0 <;> simp [h, hab.symm]
  have h2 : {ω : ℕ → Bool | (if ω 0 then a else b) = b} = {ω | ω 0 = false} := by
    ext ω; cases h : ω 0 <;> simp [h, hab]
  rw [h1, h2]
  exact ⟨bernoulliSeqMeasure_half_coord_zero_eq hp true,
    bernoulliSeqMeasure_half_coord_zero_eq hp false⟩

/-- Non-triviality `⊥ < comap (fun ω ↦ if ω 0 then a else b) < ⊤` whenever `a ≠ b`. -/
private lemma bot_lt_and_lt_top_comap_coord_zero_ite {a b : ℝ} (hab : a ≠ b) :
    ⊥ < MeasurableSpace.comap (fun ω : ℕ → Bool ↦ if ω 0 then a else b) inferInstance ∧
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ if ω 0 then a else b) inferInstance < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_⟩
  · intro hbot
    have hm : MeasurableSet[MeasurableSpace.comap
        (fun ω : ℕ → Bool ↦ if ω 0 then a else b) inferInstance]
        ((fun ω : ℕ → Bool ↦ if ω 0 then a else b) ⁻¹' {a}) :=
      ⟨{a}, measurableSet_singleton a, rfl⟩
    rw [← hbot, MeasurableSpace.measurableSet_bot_iff] at hm
    rcases hm with hemp | huniv
    · have hmem : (fun _ : ℕ ↦ true) ∈ (fun ω : ℕ → Bool ↦ if ω 0 then a else b) ⁻¹' {a} := by
        simp
      rw [hemp] at hmem; exact hmem
    · have hmem : (fun _ : ℕ ↦ false) ∈ (fun ω : ℕ → Bool ↦ if ω 0 then a else b) ⁻¹' {a} := by
        rw [huniv]; trivial
      simp [hab.symm] at hmem
  · intro htop
    let S : Set (ℕ → Bool) := {ω | ω 1 = true}
    have hS : MeasurableSet[MeasurableSpace.comap
        (fun ω : ℕ → Bool ↦ if ω 0 then a else b) inferInstance] S := by rw [htop]; trivial
    rcases hS with ⟨B, _, hB⟩
    let ω₁ : ℕ → Bool := fun _ ↦ true
    let ω₂ : ℕ → Bool := fun i ↦ i = 0
    have hf12 : (if ω₁ 0 then a else b) = (if ω₂ 0 then a else b) := by simp [ω₁, ω₂]
    have hmem1 : ω₁ ∈ S := by simp [S, ω₁]
    have hmemB : (if ω₂ 0 then a else b) ∈ B := by
      rw [← hf12]
      have : ω₁ ∈ (fun ω : ℕ → Bool ↦ if ω 0 then a else b) ⁻¹' B := by rwa [hB]
      exact this
    have hmem2 : ω₂ ∈ S := by rw [← hB]; exact hmemB
    simp [S, ω₂] at hmem2

/-- Stochastic Markov process on `ℕ → Bool` with non-constant random initial state `X_0 ∈ {4, 8}`:
above threshold `2`, `X_{t+1}` moves to `X_t / 4` or `3 X_t / 4` with equal probability `1 / 2`,
and from `[0, 2]` it transitions directly to `0`. -/
def randomInitHalvingProcess : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun ω ↦ if ω 0 then 4 else 8
  | t + 1 => fun ω ↦
      if randomInitHalvingProcess t ω ≤ 2 then 0
      else if ω (t + 1) then randomInitHalvingProcess t ω / 4
      else 3 * randomInitHalvingProcess t ω / 4

/-- Unfolding identity for `randomInitHalvingProcess`. -/
theorem randomInitHalvingProcess_def :
    randomInitHalvingProcess =
      Nat.rec (fun ω ↦ if ω 0 then 4 else 8)
        (fun _ Xt ω ↦
          if Xt ω ≤ 2 then 0 else if ω ‹ℕ›.succ then Xt ω / 4 else 3 * Xt ω / 4) := by
  ext t ω; induction t with
  | zero => rfl
  | succ t ih => simp [randomInitHalvingProcess, ih]

/-- Initial value of `randomInitHalvingProcess`. -/
@[simp, grind =]
theorem randomInitHalvingProcess_zero (ω : ℕ → Bool) :
    randomInitHalvingProcess 0 ω = if ω 0 then 4 else 8 := by rfl

/-- One-step recursion of `randomInitHalvingProcess`. -/
@[simp, grind =]
theorem randomInitHalvingProcess_succ (t : ℕ) (ω : ℕ → Bool) :
    randomInitHalvingProcess (t + 1) ω =
      if randomInitHalvingProcess t ω ≤ 2 then 0
      else if ω (t + 1) then randomInitHalvingProcess t ω / 4
      else 3 * randomInitHalvingProcess t ω / 4 := by rfl

private lemma measurable_randomInitHalvingStep :
    Measurable fun z : ℝ × Bool ↦
      if z.1 ≤ 2 then (0 : ℝ) else if z.2 then z.1 / 4 else 3 * z.1 / 4 :=
  measurable_piecewise_Iic_bool 2 0 (measurable_id.div_const 4)
    ((measurable_id.const_mul 3).div_const 4)

/-- Strong measurability of `randomInitHalvingProcess` at each time step. -/
theorem stronglyMeasurable_randomInitHalvingProcess (t : ℕ) :
    StronglyMeasurable (randomInitHalvingProcess t) := by
  have hinit : Measurable fun b : Bool ↦ if b then (4 : ℝ) else 8 := measurable_of_countable _
  exact ((measurable_blockSigma_Iic_of_randomInit_step hinit measurable_randomInitHalvingStep
    randomInitHalvingProcess_zero randomInitHalvingProcess_succ t).mono
    (TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i) le_rfl).stronglyMeasurable

private lemma randomInitHalvingProcess_bounds_and_gap (t : ℕ) (ω : ℕ → Bool) :
    0 ≤ randomInitHalvingProcess t ω ∧ randomInitHalvingProcess t ω ≤ 8 ∧
      (randomInitHalvingProcess t ω = 0 ∨ 1 / 2 < randomInitHalvingProcess t ω) := by
  induction t with
  | zero =>
    simp only [randomInitHalvingProcess_zero]
    split_ifs <;> refine ⟨by norm_num, by norm_num, Or.inr (by norm_num)⟩
  | succ t ih =>
    obtain ⟨_, h8, _⟩ := ih
    rw [randomInitHalvingProcess_succ]
    split_ifs with hle
    · exact ⟨le_rfl, by norm_num, Or.inl rfl⟩
    · have hgt2 : 2 < randomInitHalvingProcess t ω := not_le.mp hle
      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
    · have hgt2 : 2 < randomInitHalvingProcess t ω := not_le.mp hle
      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩

/-- Integrability of `randomInitHalvingProcess` at each time step under any finite measure. -/
theorem integrable_randomInitHalvingProcess {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ] (t : ℕ) :
    Integrable (randomInitHalvingProcess t) μ := by
  refine Integrable.of_bound (stronglyMeasurable_randomInitHalvingProcess t).aestronglyMeasurable 8
    (ae_of_all μ fun ω ↦ ?_)
  obtain ⟨h0, h8, _⟩ := randomInitHalvingProcess_bounds_and_gap t ω
  rwa [Real.norm_of_nonneg h0]

/-- Pointwise conditional drift formula for `randomInitHalvingProcess` under
`bernoulliSeqMeasure (1 / 2) hp`: equals `X_t` if `X_t ≤ 2`, and `(1 / 2) * X_t` if `2 < X_t`. -/
theorem randomInitHalvingProcess_drift (hp : (1 / 2 : ℝ≥0) ≤ 1) (t : ℕ) :
    let P := bernoulliSeqMeasure (1 / 2) hp
    ∀ᵐ ω ∂P,
      randomInitHalvingProcess t ω -
        P[randomInitHalvingProcess (t + 1) |
          Filtration.natural randomInitHalvingProcess
            stronglyMeasurable_randomInitHalvingProcess t] ω =
        if randomInitHalvingProcess t ω ≤ 2 then randomInitHalvingProcess t ω
        else (1 / 2) * randomInitHalvingProcess t ω := by
  dsimp only
  have hinit : Measurable fun b : Bool ↦ if b then (4 : ℝ) else 8 := measurable_of_countable _
  have hce := condExp_comp_randomInit_step_half hinit measurable_randomInitHalvingStep
    measurable_randomInitHalvingStep randomInitHalvingProcess_zero randomInitHalvingProcess_succ
    stronglyMeasurable_randomInitHalvingProcess hp t
    (integrable_randomInitHalvingProcess (t + 1))
  filter_upwards [hce] with ω hω
  change randomInitHalvingProcess t ω -
      (bernoulliSeqMeasure (1 / 2) hp)[
        fun w ↦ if randomInitHalvingProcess t w ≤ 2 then 0
          else if w (t + 1) then randomInitHalvingProcess t w / 4
          else 3 * randomInitHalvingProcess t w / 4 |
        Filtration.natural randomInitHalvingProcess
          stronglyMeasurable_randomInitHalvingProcess t] ω = _
  rw [hω]
  by_cases hle : randomInitHalvingProcess t ω ≤ 2
  · simp only [hle, ↓reduceIte]; ring
  · simp only [hle, ↓reduceIte, Bool.false_eq_true]; ring

/-- Joint non-vacuity and non-degeneracy witness on `(ℕ → Bool, bernoulliSeqMeasure (1 / 2) _)`:
`randomInitHalvingProcess` has a non-constant initial state (`P(X_0 = 4) = P(X_0 = 8) = 1 / 2` and
`⊥ < σ(X_0) < ⊤`) and simultaneously satisfies all hypotheses and conclusions of
`addDrift_unbounded`, `addDrift_boundedSteps`, `addDrift_bounded`,
`addDrift_lowerBound_expectedBoundedSteps`, `varDrift_unbounded`, and `multiDrift_unbounded`. -/
theorem exists_nonconstant_stochastic_drift_witness :
    let hp : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    let P : Measure (ℕ → Bool) := bernoulliSeqMeasure (1 / 2) hp
    let X : ℕ → (ℕ → Bool) → ℝ := randomInitHalvingProcess
    let hX : ∀ t, StronglyMeasurable (X t) := stronglyMeasurable_randomInitHalvingProcess
    P {ω | X 0 ω = 4} = 1 / 2 ∧
      P {ω | X 0 ω = 8} = 1 / 2 ∧
      ⊥ < MeasurableSpace.comap (X 0) inferInstance ∧
      MeasurableSpace.comap (X 0) inferInstance < ⊤ ∧
      (∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ 8 ∧ |X (t + 1) ω - X t ω| ≤ 8) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂P,
        (t : ℕ∞) < hittingAfter X (Set.Iic 0) 0 ω →
          1 / 2 ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω ∧
            X t ω - P[X (t + 1) | Filtration.natural X hX t] ω ≤ 4 ∧
            P[fun ω' ↦ |X (t + 1) ω' - X t ω'| | Filtration.natural X hX t] ω ≤ 8) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂P,
        (t : ℕ∞) < hittingAfter X (Set.Iio 2) 0 ω →
          (1 / 2) * X t ω ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) ∧
      (∀ᵐ ω ∂P,
        ((X 0 ω / 4 : ℝ) : EReal) ≤
          (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic 0) 0 ω') |
              MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ∧
        (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic 0) 0 ω') |
            MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
          ((X 0 ω / (1 / 2) : ℝ) : EReal) ∧
        (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iio 2) 0 ω') |
            MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
          (((1 + Real.log (X 0 ω / 2)) / (1 / 2) : ℝ) : EReal)) := by
  dsimp only
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let P : Measure (ℕ → Bool) := bernoulliSeqMeasure (1 / 2) hp
  have hX0_eq : randomInitHalvingProcess 0 = fun ω : ℕ → Bool ↦ if ω 0 then (4 : ℝ) else 8 :=
    funext randomInitHalvingProcess_zero
  obtain ⟨hP4, hP8⟩ :
      P {ω | randomInitHalvingProcess 0 ω = 4} = 1 / 2 ∧
        P {ω | randomInitHalvingProcess 0 ω = 8} = 1 / 2 := by
    simp only [randomInitHalvingProcess_zero]
    exact bernoulliSeqMeasure_half_ite_zero_eq hp (by norm_num)
  obtain ⟨hbot, htop⟩ :
      ⊥ < MeasurableSpace.comap (randomInitHalvingProcess 0) inferInstance ∧
        MeasurableSpace.comap (randomInitHalvingProcess 0) inferInstance < ⊤ := by
    rw [hX0_eq]; exact bot_lt_and_lt_top_comap_coord_zero_ite (by norm_num)
  have hpoint : ∀ t ω, 0 ≤ randomInitHalvingProcess t ω ∧ randomInitHalvingProcess t ω ≤ 8 ∧
      |randomInitHalvingProcess (t + 1) ω - randomInitHalvingProcess t ω| ≤ 8 := fun t ω ↦ by
    obtain ⟨h0, h8, _⟩ := randomInitHalvingProcess_bounds_and_gap t ω
    obtain ⟨h0', h8', _⟩ := randomInitHalvingProcess_bounds_and_gap (t + 1) ω
    exact ⟨h0, h8, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  let hX := stronglyMeasurable_randomInitHalvingProcess
  have hstep_ce : ∀ t : ℕ, ∀ᵐ ω ∂P,
      P[fun ω' ↦ |randomInitHalvingProcess (t + 1) ω' - randomInitHalvingProcess t ω'| |
          Filtration.natural randomInitHalvingProcess hX t] ω ≤ 8 := fun t ↦ by
    let ℱ := Filtration.natural randomInitHalvingProcess hX
    have hmono :
        P[fun ω' ↦ |randomInitHalvingProcess (t + 1) ω' - randomInitHalvingProcess t ω'| |
            ℱ t] ≤ᵐ[P] P[fun _ ↦ (8 : ℝ) | ℱ t] :=
      condExp_mono ((integrable_randomInitHalvingProcess (t + 1)).sub
          (integrable_randomInitHalvingProcess t)).abs
        (integrable_const 8) (Eventually.of_forall fun ω' ↦ (hpoint t ω').2.2)
    have hconst : P[fun _ ↦ (8 : ℝ) | ℱ t] = fun _ ↦ 8 := condExp_const (ℱ.le t) 8
    filter_upwards [hmono] with ω hω; rwa [hconst] at hω
  have hadd_conds : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter randomInitHalvingProcess (Set.Iic 0) 0 ω →
        1 / 2 ≤ randomInitHalvingProcess t ω -
            P[randomInitHalvingProcess (t + 1) |
              Filtration.natural randomInitHalvingProcess hX t] ω ∧
          randomInitHalvingProcess t ω -
            P[randomInitHalvingProcess (t + 1) |
              Filtration.natural randomInitHalvingProcess hX t] ω ≤ 4 ∧
          P[fun ω' ↦ |randomInitHalvingProcess (t + 1) ω' - randomInitHalvingProcess t ω'| |
              Filtration.natural randomInitHalvingProcess hX t] ω ≤ 8 := fun t ↦ by
    filter_upwards [randomInitHalvingProcess_drift hp t, hstep_ce t] with ω hdr hst hlt
    have hpos : 0 < randomInitHalvingProcess t ω := by
      by_contra hle0
      exact not_lt_of_ge (hittingAfter_le_of_mem (Nat.zero_le t)
        (Set.mem_Iic.mpr (not_lt.mp hle0))) hlt
    obtain ⟨_, h8, hgap⟩ := randomInitHalvingProcess_bounds_and_gap t ω
    have hgt_half : 1 / 2 < randomInitHalvingProcess t ω := hgap.resolve_left hpos.ne'
    rw [hdr]; split_ifs with hle2
    · exact ⟨hgt_half.le, by linarith, hst⟩
    · exact ⟨by linarith, by linarith, hst⟩
  have hmulti_cond : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter randomInitHalvingProcess (Set.Iio 2) 0 ω →
        (1 / 2) * randomInitHalvingProcess t ω ≤
          randomInitHalvingProcess t ω -
            P[randomInitHalvingProcess (t + 1) |
              Filtration.natural randomInitHalvingProcess hX t] ω := fun t ↦ by
    filter_upwards [randomInitHalvingProcess_drift hp t] with ω hdr hlt
    have hge2 : 2 ≤ randomInitHalvingProcess t ω := by
      by_contra hlt2
      exact not_lt_of_ge (hittingAfter_le_of_mem (Nat.zero_le t)
        (Set.mem_Iio.mpr (not_le.mp hlt2))) hlt
    rw [hdr]; split_ifs with hle2
    · linarith
    · exact le_rfl
  have hX_int : ∀ t, Integrable (randomInitHalvingProcess t) P :=
    integrable_randomInitHalvingProcess
  have hnn_Iic : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter randomInitHalvingProcess (Set.Iic 0) 0 ω →
        0 ≤ randomInitHalvingProcess t ω :=
    fun t ↦ ae_of_all P fun ω _ ↦ (hpoint t ω).1
  have hup_add := addDrift_bounded hX hX_int hnn_Iic (δ := 1 / 2) (by norm_num)
    (fun t ↦ by filter_upwards [hadd_conds t] with ω hω ht using (hω ht).1)
    (c := 8) (by norm_num) (fun t ↦ ae_of_all P fun ω _ ↦ (hpoint t ω).2.1)
  have hlo_add := addDrift_lowerBound_expectedBoundedSteps hX hX_int (δ := 4) (by norm_num)
    (fun t ↦ by filter_upwards [hadd_conds t] with ω hω ht using (hω ht).2.1)
    (c := 8) (by norm_num)
    (fun t ↦ by filter_upwards [hadd_conds t] with ω hω ht using (hω ht).2.2)
  have hX0_ge2 : ∀ᵐ ω ∂P, (2 : ℝ) ≤ randomInitHalvingProcess 0 ω := ae_of_all P fun ω ↦ by
    simp only [randomInitHalvingProcess_zero]; split_ifs <;> norm_num
  have hnn_Iio : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) ≤ hittingAfter randomInitHalvingProcess (Set.Iio 2) 0 ω →
        0 ≤ randomInitHalvingProcess t ω :=
    fun t ↦ ae_of_all P fun ω _ ↦ (hpoint t ω).1
  have hup_multi := multiDrift_unbounded hX hX_int (xMin := 2) (by norm_num)
    hX0_ge2 hnn_Iio (δ := 1 / 2) (by norm_num) hmulti_cond
  refine ⟨hP4, hP8, hbot, htop, hpoint, hadd_conds, hmulti_cond, ?_⟩
  filter_upwards [hlo_add, hup_add, hup_multi] with ω hlo hup hm
  exact ⟨hlo, hup, hm⟩

/-- Stochastic Markov process on `ℕ → Bool` with non-constant random initial state `X_0 ∈ {2, 4}`
that stays in `{1, 2, 4}` (`≥ 1` everywhere) and halves with probability `1 / 2` at each step while
`X_t > 1`, witnessing `multiDrift_unbounded_hitting` and `varDrift_unbounded_hitting`. -/
def randomInitHittingTargetProcess : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun ω ↦ if ω 0 then 2 else 4
  | t + 1 => fun ω ↦
      if randomInitHittingTargetProcess t ω ≤ 1 then 1
      else if ω (t + 1) then randomInitHittingTargetProcess t ω / 2
      else randomInitHittingTargetProcess t ω

/-- Unfolding identity for `randomInitHittingTargetProcess`. -/
theorem randomInitHittingTargetProcess_def :
    randomInitHittingTargetProcess =
      Nat.rec (fun ω ↦ if ω 0 then 2 else 4)
        (fun _ Xt ω ↦
          if Xt ω ≤ 1 then 1 else if ω ‹ℕ›.succ then Xt ω / 2 else Xt ω) := by
  ext t ω; induction t with
  | zero => rfl
  | succ t ih => simp [randomInitHittingTargetProcess, ih]

/-- Initial value of `randomInitHittingTargetProcess`. -/
@[simp, grind =]
theorem randomInitHittingTargetProcess_zero (ω : ℕ → Bool) :
    randomInitHittingTargetProcess 0 ω = if ω 0 then 2 else 4 := by rfl

/-- One-step recursion of `randomInitHittingTargetProcess`. -/
@[simp, grind =]
theorem randomInitHittingTargetProcess_succ (t : ℕ) (ω : ℕ → Bool) :
    randomInitHittingTargetProcess (t + 1) ω =
      if randomInitHittingTargetProcess t ω ≤ 1 then 1
      else if ω (t + 1) then randomInitHittingTargetProcess t ω / 2
      else randomInitHittingTargetProcess t ω := by rfl

private lemma measurable_randomInitHittingStep :
    Measurable fun z : ℝ × Bool ↦
      if z.1 ≤ 1 then (1 : ℝ) else if z.2 then z.1 / 2 else z.1 :=
  measurable_piecewise_Iic_bool 1 1 (measurable_id.div_const 2) measurable_id

/-- Strong measurability of `randomInitHittingTargetProcess` at each time step. -/
theorem stronglyMeasurable_randomInitHittingTargetProcess (t : ℕ) :
    StronglyMeasurable (randomInitHittingTargetProcess t) := by
  have hinit : Measurable fun b : Bool ↦ if b then (2 : ℝ) else 4 := measurable_of_countable _
  exact ((measurable_blockSigma_Iic_of_randomInit_step hinit measurable_randomInitHittingStep
    randomInitHittingTargetProcess_zero randomInitHittingTargetProcess_succ t).mono
    (TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i) le_rfl).stronglyMeasurable

private lemma randomInitHittingTargetProcess_mem_states (t : ℕ) (ω : ℕ → Bool) :
    randomInitHittingTargetProcess t ω = 1 ∨
      randomInitHittingTargetProcess t ω = 2 ∨
      randomInitHittingTargetProcess t ω = 4 := by
  induction t with
  | zero => simp only [randomInitHittingTargetProcess_zero]; split_ifs <;> simp
  | succ t ih =>
    rw [randomInitHittingTargetProcess_succ]
    rcases ih with h | h | h <;> rw [h]
    · norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num

/-- Integrability of `randomInitHittingTargetProcess` at each time step under any finite measure. -/
theorem integrable_randomInitHittingTargetProcess {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ]
    (t : ℕ) :
    Integrable (randomInitHittingTargetProcess t) μ := by
  refine Integrable.of_bound
    (stronglyMeasurable_randomInitHittingTargetProcess t).aestronglyMeasurable 4
    (ae_of_all μ fun ω ↦ ?_)
  rcases randomInitHittingTargetProcess_mem_states t ω with h | h | h <;> rw [h] <;> norm_num

/-- Non-constant stochastic witness for `multiDrift_unbounded_hitting` and
`varDrift_unbounded_hitting` (`xMin = 1`, `δ = 1 / 4`) on
`(ℕ → Bool, bernoulliSeqMeasure (1 / 2) _)`. -/
theorem exists_nonconstant_stochastic_hitting_drift_witness :
    let hp : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    let P : Measure (ℕ → Bool) := bernoulliSeqMeasure (1 / 2) hp
    let X : ℕ → (ℕ → Bool) → ℝ := randomInitHittingTargetProcess
    let hX : ∀ t, StronglyMeasurable (X t) := stronglyMeasurable_randomInitHittingTargetProcess
    P {ω | X 0 ω = 2} = 1 / 2 ∧
      P {ω | X 0 ω = 4} = 1 / 2 ∧
      ⊥ < MeasurableSpace.comap (X 0) inferInstance ∧
      MeasurableSpace.comap (X 0) inferInstance < ⊤ ∧
      (∀ t ω, 1 ≤ X t ω) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂P,
        (t : ℕ∞) < hittingAfter X (Set.Iic 1) 0 ω →
          (1 / 4) * X t ω ≤ X t ω - P[X (t + 1) | Filtration.natural X hX t] ω) ∧
      (∀ᵐ ω ∂P,
        (P⁻[fun ω' ↦ ENat.toENNReal (hittingAfter X (Set.Iic 1) 0 ω') |
            MeasurableSpace.comap (X 0) inferInstance] ω : EReal) ≤
          ((Real.log (X 0 ω / 1) / (1 / 4) : ℝ) : EReal)) := by
  dsimp only
  have hp : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let P : Measure (ℕ → Bool) := bernoulliSeqMeasure (1 / 2) hp
  obtain ⟨hP2, hP4⟩ :
      P {ω | randomInitHittingTargetProcess 0 ω = 2} = 1 / 2 ∧
        P {ω | randomInitHittingTargetProcess 0 ω = 4} = 1 / 2 := by
    simp only [randomInitHittingTargetProcess_zero]
    exact bernoulliSeqMeasure_half_ite_zero_eq hp (by norm_num)
  have hX0_eq :
      randomInitHittingTargetProcess 0 = fun ω : ℕ → Bool ↦ if ω 0 then (2 : ℝ) else 4 :=
    funext randomInitHittingTargetProcess_zero
  obtain ⟨hbot, htop⟩ :
      ⊥ < MeasurableSpace.comap (randomInitHittingTargetProcess 0) inferInstance ∧
        MeasurableSpace.comap (randomInitHittingTargetProcess 0) inferInstance < ⊤ := by
    rw [hX0_eq]; exact bot_lt_and_lt_top_comap_coord_zero_ite (by norm_num)
  have hge1 : ∀ t ω, 1 ≤ randomInitHittingTargetProcess t ω := fun t ω ↦ by
    rcases randomInitHittingTargetProcess_mem_states t ω with h | h | h <;> rw [h] <;> norm_num
  have hinit : Measurable fun b : Bool ↦ if b then (2 : ℝ) else 4 := measurable_of_countable _
  let hX := stronglyMeasurable_randomInitHittingTargetProcess
  have hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P,
      (t : ℕ∞) < hittingAfter randomInitHittingTargetProcess (Set.Iic 1) 0 ω →
        (1 / 4) * randomInitHittingTargetProcess t ω ≤
          randomInitHittingTargetProcess t ω -
            P[randomInitHittingTargetProcess (t + 1) |
              Filtration.natural randomInitHittingTargetProcess hX t] ω := fun t ↦ by
    have hce := condExp_comp_randomInit_step_half hinit measurable_randomInitHittingStep
      measurable_randomInitHittingStep randomInitHittingTargetProcess_zero
      randomInitHittingTargetProcess_succ hX hp t
      (integrable_randomInitHittingTargetProcess (t + 1))
    filter_upwards [hce] with ω hω hlt
    have hgt1 : 1 < randomInitHittingTargetProcess t ω := by
      by_contra hle1
      exact not_lt_of_ge (hittingAfter_le_of_mem (Nat.zero_le t)
        (Set.mem_Iic.mpr (not_lt.mp hle1))) hlt
    have hnle1 : ¬ randomInitHittingTargetProcess t ω ≤ 1 := not_le.mpr hgt1
    change (1 / 4) * randomInitHittingTargetProcess t ω ≤ randomInitHittingTargetProcess t ω -
        P[fun w ↦ if randomInitHittingTargetProcess t w ≤ 1 then 1
          else if w (t + 1) then randomInitHittingTargetProcess t w / 2
          else randomInitHittingTargetProcess t w |
          Filtration.natural randomInitHittingTargetProcess hX t] ω
    rw [hω]; simp only [hnle1, ↓reduceIte, Bool.false_eq_true]; linarith
  have hbound := multiDrift_unbounded_hitting hX integrable_randomInitHittingTargetProcess
    (xMin := 1) zero_lt_one (fun t ↦ ae_of_all P fun ω _ ↦ hge1 t ω)
    (δ := 1 / 4) (by norm_num) hdrift
  exact ⟨hP2, hP4, hbot, htop, hge1, hdrift, hbound⟩

end Papers.arxiv_1805_09415

end
