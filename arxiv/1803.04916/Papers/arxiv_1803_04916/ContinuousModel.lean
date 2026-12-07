module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Papers.arxiv_1803_04916.ConditionalProbability
public import Papers.arxiv_1803_04916.WienerSpace

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model B: Continuous-Time 1-D Kinematics on a Random Space

This module formalizes Sections 4.B–4.E of Luca Curcuraci, *"On non-commutativity in quantum
theory (II): toy models for non-commutative kinematics"* (`arXiv:1803.04916v2`), building on
`Papers.arxiv_1803_04916.WienerSpace` (Section 4.A) and
`Papers.arxiv_1803_04916.ConditionalProbability` (Appendix C). All declarations are verified
under standard Lean axioms.

## Main declarations

* Section 4.B: `continuousPosition`, `continuousPositionOn`, `continuousMeanVelocity`,
  `continuousParticleProcess`, `marginalVelocityDensity`, `IsSymmetricTransitionDensity`.
* Section 4.C: `continuousInterferenceSetFn`, `continuousInterferenceRN`,
  `uncondTransitionVelPred`, `setIntegral_condDistrib_eq_add_continuousInterferenceSetFn`,
  `contV1_of_condDistrib`, `contV1_of_condDistrib_withDensity`, `continuousInterferenceDensity`,
  `continuousInterferenceDensity_ae_eq_joint_div`.
* Section 4.C discretization: `PartitionOutcome`, `boundedRestriction`, `partitionBinIndex`,
  `discretizedBoundedRV`.
* Sections 4.D–4.E: `equalWidthBin`, `tendsto_setIntegral_partitionBin_zero`,
  `integral_continuousMeanVelocity_eq_sub_div`, `tendsto_expectation_meanVelocity_ehrenfest`,
  `tendsto_integral_continuousMeanVelocity_ehrenfest`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1803_04916

/-! ### Section 4.B: The Continuous Particle Process -/

section ContinuousParticleProcess

/-- Continuous-time particle position `X_t(ω_I, s) = W_t^{(I_t(ω_I))}(s) - W_t^{(i_O)}(s)`. -/
def continuousPosition {M : ℕ} {Ω_I Ω_S : Type*}
    (W_t : Ω_S → Fin M → ℝ) (I_t : Ω_I → Fin M) (i_O : Fin M) (ω : Ω_I × Ω_S) : ℝ :=
  W_t ω.2 (I_t ω.1) - W_t ω.2 i_O
lemma continuousPosition_def {M : ℕ} {Ω_I Ω_S : Type*} (W_t : Ω_S → Fin M → ℝ)
    (I_t : Ω_I → Fin M) (i_O : Fin M) (ω : Ω_I × Ω_S) :
    continuousPosition W_t I_t i_O ω = W_t ω.2 (I_t ω.1) - W_t ω.2 i_O := rfl
@[simp, grind =]
lemma continuousPosition_apply {M : ℕ} {Ω_I Ω_S : Type*} (W_t : Ω_S → Fin M → ℝ)
    (I_t : Ω_I → Fin M) (i_O : Fin M) (ω_I : Ω_I) (ω_S : Ω_S) :
    continuousPosition W_t I_t i_O (ω_I, ω_S) = W_t ω_S (I_t ω_I) - W_t ω_S i_O := rfl

/-- When `I_t ω.1 = i_O`, the relative particle position vanishes. -/
theorem continuousPosition_eq_zero_of_eq {M : ℕ} {Ω_I Ω_S : Type*} (W_t : Ω_S → Fin M → ℝ)
    (I_t : Ω_I → Fin M) (i_O : Fin M) (ω : Ω_I × Ω_S) (h : I_t ω.1 = i_O) :
    continuousPosition W_t I_t i_O ω = 0 := by simp [continuousPosition, h]

/-- Continuous-time particle position `X_t(ω) = W_t(ω, I_t(ω)) - W_t(ω, i_O)` on `Ω`. -/
def continuousPositionOn {M : ℕ} {Ω : Type*}
    (W_t : Ω → Fin M → ℝ) (I_t : Ω → Fin M) (i_O : Fin M) (ω : Ω) : ℝ :=
  W_t ω (I_t ω) - W_t ω i_O
lemma continuousPositionOn_def {M : ℕ} {Ω : Type*}
    (W_t : Ω → Fin M → ℝ) (I_t : Ω → Fin M) (i_O : Fin M) (ω : Ω) :
    continuousPositionOn W_t I_t i_O ω = W_t ω (I_t ω) - W_t ω i_O := rfl
@[simp, grind =]
lemma continuousPositionOn_apply {M : ℕ} {Ω : Type*}
    (W_t : Ω → Fin M → ℝ) (I_t : Ω → Fin M) (i_O : Fin M) (ω : Ω) :
    continuousPositionOn W_t I_t i_O ω = W_t ω (I_t ω) - W_t ω i_O := rfl

/-- `continuousPosition` specializes `continuousPositionOn` to product projections. -/
theorem continuousPosition_eq_continuousPositionOn {M : ℕ} {Ω_I Ω_S : Type*}
    (W_t : Ω_S → Fin M → ℝ) (I_t : Ω_I → Fin M) (i_O : Fin M) (ω : Ω_I × Ω_S) :
    continuousPosition W_t I_t i_O ω = continuousPositionOn
      (fun p : Ω_I × Ω_S ↦ W_t p.2) (fun p : Ω_I × Ω_S ↦ I_t p.1) i_O ω := rfl

/-- Measurability of `continuousPositionOn` when `W_t · i` and `I_t` are measurable. -/
theorem measurable_continuousPositionOn {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W_t : Ω → Fin M → ℝ} {I_t : Ω → Fin M} (i_O : Fin M)
    (hW : ∀ i : Fin M, Measurable (fun ω ↦ W_t ω i)) (hI : Measurable I_t) :
    Measurable (continuousPositionOn W_t I_t i_O) := by
  have h_uncurry : Measurable (fun p : Ω × Fin M ↦ W_t p.1 p.2) :=
    measurable_from_prod_countable_left hW
  exact (h_uncurry.comp (measurable_id.prodMk hI)).sub (hW i_O)

/-- Measurability of `continuousPosition` on `Ω_I × Ω_S`. -/
theorem measurable_continuousPosition {M : ℕ} {Ω_I Ω_S : Type*}
    [MeasurableSpace Ω_I] [MeasurableSpace Ω_S] {W_t : Ω_S → Fin M → ℝ} {I_t : Ω_I → Fin M}
    (i_O : Fin M) (hW : ∀ i : Fin M, Measurable (fun s ↦ W_t s i)) (hI : Measurable I_t) :
    Measurable (continuousPosition W_t I_t i_O) :=
  measurable_continuousPositionOn i_O (fun i ↦ (hW i).comp measurable_snd)
    (hI.comp measurable_fst)

/-- Mean velocity random variable `V_t(t')(ω) = (X_{t'}(ω) - X_t(ω)) / (t' - t)`. -/
noncomputable def continuousMeanVelocity {Ω : Type*}
    (t t' : ℝ) (X_t X_t' : Ω → ℝ) (ω : Ω) : ℝ := (X_t' ω - X_t ω) / (t' - t)
lemma continuousMeanVelocity_def {Ω : Type*} (t t' : ℝ) (X_t X_t' : Ω → ℝ) (ω : Ω) :
    continuousMeanVelocity t t' X_t X_t' ω = (X_t' ω - X_t ω) / (t' - t) := rfl

@[simp, grind =]
theorem continuousMeanVelocity_self {Ω : Type*} (t t' : ℝ) (X_t : Ω → ℝ) (ω : Ω) :
    continuousMeanVelocity t t' X_t X_t ω = 0 := by simp [continuousMeanVelocity]

@[simp, grind =]
theorem continuousMeanVelocity_add_one {Ω : Type*} (t : ℝ) (X_t X_t' : Ω → ℝ) (ω : Ω) :
    continuousMeanVelocity t (t + 1) X_t X_t' ω = X_t' ω - X_t ω := by
  simp [continuousMeanVelocity]

/-- When `t ≠ t'`, `X_{t'}(ω) = X_t(ω) + (t' - t) * V_t(t')(ω)`. -/
theorem continuousMeanVelocity_kinematic_step {Ω : Type*} {t t' : ℝ} (htt' : t ≠ t')
    (X_t X_t' : Ω → ℝ) (ω : Ω) :
    X_t ω + (t' - t) * continuousMeanVelocity t t' X_t X_t' ω = X_t' ω := by
  rw [continuousMeanVelocity_def, mul_div_cancel₀ _ (sub_ne_zero.mpr htt'.symm), add_sub_cancel]

/-- Measurability of `continuousMeanVelocity t t' X_t X_t'`. -/
theorem measurable_continuousMeanVelocity {Ω : Type*} [MeasurableSpace Ω] (t t' : ℝ)
    {X_t X_t' : Ω → ℝ} (hXt : Measurable X_t) (hXt' : Measurable X_t') :
    Measurable (continuousMeanVelocity t t' X_t X_t') := (hXt'.sub hXt).div_const (t' - t)

/-- Joint particle process `P_t(t')(ω) = (X_t(ω), V_t(t')(ω))`. -/
noncomputable def continuousParticleProcess {Ω : Type*} (t t' : ℝ) (X_t X_t' : Ω → ℝ)
    (ω : Ω) : ℝ × ℝ := (X_t ω, continuousMeanVelocity t t' X_t X_t' ω)
lemma continuousParticleProcess_def {Ω : Type*} (t t' : ℝ) (X_t X_t' : Ω → ℝ) (ω : Ω) :
    continuousParticleProcess t t' X_t X_t' ω = (X_t ω, continuousMeanVelocity t t' X_t X_t' ω) :=
  rfl
@[simp, grind =]
lemma continuousParticleProcess_fst {Ω : Type*} (t t' : ℝ) (X_t X_t' : Ω → ℝ) (ω : Ω) :
    (continuousParticleProcess t t' X_t X_t' ω).1 = X_t ω := rfl
@[simp, grind =]
lemma continuousParticleProcess_snd {Ω : Type*} (t t' : ℝ) (X_t X_t' : Ω → ℝ) (ω : Ω) :
    (continuousParticleProcess t t' X_t X_t' ω).2 = continuousMeanVelocity t t' X_t X_t' ω := rfl

/-- Measurability of `continuousParticleProcess t t' X_t X_t'`. -/
theorem measurable_continuousParticleProcess {Ω : Type*} [MeasurableSpace Ω] (t t' : ℝ)
    {X_t X_t' : Ω → ℝ} (hXt : Measurable X_t) (hXt' : Measurable X_t') :
    Measurable (continuousParticleProcess t t' X_t X_t') :=
  hXt.prodMk (measurable_continuousMeanVelocity t t' hXt hXt')

/-- Marginal velocity density `μ_{V_t(t')}(v) = ∫ x, α v x * μ_X x`. -/
noncomputable def marginalVelocityDensity (α : ℝ → ℝ → ℝ) (μ_X : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ x : ℝ, α v x * μ_X x
lemma marginalVelocityDensity_def (α : ℝ → ℝ → ℝ) (μ_X : ℝ → ℝ) (v : ℝ) :
    marginalVelocityDensity α μ_X v = ∫ x : ℝ, α v x * μ_X x := rfl

/-- Nonnegativity of `marginalVelocityDensity` for nonnegative kernels and densities. -/
theorem marginalVelocityDensity_nonneg {α : ℝ → ℝ → ℝ} {μ_X : ℝ → ℝ} (v : ℝ)
    (hα : ∀ x, 0 ≤ α v x) (hμ : ∀ x, 0 ≤ μ_X x) : 0 ≤ marginalVelocityDensity α μ_X v :=
  integral_nonneg (fun x ↦ mul_nonneg (hα x) (hμ x))

/-- Symmetry predicate `∀ v x, α v x = α x v` for a transition density kernel `α`. -/
def IsSymmetricTransitionDensity (α : ℝ → ℝ → ℝ) : Prop := ∀ v x : ℝ, α v x = α x v
lemma isSymmetricTransitionDensity_def (α : ℝ → ℝ → ℝ) :
    IsSymmetricTransitionDensity α = ∀ v x : ℝ, α v x = α x v := rfl
@[simp, grind =]
lemma isSymmetricTransitionDensity_iff (α : ℝ → ℝ → ℝ) :
    IsSymmetricTransitionDensity α ↔ ∀ v x : ℝ, α v x = α x v := Iff.rfl

/-- Applying `IsSymmetricTransitionDensity` exchanges the two arguments of `α`. -/
theorem IsSymmetricTransitionDensity.apply_comm {α : ℝ → ℝ → ℝ}
    (hα : IsSymmetricTransitionDensity α) (v x : ℝ) : α v x = α x v := hα v x

/-- The 1-D Wiener transition density is symmetric for every `t : ℝ`. -/
theorem isSymmetricTransitionDensity_wienerTransitionDensity (t : ℝ) :
    IsSymmetricTransitionDensity (wienerTransitionDensity t) :=
  fun v x ↦ wienerTransitionDensity_symm t v x

/-- Rewriting `marginalVelocityDensity` under `IsSymmetricTransitionDensity`. -/
theorem marginalVelocityDensity_eq_of_isSymmetric {α : ℝ → ℝ → ℝ}
    (hα : IsSymmetricTransitionDensity α) (μ_X : ℝ → ℝ) (v : ℝ) :
    marginalVelocityDensity α μ_X v = ∫ x : ℝ, α x v * μ_X x := by
  simp only [marginalVelocityDensity_def, hα.apply_comm v]

end ContinuousParticleProcess

/-! ### Section 4.C: Removal of the Space Process -/

section RemovalOfSpaceProcess

/-- Interference set function `Δ(B | X_t, Γ) = ∫ s in Γᶜ, (Q_V s B - P_V s B) ∂μ_S`. -/
noncomputable def continuousInterferenceSetFn {S : Type*} [MeasurableSpace S]
    (μ_S : Measure S) (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) (Γ : Set S) : ℝ :=
  ∫ s in Γᶜ, (Q_V s B - P_V s B) ∂μ_S
lemma continuousInterferenceSetFn_def {S : Type*} [MeasurableSpace S]
    (μ_S : Measure S) (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) (Γ : Set S) :
    continuousInterferenceSetFn μ_S Q_V P_V B Γ = ∫ s in Γᶜ, (Q_V s B - P_V s B) ∂μ_S := rfl

@[simp, grind =]
theorem continuousInterferenceSetFn_univ {S : Type*} [MeasurableSpace S] (μ_S : Measure S)
    (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) :
    continuousInterferenceSetFn μ_S Q_V P_V B Set.univ = 0 := by
  simp [continuousInterferenceSetFn]

/-- Vanishing of `continuousInterferenceSetFn` on `∅` under equal total expectations. -/
theorem continuousInterferenceSetFn_empty {S : Type*} [MeasurableSpace S] (μ_S : Measure S)
    (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) (hQ : Integrable (fun s ↦ Q_V s B) μ_S)
    (hP : Integrable (fun s ↦ P_V s B) μ_S) (h_tot : ∫ s, P_V s B ∂μ_S = ∫ s, Q_V s B ∂μ_S) :
    continuousInterferenceSetFn μ_S Q_V P_V B ∅ = 0 := by
  rw [continuousInterferenceSetFn_def, Set.compl_empty, Measure.restrict_univ,
    integral_sub hQ hP, h_tot, sub_self]

/-- Set-integral decomposition of `P_V` into `Q_V` plus `continuousInterferenceSetFn`. -/
theorem setIntegral_condVel_eq_add_continuousInterferenceSetFn {S : Type*} [MeasurableSpace S]
    (μ_S : Measure S) (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) {Γ : Set S} (hΓ : MeasurableSet Γ)
    (hQ : Integrable (fun s ↦ Q_V s B) μ_S) (hP : Integrable (fun s ↦ P_V s B) μ_S)
    (h_tot : ∫ s, P_V s B ∂μ_S = ∫ s, Q_V s B ∂μ_S) :
    ∫ s in Γ, P_V s B ∂μ_S =
      (∫ s in Γ, Q_V s B ∂μ_S) + continuousInterferenceSetFn μ_S Q_V P_V B Γ := by
  have h_compl : continuousInterferenceSetFn μ_S Q_V P_V B Γ =
      (∫ s in Γᶜ, Q_V s B ∂μ_S) - (∫ s in Γᶜ, P_V s B ∂μ_S) := by
    rw [continuousInterferenceSetFn_def, integral_sub hQ.integrableOn hP.integrableOn]
  linarith [integral_add_compl hΓ hP, integral_add_compl hΓ hQ]

/-- Pointwise Radon–Nikodym density `δ(B | X_t, s) = -(Q_V s B - P_V s B)`. -/
def continuousInterferenceRN {S : Type*} (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) (s : S) : ℝ :=
  -(Q_V s B - P_V s B)
lemma continuousInterferenceRN_def {S : Type*} (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) (s : S) :
    continuousInterferenceRN Q_V P_V B s = -(Q_V s B - P_V s B) := rfl

@[simp, grind =]
theorem continuousInterferenceRN_eq_sub {S : Type*} (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ)
    (s : S) :
    continuousInterferenceRN Q_V P_V B s = P_V s B - Q_V s B := neg_sub (Q_V s B) (P_V s B)

/-- Radon–Nikodym integral identity for `continuousInterferenceSetFn`. -/
theorem continuousInterferenceSetFn_eq_setIntegral_rn {S : Type*} [MeasurableSpace S]
    (μ_S : Measure S) (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) {Γ : Set S} (hΓ : MeasurableSet Γ)
    (hQ : Integrable (fun s ↦ Q_V s B) μ_S) (hP : Integrable (fun s ↦ P_V s B) μ_S)
    (h_tot : ∫ s, P_V s B ∂μ_S = ∫ s, Q_V s B ∂μ_S) :
    continuousInterferenceSetFn μ_S Q_V P_V B Γ =
      ∫ s in Γ, continuousInterferenceRN Q_V P_V B s ∂μ_S := by
  have h1 := setIntegral_condVel_eq_add_continuousInterferenceSetFn μ_S Q_V P_V B hΓ hQ hP h_tot
  have h2 : ∫ s in Γ, continuousInterferenceRN Q_V P_V B s ∂μ_S =
      (∫ s in Γ, P_V s B ∂μ_S) - (∫ s in Γ, Q_V s B ∂μ_S) := by
    simp_rw [continuousInterferenceRN_eq_sub]; exact integral_sub hP.integrableOn hQ.integrableOn
  linarith

/-- Finite additivity of `continuousInterferenceSetFn` on disjoint measurable subsets. -/
theorem continuousInterferenceSetFn_union {S : Type*} [MeasurableSpace S]
    (μ_S : Measure S) (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) {Γ₁ Γ₂ : Set S}
    (hΓ₁ : MeasurableSet Γ₁) (hΓ₂ : MeasurableSet Γ₂) (hd : Disjoint Γ₁ Γ₂)
    (hQ : Integrable (fun s ↦ Q_V s B) μ_S) (hP : Integrable (fun s ↦ P_V s B) μ_S)
    (h_tot : ∫ s, P_V s B ∂μ_S = ∫ s, Q_V s B ∂μ_S) :
    continuousInterferenceSetFn μ_S Q_V P_V B (Γ₁ ∪ Γ₂) =
      continuousInterferenceSetFn μ_S Q_V P_V B Γ₁ +
        continuousInterferenceSetFn μ_S Q_V P_V B Γ₂ := by
  rw [continuousInterferenceSetFn_eq_setIntegral_rn μ_S Q_V P_V B (hΓ₁.union hΓ₂) hQ hP h_tot,
    continuousInterferenceSetFn_eq_setIntegral_rn μ_S Q_V P_V B hΓ₁ hQ hP h_tot,
    continuousInterferenceSetFn_eq_setIntegral_rn μ_S Q_V P_V B hΓ₂ hQ hP h_tot]
  have h_rn : Integrable (fun s ↦ continuousInterferenceRN Q_V P_V B s) μ_S := by
    simp_rw [continuousInterferenceRN_eq_sub]; exact hP.sub hQ
  exact setIntegral_union hd hΓ₂ h_rn.integrableOn h_rn.integrableOn

/-- Pointwise decomposition `P_V s B = Q_V s B + continuousInterferenceRN Q_V P_V B s`. -/
theorem condVelProb_eq_add_continuousInterferenceRN {S : Type*}
    (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) (s : S) :
    P_V s B = Q_V s B + continuousInterferenceRN Q_V P_V B s := by simp [continuousInterferenceRN]

/-- Unconditional-transition velocity prediction `∫ v in B, ∫ x, α v x ∂(μ_X_cond s)`. -/
noncomputable def uncondTransitionVelPred {S : Type*}
    (α : ℝ → ℝ → ℝ) (μ_X_cond : S → Measure ℝ) (s : S) (B : Set ℝ) : ℝ :=
  ∫ v in B, ∫ x, α v x ∂(μ_X_cond s)
lemma uncondTransitionVelPred_def {S : Type*}
    (α : ℝ → ℝ → ℝ) (μ_X_cond : S → Measure ℝ) (s : S) (B : Set ℝ) :
    uncondTransitionVelPred α μ_X_cond s B = ∫ v in B, ∫ x, α v x ∂(μ_X_cond s) := rfl

/-- Conditional velocity decomposition in terms of `uncondTransitionVelPred`. -/
theorem condVelProb_eq_doubleIntegral_add_continuousInterferenceRN {S : Type*} [MeasurableSpace S]
    (μ_S : Measure S) (α : ℝ → ℝ → ℝ) (μ_X_cond : S → Measure ℝ) (P_V : S → Set ℝ → ℝ)
    (B : Set ℝ) (s : S) :
    P_V s B = (∫ v in B, ∫ x, α v x ∂(μ_X_cond s)) +
        continuousInterferenceRN (uncondTransitionVelPred α μ_X_cond) P_V B s ∧
      ∀ {Γ : Set S}, MeasurableSet Γ →
        Integrable (fun s' ↦ uncondTransitionVelPred α μ_X_cond s' B) μ_S →
        Integrable (fun s' ↦ P_V s' B) μ_S →
        (∫ s', P_V s' B ∂μ_S = ∫ s', uncondTransitionVelPred α μ_X_cond s' B ∂μ_S) →
        continuousInterferenceSetFn μ_S (uncondTransitionVelPred α μ_X_cond) P_V B Γ =
          ∫ s' in Γ,
            continuousInterferenceRN (uncondTransitionVelPred α μ_X_cond) P_V B s' ∂μ_S :=
  ⟨by rw [← uncondTransitionVelPred_def]
      exact condVelProb_eq_add_continuousInterferenceRN _ P_V B s,
   fun hΓ hQ hP h_tot ↦ continuousInterferenceSetFn_eq_setIntegral_rn μ_S
      (uncondTransitionVelPred α μ_X_cond) P_V B hΓ hQ hP h_tot⟩

/-- Integrability of `s ↦ (condDistrib V_t S_t P s).real B` under `P.map S_t`. -/
theorem integrable_condDistrib_measureReal {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsFiniteMeasure P] (S_t : Ω → S) (V_t : Ω → ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    Integrable (fun s ↦ (ProbabilityTheory.condDistrib V_t S_t P s).real B) (P.map S_t) := by
  have _ : IsFiniteMeasure (P.map S_t) := Measure.isFiniteMeasure_map P S_t
  refine Integrable.of_bound
    ((ProbabilityTheory.Kernel.measurable_coe _ hB).ennreal_toReal.aestronglyMeasurable) 1
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Set-integral disintegration `∫ s in Γ, (condDistrib V_t S_t P s).real B ∂(P.map S_t) =
P.real (S_t ⁻¹' Γ ∩ V_t ⁻¹' B)`. -/
theorem setIntegral_condDistrib_vel_eq_probReal {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P] {S_t : Ω → S} (hS : Measurable S_t)
    {V_t : Ω → ℝ} (hV : Measurable V_t) {B : Set ℝ} (hB : MeasurableSet B) {Γ : Set S}
    (hΓ : MeasurableSet Γ) :
    ∫ s in Γ, (ProbabilityTheory.condDistrib V_t S_t P s).real B ∂(P.map S_t) =
      P.real (S_t ⁻¹' Γ ∩ V_t ⁻¹' B) := by
  have hm := ProbabilityTheory.Kernel.measurable_coe (ProbabilityTheory.condDistrib V_t S_t P) hB
  simp_rw [measureReal_def]
  rw [integral_toReal hm.aemeasurable.restrict (ae_of_all _ fun _ ↦ measure_lt_top _ _),
    setLIntegral_map hΓ hm hS,
    ProbabilityTheory.setLIntegral_preimage_condDistrib hS hV.aemeasurable hB hΓ]

/-- Unconditional law of total probability for `(condDistrib V_t S_t P s).real B`. -/
theorem integral_condDistrib_vel_eq_probReal {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsFiniteMeasure P] {S_t : Ω → S} (hS : Measurable S_t)
    {V_t : Ω → ℝ} (hV : Measurable V_t) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ s, (ProbabilityTheory.condDistrib V_t S_t P s).real B ∂(P.map S_t) =
      P.real (V_t ⁻¹' B) := by
  simpa only [Measure.restrict_univ, Set.preimage_univ, Set.univ_inter] using
    setIntegral_condDistrib_vel_eq_probReal P hS hV hB MeasurableSet.univ

/-- Integrability and unconditional law of total probability for
`Q_V s B = ∫ x, (condDistrib V_t X_t P x).real B ∂(condDistrib X_t S_t P s)`. -/
theorem integrable_and_integral_condDistrib_comp_eq_probReal {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P] {S_t : Ω → S} (hS : Measurable S_t)
    {X_t V_t : Ω → ℝ} (hX : Measurable X_t) (hV : Measurable V_t) {B : Set ℝ}
    (hB : MeasurableSet B) :
    let Q_V := fun s B' ↦ ∫ x, (ProbabilityTheory.condDistrib V_t X_t P x).real B'
      ∂(ProbabilityTheory.condDistrib X_t S_t P s)
    Integrable (fun s ↦ Q_V s B) (P.map S_t) ∧
      ∫ s, Q_V s B ∂(P.map S_t) = P.real (V_t ⁻¹' B) := by
  intro Q_V
  let κVX := ProbabilityTheory.condDistrib V_t X_t P
  let κXS := ProbabilityTheory.condDistrib X_t S_t P
  have hm := ProbabilityTheory.Kernel.measurable_coe (κVX ∘ₖ κXS) hB
  have hQ_eq : ∀ s : S, Q_V s B = ((κVX ∘ₖ κXS) s B).toReal := fun s ↦ by
    simp only [Q_V, κVX, κXS, measureReal_def]
    rw [integral_toReal (ProbabilityTheory.Kernel.measurable_coe _ hB).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _), ← ProbabilityTheory.Kernel.comp_apply' _ _ _ hB]
  have _ : IsFiniteMeasure (P.map S_t) := Measure.isFiniteMeasure_map P S_t
  simp_rw [hQ_eq]
  refine ⟨Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)), ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _),
    show ∫⁻ s, (κVX ∘ₖ κXS) s B ∂(P.map S_t) = P (V_t ⁻¹' B) from ?_, measureReal_def]
  rw [lintegral_congr (fun s ↦ ProbabilityTheory.Kernel.comp_apply' κVX κXS s hB),
    ← Measure.lintegral_bind (ProbabilityTheory.Kernel.aemeasurable _)
      (ProbabilityTheory.Kernel.measurable_coe _ hB).aemeasurable,
    ProbabilityTheory.condDistrib_comp_map hS.aemeasurable hX.aemeasurable,
    ← Measure.bind_apply hB (ProbabilityTheory.Kernel.aemeasurable _),
    ProbabilityTheory.condDistrib_comp_map hX.aemeasurable hV.aemeasurable,
    Measure.map_apply hV hB]

/-- Unconditional set-integral and Radon–Nikodym identity (Equations (27)–(28)) on `(Ω, P)` with
no assumed total-probability hypothesis. -/
theorem setIntegral_condDistrib_eq_add_continuousInterferenceSetFn {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P]
    {S_t : Ω → S} (hS : Measurable S_t) {X_t V_t : Ω → ℝ} (hX : Measurable X_t)
    (hV : Measurable V_t) {B : Set ℝ} (hB : MeasurableSet B) {Γ : Set S} (hΓ : MeasurableSet Γ) :
    let P_V := fun s B' ↦ (ProbabilityTheory.condDistrib V_t S_t P s).real B'
    let Q_V := fun s B' ↦ ∫ x, (ProbabilityTheory.condDistrib V_t X_t P x).real B'
      ∂(ProbabilityTheory.condDistrib X_t S_t P s)
    ∫ s in Γ, P_V s B ∂(P.map S_t) =
      (∫ s in Γ, Q_V s B ∂(P.map S_t)) + continuousInterferenceSetFn (P.map S_t) Q_V P_V B Γ ∧
      P.real (S_t ⁻¹' Γ ∩ V_t ⁻¹' B) = (∫ s in Γ, Q_V s B ∂(P.map S_t)) +
        continuousInterferenceSetFn (P.map S_t) Q_V P_V B Γ ∧
      continuousInterferenceSetFn (P.map S_t) Q_V P_V B Γ =
        ∫ s in Γ, continuousInterferenceRN Q_V P_V B s ∂(P.map S_t) := by
  intro P_V Q_V
  have hP_int := integrable_condDistrib_measureReal P S_t V_t hB
  obtain ⟨hQ_int, hQ_tot⟩ := integrable_and_integral_condDistrib_comp_eq_probReal P hS hX hV hB
  have h_tot := (integral_condDistrib_vel_eq_probReal P hS hV hB).trans hQ_tot.symm
  have h_split := setIntegral_condVel_eq_add_continuousInterferenceSetFn (P.map S_t)
    Q_V P_V B hΓ hQ_int hP_int h_tot
  exact ⟨h_split, (setIntegral_condDistrib_vel_eq_probReal P hS hV hB hΓ).symm.trans h_split,
    continuousInterferenceSetFn_eq_setIntegral_rn (P.map S_t) Q_V P_V B hΓ hQ_int hP_int h_tot⟩

/-- Unconditional Theorem 3 on `(Ω, P)` with measurable `S_t`, `X_t`, `V_t`. -/
theorem contV1_of_condDistrib {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsFiniteMeasure P] {S_t : Ω → S} (hS : Measurable S_t)
    {X_t V_t : Ω → ℝ} (hX : Measurable X_t) (hV : Measurable V_t)
    {B : Set ℝ} (hB : MeasurableSet B) :
    let P_V := fun s B' ↦ (ProbabilityTheory.condDistrib V_t S_t P s).real B'
    let Q_V := fun s B' ↦ ∫ x, (ProbabilityTheory.condDistrib V_t X_t P x).real B'
      ∂(ProbabilityTheory.condDistrib X_t S_t P s)
    (∫ s, P_V s B ∂(P.map S_t) = P.real (V_t ⁻¹' B) ∧
        ∫ s, Q_V s B ∂(P.map S_t) = P.real (V_t ⁻¹' B)) ∧
      (∀ s, P_V s B = Q_V s B + continuousInterferenceRN Q_V P_V B s) ∧
      ∀ {Γ : Set S}, MeasurableSet Γ →
        continuousInterferenceSetFn (P.map S_t) Q_V P_V B Γ =
          ∫ s in Γ, continuousInterferenceRN Q_V P_V B s ∂(P.map S_t) := by
  intro P_V Q_V
  exact ⟨⟨integral_condDistrib_vel_eq_probReal P hS hV hB,
      (integrable_and_integral_condDistrib_comp_eq_probReal P hS hX hV hB).2⟩,
    fun s ↦ condVelProb_eq_add_continuousInterferenceRN Q_V P_V B s,
    fun hΓ ↦ (setIntegral_condDistrib_eq_add_continuousInterferenceSetFn P hS hX hV hB hΓ).2.2⟩

/-- **Section 4.C signed measure (`b2.tex`, line 1011)**: the set function
$\Gamma \mapsto \Delta(B \mid X_t, \Gamma)$ realized as a canonical `MeasureTheory.SignedMeasure`
on the space-process configuration space $S$, constructed as
$\mu_{\mathbb{S}^B_t}.\mathrm{withDensityᵥ}(\delta(B \mid X_t, \cdot))$. -/
noncomputable def continuousInterferenceSignedMeasure {S : Type*} [MeasurableSpace S]
    (μ_S : Measure S) (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ) : SignedMeasure S :=
  μ_S.withDensityᵥ (continuousInterferenceRN Q_V P_V B)

/-- On every measurable configuration event $\Gamma \subseteq S$, the signed measure
`continuousInterferenceSignedMeasure` evaluates to the interference defect
$\Delta(B \mid X_t, \Gamma) = \int_\Gamma \delta(B \mid X_t, s)\,d\mu_{\mathbb{S}^B_t}(s)$
(`b2.tex`, lines 1011–1019). -/
theorem continuousInterferenceSignedMeasure_apply {S : Type*} [MeasurableSpace S]
    (μ_S : Measure S) (Q_V P_V : S → Set ℝ → ℝ) (B : Set ℝ)
    (hQ : Integrable (fun s ↦ Q_V s B) μ_S) (hP : Integrable (fun s ↦ P_V s B) μ_S)
    (h_tot : ∫ s, P_V s B ∂μ_S = ∫ s, Q_V s B ∂μ_S) {Γ : Set S} (hΓ : MeasurableSet Γ) :
    continuousInterferenceSignedMeasure μ_S Q_V P_V B Γ =
      continuousInterferenceSetFn μ_S Q_V P_V B Γ := by
  have hint : Integrable (continuousInterferenceRN Q_V P_V B) μ_S :=
    (hP.sub hQ).congr (ae_of_all _ fun s ↦ by
      rw [Pi.sub_apply, continuousInterferenceRN_def]; ring)
  rw [continuousInterferenceSignedMeasure, withDensityᵥ_apply hint hΓ]
  exact (continuousInterferenceSetFn_eq_setIntegral_rn μ_S Q_V P_V B hΓ hQ hP h_tot).symm

/-- Unconditional `SignedMeasure` realization of $\Gamma \mapsto \Delta(B \mid X_t, \Gamma)$ on
`(Ω, P)` via `ProbabilityTheory.condDistrib`, matching Section 4.C (`b2.tex`, lines 1011–1021). -/
theorem continuousInterferenceSignedMeasure_of_condDistrib {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P] {S_t : Ω → S} (hS : Measurable S_t)
    {X_t V_t : Ω → ℝ} (hX : Measurable X_t) (hV : Measurable V_t) {B : Set ℝ}
    (hB : MeasurableSet B) {Γ : Set S} (hΓ : MeasurableSet Γ) :
    let P_V := fun s B' ↦ (ProbabilityTheory.condDistrib V_t S_t P s).real B'
    let Q_V := fun s B' ↦ ∫ x, (ProbabilityTheory.condDistrib V_t X_t P x).real B'
      ∂(ProbabilityTheory.condDistrib X_t S_t P s)
    continuousInterferenceSignedMeasure (P.map S_t) Q_V P_V B Γ =
      continuousInterferenceSetFn (P.map S_t) Q_V P_V B Γ ∧
    continuousInterferenceSignedMeasure (P.map S_t) Q_V P_V B Set.univ = 0 := by
  intro P_V Q_V
  have hP := integrable_condDistrib_measureReal P S_t V_t hB
  obtain ⟨hQ, hQ_tot⟩ := integrable_and_integral_condDistrib_comp_eq_probReal P hS hX hV hB
  have h_tot := (integral_condDistrib_vel_eq_probReal P hS hV hB).trans hQ_tot.symm
  refine ⟨continuousInterferenceSignedMeasure_apply (P.map S_t) Q_V P_V B hQ hP h_tot hΓ, ?_⟩
  rw [continuousInterferenceSignedMeasure_apply (P.map S_t) Q_V P_V B hQ hP h_tot
    MeasurableSet.univ, continuousInterferenceSetFn_univ]

/-- Connecting a regular conditional probability kernel `κ_VX` with Lebesgue density
`κ_VX x = volume.withDensity (fun v ↦ ENNReal.ofReal (α v x))` to `uncondTransitionVelPred`. -/
theorem integral_condDistrib_eq_uncondTransitionVelPred {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P] (S_t : Ω → S) (X_t V_t : Ω → ℝ)
    (κ_VX : ProbabilityTheory.Kernel ℝ ℝ) (hκ_VX : IsRegularCondProbKernel P X_t V_t κ_VX)
    {α : ℝ → ℝ → ℝ} (hα_meas : Measurable (Function.uncurry α)) (hα_nonneg : ∀ v x, 0 ≤ α v x)
    (h_dens : ∀ x, κ_VX x = volume.withDensity (fun v ↦ ENNReal.ofReal (α v x)))
    {B : Set ℝ} (hB : MeasurableSet B) (s : S) :
    (∫ x, (κ_VX x).real B ∂(ProbabilityTheory.condDistrib X_t S_t P s)) =
      uncondTransitionVelPred α (fun s' ↦ ProbabilityTheory.condDistrib X_t S_t P s') s B := by
  have _ : ProbabilityTheory.IsMarkovKernel κ_VX := hκ_VX.1
  let μ_x := ProbabilityTheory.condDistrib X_t S_t P s
  have h_inner : ∀ x : ℝ, (κ_VX x).real B = ∫ v in B, α v x := fun x ↦ by
    have h_univ : ∫⁻ v, ENNReal.ofReal (α v x) ∂volume = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h_dens x, measure_univ]
    have h_int : Integrable (fun v ↦ α v x) volume :=
      ⟨(hα_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_eNorm, show (fun v ↦ ‖α v x‖ₑ) = fun v ↦ ENNReal.ofReal (α v x)
          from funext fun v ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hα_nonneg v x)],
          h_univ]; exact ENNReal.one_lt_top⟩
    rw [h_dens x, measureReal_def, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal h_int.integrableOn (ae_of_all _ (hα_nonneg · x)),
      ENNReal.toReal_ofReal (setIntegral_nonneg hB (fun v _ ↦ hα_nonneg v x))]
  simp_rw [h_inner]
  have h_swap : Integrable (fun p : ℝ × ℝ ↦ α p.2 p.1) (μ_x.prod (volume.restrict B)) := by
    refine ⟨(hα_meas.comp measurable_swap).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, show (fun p : ℝ × ℝ ↦ ‖α p.2 p.1‖ₑ) =
        fun p ↦ ENNReal.ofReal (α p.2 p.1) from funext fun p ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hα_nonneg p.2 p.1)],
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (α p.2 p.1))
        (ENNReal.measurable_ofReal.comp (hα_meas.comp measurable_swap)).aemeasurable]
    have h_le : ∫⁻ x, ∫⁻ v in B, ENNReal.ofReal (α v x) ∂volume ∂μ_x ≤
        ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ_x :=
      lintegral_mono fun x ↦ by rw [← withDensity_apply _ hB, ← h_dens x]; exact prob_le_one
    exact lt_of_le_of_lt (h_le.trans_eq (by simp [μ_x])) ENNReal.one_lt_top
  rw [integral_integral_swap h_swap, uncondTransitionVelPred_def]

/-- Unconditional density-form Theorem 3 (Equation (26)) via a regular conditional probability
kernel `κ_VX` with Lebesgue density `α` and `uncondTransitionVelPred`. -/
theorem contV1_of_condDistrib_withDensity {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsFiniteMeasure P] {S_t : Ω → S} (hS : Measurable S_t)
    {X_t V_t : Ω → ℝ} (hX : Measurable X_t) (hV : Measurable V_t)
    (κ_VX : ProbabilityTheory.Kernel ℝ ℝ) (hκ_VX : IsRegularCondProbKernel P X_t V_t κ_VX)
    {α : ℝ → ℝ → ℝ} (hα_meas : Measurable (Function.uncurry α)) (hα_nonneg : ∀ v x, 0 ≤ α v x)
    (h_dens : ∀ x, κ_VX x = volume.withDensity (fun v ↦ ENNReal.ofReal (α v x)))
    {B : Set ℝ} (hB : MeasurableSet B) :
    let P_V := fun s B' ↦ (ProbabilityTheory.condDistrib V_t S_t P s).real B'
    let μ_X_cond := fun s ↦ ProbabilityTheory.condDistrib X_t S_t P s
    (∀ s, P_V s B = (∫ v in B, ∫ x, α v x ∂(μ_X_cond s)) +
        continuousInterferenceRN (uncondTransitionVelPred α μ_X_cond) P_V B s) ∧
      ∀ {Γ : Set S}, MeasurableSet Γ →
        continuousInterferenceSetFn (P.map S_t) (uncondTransitionVelPred α μ_X_cond) P_V B Γ =
          ∫ s in Γ, continuousInterferenceRN
            (uncondTransitionVelPred α μ_X_cond) P_V B s ∂(P.map S_t) := by
  intro P_V μ_X_cond
  have _ : ProbabilityTheory.IsMarkovKernel κ_VX := hκ_VX.1
  let κXS := ProbabilityTheory.condDistrib X_t S_t P
  have hm := ProbabilityTheory.Kernel.measurable_coe (κ_VX ∘ₖ κXS) hB
  have hQ_eq : ∀ s : S, uncondTransitionVelPred α μ_X_cond s B = ((κ_VX ∘ₖ κXS) s B).toReal :=
    fun s ↦ by
      rw [← integral_condDistrib_eq_uncondTransitionVelPred P S_t X_t V_t κ_VX hκ_VX
        hα_meas hα_nonneg h_dens hB s]
      simp only [κXS, measureReal_def]
      rw [integral_toReal (ProbabilityTheory.Kernel.measurable_coe _ hB).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _),
        ← ProbabilityTheory.Kernel.comp_apply' _ _ _ hB]
  have _ : IsFiniteMeasure (P.map S_t) := Measure.isFiniteMeasure_map P S_t
  have hQ_int : Integrable (fun s ↦ uncondTransitionVelPred α μ_X_cond s B) (P.map S_t) := by
    simp_rw [hQ_eq]
    exact Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  have hQ_tot : ∫ s, uncondTransitionVelPred α μ_X_cond s B ∂(P.map S_t) = P.real (V_t ⁻¹' B) := by
    simp_rw [hQ_eq]
    rw [integral_toReal hm.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _),
      show ∫⁻ s, (κ_VX ∘ₖ κXS) s B ∂(P.map S_t) = P (V_t ⁻¹' B) from ?_, measureReal_def]
    rw [lintegral_congr (fun s ↦ ProbabilityTheory.Kernel.comp_apply' κ_VX κXS s hB),
      ← Measure.lintegral_bind (ProbabilityTheory.Kernel.aemeasurable _)
        (ProbabilityTheory.Kernel.measurable_coe _ hB).aemeasurable,
      ProbabilityTheory.condDistrib_comp_map hS.aemeasurable hX.aemeasurable,
      ← setLIntegral_univ, ← hκ_VX.2 B hB Set.univ MeasurableSet.univ,
      Set.preimage_univ, Set.inter_univ]
  refine ⟨fun s ↦ by rw [← uncondTransitionVelPred_def]; exact
      condVelProb_eq_add_continuousInterferenceRN (uncondTransitionVelPred α μ_X_cond) P_V B s,
    fun hΓ ↦ continuousInterferenceSetFn_eq_setIntegral_rn (P.map S_t)
      (uncondTransitionVelPred α μ_X_cond) P_V B hΓ hQ_int
      (integrable_condDistrib_measureReal P S_t V_t hB)
      ((integral_condDistrib_vel_eq_probReal P hS hV hB).trans hQ_tot.symm)⟩

/-- Lebesgue density `δ(v | X_t, s) = -((∫ x, α v x * μ_X_cond s x) - μ_V_cond s v)`. -/
noncomputable def continuousInterferenceDensity {S : Type*}
    (α : ℝ → ℝ → ℝ) (μ_X_cond μ_V_cond : S → ℝ → ℝ) (s : S) (v : ℝ) : ℝ :=
  -((∫ x : ℝ, α v x * μ_X_cond s x) - μ_V_cond s v)
lemma continuousInterferenceDensity_def {S : Type*} (α : ℝ → ℝ → ℝ)
    (μ_X_cond μ_V_cond : S → ℝ → ℝ) (s : S) (v : ℝ) :
    continuousInterferenceDensity α μ_X_cond μ_V_cond s v =
      -((∫ x : ℝ, α v x * μ_X_cond s x) - μ_V_cond s v) := rfl

@[simp, grind =]
theorem continuousInterferenceDensity_eq_sub {S : Type*} (α : ℝ → ℝ → ℝ)
    (μ_X_cond μ_V_cond : S → ℝ → ℝ) (s : S) (v : ℝ) :
    continuousInterferenceDensity α μ_X_cond μ_V_cond s v =
      μ_V_cond s v - ∫ x : ℝ, α v x * μ_X_cond s x :=
  neg_sub (∫ x : ℝ, α v x * μ_X_cond s x) (μ_V_cond s v)

/-- Pointwise decomposition `μ_V_cond s v = (∫ x, α v x * μ_X_cond s x) + δ(v | X_t, s)`. -/
theorem condVelDensity_eq_add_continuousInterferenceDensity {S : Type*}
    (α : ℝ → ℝ → ℝ) (μ_X_cond μ_V_cond : S → ℝ → ℝ) (s : S) (v : ℝ) :
    μ_V_cond s v = (∫ x : ℝ, α v x * μ_X_cond s x) +
      continuousInterferenceDensity α μ_X_cond μ_V_cond s v := by
  simp [continuousInterferenceDensity]

/-- Joint-density ratio formula (Equation (29)) from density identities. -/
theorem continuousInterferenceDensity_eq_joint_div {S : Type*}
    (α : ℝ → ℝ → ℝ) (μ_X_cond μ_V_cond : S → ℝ → ℝ) (μ_XS μ_VS : ℝ → S → ℝ)
    (μ_S : S → ℝ) (s : S) (v : ℝ) (hX : ∀ x : ℝ, μ_X_cond s x = μ_XS x s / μ_S s)
    (hV : μ_V_cond s v = μ_VS v s / μ_S s) :
    continuousInterferenceDensity α μ_X_cond μ_V_cond s v =
      -(μ_S s)⁻¹ * ((∫ x : ℝ, α v x * μ_XS x s) - μ_VS v s) := by
  rw [continuousInterferenceDensity_def, hV]
  have h_int : (∫ x : ℝ, α v x * μ_X_cond s x) = (∫ x : ℝ, α v x * μ_XS x s) / μ_S s := by
    simp_rw [hX, mul_div_assoc']; exact integral_div (μ_S s) (fun x ↦ α v x * μ_XS x s)
  rw [h_int]; ring

/-- Integrating `continuousInterferenceDensity` over `B` recovers `continuousInterferenceRN`. -/
theorem setIntegral_continuousInterferenceDensity_eq_rn {S : Type*}
    (α : ℝ → ℝ → ℝ) (μ_X_cond μ_V_cond : S → ℝ → ℝ) (Q_V P_V : S → Set ℝ → ℝ)
    (B : Set ℝ) (s : S) (hQ_eq : Q_V s B = ∫ v in B, ∫ x : ℝ, α v x * μ_X_cond s x)
    (hP_eq : P_V s B = ∫ v in B, μ_V_cond s v)
    (hQ_int : IntegrableOn (fun v ↦ ∫ x : ℝ, α v x * μ_X_cond s x) B)
    (hP_int : IntegrableOn (μ_V_cond s) B) :
    ∫ v in B, continuousInterferenceDensity α μ_X_cond μ_V_cond s v =
      continuousInterferenceRN Q_V P_V B s := by
  simp_rw [continuousInterferenceDensity_eq_sub, continuousInterferenceRN_eq_sub]
  rw [integral_sub hP_int hQ_int, ← hP_eq, ← hQ_eq]

/-- Almost-everywhere Lebesgue density derivation of Equation (29) from Appendix C's
`condDensity_ae_eq_joint_div_marginal`. -/
theorem continuousInterferenceDensity_ae_eq_joint_div {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P]
    (ν_S : Measure S) [SigmaFinite ν_S] {S_t : Ω → S} (hS : AEMeasurable S_t P)
    {X_t V_t : Ω → ℝ} (hX : AEMeasurable X_t P) (hV : AEMeasurable V_t P)
    (κ_X κ_V : ProbabilityTheory.Kernel S ℝ) (hκ_X : IsRegularCondProbKernel P S_t X_t κ_X)
    (hκ_V : IsRegularCondProbKernel P S_t V_t κ_V) (α : ℝ → ℝ → ℝ)
    {μ_X_cond μ_V_cond : S → ℝ → ℝ} {μ_S : S → ℝ} {μ_XS μ_VS : ℝ → S → ℝ}
    (hμ_X_meas : Measurable (Function.uncurry μ_X_cond))
    (hμ_V_meas : Measurable (Function.uncurry μ_V_cond)) (hμ_S_meas : Measurable μ_S)
    (hμ_XS_meas : Measurable (Function.uncurry μ_XS))
    (hμ_VS_meas : Measurable (Function.uncurry μ_VS))
    (hμ_X_nonneg : ∀ s x, 0 ≤ μ_X_cond s x) (hμ_V_nonneg : ∀ s v, 0 ≤ μ_V_cond s v)
    (hμ_S_nonneg : ∀ s, 0 ≤ μ_S s) (hμ_XS_nonneg : ∀ x s, 0 ≤ μ_XS x s)
    (hμ_VS_nonneg : ∀ v s, 0 ≤ μ_VS v s)
    (hκ_X_dens : ∀ s, κ_X s = volume.withDensity (fun x ↦ ENNReal.ofReal (μ_X_cond s x)))
    (hκ_V_dens : ∀ s, κ_V s = volume.withDensity (fun v ↦ ENNReal.ofReal (μ_V_cond s v)))
    (hS_dens : P.map S_t = ν_S.withDensity (fun s ↦ ENNReal.ofReal (μ_S s)))
    (hXS_dens : P.map (fun ω ↦ (X_t ω, S_t ω)) =
      (volume.prod ν_S).withDensity (fun p ↦ ENNReal.ofReal (μ_XS p.1 p.2)))
    (hVS_dens : P.map (fun ω ↦ (V_t ω, S_t ω)) =
      (volume.prod ν_S).withDensity (fun p ↦ ENNReal.ofReal (μ_VS p.1 p.2))) :
    ∀ᵐ p ∂(volume.prod ν_S), μ_S p.2 ≠ 0 →
      continuousInterferenceDensity α μ_X_cond μ_V_cond p.2 p.1 =
        -(μ_S p.2)⁻¹ * ((∫ x : ℝ, α p.1 x * μ_XS x p.2) - μ_VS p.1 p.2) := by
  have hX_ae := condDensity_ae_eq_joint_div_marginal P ν_S volume hS hX κ_X hκ_X
    hμ_X_meas hμ_S_meas hμ_XS_meas hμ_X_nonneg hμ_S_nonneg hμ_XS_nonneg hκ_X_dens hS_dens hXS_dens
  have hV_ae := condDensity_ae_eq_joint_div_marginal P ν_S volume hS hV κ_V hκ_V
    hμ_V_meas hμ_S_meas hμ_VS_meas hμ_V_nonneg hμ_S_nonneg hμ_VS_nonneg hκ_V_dens hS_dens hVS_dens
  have hX_prod : ∀ᵐ p ∂(volume.prod ν_S), ∀ᵐ x ∂volume,
      μ_S p.2 ≠ 0 → μ_X_cond p.2 x = μ_XS x p.2 / μ_S p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := ν_S)).ae
      (p := fun s ↦ ∀ᵐ x ∂volume, μ_S s ≠ 0 → μ_X_cond s x = μ_XS x s / μ_S s)
      (Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν_S) (ν := volume)).quasiMeasurePreserving.ae
          hX_ae))
  filter_upwards [hV_ae, hX_prod] with p hpV hpX hμ_ne
  have h_congr : (fun x : ℝ ↦ α p.1 x * μ_X_cond p.2 x) =ᵐ[volume]
      fun x : ℝ ↦ (α p.1 x * μ_XS x p.2) / μ_S p.2 :=
    hpX.mono fun x hx ↦ by dsimp only; rw [hx hμ_ne, mul_div_assoc']
  rw [continuousInterferenceDensity_def, hpV hμ_ne, integral_congr_ae h_congr,
    integral_div (μ_S p.2) (fun x ↦ α p.1 x * μ_XS x p.2)]
  ring

end RemovalOfSpaceProcess

/-! ### Section 4.C (Discretization): Partition Outcomes and Bounded Restrictions -/

section Discretization

/-- Outcome of discretizing a bounded real random variable against `N` partition bins: either
`outOfRange` when outside all bins, or `bin k` for `k : Fin N`. -/
inductive PartitionOutcome (N : ℕ) : Type
  | outOfRange : PartitionOutcome N
  | bin (k : Fin N) : PartitionOutcome N
  deriving DecidableEq, Fintype

instance instMeasurableSpacePartitionOutcome (N : ℕ) : MeasurableSpace (PartitionOutcome N) := ⊤
instance instMeasurableSingletonClassPartitionOutcome (N : ℕ) :
    MeasurableSingletonClass (PartitionOutcome N) := ⟨fun _ ↦ trivial⟩

/-- Bounded restriction `X|_Λ(ω) = X(ω) χ_Λ(X(ω))` of `X` to `Λ ⊆ ℝ`. -/
noncomputable def boundedRestriction {Ω : Type*} (Λ : Set ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  Λ.indicator id (X ω)
lemma boundedRestriction_def {Ω : Type*} (Λ : Set ℝ) (X : Ω → ℝ) (ω : Ω) :
    boundedRestriction Λ X ω = Λ.indicator id (X ω) := rfl
@[simp, grind =]
theorem boundedRestriction_of_mem {Ω : Type*} {Λ : Set ℝ} {X : Ω → ℝ} {ω : Ω} (h : X ω ∈ Λ) :
    boundedRestriction Λ X ω = X ω := Set.indicator_of_mem h id
@[simp, grind =]
theorem boundedRestriction_of_notMem {Ω : Type*} {Λ : Set ℝ} {X : Ω → ℝ} {ω : Ω} (h : X ω ∉ Λ) :
    boundedRestriction Λ X ω = 0 := Set.indicator_of_notMem h id

/-- Indicator-product representation `X|_Λ(ω) = X(ω) * χ_Λ(X(ω))`. -/
theorem boundedRestriction_eq_mul_indicator {Ω : Type*} (Λ : Set ℝ) (X : Ω → ℝ) (ω : Ω) :
    boundedRestriction Λ X ω = X ω * Λ.indicator (fun _ ↦ (1 : ℝ)) (X ω) := by
  by_cases h : X ω ∈ Λ <;> simp [h]

/-- Uniform bound `|boundedRestriction Λ X ω| ≤ M_Λ` when `Λ ⊆ [-M_Λ, M_Λ]`. -/
theorem abs_boundedRestriction_le {Ω : Type*} {Λ : Set ℝ} (X : Ω → ℝ) {M_Λ : ℝ}
    (hM : 0 ≤ M_Λ) (hΛ : ∀ x ∈ Λ, |x| ≤ M_Λ) (ω : Ω) :
    |boundedRestriction Λ X ω| ≤ M_Λ := by
  by_cases h : X ω ∈ Λ
  · rw [boundedRestriction_of_mem h]; exact hΛ (X ω) h
  · rw [boundedRestriction_of_notMem h, abs_zero]; exact hM

/-- Measurability of `boundedRestriction Λ X` when `Λ` and `X` are measurable. -/
theorem measurable_boundedRestriction {Ω : Type*} [MeasurableSpace Ω] {Λ : Set ℝ} {X : Ω → ℝ}
    (hΛ : MeasurableSet Λ) (hX : Measurable X) : Measurable (boundedRestriction Λ X) :=
  (measurable_id.indicator hΛ).comp hX

/-- Least-index bin assignment in `PartitionOutcome N` for `Δ : Fin N → Set ℝ`. -/
noncomputable def partitionBinIndex (N : ℕ) (Δ : Fin N → Set ℝ) (x : ℝ) : PartitionOutcome N :=
  let _ := Classical.propDecidable
  if h : ∃ k : Fin N, x ∈ Δ k then PartitionOutcome.bin (Fin.find (fun k ↦ x ∈ Δ k) h)
  else PartitionOutcome.outOfRange
lemma partitionBinIndex_def (N : ℕ) (Δ : Fin N → Set ℝ) (x : ℝ) :
    partitionBinIndex N Δ x =
      let _ := Classical.propDecidable
      if h : ∃ k : Fin N, x ∈ Δ k then PartitionOutcome.bin (Fin.find (fun k ↦ x ∈ Δ k) h)
      else PartitionOutcome.outOfRange := rfl

@[simp, grind =]
theorem partitionBinIndex_zero (Δ : Fin 0 → Set ℝ) (x : ℝ) :
    partitionBinIndex 0 Δ x = PartitionOutcome.outOfRange := by rw [partitionBinIndex_def]; simp

@[simp, grind =]
theorem partitionBinIndex_eq_outOfRange_iff {N : ℕ} (Δ : Fin N → Set ℝ) (x : ℝ) :
    partitionBinIndex N Δ x = PartitionOutcome.outOfRange ↔ ∀ k : Fin N, x ∉ Δ k := by
  rw [partitionBinIndex_def]; split_ifs with h <;> simp_all

/-- `partitionBinIndex N Δ x = .bin k` iff `k` is the least index with `x ∈ Δ k`. -/
theorem partitionBinIndex_eq_bin_iff {N : ℕ} (Δ : Fin N → Set ℝ) (x : ℝ) (k : Fin N) :
    partitionBinIndex N Δ x = PartitionOutcome.bin k ↔
      x ∈ Δ k ∧ ∀ j : Fin N, j < k → x ∉ Δ j := by
  classical
  rw [partitionBinIndex_def]
  split_ifs with h
  · dsimp only; refine ⟨fun hbin ↦ ?_, fun ⟨hxk, hmin⟩ ↦ ?_⟩
    · have hk : Fin.find (fun i ↦ x ∈ Δ i) h = k := by cases hbin; rfl
      exact (Fin.find_eq_iff h).mp hk
    · congr 1; exact (Fin.find_eq_iff h).mpr ⟨hxk, hmin⟩
  · exact ⟨fun hbin ↦ (by cases hbin), fun ⟨hxk, _⟩ ↦ absurd ⟨k, hxk⟩ h⟩

/-- If `partitionBinIndex N Δ x = PartitionOutcome.bin k`, then `x ∈ Δ k`. -/
theorem mem_of_partitionBinIndex_eq_bin {N : ℕ} {Δ : Fin N → Set ℝ} {x : ℝ} {k : Fin N}
    (h : partitionBinIndex N Δ x = PartitionOutcome.bin k) : x ∈ Δ k :=
  ((partitionBinIndex_eq_bin_iff Δ x k).mp h).1

/-- For pairwise disjoint bins `Δ`, `x ∈ Δ k` implies `partitionBinIndex N Δ x = .bin k`. -/
theorem partitionBinIndex_eq_bin_of_pairwiseDisjoint {N : ℕ} {Δ : Fin N → Set ℝ} {x : ℝ}
    {k : Fin N} (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hx : x ∈ Δ k) :
    partitionBinIndex N Δ x = PartitionOutcome.bin k :=
  (partitionBinIndex_eq_bin_iff Δ x k).mpr
    ⟨hx, fun _ hj hxj ↦ Set.disjoint_left.mp (hdisj hj.ne) hxj hx⟩

/-- Measurability of `partitionBinIndex N Δ` when every bin `Δ k` is measurable. -/
theorem measurable_partitionBinIndex (N : ℕ) {Δ : Fin N → Set ℝ}
    (hΔ : ∀ k : Fin N, MeasurableSet (Δ k)) : Measurable (partitionBinIndex N Δ) := by
  intro s _
  rw [show partitionBinIndex N Δ ⁻¹' s = ⋃ y ∈ s, partitionBinIndex N Δ ⁻¹' {y} by ext x; simp]
  refine MeasurableSet.biUnion s.to_countable fun y _ ↦ ?_
  cases y with
  | outOfRange =>
    rw [show partitionBinIndex N Δ ⁻¹' {PartitionOutcome.outOfRange} = ⋂ k : Fin N, (Δ k)ᶜ
      by ext x; simp [partitionBinIndex_eq_outOfRange_iff]]
    exact MeasurableSet.iInter fun k ↦ (hΔ k).compl
  | bin k =>
    rw [show partitionBinIndex N Δ ⁻¹' {PartitionOutcome.bin k} =
        Δ k ∩ ⋂ (j : Fin N) (_ : j < k), (Δ j)ᶜ by ext x; simp [partitionBinIndex_eq_bin_iff]]
    exact (hΔ k).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hΔ j).compl)

/-- Bounded discretized random variable `X_t^Δ|_Λ(ω)` valued in `PartitionOutcome N`. -/
noncomputable def discretizedBoundedRV {Ω : Type*}
    (N : ℕ) (Λ : Set ℝ) (Δ : Fin N → Set ℝ) (X : Ω → ℝ) (ω : Ω) : PartitionOutcome N :=
  partitionBinIndex N Δ (boundedRestriction Λ X ω)
lemma discretizedBoundedRV_def {Ω : Type*}
    (N : ℕ) (Λ : Set ℝ) (Δ : Fin N → Set ℝ) (X : Ω → ℝ) (ω : Ω) :
    discretizedBoundedRV N Λ Δ X ω = partitionBinIndex N Δ (boundedRestriction Λ X ω) := rfl

/-- If `discretizedBoundedRV N Λ Δ X ω = PartitionOutcome.bin k`, then `X|_Λ(ω) ∈ Δ k`. -/
theorem mem_of_discretizedBoundedRV_eq_bin {Ω : Type*} {N : ℕ} {Λ : Set ℝ}
    {Δ : Fin N → Set ℝ} {X : Ω → ℝ} {ω : Ω} {k : Fin N}
    (h : discretizedBoundedRV N Λ Δ X ω = PartitionOutcome.bin k) :
    boundedRestriction Λ X ω ∈ Δ k := mem_of_partitionBinIndex_eq_bin h

/-- For pairwise disjoint bins `Δ`, `X|_Λ(ω) ∈ Δ k` implies `discretizedBoundedRV = .bin k`. -/
theorem discretizedBoundedRV_eq_bin_of_pairwiseDisjoint {Ω : Type*} {N : ℕ} {Λ : Set ℝ}
    {Δ : Fin N → Set ℝ} {X : Ω → ℝ} {ω : Ω} {k : Fin N}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Δ i) (Δ j))) (hx : boundedRestriction Λ X ω ∈ Δ k) :
    discretizedBoundedRV N Λ Δ X ω = PartitionOutcome.bin k :=
  partitionBinIndex_eq_bin_of_pairwiseDisjoint hdisj hx

/-- Measurability of `discretizedBoundedRV N Λ Δ X` when `Λ`, `Δ k`, and `X` are measurable. -/
theorem measurable_discretizedBoundedRV {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) {Λ : Set ℝ}
    {Δ : Fin N → Set ℝ} {X : Ω → ℝ} (hΛ : MeasurableSet Λ)
    (hΔ : ∀ k : Fin N, MeasurableSet (Δ k)) (hX : Measurable X) :
    Measurable (discretizedBoundedRV N Λ Δ X) :=
  (measurable_partitionBinIndex N hΔ).comp (measurable_boundedRestriction hΛ hX)

end Discretization

/-! ### Sections 4.D & 4.E: Shrinking-Partition Limit and Ehrenfest Weak-Limit -/

section ShrinkingPartitionAndEhrenfest

/-- Equal-width partition interval `[a, a + L / (N + 1)]`. -/
noncomputable def equalWidthBin (a L : ℝ) (N : ℕ) : Set ℝ := Set.Icc a (a + L / ((N : ℝ) + 1))
lemma equalWidthBin_def (a L : ℝ) (N : ℕ) :
    equalWidthBin a L N = Set.Icc a (a + L / ((N : ℝ) + 1)) := rfl

/-- Mass bound `0 ≤ ∫ x in equalWidthBin a L N, ρ x ≤ M_ρ * (L / (N + 1))` for `0 ≤ ρ ≤ M_ρ`. -/
theorem setIntegral_equalWidthBin_le {ρ : ℝ → ℝ} {M_ρ a L : ℝ} (N : ℕ) (hL : 0 ≤ L)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_le : ∀ x, ρ x ≤ M_ρ) :
    0 ≤ ∫ x in equalWidthBin a L N, ρ x ∧
      (∫ x in equalWidthBin a L N, ρ x) ≤ M_ρ * (L / ((N : ℝ) + 1)) := by
  have hM : 0 ≤ M_ρ := le_trans (hρ_nonneg 0) (hρ_le 0)
  have h_width : 0 ≤ L / ((N : ℝ) + 1) := div_nonneg hL (by positivity)
  refine ⟨integral_nonneg hρ_nonneg, ?_⟩
  by_cases hInt : IntegrableOn ρ (equalWidthBin a L N)
  · have h_c : IntegrableOn (fun _ : ℝ ↦ M_ρ) (equalWidthBin a L N) := by
      rw [equalWidthBin_def]; exact integrableOn_const measure_Icc_lt_top.ne
    refine (setIntegral_mono hInt h_c hρ_le).trans_eq ?_
    rw [equalWidthBin_def, setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.toReal_ofReal h_width, smul_eq_mul, mul_comm]
  · rw [integral_undef hInt]; exact mul_nonneg hM h_width

/-- Shrinking-partition limit `\lim_{N → ∞} ∫ x in equalWidthBin (a N) L N, ρ x = 0`. -/
theorem tendsto_setIntegral_partitionBin_zero {ρ : ℝ → ℝ} {M_ρ L : ℝ} (a : ℕ → ℝ) (hL : 0 ≤ L)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_le : ∀ x, ρ x ≤ M_ρ) :
    Tendsto (fun N : ℕ ↦ ∫ x in equalWidthBin (a N) L N, ρ x) atTop (𝓝 0) := by
  have h_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_up : Tendsto (fun N : ℕ ↦ M_ρ * (L / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    rw [show (fun N : ℕ ↦ M_ρ * (L / ((N : ℝ) + 1))) = fun N : ℕ ↦ (M_ρ * L) * ((N : ℝ) + 1)⁻¹
      by ext N; ring, ← mul_zero (M_ρ * L)]
    exact h_inv.const_mul (M_ρ * L)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_up
    (fun N ↦ (setIntegral_equalWidthBin_le N hL hρ_nonneg hρ_le).1)
    (fun N ↦ (setIntegral_equalWidthBin_le N hL hρ_nonneg hρ_le).2)

/-- Expectation linearity `E[V_t(t')] = (E[X_{t'}] - E[X_t]) / (t' - t)` under `P_s`. -/
theorem integral_continuousMeanVelocity_eq_sub_div {Ω : Type*} [MeasurableSpace Ω]
    (P_s : Measure Ω) (t t' : ℝ) {X_t X_t' : Ω → ℝ}
    (hXt : Integrable X_t P_s) (hXt' : Integrable X_t' P_s) :
    ∫ ω, continuousMeanVelocity t t' X_t X_t' ω ∂P_s =
      ((∫ ω, X_t' ω ∂P_s) - (∫ ω, X_t ω ∂P_s)) / (t' - t) := by
  simp_rw [continuousMeanVelocity_def]; rw [integral_div, integral_sub hXt' hXt]

/-- Ehrenfest weak-limit identity `(expX t' - expX t) / (t' - t) → expP / m` as `t' → t`. -/
theorem tendsto_expectation_meanVelocity_ehrenfest
    {expX : ℝ → ℝ} {t expP m : ℝ} (hEhrenfest : HasDerivAt expX (expP / m) t) :
    Tendsto (fun t' : ℝ ↦ (expX t' - expX t) / (t' - t)) (𝓝[≠] t) (𝓝 (expP / m)) := by
  simpa only [← slope_def_field] using hEhrenfest.tendsto_slope

/-- Right-hand Ehrenfest weak-limit identity as `t' → t` from above (`t' > t`). -/
theorem tendsto_expectation_meanVelocity_ehrenfest_right
    {expX : ℝ → ℝ} {t expP m : ℝ} (hEhrenfest : HasDerivAt expX (expP / m) t) :
    Tendsto (fun t' : ℝ ↦ (expX t' - expX t) / (t' - t)) (𝓝[>] t) (𝓝 (expP / m)) :=
  (tendsto_expectation_meanVelocity_ehrenfest hEhrenfest).mono_left (nhdsGT_le_nhdsNE t)

/-- Measure-theoretic Ehrenfest weak-limit identity for `continuousMeanVelocity`. -/
theorem tendsto_integral_continuousMeanVelocity_ehrenfest {Ω : Type*} [MeasurableSpace Ω]
    (P_s : Measure Ω) {X : ℝ → Ω → ℝ} {t expP m : ℝ} (hX : ∀ τ : ℝ, Integrable (X τ) P_s)
    (hEhrenfest : HasDerivAt (fun τ ↦ ∫ ω, X τ ω ∂P_s) (expP / m) t) :
    Tendsto (fun t' : ℝ ↦ ∫ ω, continuousMeanVelocity t t' (X t) (X t') ω ∂P_s)
      (𝓝[≠] t) (𝓝 (expP / m)) := by
  simpa only [fun t' ↦ integral_continuousMeanVelocity_eq_sub_div P_s t t' (hX t) (hX t')] using
    tendsto_expectation_meanVelocity_ehrenfest hEhrenfest

end ShrinkingPartitionAndEhrenfest

end Papers.arxiv_1803_04916
