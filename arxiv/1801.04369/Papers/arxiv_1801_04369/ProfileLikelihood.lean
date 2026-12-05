module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver J. Maclaren, "Is profile likelihood a
   true likelihood? An argument in favor", arXiv:1801.04369 (v1),
   https://arxiv.org/abs/1801.04369. Original paper copyright (c) 2018 Oliver J. Maclaren,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Possibility.Basic
public import PaperLib.Probability.Possibility.CostDuality
public import PaperLib.Probability.Possibility.Distribution
public import PaperLib.Probability.Possibility.GaussianMarginal
public import PaperLib.Probability.Possibility.Pushforward
public import PaperLib.Probability.Possibility.SupIntegral
public import PaperLib.Probability.Possibility.TropicalSemifield
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Profile Likelihood as Possibilistic Pushforward and Marginal Possibility (`arXiv:1801.04369v1`)

This module formalizes Sections 2, 3, 4, and 7.5 of Oliver J. Maclaren, *"Is profile likelihood a
true likelihood? An argument in favor"* (`arXiv:1801.04369v1`), under standard Lean axioms:

1. **Section 2 — Possibility axioms versus additive probability axioms (Equations (2.1) & (2.2))**:
   contrasts unconditional binary maxitivity of `ProbabilityTheory.IsPossibilityMeasure` (including
   idempotence `P (A ∪ A) = P A`) with disjoint binary additivity of `MeasureTheory.Measure.real`
   under `MeasureTheory.IsProbabilityMeasure`, where `μ.real (A ∪ A) ≠ μ.real A + μ.real A` whenever
   `0 < μ.real A`.
2. **Section 3 — Pushforward probability measures, delta-kernel change of variables, and coordinate
   marginalization (Equations (3.1) & (3.2))**: establishes probability preservation under
   `MeasureTheory.Measure.map` (on general measurable spaces and Euclidean maps
   `(Fin n → ℝ) → (Fin m → ℝ)`), indicator and test-function pushforward identities for
   `Measure.withDensity`, exact discrete Kronecker-delta pushforward summation on `PMF` via
   `Papers.arxiv_1801_04369.diracIndicator`, `Measure.withDensity` coordinate-projection
   marginalization, and Euclidean Bochner marginal density normalization
   (`Papers.arxiv_1801_04369.marginalProbDensityFst`).
3. **Section 4 — Profile likelihood as marginal and general pushforward possibility (Equations
   (4.1) & (4.2))**: defines `Papers.arxiv_1801_04369.profileLikelihood`,
   `Papers.arxiv_1801_04369.profileLikelihoodReal`,
   `Papers.arxiv_1801_04369.marginalProfileLikelihood`,
   `Papers.arxiv_1801_04369.marginalProfileLikelihoodReal`, and
   `Papers.arxiv_1801_04369.diracDeltaReal`; proves exact delta-supremum and fiber-supremum
   representations matching Equations (4.1) and (4.2); and establishes closure of normalized real
   possibility distributions and generated possibility measures under arbitrary parameter
   transformations `T : X → Y`.
4. **Section 7.5 — Set-valued composite likelihood and active inequality constraints (Equation
   (7.1))**: defines `Papers.arxiv_1801_04369.setProfileLikelihoodReal` and proves equality-fiber
   recovery, preordered sublevel reduction `{x | T x ≤ t}`, and reduction of sublevel composite
   likelihood to the boundary profile likelihood when a constrained maximizer is active
   (`T x₀ = t`).
5. **Continuous multiparameter Gaussian model witness**: proves on `ℝ × ℝ` that the bivariate
   Gaussian likelihood profile (`Papers.arxiv_1801_04369.bivariateGaussianLikelihood`) is a
   normalized real possibility distribution whose marginal profile likelihood equals the univariate
   Gaussian likelihood (`Papers.arxiv_1801_04369.univariateGaussianLikelihood`), alongside the exact
   marginal integral identity for the bivariate standard normal probability density
   (`Papers.arxiv_1801_04369.bivariateStdNormalPDF`).

## Main declarations

* `Papers.arxiv_1801_04369.measureReal_empty_univ_union_disjoint`,
  `Papers.arxiv_1801_04369.measureReal_self_union_ne_add_of_pos`,
  `Papers.arxiv_1801_04369.isPossibilityMeasure_self_union`: Section 2 axiom comparison
  (Eqs. (2.1)–(2.2)).
* `Papers.arxiv_1801_04369.isProbabilityMeasure_map_euclidean`,
  `Papers.arxiv_1801_04369.map_withDensity_apply_indicator`,
  `Papers.arxiv_1801_04369.lintegral_map_withDensity`, `Papers.arxiv_1801_04369.diracIndicator`,
  `Papers.arxiv_1801_04369.pmf_map_eq_tsum_diracIndicator`,
  `Papers.arxiv_1801_04369.map_fst_prod_withDensity`,
  `Papers.arxiv_1801_04369.marginalProbDensityFst`,
  `Papers.arxiv_1801_04369.integral_marginalProbDensityFst_eq_one`: Section 3 pushforward
  probability and marginal density calculus (Eqs. (3.1)–(3.2)).
* `Papers.arxiv_1801_04369.diracDeltaReal`, `Papers.arxiv_1801_04369.profileLikelihood`,
  `Papers.arxiv_1801_04369.profileLikelihoodReal`,
  `Papers.arxiv_1801_04369.marginalProfileLikelihood`,
  `Papers.arxiv_1801_04369.marginalProfileLikelihoodReal`,
  `Papers.arxiv_1801_04369.marginalProfileLikelihoodReal_eq_sup_diracDeltaReal`,
  `Papers.arxiv_1801_04369.profileLikelihoodReal_eq_sup_diracDeltaReal`,
  `Papers.arxiv_1801_04369.isRealPossibilityDist_profileLikelihoodReal`,
  `Papers.arxiv_1801_04369.isPossibilityMeasure_possSetReal_profileLikelihoodReal`: Section 4
  profile likelihood representations and closure theorems (Eqs. (4.1)–(4.2)).
* `Papers.arxiv_1801_04369.setProfileLikelihoodReal`,
  `Papers.arxiv_1801_04369.setProfileLikelihoodReal_fiber_eq`,
  `Papers.arxiv_1801_04369.setProfileLikelihoodReal_sublevel_eq`,
  `Papers.arxiv_1801_04369.setProfileLikelihoodReal_sublevel_eq_profileLikelihoodReal_of_active`:
  Section 7.5 composite set likelihood and active inequality reduction (Eq. (7.1)).
* `Papers.arxiv_1801_04369.bivariateGaussianLikelihood`,
  `Papers.arxiv_1801_04369.univariateGaussianLikelihood`,
  `Papers.arxiv_1801_04369.isRealPossibilityDist_bivariateGaussianLikelihood`,
  `Papers.arxiv_1801_04369.marginalProfileLikelihoodReal_bivariateGaussianLikelihood`,
  `Papers.arxiv_1801_04369.bivariateStdNormalPDF`,
  `Papers.arxiv_1801_04369.integral_bivariateStdNormalPDF_snd`,
  `Papers.arxiv_1801_04369.integral_bivariateStdNormalPDF`: continuous bivariate Gaussian likelihood
  and density witnesses.

## Source correspondence

Source file: `profile-likelihood-ojm-jstp.tex` (`arXiv:1801.04369v1`).

* Section 2 (lines 77–112, Equations (2.1) & (2.2)):
  `isPossibilityMeasure_axioms`, `isPossibilityMeasure_self_union`,
  `measureReal_empty_univ_union_disjoint`, `measureReal_self_union_ne_add_of_pos`.
* Section 3 (lines 113–134, Equations (3.1) & (3.2)):
  `isProbabilityMeasure_map_of_aemeasurable`, `isProbabilityMeasure_map_euclidean`,
  `map_withDensity_apply_indicator`, `lintegral_map_withDensity`, `diracIndicator`,
  `diracIndicator_def`, `diracIndicator_zero`, `diracIndicator_of_ne_zero`,
  `pmf_map_eq_tsum_diracIndicator`, `pmf_map_fst_eq_tsum_diracIndicator`,
  `map_fst_prod_withDensity`, `marginalProbDensityFst`, `marginalProbDensityFst_def`,
  `marginalProbDensityFst_apply`, `marginalProbDensityFst_nonneg`,
  `integrable_marginalProbDensityFst`, `integral_marginalProbDensityFst_eq_one`.
* Section 4 (lines 135–160, Equations (4.1) & (4.2)) and Section 1 / 7.1 / 8 closure claims:
  `diracDeltaReal`, `diracDeltaReal_def`, `diracDeltaReal_zero`, `diracDeltaReal_of_ne_zero`,
  `profileLikelihood`, `profileLikelihood_def`, `profileLikelihood_apply`,
  `profileLikelihoodReal`, `profileLikelihoodReal_def`, `profileLikelihoodReal_apply`,
  `marginalProfileLikelihood`, `marginalProfileLikelihood_def`, `marginalProfileLikelihood_apply`,
  `marginalProfileLikelihoodReal`, `marginalProfileLikelihoodReal_def`,
  `marginalProfileLikelihoodReal_apply`,
  `marginalProfileLikelihood_eq_sup_diracIndicator`, `marginalProfileLikelihood_eq_sSup_fiber`,
  `marginalProfileLikelihoodReal_eq_sup_diracDeltaReal`,
  `marginalProfileLikelihoodReal_eq_sSup_fiber`,
  `profileLikelihood_eq_sup_diracIndicator`, `profileLikelihood_eq_sSup_fiber`,
  `profileLikelihoodReal_eq_sup_diracDeltaReal`, `profileLikelihoodReal_eq_sSup_fiber`,
  `isPossibilityDist_profileLikelihood`, `isRealPossibilityDist_profileLikelihoodReal`,
  `isRealPossibilityDist_marginalProfileLikelihoodReal`,
  `isPossibilityMeasure_possSetReal_profileLikelihoodReal`,
  `possSetReal_profileLikelihoodReal_eq_preimage`, `profileLikelihoodReal_comp`.
* Section 7.5 (lines 213–225, Equation (7.1)):
  `setProfileLikelihoodReal`, `setProfileLikelihoodReal_def`, `setProfileLikelihoodReal_apply`,
  `setProfileLikelihoodReal_fiber_eq`, `setProfileLikelihoodReal_sublevel_eq`,
  `setProfileLikelihoodReal_sublevel_eq_profileLikelihoodReal_of_active`.
* Continuous Gaussian likelihood and density model witnesses:
  `univariateGaussianLikelihood`, `bivariateGaussianLikelihood`, `bivariateGaussianLikelihood_pos`,
  `bivariateGaussianLikelihood_le_one`, `bivariateGaussianLikelihood_self`,
  `isRealPossibilityDist_bivariateGaussianLikelihood`,
  `marginalProfileLikelihoodReal_bivariateGaussianLikelihood`,
  `isRealPossibilityDist_marginalProfileLikelihoodReal_bivariateGaussianLikelihood`,
  `univariateStdNormalPDF`, `bivariateStdNormalPDF`, `bivariateStdNormalPDF_eq`,
  `integral_univariateStdNormalPDF`, `integral_bivariateStdNormalPDF_snd`,
  `integral_bivariateStdNormalPDF`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1801_04369

/-! ### 1. Section 2: Possibility axioms versus additive probability axioms (Eqs. (2.1) & (2.2)) -/

section PossibilityVsProbability

/-- Elementary possibility axioms: empty-set vanishing, unit full-space
possibility, and unconditional binary union maxitivity on arbitrary events. -/
theorem isPossibilityMeasure_axioms {Ω : Type*} {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) :
    P ∅ = 0 ∧ P Set.univ = 1 ∧ ∀ A B : Set Ω, P (A ∪ B) = max (P A) (P B) :=
  isPossibilityMeasure_iff.mp hP

/-- Idempotence of possibility on overlapping self-unions: `P (A ∪ A) = max (P A) (P A) = P A`
holds unconditionally for every event `A` without any disjointness restriction. -/
theorem isPossibilityMeasure_self_union {Ω : Type*} {P : Set Ω → ℝ}
    (hP : IsPossibilityMeasure P) (A : Set Ω) :
    P (A ∪ A) = max (P A) (P A) ∧ max (P A) (P A) = P A :=
  ⟨hP.union A A, max_self (P A)⟩

/-- Real-valued probability axioms for any countably additive probability measure
`μ`: empty-set vanishing, unit total mass, and binary additivity on **disjoint** events. -/
theorem measureReal_empty_univ_union_disjoint {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    μ.real ∅ = 0 ∧ μ.real Set.univ = 1 ∧
      ∀ ⦃A B : Set Ω⦄, MeasurableSet B → Disjoint A B → μ.real (A ∪ B) = μ.real A + μ.real B :=
  ⟨measureReal_empty, probReal_univ, fun _ _ hB hAB ↦ measureReal_union hAB hB⟩

/-- Failure of non-disjoint union additivity for probability measures: for any event `A` of strictly
positive probability `0 < μ.real A`, `μ.real (A ∪ A) ≠ μ.real A + μ.real A`. -/
theorem measureReal_self_union_ne_add_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A : Set Ω} (hpos : 0 < μ.real A) :
    μ.real (A ∪ A) ≠ μ.real A + μ.real A := by
  rw [Set.union_self]
  linarith

end PossibilityVsProbability

/-! ### 2. Section 3: Pushforward probability measures and delta-method marginalization -/

section PushforwardProbability

/-- Pushing forward a probability measure `μ` along an `AEMeasurable` transformation `T` yields a
probability measure `Measure.map T μ`. -/
theorem isProbabilityMeasure_map_of_aemeasurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → Y} (hT : AEMeasurable T μ) :
    IsProbabilityMeasure (Measure.map T μ) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Euclidean specialization: for any probability measure `μ` on `Fin n → ℝ`
and `μ`-almost-everywhere measurable map `T : (Fin n → ℝ) → (Fin m → ℝ)`, the pushforward
`Measure.map T μ` is a probability measure on `Fin m → ℝ`. -/
theorem isProbabilityMeasure_map_euclidean {n m : ℕ}
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {T : (Fin n → ℝ) → (Fin m → ℝ)} (hT : AEMeasurable T μ) :
    IsProbabilityMeasure (Measure.map T μ) :=
  isProbabilityMeasure_map_of_aemeasurable hT

/-- Event-indicator pushforward identity: evaluating `Measure.map T (ν.withDensity ρ)` on a
measurable target event `B` integrates `(B.indicator 1 ∘ T) * ρ` against `ν`. -/
theorem map_withDensity_apply_indicator {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : X → ℝ≥0∞)
    {T : X → Y} (hT : Measurable T) {B : Set Y} (hB : MeasurableSet B) :
    (Measure.map T (ν.withDensity ρ)) B = ∫⁻ x, B.indicator 1 (T x) * ρ x ∂ν := by
  rw [Measure.map_apply hT hB, withDensity_apply ρ (hT hB), ← lintegral_indicator (hT hB) ρ]
  congr 1 with x
  by_cases hx : T x ∈ B <;> simp [hx]

/-- Test-function pushforward integral identity: integrating a measurable test function `φ`
against the pushforward `Measure.map T (ν.withDensity ρ)` equals `∫⁻ x, φ (T x) * ρ x ∂ν`. -/
theorem lintegral_map_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) {ρ : X → ℝ≥0∞} (hρ : AEMeasurable ρ ν)
    {T : X → Y} (hT : Measurable T) {φ : Y → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂(Measure.map T (ν.withDensity ρ)) = ∫⁻ x, φ (T x) * ρ x ∂ν := by
  rw [lintegral_map hφ hT]
  change ∫⁻ x, (φ ∘ T) x ∂(ν.withDensity ρ) = ∫⁻ x, φ (T x) * ρ x ∂ν
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρ (hφ.comp hT).aemeasurable]
  congr 1 with x
  exact mul_comm (ρ x) (φ (T x))

/-- `ℝ≥0∞`-valued Kronecker point-mass indicator `δ₀(u) := ({0} : Set G).indicator 1 u` at `0`. -/
noncomputable def diracIndicator {G : Type*} [Zero G] (u : G) : ℝ≥0∞ :=
  ({0} : Set G).indicator 1 u

/-- Definitional unfolding of `diracIndicator`. -/
theorem diracIndicator_def {G : Type*} [Zero G] (u : G) :
    diracIndicator u = ({0} : Set G).indicator 1 u := rfl

/-- `diracIndicator 0 = 1`. -/
@[simp, grind =] theorem diracIndicator_zero {G : Type*} [Zero G] :
    diracIndicator (0 : G) = 1 := by simp [diracIndicator_def]

/-- `diracIndicator u = 0` whenever `u ≠ 0`. -/
theorem diracIndicator_of_ne_zero {G : Type*} [Zero G] {u : G} (hu : u ≠ 0) :
    diracIndicator u = 0 := by simp [diracIndicator_def, hu]

/-- Discrete probability mass function Kronecker-delta pushforward identity: for any `p : PMF X`,
map `T : X → Y` into an additive group `Y`, and target point `t : Y`,
`(p.map T) t = ∑' x, diracIndicator (t - T x) * p x`. -/
theorem pmf_map_eq_tsum_diracIndicator {X Y : Type*} [AddGroup Y]
    (p : PMF X) (T : X → Y) (t : Y) :
    (p.map T) t = ∑' x : X, diracIndicator (t - T x) * p x := by
  classical
  rw [PMF.map_apply]
  congr 1 with x
  by_cases h : t = T x
  · simp [h]
  · have hne : t - T x ≠ 0 := sub_ne_zero.mpr h
    simp [h, diracIndicator_of_ne_zero hne]

/-- Discrete coordinate marginalization on `PMF` as pushforward along `Prod.fst`. -/
theorem pmf_map_fst_eq_tsum_diracIndicator {X₁ X₂ : Type*} [AddGroup X₁]
    (p : PMF (X₁ × X₂)) (x₁ : X₁) :
    (p.map Prod.fst) x₁ = ∑' x : X₁ × X₂, diracIndicator (x₁ - x.1) * p x :=
  pmf_map_eq_tsum_diracIndicator p Prod.fst x₁

/-- Measure-theoretic coordinate marginalization: pushing forward `(μ₁.prod μ₂).withDensity ρ`
along `Prod.fst` yields `μ₁.withDensity` of the integrated marginal density
`x₁ ↦ ∫⁻ x₂, ρ (x₁, x₂) ∂μ₂`. -/
theorem map_fst_prod_withDensity {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SFinite μ₁] [SFinite μ₂]
    {ρ : X₁ × X₂ → ℝ≥0∞} (hρ : AEMeasurable ρ (μ₁.prod μ₂)) :
    Measure.map Prod.fst ((μ₁.prod μ₂).withDensity ρ) =
      μ₁.withDensity (fun x₁ ↦ ∫⁻ x₂, ρ (x₁, x₂) ∂μ₂) := by
  ext B hB
  have hpre : Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set X₂) := by ext p; simp
  have hmeas_eq : (μ₁.prod μ₂).restrict (B ×ˢ Set.univ) = (μ₁.restrict B).prod μ₂ := by
    rw [← Measure.prod_restrict B Set.univ, Measure.restrict_univ]
  have hρ_res : AEMeasurable ρ ((μ₁.restrict B).prod μ₂) :=
    hmeas_eq ▸ (hρ.restrict : AEMeasurable ρ ((μ₁.prod μ₂).restrict (B ×ˢ Set.univ)))
  rw [Measure.map_apply measurable_fst hB, withDensity_apply ρ (measurable_fst hB),
    withDensity_apply _ hB, hpre]
  exact (congrArg (fun ν ↦ ∫⁻ p, ρ p ∂ν) hmeas_eq).trans (lintegral_prod ρ hρ_res)

/-- Euclidean real marginal probability density `ρ₁(x₁) := ∫ x₂, ρ(x₁, x₂)` over nuisance
parameters `x₂ : Fin n₂ → ℝ`. -/
noncomputable def marginalProbDensityFst {n₁ n₂ : ℕ}
    (ρ : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ) (x₁ : Fin n₁ → ℝ) : ℝ :=
  ∫ x₂, ρ (x₁, x₂)

/-- Function-level unfolding of `marginalProbDensityFst`. -/
theorem marginalProbDensityFst_def {n₁ n₂ : ℕ}
    (ρ : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ) :
    marginalProbDensityFst ρ = fun x₁ ↦ ∫ x₂, ρ (x₁, x₂) := rfl

/-- Pointwise evaluation of `marginalProbDensityFst`. -/
@[simp, grind =] theorem marginalProbDensityFst_apply {n₁ n₂ : ℕ}
    (ρ : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ) (x₁ : Fin n₁ → ℝ) :
    marginalProbDensityFst ρ x₁ = ∫ x₂, ρ (x₁, x₂) := rfl

/-- Nonnegativity of the Euclidean marginal density when `ρ` is pointwise nonnegative. -/
theorem marginalProbDensityFst_nonneg {n₁ n₂ : ℕ}
    {ρ : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (x₁ : Fin n₁ → ℝ) :
    0 ≤ marginalProbDensityFst ρ x₁ :=
  integral_nonneg fun x₂ ↦ h0 (x₁, x₂)

/-- Integrability of `marginalProbDensityFst ρ` when `ρ` is integrable on product space. -/
theorem integrable_marginalProbDensityFst {n₁ n₂ : ℕ}
    {ρ : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ} (hρ : Integrable ρ) :
    Integrable (marginalProbDensityFst ρ) := by
  rw [Measure.volume_eq_prod] at hρ
  exact hρ.integral_prod_left

/-- Integration over nuisance variables preserves unit total mass (`∫ x₁, ρ₁(x₁) = 1`), showing
that marginalization maps probability densities to probability densities. -/
theorem integral_marginalProbDensityFst_eq_one {n₁ n₂ : ℕ}
    {ρ : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ} (hρ : Integrable ρ) (h1 : ∫ x, ρ x = 1) :
    ∫ x₁, marginalProbDensityFst ρ x₁ = 1 := by
  have hρ_prod : Integrable ρ := hρ
  rw [Measure.volume_eq_prod] at hρ_prod
  rw [← h1, Measure.volume_eq_prod, integral_prod ρ hρ_prod]
  rfl

end PushforwardProbability

/-! ### 3. Section 4: Profile likelihood as marginal and general pushforward possibility -/

section ProfileLikelihoodSection4

/-- Real-valued Kronecker delta indicator `δ(u) := ({0} : Set G).indicator 1 u` equal to `1` at
`u = 0` and `0` otherwise. -/
noncomputable def diracDeltaReal {G : Type*} [Zero G] (u : G) : ℝ :=
  ({0} : Set G).indicator 1 u

/-- Definitional unfolding of `diracDeltaReal`. -/
theorem diracDeltaReal_def {G : Type*} [Zero G] (u : G) :
    diracDeltaReal u = ({0} : Set G).indicator 1 u := rfl

/-- `diracDeltaReal 0 = 1`. -/
@[simp, grind =] theorem diracDeltaReal_zero {G : Type*} [Zero G] :
    diracDeltaReal (0 : G) = 1 := by simp [diracDeltaReal_def]

/-- `diracDeltaReal u = 0` for `u ≠ 0`. -/
theorem diracDeltaReal_of_ne_zero {G : Type*} [Zero G] {u : G} (hu : u ≠ 0) :
    diracDeltaReal u = 0 := by simp [diracDeltaReal_def, hu]

/-- Extended-nonnegative-real **profile likelihood** `T ⋆_p L` along an arbitrary parameter map
`T : X → Y`. -/
noncomputable def profileLikelihood {X Y : Type*} (T : X → Y) (L : X → ℝ≥0∞) : Y → ℝ≥0∞ :=
  possPushforward T L

/-- Definitional unfolding of `profileLikelihood`. -/
theorem profileLikelihood_def {X Y : Type*} (T : X → Y) (L : X → ℝ≥0∞) :
    profileLikelihood T L = possPushforward T L := rfl

/-- Pointwise fiber-supremum evaluation of `profileLikelihood`. -/
theorem profileLikelihood_apply {X Y : Type*} (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    profileLikelihood T L t = sSup (L '' {x | T x = t}) :=
  possPushforward_apply T L t

/-- Real-valued **profile likelihood** `T ⋆_p L` along an arbitrary parameter transformation
`T : X → Y`. -/
noncomputable def profileLikelihoodReal {X Y : Type*} (T : X → Y) (L : X → ℝ) : Y → ℝ :=
  possPushforwardReal T L

/-- Definitional unfolding of `profileLikelihoodReal`. -/
theorem profileLikelihoodReal_def {X Y : Type*} (T : X → Y) (L : X → ℝ) :
    profileLikelihoodReal T L = possPushforwardReal T L := rfl

/-- Pointwise fiber-supremum evaluation of `profileLikelihoodReal`. -/
theorem profileLikelihoodReal_apply {X Y : Type*} (T : X → Y) (L : X → ℝ) (t : Y) :
    profileLikelihoodReal T L t = sSup (L '' {x | T x = t}) :=
  possPushforwardReal_apply T L t

/-- Extended-nonnegative-real **marginal profile likelihood** for the first component `x₁` of a
partitioned parameter `x = (x₁, x₂)`. -/
noncomputable def marginalProfileLikelihood {X₁ X₂ : Type*}
    (L : X₁ × X₂ → ℝ≥0∞) : X₁ → ℝ≥0∞ :=
  marginalPossibilityFst L

/-- Definitional unfolding of `marginalProfileLikelihood`. -/
theorem marginalProfileLikelihood_def {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) :
    marginalProfileLikelihood L = marginalPossibilityFst L := rfl

/-- Nuisance-parameter supremum evaluation of `marginalProfileLikelihood`. -/
theorem marginalProfileLikelihood_apply {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) (x₁ : X₁) :
    marginalProfileLikelihood L x₁ = sSup (Set.range fun x₂ ↦ L (x₁, x₂)) :=
  marginalPossibilityFst_apply L x₁

/-- Real-valued **marginal profile likelihood** for `x₁` eliminating nuisance parameter `x₂`. -/
noncomputable def marginalProfileLikelihoodReal {X₁ X₂ : Type*}
    (L : X₁ × X₂ → ℝ) : X₁ → ℝ :=
  marginalPossibilityFstReal L

/-- Definitional unfolding of `marginalProfileLikelihoodReal`. -/
theorem marginalProfileLikelihoodReal_def {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ) :
    marginalProfileLikelihoodReal L = marginalPossibilityFstReal L := rfl

/-- Nuisance-parameter supremum evaluation of `marginalProfileLikelihoodReal`. -/
theorem marginalProfileLikelihoodReal_apply {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ) (x₁ : X₁) :
    marginalProfileLikelihoodReal L x₁ = sSup (Set.range fun x₂ ↦ L (x₁, x₂)) :=
  marginalPossibilityFstReal_apply L x₁

/-- Unconditional `ℝ≥0∞` marginal delta-supremum identity:
`marginalProfileLikelihood L x₁ = sSup (Set.range fun x ↦ diracIndicator (x₁ - x.1) * L x)`. -/
theorem marginalProfileLikelihood_eq_sup_diracIndicator {X₁ X₂ : Type*} [AddGroup X₁]
    (L : X₁ × X₂ → ℝ≥0∞) (x₁ : X₁) :
    marginalProfileLikelihood L x₁ =
      sSup (Set.range fun x : X₁ × X₂ ↦ diracIndicator (x₁ - x.1) * L x) := by
  rw [marginalProfileLikelihood_def, marginalPossibilityFst_def,
    possPushforward_eq_supIntegral_sub_eq_zero, supIntegral_def]
  rfl

/-- Unconditional `ℝ≥0∞` marginal fiber-supremum identity:
`marginalProfileLikelihood L x₁ = sSup (L '' {x | x.1 = x₁})`. -/
theorem marginalProfileLikelihood_eq_sSup_fiber {X₁ X₂ : Type*}
    (L : X₁ × X₂ → ℝ≥0∞) (x₁ : X₁) :
    marginalProfileLikelihood L x₁ = sSup (L '' {x : X₁ × X₂ | x.1 = x₁}) := by
  rw [marginalProfileLikelihood_def, marginalPossibilityFst_def, possPushforward_apply]

/-- Marginal delta-supremum identity for bounded nonnegative real likelihood profiles:
`marginalProfileLikelihoodReal L x₁ = sSup (Set.range fun x ↦ diracDeltaReal (x₁ - x.1) * L x)`. -/
theorem marginalProfileLikelihoodReal_eq_sup_diracDeltaReal {X₁ X₂ : Type*} [AddGroup X₁]
    {L : X₁ × X₂ → ℝ} (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (x₁ : X₁) :
    marginalProfileLikelihoodReal L x₁ =
      sSup (Set.range fun x : X₁ × X₂ ↦ diracDeltaReal (x₁ - x.1) * L x) := by
  rw [marginalProfileLikelihoodReal_def, marginalPossibilityFstReal_def,
    possPushforwardReal_eq_supIntegralReal_sub_eq_zero Prod.fst h0 hbdd, supIntegralReal_def]
  rfl

/-- Fiber-supremum identity for bounded nonnegative real profile likelihood:
`profileLikelihoodReal T L t = sSup (L '' {x | T x = t})`. -/
theorem profileLikelihoodReal_eq_sSup_fiber {X Y : Type*} (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    profileLikelihoodReal T L t = sSup (L '' {x | T x = t}) := by
  apply le_antisymm
  · rw [profileLikelihoodReal_def, possPushforwardReal_def]
    have hs0 : 0 ≤ sSup (L '' {x | T x = t}) := by
      rcases ({x | T x = t} : Set X).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · simp [hemp]
      · exact (h0 x₀).trans
          (le_csSup (hbdd.mono (Set.image_subset_range L _)) ⟨x₀, hx₀, rfl⟩)
    exact (possSetReal_le_iff hbdd hs0).mpr fun x hx ↦
      le_csSup (hbdd.mono (Set.image_subset_range L _)) ⟨x, hx, rfl⟩
  · rcases ({x | T x = t} : Set X).eq_empty_or_nonempty with hemp | hne
    · simp [hemp, profileLikelihoodReal_def, possPushforwardReal_nonneg T h0 hbdd t]
    · refine csSup_le (hne.image L) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [profileLikelihoodReal_def, possPushforwardReal_def]
      exact le_possSetReal hbdd hx

/-- Marginal fiber-supremum identity for bounded nonnegative real likelihood profiles:
`marginalProfileLikelihoodReal L x₁ = sSup (L '' {x | x.1 = x₁})`. -/
theorem marginalProfileLikelihoodReal_eq_sSup_fiber {X₁ X₂ : Type*}
    {L : X₁ × X₂ → ℝ} (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (x₁ : X₁) :
    marginalProfileLikelihoodReal L x₁ = sSup (L '' {x : X₁ × X₂ | x.1 = x₁}) := by
  rw [marginalProfileLikelihoodReal_def, marginalPossibilityFstReal_def,
    ← profileLikelihoodReal_def]
  exact profileLikelihoodReal_eq_sSup_fiber Prod.fst h0 hbdd x₁

/-- Unconditional `ℝ≥0∞` delta-supremum identity for general parameter maps `T`:
`profileLikelihood T L t = sSup (Set.range fun x ↦ diracIndicator (t - T x) * L x)`. -/
theorem profileLikelihood_eq_sup_diracIndicator {X Y : Type*} [AddGroup Y]
    (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    profileLikelihood T L t = sSup (Set.range fun x ↦ diracIndicator (t - T x) * L x) := by
  rw [profileLikelihood_def, possPushforward_eq_supIntegral_sub_eq_zero, supIntegral_def]
  rfl

/-- Unconditional `ℝ≥0∞` fiber-supremum identity:
`profileLikelihood T L t = sSup (L '' {x | T x = t})`. -/
theorem profileLikelihood_eq_sSup_fiber {X Y : Type*} (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    profileLikelihood T L t = sSup (L '' {x | T x = t}) :=
  profileLikelihood_apply T L t

/-- Delta-supremum identity for bounded nonnegative real likelihood profiles along an arbitrary
parameter transformation `T : X → Y`:
`profileLikelihoodReal T L t = sSup (Set.range fun x ↦ diracDeltaReal (t - T x) * L x)`. -/
theorem profileLikelihoodReal_eq_sup_diracDeltaReal {X Y : Type*} [AddGroup Y]
    (T : X → Y) {L : X → ℝ} (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    profileLikelihoodReal T L t =
      sSup (Set.range fun x ↦ diracDeltaReal (t - T x) * L x) := by
  rw [profileLikelihoodReal_def,
    possPushforwardReal_eq_supIntegralReal_sub_eq_zero T h0 hbdd, supIntegralReal_def]
  rfl

/-- Closure of `ℝ≥0∞` possibility distributions under profiling along any map `T : X → Y`. -/
theorem isPossibilityDist_profileLikelihood {X Y : Type*} {L : X → ℝ≥0∞}
    (hL : IsPossibilityDist L) (T : X → Y) :
    IsPossibilityDist (profileLikelihood T L) :=
  hL.possPushforward T

/-- **Main closure theorem**: profiling a normalized real possibility distribution `L` along any
(not necessarily injective) parameter map `T : X → Y` yields a normalized real possibility
distribution `profileLikelihoodReal T L`. -/
theorem isRealPossibilityDist_profileLikelihoodReal {X Y : Type*} {L : X → ℝ}
    (hL : IsRealPossibilityDist L) (T : X → Y) :
    IsRealPossibilityDist (profileLikelihoodReal T L) :=
  hL.possPushforwardReal T

/-- Marginal profiling over nuisance parameters preserves `IsRealPossibilityDist`. -/
theorem isRealPossibilityDist_marginalProfileLikelihoodReal {X₁ X₂ : Type*} {L : X₁ × X₂ → ℝ}
    (hL : IsRealPossibilityDist L) :
    IsRealPossibilityDist (marginalProfileLikelihoodReal L) :=
  hL.possPushforwardReal Prod.fst

/-- For any normalized real possibility distribution `L : X → ℝ` and map `T : X → Y`, the set
function `possSetReal (profileLikelihoodReal T L)` satisfies all axioms of an elementary
possibility measure (`IsPossibilityMeasure`). -/
theorem isPossibilityMeasure_possSetReal_profileLikelihoodReal {X Y : Type*} {L : X → ℝ}
    (hL : IsRealPossibilityDist L) (T : X → Y) :
    IsPossibilityMeasure (possSetReal (profileLikelihoodReal T L)) :=
  (isRealPossibilityDist_profileLikelihoodReal hL T).isPossibilityMeasure_possSetReal

/-- Commutation between set-level preimage pushforward and point-level profile likelihood:
`possSetReal (profileLikelihoodReal T L) B = possSetReal L (T ⁻¹' B)`. -/
theorem possSetReal_profileLikelihoodReal_eq_preimage {X Y : Type*} (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (B : Set Y) :
    possSetReal (profileLikelihoodReal T L) B = possSetReal L (T ⁻¹' B) :=
  possSetReal_possPushforwardReal T h0 hbdd B

/-- Transitivity (iterated profiling consistency) of `profileLikelihoodReal` under composition of
parameter maps `S ∘ T`. -/
theorem profileLikelihoodReal_comp {X Y Z : Type*} (S : Y → Z) (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) :
    profileLikelihoodReal (S ∘ T) L = profileLikelihoodReal S (profileLikelihoodReal T L) :=
  possPushforwardReal_comp S T h0 hbdd

end ProfileLikelihoodSection4

/-! ### 4. Section 7.5: Set-valued composite likelihood and active inequality constraints -/

section SetProfileLikelihoodSection75

/-- Set-valued composite likelihood `L_p(A) := possSetReal L A = sSup (L '' A)`. -/
noncomputable def setProfileLikelihoodReal {X : Type*} (L : X → ℝ) (A : Set X) : ℝ :=
  possSetReal L A

/-- Definitional unfolding of `setProfileLikelihoodReal`. -/
theorem setProfileLikelihoodReal_def {X : Type*} (L : X → ℝ) (A : Set X) :
    setProfileLikelihoodReal L A = possSetReal L A := rfl

/-- Explicit supremum evaluation `setProfileLikelihoodReal L A = sSup (L '' A)`. -/
theorem setProfileLikelihoodReal_apply {X : Type*} (L : X → ℝ) (A : Set X) :
    setProfileLikelihoodReal L A = sSup (L '' A) :=
  possSetReal_apply L A

/-- Evaluating `setProfileLikelihoodReal L` on an equality constraint fiber `{x | T x = t}`
recovers `profileLikelihoodReal T L t` for bounded nonnegative `L`. -/
theorem setProfileLikelihoodReal_fiber_eq {X Y : Type*} (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    setProfileLikelihoodReal L {x | T x = t} = profileLikelihoodReal T L t :=
  (setProfileLikelihoodReal_apply L {x | T x = t}).trans
    (profileLikelihoodReal_eq_sSup_fiber T h0 hbdd t).symm

/-- Sublevel inequality-constraint reduction: on a preordered target space `Y`, the composite
likelihood of `{x | T x ≤ t}` equals the composite likelihood of `Set.Iic t` under
`profileLikelihoodReal T L`. -/
theorem setProfileLikelihoodReal_sublevel_eq {X Y : Type*} [Preorder Y]
    (T : X → Y) {L : X → ℝ} (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    setProfileLikelihoodReal L {x | T x ≤ t} =
      setProfileLikelihoodReal (profileLikelihoodReal T L) (Set.Iic t) :=
  possSetReal_preimage_Iic T h0 hbdd t

/-- Active-boundary inequality reduction: if a constrained maximizer `x₀` of `L` on
`{x | T x ≤ t}` satisfies the active equality constraint `T x₀ = t`, then the composite sublevel
likelihood reduces to the equality-constrained profile likelihood `profileLikelihoodReal T L t`. -/
theorem setProfileLikelihoodReal_sublevel_eq_profileLikelihoodReal_of_active
    {X Y : Type*} [Preorder Y] (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L))
    {t : Y} {x₀ : X} (hmax : IsMaxOn L {x | T x ≤ t} x₀) (hact : T x₀ = t) :
    setProfileLikelihoodReal L {x | T x ≤ t} = profileLikelihoodReal T L t :=
  possSetReal_preimage_Iic_eq_possPushforwardReal_of_isMaxOn T h0 hbdd hmax hact

end SetProfileLikelihoodSection75

/-! ### 5. Continuous multiparameter bivariate Gaussian likelihood and density witnesses -/

section ContinuousGaussianWitness

/-- Normalized univariate Gaussian likelihood profile `θ₁ ↦ exp (-(y₁ - θ₁)^2 / 2)` for fixed
observation `y₁ : ℝ`. -/
noncomputable def univariateGaussianLikelihood (y₁ : ℝ) (θ₁ : ℝ) : ℝ :=
  exp (-(y₁ - θ₁) ^ 2 / 2)

/-- Normalized bivariate Gaussian likelihood profile
`θ ↦ exp (-((y.1 - θ.1)^2 + (y.2 - θ.2)^2) / 2)` on `ℝ × ℝ` for fixed data `y : ℝ × ℝ`. -/
noncomputable def bivariateGaussianLikelihood (y : ℝ × ℝ) (θ : ℝ × ℝ) : ℝ :=
  exp (-((y.1 - θ.1) ^ 2 + (y.2 - θ.2) ^ 2) / 2)

/-- Strict positivity of `bivariateGaussianLikelihood y θ`. -/
theorem bivariateGaussianLikelihood_pos (y θ : ℝ × ℝ) :
    0 < bivariateGaussianLikelihood y θ :=
  exp_pos _

/-- Unit upper bound `bivariateGaussianLikelihood y θ ≤ 1`. -/
theorem bivariateGaussianLikelihood_le_one (y θ : ℝ × ℝ) :
    bivariateGaussianLikelihood y θ ≤ 1 := by
  rw [bivariateGaussianLikelihood, ← exp_zero, exp_le_exp]
  have hsq : 0 ≤ (y.1 - θ.1) ^ 2 + (y.2 - θ.2) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- At the maximum-likelihood estimate `θ = y`, `bivariateGaussianLikelihood y y = 1`. -/
@[simp] theorem bivariateGaussianLikelihood_self (y : ℝ × ℝ) :
    bivariateGaussianLikelihood y y = 1 := by
  simp [bivariateGaussianLikelihood]

/-- For every fixed observation `y : ℝ × ℝ`, `bivariateGaussianLikelihood y` is a normalized real
possibility distribution on `ℝ × ℝ`. -/
theorem isRealPossibilityDist_bivariateGaussianLikelihood (y : ℝ × ℝ) :
    IsRealPossibilityDist (bivariateGaussianLikelihood y) := by
  have hbdd : BddAbove (Set.range (bivariateGaussianLikelihood y)) :=
    ⟨1, by rintro _ ⟨θ, rfl⟩; exact bivariateGaussianLikelihood_le_one y θ⟩
  refine ⟨fun θ ↦ (bivariateGaussianLikelihood_pos y θ).le, hbdd, ?_⟩
  apply le_antisymm
  · refine csSup_le ⟨1, ⟨y, bivariateGaussianLikelihood_self y⟩⟩ ?_
    rintro _ ⟨θ, rfl⟩
    exact bivariateGaussianLikelihood_le_one y θ
  · exact (bivariateGaussianLikelihood_self y).symm ▸ le_csSup hbdd ⟨y, rfl⟩

/-- Profiling `bivariateGaussianLikelihood y` over the second parameter `θ₂` yields the exact
`univariateGaussianLikelihood y.1`. -/
theorem marginalProfileLikelihoodReal_bivariateGaussianLikelihood (y : ℝ × ℝ) :
    marginalProfileLikelihoodReal (bivariateGaussianLikelihood y) =
      univariateGaussianLikelihood y.1 := by
  ext θ₁
  rw [marginalProfileLikelihoodReal_apply]
  have hle : ∀ θ₂ : ℝ,
      bivariateGaussianLikelihood y (θ₁, θ₂) ≤ univariateGaussianLikelihood y.1 θ₁ := by
    intro θ₂
    rw [bivariateGaussianLikelihood, univariateGaussianLikelihood, exp_le_exp]
    have hsq : 0 ≤ (y.2 - θ₂) ^ 2 := sq_nonneg _
    linarith
  have hatt : bivariateGaussianLikelihood y (θ₁, y.2) = univariateGaussianLikelihood y.1 θ₁ := by
    simp [bivariateGaussianLikelihood, univariateGaussianLikelihood]
  have hbdd : BddAbove (Set.range fun θ₂ ↦ bivariateGaussianLikelihood y (θ₁, θ₂)) :=
    ⟨univariateGaussianLikelihood y.1 θ₁, by rintro _ ⟨θ₂, rfl⟩; exact hle θ₂⟩
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨y.2, rfl⟩⟩ ?_
    rintro _ ⟨θ₂, rfl⟩
    exact hle θ₂
  · exact hatt ▸ le_csSup hbdd ⟨y.2, rfl⟩

/-- The marginal profile likelihood of `bivariateGaussianLikelihood y` is a normalized real
possibility distribution on `ℝ`. -/
theorem isRealPossibilityDist_marginalProfileLikelihoodReal_bivariateGaussianLikelihood
    (y : ℝ × ℝ) :
    IsRealPossibilityDist (marginalProfileLikelihoodReal (bivariateGaussianLikelihood y)) :=
  isRealPossibilityDist_marginalProfileLikelihoodReal
    (isRealPossibilityDist_bivariateGaussianLikelihood y)

/-- Univariate standard normal probability density `(√(2π))⁻¹ * exp (-x^2 / 2)` on `ℝ`. -/
noncomputable def univariateStdNormalPDF (x : ℝ) : ℝ :=
  (sqrt (2 * π))⁻¹ * exp (-x ^ 2 / 2)

/-- Bivariate standard normal probability density on `ℝ × ℝ` as the product of independent
standard normal marginals. -/
noncomputable def bivariateStdNormalPDF (x : ℝ × ℝ) : ℝ :=
  univariateStdNormalPDF x.1 * univariateStdNormalPDF x.2

/-- Joint radial formula `bivariateStdNormalPDF x = (2 * π)⁻¹ * exp (-(x.1^2 + x.2^2) / 2)`. -/
theorem bivariateStdNormalPDF_eq (x : ℝ × ℝ) :
    bivariateStdNormalPDF x = (2 * π)⁻¹ * exp (-(x.1 ^ 2 + x.2 ^ 2) / 2) := by
  have h2pi : 0 ≤ 2 * π := by positivity
  have hexp : (-x.1 ^ 2 / 2) + (-x.2 ^ 2 / 2) = -(x.1 ^ 2 + x.2 ^ 2) / 2 := by ring
  calc bivariateStdNormalPDF x
      = ((sqrt (2 * π))⁻¹ * (sqrt (2 * π))⁻¹) * (exp (-x.1 ^ 2 / 2) * exp (-x.2 ^ 2 / 2)) := by
          unfold bivariateStdNormalPDF univariateStdNormalPDF; ring
    _ = (sqrt (2 * π) * sqrt (2 * π))⁻¹ * exp ((-x.1 ^ 2 / 2) + (-x.2 ^ 2 / 2)) := by
          rw [← mul_inv, ← exp_add]
    _ = (2 * π)⁻¹ * exp (-(x.1 ^ 2 + x.2 ^ 2) / 2) := by
          rw [mul_self_sqrt h2pi, hexp]

/-- The univariate standard normal density integrates to `1` over `ℝ`. -/
theorem integral_univariateStdNormalPDF : ∫ x : ℝ, univariateStdNormalPDF x = 1 := by
  have hrew : (fun x : ℝ ↦ exp (-x ^ 2 / 2)) = fun x : ℝ ↦ exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; congr 1; ring
  have hdiv : π / (1 / 2 : ℝ) = 2 * π := by ring
  have hsqrt_ne : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  unfold univariateStdNormalPDF
  rw [integral_const_mul, hrew, integral_gaussian (1 / 2 : ℝ), hdiv, inv_mul_cancel₀ hsqrt_ne]

/-- Marginalizing `bivariateStdNormalPDF` over `x₂ : ℝ` recovers `univariateStdNormalPDF x₁`. -/
theorem integral_bivariateStdNormalPDF_snd (x₁ : ℝ) :
    ∫ x₂ : ℝ, bivariateStdNormalPDF (x₁, x₂) = univariateStdNormalPDF x₁ := by
  dsimp only [bivariateStdNormalPDF]
  rw [integral_const_mul, integral_univariateStdNormalPDF, mul_one]

/-- The bivariate standard normal density integrates to `1` over `ℝ × ℝ`. -/
theorem integral_bivariateStdNormalPDF : ∫ x : ℝ × ℝ, bivariateStdNormalPDF x = 1 := by
  unfold bivariateStdNormalPDF
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_univariateStdNormalPDF, one_mul]

end ContinuousGaussianWitness

end Papers.arxiv_1801_04369
