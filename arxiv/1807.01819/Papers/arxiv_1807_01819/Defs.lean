module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Klobusicky, "Renewal-scaled solutions
   of the Kolmogorov forward equation for residual times", arXiv:1807.01819,
   https://arxiv.org/abs/1807.01819. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Density
public import TauCeti.Probability.Renewal.Equation
public import TauCeti.Probability.Renewal.Excess.Basic

/-!
# Definitions and Forward Equation Derivation for `arXiv:1807.01819v3`

This module formalizes the core definitions, delayed renewal process identities, dynamical system
representation of residual times, and asymptotic expansion derivation of the Kolmogorov forward
equation from Joe Klobusicky (published as Joseph Klobusicky in `v3`), *"Renewal-scaled solutions
of the Kolmogorov forward equation for residual times"* (`arXiv:1807.01819v3`):

* Section 1 (`intro.tex:23-54`): delayed renewal process `N(τ)` (`TauCeti.Probability.renewalCount`
  / `renewalCountNat`), residual time `R(τ)` (`TauCeti.Probability.renewalExcess`), renewal density
  `α(τ)` (`renewalDensity`), explicit forward-equation solution `u(x, τ)` (`strongSolution`), and
  expected renewals `A(τ) = E[N(τ)] = ∫₀^τ α(s) ds` (`expectedRenewals`).
* Section 2.1 (`solutions.tex:1-65`): dynamical system unit-speed drift and origin-reassignment
  identities for `R(τ)` (Figure 2.1, `onespecpic.eps`) and the second-order asymptotic expansions
  `(2.1)`–`(2.3)` deriving the Kolmogorov forward equation
  `∂_τ u(x, τ) - ∂_x u(x, τ) = p(x) u(0, τ)`.
* Section 2.2 & Section 3.1 (`solutions.tex:66-75, 159-186`): classical density space `𝒞`
  (`ClassicalDensitySpace`), strong solutions (`IsStrongSolution`, Definition 1), delayed renewal
  measure `A = F₀ ∗ ∑_{i≥0} P^{*(i)}` (`delayedRenewalMeasure`, `(3.7)`), cumulative function
  `A(τ)` (`delayedRenewalCDF`), generalized inverse `f†` (`generalizedInverse`, `(3.9)`),
  intrinsic time scale `τ(t) = A†(t)` (`renewalTimeScale`, `(3.10)`), and renewal-scaled measure
  solutions `F_t` (`renewalScaledLaplace`, `renewalScaledMeasure`, `IsRenewalScaledSolution`,
  Definition 3).

## Main declarations

* `Papers.arxiv_1807_01819.ClassicalDensitySpace`
* `Papers.arxiv_1807_01819.ContinuousDensitySpace`
* `Papers.arxiv_1807_01819.L1DensitySpace`
* `Papers.arxiv_1807_01819.densityMeasure`
* `Papers.arxiv_1807_01819.IsStrongSolution`
* `Papers.arxiv_1807_01819.renewalDensity`
* `Papers.arxiv_1807_01819.strongSolution`
* `Papers.arxiv_1807_01819.expectedRenewals`
* `Papers.arxiv_1807_01819.delayedRenewalMeasure`
* `Papers.arxiv_1807_01819.delayedRenewalCDF`
* `Papers.arxiv_1807_01819.generalizedInverse`
* `Papers.arxiv_1807_01819.renewalTimeScale`
* `Papers.arxiv_1807_01819.renewalScaledLaplace`
* `Papers.arxiv_1807_01819.complexLaplaceTransform`
* `Papers.arxiv_1807_01819.complexRenewalScaledLaplace`
* `Papers.arxiv_1807_01819.renewalScaledMeasure`
* `Papers.arxiv_1807_01819.IsRenewalScaledSolution`
* `Papers.arxiv_1807_01819.asymptotic_prob_interval`
* `Papers.arxiv_1807_01819.asymptotic_prob_eventA`
* `Papers.arxiv_1807_01819.asymptotic_prob_eventB`
* `Papers.arxiv_1807_01819.kolmogorov_forward_eq_of_asymptotic_balance`
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Classical and Continuous Holding-Time Density Spaces -/

/-- The classical density space `𝒞` on `ℝ⁺ = [0, ∞)` (`solutions.tex:70`, Eq. `(2.4)`):
`𝒞 = {u ∈ C¹(ℝ⁺) ∩ L¹(ℝ⁺) : u > 0, ‖u‖₁ = 1, u(x) → 0 as x → ∞}`. -/
def ClassicalDensitySpace : Set (ℝ → ℝ) :=
  {u | ContDiffOn ℝ 1 u (Ici 0) ∧
    IntegrableOn u (Ici 0) volume ∧
    (∀ x ≥ 0, 0 < u x) ∧
    (∫ x in Ici (0 : ℝ), u x) = 1 ∧
    Tendsto u atTop (𝓝 0)}

theorem ClassicalDensitySpace_def :
    ClassicalDensitySpace =
      {u : ℝ → ℝ | ContDiffOn ℝ 1 u (Ici 0) ∧
        IntegrableOn u (Ici 0) volume ∧
        (∀ x ≥ 0, 0 < u x) ∧
        (∫ x in Ici (0 : ℝ), u x) = 1 ∧
        Tendsto u atTop (𝓝 0)} := by rfl

theorem mem_ClassicalDensitySpace_iff {u : ℝ → ℝ} :
    u ∈ ClassicalDensitySpace ↔
      ContDiffOn ℝ 1 u (Ici 0) ∧
      IntegrableOn u (Ici 0) volume ∧
      (∀ x ≥ 0, 0 < u x) ∧
      (∫ x in Ici (0 : ℝ), u x) = 1 ∧
      Tendsto u atTop (𝓝 0) := by rfl

/-- Space of continuous probability densities on `ℝ⁺ = [0, ∞)`, capturing continuous holding time
densities `p(x) ∈ C(ℝ⁺)` in Theorem 2 (`solutions.tex:120`). -/
def ContinuousDensitySpace : Set (ℝ → ℝ) :=
  {p | ContinuousOn p (Ici 0) ∧
    IntegrableOn p (Ici 0) volume ∧
    (∀ x ≥ 0, 0 ≤ p x) ∧
    (∫ x in Ici (0 : ℝ), p x) = 1}

theorem ContinuousDensitySpace_def :
    ContinuousDensitySpace =
      {p : ℝ → ℝ | ContinuousOn p (Ici 0) ∧
        IntegrableOn p (Ici 0) volume ∧
        (∀ x ≥ 0, 0 ≤ p x) ∧
        (∫ x in Ici (0 : ℝ), p x) = 1} := by rfl

theorem mem_ContinuousDensitySpace_iff {p : ℝ → ℝ} :
    p ∈ ContinuousDensitySpace ↔
      ContinuousOn p (Ici 0) ∧
      IntegrableOn p (Ici 0) volume ∧
      (∀ x ≥ 0, 0 ≤ p x) ∧
      (∫ x in Ici (0 : ℝ), p x) = 1 := by rfl

/-- Space of `L¹` probability densities on `ℝ⁺ = [0, ∞)` (`intro.tex:23`). -/
def L1DensitySpace : Set (ℝ → ℝ) :=
  {p | IntegrableOn p (Ici 0) volume ∧
    (∀ᵐ x ∂(volume.restrict (Ici 0)), 0 ≤ p x) ∧
    (∫ x in Ici (0 : ℝ), p x) = 1}

theorem L1DensitySpace_def :
    L1DensitySpace =
      {p : ℝ → ℝ | IntegrableOn p (Ici 0) volume ∧
        (∀ᵐ x ∂(volume.restrict (Ici 0)), 0 ≤ p x) ∧
        (∫ x in Ici (0 : ℝ), p x) = 1} := by rfl

theorem mem_L1DensitySpace_iff {p : ℝ → ℝ} :
    p ∈ L1DensitySpace ↔
      IntegrableOn p (Ici 0) volume ∧
      (∀ᵐ x ∂(volume.restrict (Ici 0)), 0 ≤ p x) ∧
      (∫ x in Ici (0 : ℝ), p x) = 1 := by rfl

theorem ContinuousDensitySpace.l1DensitySpace {p : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) : p ∈ L1DensitySpace :=
  ⟨hp.2.1, ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ hp.2.2.1 x hx, hp.2.2.2⟩

theorem ClassicalDensitySpace.continuousDensitySpace {u : ℝ → ℝ}
    (hu : u ∈ ClassicalDensitySpace) : u ∈ ContinuousDensitySpace :=
  ⟨hu.1.continuousOn, hu.2.1, fun x hx ↦ (hu.2.2.1 x hx).le, hu.2.2.2.1⟩

/-- The measure on `ℝ≥0` with density `g : ℝ → ℝ` with respect to Lebesgue measure `nnvolume` on
`ℝ⁺ = [0, ∞)` (`solutions.tex:130`, `G(dx) = g(x) dx`). -/
noncomputable def densityMeasure (g : ℝ → ℝ) : Measure ℝ≥0 :=
  nnvolume.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (g x))

theorem densityMeasure_def (g : ℝ → ℝ) :
    densityMeasure g = nnvolume.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (g x)) := by rfl

@[simp]
theorem densityMeasure_apply (g : ℝ → ℝ) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    densityMeasure g s = ∫⁻ x in s, ENNReal.ofReal (g x) ∂nnvolume :=
  withDensity_apply _ hs

/-! ## Strong Solutions, Renewal Density, and Explicit Formula -/

/-- Partial derivative with respect to spatial variable `x ∈ ℝ⁺` on `[0, ∞)`. -/
noncomputable def partialX (u : ℝ → ℝ → ℝ) (x τ : ℝ) : ℝ :=
  derivWithin (fun x' ↦ u x' τ) (Ici 0) x

theorem partialX_def (u : ℝ → ℝ → ℝ) (x τ : ℝ) :
    partialX u x τ = derivWithin (fun x' ↦ u x' τ) (Ici 0) x := by rfl

theorem partialX_apply (u : ℝ → ℝ → ℝ) (x τ : ℝ) :
    partialX u x τ = derivWithin (fun x' ↦ u x' τ) (Ici 0) x := by rfl

/-- Partial derivative with respect to time variable `τ ∈ ℝ⁺` on `[0, ∞)`. -/
noncomputable def partialTau (u : ℝ → ℝ → ℝ) (x τ : ℝ) : ℝ :=
  derivWithin (fun τ' ↦ u x τ') (Ici 0) τ

theorem partialTau_def (u : ℝ → ℝ → ℝ) (x τ : ℝ) :
    partialTau u x τ = derivWithin (fun τ' ↦ u x τ') (Ici 0) τ := by rfl

theorem partialTau_apply (u : ℝ → ℝ → ℝ) (x τ : ℝ) :
    partialTau u x τ = derivWithin (fun τ' ↦ u x τ') (Ici 0) τ := by rfl

/-- **Definition 1** (`solutions.tex:72-75`): For a holding time density `p` and initial density
`u₀ ∈ 𝒞`, a function `u ∈ C¹(ℝ⁺ × ℝ⁺; ℝ⁺)` with `u(x, 0) = u₀(x)` solving the Kolmogorov forward
equation `∂_τ u(x, τ) - ∂_x u(x, τ) = p(x) u(0, τ)` (`(1.3)`) for all `x, τ ≥ 0` is a
**strong solution**. -/
def IsStrongSolution (p u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  u₀ ∈ ClassicalDensitySpace ∧
  ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Ici 0) ∧
  (∀ x ≥ 0, ∀ τ ≥ 0, 0 ≤ u x τ) ∧
  (∀ x ≥ 0, u x 0 = u₀ x) ∧
  (∀ x ≥ 0, ∀ τ ≥ 0, partialTau u x τ - partialX u x τ = p x * u 0 τ)

theorem IsStrongSolution_def (p u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsStrongSolution p u₀ u =
      (u₀ ∈ ClassicalDensitySpace ∧
      ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Ici 0) ∧
      (∀ x ≥ 0, ∀ τ ≥ 0, 0 ≤ u x τ) ∧
      (∀ x ≥ 0, u x 0 = u₀ x) ∧
      (∀ x ≥ 0, ∀ τ ≥ 0, partialTau u x τ - partialX u x τ = p x * u 0 τ)) := by rfl

theorem isStrongSolution_iff {p u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsStrongSolution p u₀ u ↔
      u₀ ∈ ClassicalDensitySpace ∧
      ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Ici 0) ∧
      (∀ x ≥ 0, ∀ τ ≥ 0, 0 ≤ u x τ) ∧
      (∀ x ≥ 0, u x 0 = u₀ x) ∧
      (∀ x ≥ 0, ∀ τ ≥ 0, partialTau u x τ - partialX u x τ = p x * u 0 τ) := by rfl

/-- The renewal density `α(τ) = (u₀ ∗ ∑_{i=0}^∞ p^{*(i)})(τ)` (`intro.tex:47`, Eq. `(1.5)`, and
`solutions.tex:115`, Eq. `(2.11)`), defined via `TauCeti.Probability.renewalConv` against the
renewal measure `(densityMeasure p).renewalMeasure = ∑_{i=0}^∞ (densityMeasure p)^{*(i)}`. -/
noncomputable def renewalDensity (p u₀ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if 0 ≤ τ then renewalConv (fun s : ℝ≥0 ↦ u₀ s) (densityMeasure p).renewalMeasure τ.toNNReal else 0

theorem renewalDensity_def (p u₀ : ℝ → ℝ) (τ : ℝ) :
    renewalDensity p u₀ τ =
      if 0 ≤ τ then
        renewalConv (fun s : ℝ≥0 ↦ u₀ s) (densityMeasure p).renewalMeasure τ.toNNReal
      else 0 := by rfl

@[simp]
theorem renewalDensity_of_nonneg (p u₀ : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    renewalDensity p u₀ τ =
      renewalConv (fun s : ℝ≥0 ↦ u₀ s) (densityMeasure p).renewalMeasure τ.toNNReal := by
  simp [renewalDensity_def, hτ]

theorem renewalDensity_coe (p u₀ : ℝ → ℝ) (τ : ℝ≥0) :
    renewalDensity p u₀ (τ : ℝ) =
      renewalConv (fun s : ℝ≥0 ↦ u₀ s) (densityMeasure p).renewalMeasure τ := by
  simp

@[simp]
theorem renewalDensity_of_neg (p u₀ : ℝ → ℝ) {τ : ℝ} (hτ : τ < 0) :
    renewalDensity p u₀ τ = 0 := by
  simp [renewalDensity_def, hτ.not_ge]

/-- The explicit solution formula `(1.4)` (`intro.tex:43` and `solutions.tex:120`):
`u(x, τ) = u₀(x + τ) + ∫₀^τ p(x + τ - s) α(s) ds`. -/
noncomputable def strongSolution (p u₀ : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  u₀ (x + τ) + ∫ s in (0 : ℝ)..τ, p (x + τ - s) * renewalDensity p u₀ s

theorem strongSolution_def (p u₀ : ℝ → ℝ) (x τ : ℝ) :
    strongSolution p u₀ x τ =
      u₀ (x + τ) + ∫ s in (0 : ℝ)..τ, p (x + τ - s) * renewalDensity p u₀ s := by rfl

theorem strongSolution_apply (p u₀ : ℝ → ℝ) (x τ : ℝ) :
    strongSolution p u₀ x τ =
      u₀ (x + τ) + ∫ s in (0 : ℝ)..τ, p (x + τ - s) * renewalDensity p u₀ s := by rfl

@[simp]
theorem strongSolution_zero_right (p u₀ : ℝ → ℝ) (x : ℝ) :
    strongSolution p u₀ x 0 = u₀ x := by
  simp [strongSolution_def]

/-- Expected renewals `A(τ) = ∫₀^τ α(s) ds` (`intro.tex:53`, Eq. `(1.6)`, and
`solutions.tex:136`). -/
noncomputable def expectedRenewals (p u₀ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, renewalDensity p u₀ s

theorem expectedRenewals_def (p u₀ : ℝ → ℝ) (τ : ℝ) :
    expectedRenewals p u₀ τ = ∫ s in (0 : ℝ)..τ, renewalDensity p u₀ s := by rfl

theorem expectedRenewals_apply (p u₀ : ℝ → ℝ) (τ : ℝ) :
    expectedRenewals p u₀ τ = ∫ s in (0 : ℝ)..τ, renewalDensity p u₀ s := by rfl

@[simp]
theorem expectedRenewals_zero (p u₀ : ℝ → ℝ) :
    expectedRenewals p u₀ 0 = 0 := by
  simp [expectedRenewals_def]

/-! ## Delayed Renewal Measure, Generalized Inverse, and Renewal-Scaled Solutions -/

/-- The delayed renewal measure `A = F₀ ∗ ∑_{i=0}^∞ P^{*(i)}` on `ℝ≥0` (`solutions.tex:163`,
Eq. `(3.7)`), where `P.renewalMeasure = ∑_{i=0}^∞ P^{*(i)}`. -/
noncomputable def delayedRenewalMeasure (P F₀ : Measure ℝ≥0) : Measure ℝ≥0 :=
  F₀ ∗ P.renewalMeasure

theorem delayedRenewalMeasure_def (P F₀ : Measure ℝ≥0) :
    delayedRenewalMeasure P F₀ = F₀ ∗ P.renewalMeasure := by rfl

theorem delayedRenewalMeasure_apply_eq (P F₀ : Measure ℝ≥0) :
    delayedRenewalMeasure P F₀ = F₀ ∗ P.renewalMeasure := by rfl

/-- The cumulative function `A(τ) = A([0, τ])` of the delayed renewal measure
`A = F₀ ∗ ∑_{i=0}^∞ P^{*(i)}` (`solutions.tex:163-181`), extended by `0` for `τ < 0`. -/
noncomputable def delayedRenewalCDF (P F₀ : Measure ℝ≥0) (τ : ℝ) : ℝ :=
  if 0 ≤ τ then (delayedRenewalMeasure P F₀).real (Iic τ.toNNReal) else 0

theorem delayedRenewalCDF_def (P F₀ : Measure ℝ≥0) (τ : ℝ) :
    delayedRenewalCDF P F₀ τ =
      if 0 ≤ τ then (delayedRenewalMeasure P F₀).real (Iic τ.toNNReal) else 0 := by rfl

@[simp]
theorem delayedRenewalCDF_of_nonneg (P F₀ : Measure ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    delayedRenewalCDF P F₀ τ = (delayedRenewalMeasure P F₀).real (Iic τ.toNNReal) := by
  simp [delayedRenewalCDF_def, hτ]

theorem delayedRenewalCDF_coe (P F₀ : Measure ℝ≥0) (τ : ℝ≥0) :
    delayedRenewalCDF P F₀ (τ : ℝ) = (delayedRenewalMeasure P F₀).real (Iic τ) := by
  simp

@[simp]
theorem delayedRenewalCDF_of_neg (P F₀ : Measure ℝ≥0) {τ : ℝ} (hτ : τ < 0) :
    delayedRenewalCDF P F₀ τ = 0 := by
  simp [delayedRenewalCDF_def, hτ.not_ge]

/-- The generalized inverse `f† : ℝ → ℝ` of a nondecreasing function `f : ℝ → ℝ` on `ℝ⁺ = [0, ∞)`
(`solutions.tex:176`, Eq. `(3.9)`):
`f†(q) = inf {s ∈ ℝ⁺ | f(s) > q}`. -/
noncomputable def generalizedInverse (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ q < f s}

theorem generalizedInverse_def (f : ℝ → ℝ) (q : ℝ) :
    generalizedInverse f q = sInf {s : ℝ | 0 ≤ s ∧ q < f s} := by rfl

theorem generalizedInverse_apply (f : ℝ → ℝ) (q : ℝ) :
    generalizedInverse f q = sInf {s : ℝ | 0 ≤ s ∧ q < f s} := by rfl

/-- The intrinsic renewal time scale `τ(t) = A†(t)` (`solutions.tex:180`, Eq. `(3.10)`). -/
noncomputable def renewalTimeScale (P F₀ : Measure ℝ≥0) (t : ℝ) : ℝ :=
  generalizedInverse (delayedRenewalCDF P F₀) t

theorem renewalTimeScale_def (P F₀ : Measure ℝ≥0) (t : ℝ) :
    renewalTimeScale P F₀ t = generalizedInverse (delayedRenewalCDF P F₀) t := by rfl

theorem renewalTimeScale_apply (P F₀ : Measure ℝ≥0) (t : ℝ) :
    renewalTimeScale P F₀ t = generalizedInverse (delayedRenewalCDF P F₀) t := by rfl

/-- The renewal-scaled Laplace transform formula `(3.6)` (`solutions.tex:155`):
`F̄_t(q) = (1 - P̄(q)) ∫_t^∞ e^{q(τ(t) - τ(s))} ds` for `q > 0` (and `1` at `q ≤ 0`). -/
noncomputable def renewalScaledLaplace (P F₀ : Measure ℝ≥0) (t q : ℝ) : ℝ :=
  if 0 < q then
    (1 - laplaceTransform P q) *
      ∫ s in Ici t, Real.exp (q * (renewalTimeScale P F₀ t - renewalTimeScale P F₀ s))
  else 1

theorem renewalScaledLaplace_def (P F₀ : Measure ℝ≥0) (t q : ℝ) :
    renewalScaledLaplace P F₀ t q =
      if 0 < q then
        (1 - laplaceTransform P q) *
          ∫ s in Ici t, Real.exp (q * (renewalTimeScale P F₀ t - renewalTimeScale P F₀ s))
      else 1 := by rfl

@[simp]
theorem renewalScaledLaplace_of_pos (P F₀ : Measure ℝ≥0) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    renewalScaledLaplace P F₀ t q =
      (1 - laplaceTransform P q) *
        ∫ s in Ici t, Real.exp (q * (renewalTimeScale P F₀ t - renewalTimeScale P F₀ s)) := by
  simp [renewalScaledLaplace_def, hq]

@[simp]
theorem renewalScaledLaplace_of_nonpos (P F₀ : Measure ℝ≥0) (t : ℝ) {q : ℝ} (hq : q ≤ 0) :
    renewalScaledLaplace P F₀ t q = 1 := by
  simp [renewalScaledLaplace_def, hq.not_gt]

theorem renewalScaledLaplace_zero (P F₀ : Measure ℝ≥0) (t : ℝ) :
    renewalScaledLaplace P F₀ t 0 = 1 := by
  simp

/-- The renewal-scaled measure `F_t` on `ℝ≥0` defined via its Laplace transform `(3.6)`
(`solutions.tex:155, 184-186`, Definition 3) using the Hausdorff–Bernstein–Widder representing
measure `TauCeti.bernsteinMeasure`. -/
noncomputable def renewalScaledMeasure (P F₀ : Measure ℝ≥0) (t : ℝ) : Measure ℝ≥0 :=
  bernsteinMeasure (renewalScaledLaplace P F₀ t)

theorem renewalScaledMeasure_def (P F₀ : Measure ℝ≥0) (t : ℝ) :
    renewalScaledMeasure P F₀ t = bernsteinMeasure (renewalScaledLaplace P F₀ t) := by rfl

instance instIsFiniteMeasureRenewalScaledMeasure (P F₀ : Measure ℝ≥0) (t : ℝ) :
    IsFiniteMeasure (renewalScaledMeasure P F₀ t) := by
  rw [renewalScaledMeasure_def]
  infer_instance

/-- **Definition 3** (`solutions.tex:184-186`): For a holding time measure `P ∈ 𝒫(ℝ⁺)`, a family
`(F₀, t) ↦ F_t ∈ 𝒫(ℝ⁺)` is a **renewal-scaled solution** to `(1.3)` if for every `q > 0`, the
Laplace transform `F̄_t(q)` satisfies `(3.6)`:
`F̄_t(q) = (1 - P̄(q)) ∫_t^∞ e^{q(τ(t) - τ(s))} ds`, where `A` and `τ(t) = A†(t)` are given by
`(3.7)` and `(3.10)`. -/
def IsRenewalScaledSolution (P F₀ : Measure ℝ≥0) (F : ℝ → Measure ℝ≥0) : Prop :=
  IsProbabilityMeasure P ∧
  IsProbabilityMeasure F₀ ∧
  (∀ t ≥ 0, IsProbabilityMeasure (F t)) ∧
  (∀ t ≥ 0, ∀ q > 0, laplaceTransform (F t) q =
    (1 - laplaceTransform P q) *
      ∫ s in Ici t, Real.exp (q * (renewalTimeScale P F₀ t - renewalTimeScale P F₀ s)))

theorem IsRenewalScaledSolution_def (P F₀ : Measure ℝ≥0) (F : ℝ → Measure ℝ≥0) :
    IsRenewalScaledSolution P F₀ F =
      (IsProbabilityMeasure P ∧
      IsProbabilityMeasure F₀ ∧
      (∀ t ≥ 0, IsProbabilityMeasure (F t)) ∧
      (∀ t ≥ 0, ∀ q > 0, laplaceTransform (F t) q =
        (1 - laplaceTransform P q) *
          ∫ s in Ici t, Real.exp (q * (renewalTimeScale P F₀ t - renewalTimeScale P F₀ s)))) := by
  rfl

theorem isRenewalScaledSolution_iff {P F₀ : Measure ℝ≥0} {F : ℝ → Measure ℝ≥0} :
    IsRenewalScaledSolution P F₀ F ↔
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure F₀ ∧
      (∀ t ≥ 0, IsProbabilityMeasure (F t)) ∧
      (∀ t ≥ 0, ∀ q > 0, laplaceTransform (F t) q =
        (1 - laplaceTransform P q) *
          ∫ s in Ici t, Real.exp (q * (renewalTimeScale P F₀ t - renewalTimeScale P F₀ s))) := by
  rfl

/-- Complex Laplace transform `Ḡ(q) = ∫₀^∞ e^{-qx} G(dx)` for `q ∈ ℂ`
(`solutions.tex:83, 127`, Eq. `(3.1)`). -/
noncomputable def complexLaplaceTransform (μ : Measure ℝ≥0) (q : ℂ) : ℂ :=
  ∫ x : ℝ≥0, Complex.exp (-q * (x : ℂ)) ∂μ

theorem complexLaplaceTransform_def (μ : Measure ℝ≥0) (q : ℂ) :
    complexLaplaceTransform μ q = ∫ x : ℝ≥0, Complex.exp (-q * (x : ℂ)) ∂μ := by rfl

theorem complexLaplaceTransform_ofReal (μ : Measure ℝ≥0) (q : ℝ) :
    complexLaplaceTransform μ (q : ℂ) = (laplaceTransform μ q : ℂ) := by
  rw [complexLaplaceTransform_def, laplaceTransform_apply]
  have hrew : (fun x : ℝ≥0 ↦ Complex.exp (-(q : ℂ) * (x : ℂ))) =
      fun x : ℝ≥0 ↦ (Real.exp (-(q * (x : ℝ))) : ℂ) := by
    ext x
    rw [show -(q : ℂ) * (x : ℂ) = ((-(q * (x : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  rw [hrew, integral_complex_ofReal]

/-- Complex renewal-scaled Laplace transform formula `(3.6)` for `q ∈ ℂ` with `Re(q) > 0`
(`solutions.tex:127, 155`):
`F̄_t(q) = (1 - P̄(q)) ∫_t^∞ e^{q(τ(t) - τ(s))} ds`. -/
noncomputable def complexRenewalScaledLaplace (P F₀ : Measure ℝ≥0) (t : ℝ) (q : ℂ) : ℂ :=
  if 0 < q.re then
    (1 - complexLaplaceTransform P q) *
      ∫ s in Ici t,
        Complex.exp (q * ((renewalTimeScale P F₀ t - renewalTimeScale P F₀ s : ℝ) : ℂ))
  else 1

theorem complexRenewalScaledLaplace_def (P F₀ : Measure ℝ≥0) (t : ℝ) (q : ℂ) :
    complexRenewalScaledLaplace P F₀ t q =
      if 0 < q.re then
        (1 - complexLaplaceTransform P q) *
          ∫ s in Ici t,
            Complex.exp (q * ((renewalTimeScale P F₀ t - renewalTimeScale P F₀ s : ℝ) : ℂ))
      else 1 := by rfl

theorem complexRenewalScaledLaplace_ofReal (P F₀ : Measure ℝ≥0) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    complexRenewalScaledLaplace P F₀ t (q : ℂ) = (renewalScaledLaplace P F₀ t q : ℂ) := by
  rw [complexRenewalScaledLaplace_def, renewalScaledLaplace_of_pos P F₀ t hq]
  rw [show (if 0 < (q : ℂ).re then
      (1 - complexLaplaceTransform P ↑q) *
        ∫ (s : ℝ) in Ici t,
          Complex.exp (↑q * ↑(renewalTimeScale P F₀ t - renewalTimeScale P F₀ s))
    else 1) =
      (1 - complexLaplaceTransform P ↑q) *
        ∫ (s : ℝ) in Ici t,
          Complex.exp (↑q * ↑(renewalTimeScale P F₀ t - renewalTimeScale P F₀ s)) by simp [hq],
    complexLaplaceTransform_ofReal]
  have hrew : (fun s : ℝ ↦
        Complex.exp ((q : ℂ) * ((renewalTimeScale P F₀ t - renewalTimeScale P F₀ s : ℝ) : ℂ))) =
      fun s : ℝ ↦
        (Real.exp (q * (renewalTimeScale P F₀ t - renewalTimeScale P F₀ s)) : ℂ) := by
    ext s
    rw [show (q : ℂ) * ((renewalTimeScale P F₀ t - renewalTimeScale P F₀ s : ℝ) : ℂ) =
      ((q * (renewalTimeScale P F₀ t - renewalTimeScale P F₀ s) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp]
  rw [hrew, integral_complex_ofReal]
  push_cast
  rfl

/-! ## Section 2.1: Dynamical System Representation of Residual Times (Figure 2.1) -/

/-- **Dynamical system representation of residual times: initial position and origin resets**
(`solutions.tex:15-28`, Figure 2.1):
In the random dynamical system representation of `R(τ) = renewalExcess X τ`, a particle starting at
`R(0) = X₀` (`k = 0`) and reaching the origin at renewal arrival time `S_k = ∑_{j=0}^{k-1} X_j`
(`arrival X k`) is immediately reassigned to `R(S_k) = X_k` whenever `X_k > 0`. -/
theorem renewalExcess_at_arrival_eq {Ω : Type*} (X : ℕ → Ω → ℝ≥0) (k : ℕ) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop) (hpos : 0 < X k ω) :
    renewalExcess X (arrival X k ω) ω = X k ω := by
  have hlt : arrival X k ω < arrival X (k + 1) ω := by
    rw [arrival_succ]
    exact lt_add_of_pos_right _ hpos
  have hcount : renewalCountNat X (arrival X k ω) ω = k :=
    (renewalCountNat_eq_iff hω).mpr ⟨le_rfl, hlt⟩
  rw [renewalExcess_def, hcount, arrival_succ, add_tsub_cancel_left]

/-- **Dynamical system representation of residual times: unit-speed drift toward the origin**
(`solutions.tex:19-28`, Figure 2.1):
During the `k`-th holding interval `τ ∈ [S_k, S_{k+1})`, the particle position `R(τ)` drifts toward
the origin at unit speed: `R(τ) = R(S_k) - (τ - S_k) = S_{k+1} - τ`. -/
theorem renewalExcess_drift_on_interval {Ω : Type*} (X : ℕ → Ω → ℝ≥0) (k : ℕ) (τ : ℝ≥0) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop)
    (hge : arrival X k ω ≤ τ) (hlt : τ < arrival X (k + 1) ω) :
    renewalExcess X τ ω = X k ω - (τ - arrival X k ω) := by
  have hcount : renewalCountNat X τ ω = k :=
    (renewalCountNat_eq_iff hω).mpr ⟨hge, hlt⟩
  rw [renewalExcess_def, hcount, arrival_succ, tsub_tsub_eq_add_tsub_of_le hge, add_comm]

/-! ## Section 2.1: Asymptotic Expansion Derivation of Forward Equation `(1.3)` -/

/-- **Asymptotic expansion `(2.1)`** (`solutions.tex:34-38`):
For a `C¹` density `u(x, τ)` on `ℝ⁺ × ℝ⁺`, the probability `∫_x^{x+Δx} u(y, τ) dy` that the
residual time `R(τ)` lies in `[x, x + Δx]` has the second-order Taylor expansion
`∫_x^{x+Δx} u(y, τ) dy = u(x, τ) Δx + (1/2) ∂_x u(x, τ) (Δx)² + o((Δx)²)` as `Δx → 0⁺`. -/
theorem asymptotic_prob_interval {u : ℝ → ℝ → ℝ} {x τ : ℝ} (hx : 0 ≤ x)
    (hu : ContDiffOn ℝ 1 (fun y ↦ u y τ) (Ici 0)) :
    Tendsto (fun Δx : ℝ ↦
      ((∫ y in x..(x + Δx), u y τ) -
        (u x τ * Δx + (1 / 2 : ℝ) * partialX u x τ * Δx ^ 2)) / Δx ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hcont_deriv : ContinuousWithinAt (fun y ↦ derivWithin (fun x' ↦ u x' τ) (Ici 0) y)
      (Ici 0) x :=
    (hu.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).continuousWithinAt hx
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hcont_deriv (ε / 2) hε2
  refine ⟨δ₁, hδ₁_pos, fun Δx hΔx_pos hΔx_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hΔx_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hΔx_pos] at hΔx_dist
  have hIcc_sub : uIcc x (x + Δx) ⊆ Ici 0 := by
    rw [uIcc_of_le (by linarith)]
    intro y hy
    exact hx.trans hy.1
  have hu_cont : ContinuousOn (fun y ↦ u y τ) (uIcc x (x + Δx)) :=
    hu.continuousOn.mono hIcc_sub
  have hu_int : IntervalIntegrable (fun y ↦ u y τ) volume x (x + Δx) :=
    hu_cont.intervalIntegrable
  have hderiv_at : ∀ y ∈ Icc x (x + Δx),
      HasDerivWithinAt (fun x' ↦ u x' τ) (derivWithin (fun x' ↦ u x' τ) (Ici 0) y)
        (Ici 0) y := by
    intro y hy
    exact (hu.differentiableOn one_ne_zero y (hx.trans hy.1)).hasDerivWithinAt
  have hbound : ∀ y ∈ Icc x (x + Δx),
      |derivWithin (fun x' ↦ u x' τ) (Ici 0) y - partialX u x τ| ≤ ε / 2 := by
    intro y hy
    have hy0 : y ∈ Ici 0 := hx.trans hy.1
    have hydist : dist y x < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
    exact (Real.dist_eq _ _ ▸ (hδ₁ hy0 hydist).le)
  have hlip : ∀ y ∈ Icc x (x + Δx),
      |u y τ - (u x τ + partialX u x τ * (y - x))| ≤ (ε / 2) * (y - x) := by
    intro y hy
    let g : ℝ → ℝ := fun z ↦ u z τ - (u x τ + partialX u x τ * (z - x))
    have hg_deriv : ∀ z ∈ Icc x y, HasDerivWithinAt g
        (derivWithin (fun x' ↦ u x' τ) (Ici 0) z - partialX u x τ) (Icc x y) z := by
      intro z hz
      have hz_Icc : z ∈ Icc x (x + Δx) := ⟨hz.1, hz.2.trans hy.2⟩
      have h1 : HasDerivWithinAt (fun x' ↦ u x' τ)
          (derivWithin (fun x' ↦ u x' τ) (Ici 0) z) (Icc x y) z :=
        (hderiv_at z hz_Icc).mono fun w hw ↦ hx.trans hw.1
      have h2 : HasDerivWithinAt (fun z' ↦ u x τ + partialX u x τ * (z' - x))
          (partialX u x τ) (Icc x y) z := by
        simpa using ((hasDerivAt_id z).sub_const x |>.const_mul (partialX u x τ)
          |>.const_add (u x τ)).hasDerivWithinAt
      exact h1.sub h2
    have hg_norm : ∀ z ∈ Ico x y,
        ‖derivWithin (fun x' ↦ u x' τ) (Ici 0) z - partialX u x τ‖ ≤ ε / 2 := by
      intro z hz
      rw [Real.norm_eq_abs]
      exact hbound z ⟨hz.1, hz.2.le.trans hy.2⟩
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hg_deriv hg_norm y
      ⟨hy.1, le_rfl⟩
    simpa [g, Real.norm_eq_abs] using hmvt
  have hint_linear :
      (∫ y in x..(x + Δx), (u x τ + partialX u x τ * (y - x))) =
        u x τ * Δx + (1 / 2 : ℝ) * partialX u x τ * Δx ^ 2 := by
    have h1 : (∫ y in x..(x + Δx), (u x τ + partialX u x τ * (y - x))) =
        (∫ _ in x..(x + Δx), u x τ) +
          partialX u x τ * (∫ y in x..(x + Δx), (y - x)) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((Continuous.intervalIntegrable (by fun_prop) _ _)),
        intervalIntegral.integral_const_mul]
    rw [h1, intervalIntegral.integral_const,
      intervalIntegral.integral_comp_sub_right (fun z ↦ z) x, integral_id]
    ring
  have hint_diff :
      |(∫ y in x..(x + Δx), u y τ) -
        (u x τ * Δx + (1 / 2 : ℝ) * partialX u x τ * Δx ^ 2)| ≤
        (ε / 2) * (Δx ^ 2 / 2) := by
    rw [← hint_linear, ← intervalIntegral.integral_sub hu_int
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hle : ‖∫ y in x..(x + Δx), (u y τ - (u x τ + partialX u x τ * (y - x)))‖ ≤
        ∫ y in x..(x + Δx), (ε / 2) * (y - x) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      refine Eventually.of_forall fun y hy ↦ ?_
      rw [Real.norm_eq_abs]
      exact hlip y ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun z ↦ z) x, integral_id]
    ring
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hΔx_pos)]
  have hdiv :
      |(∫ y in x..(x + Δx), u y τ) -
        (u x τ * Δx + (1 / 2 : ℝ) * partialX u x τ * Δx ^ 2)| / Δx ^ 2 ≤ ε / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hΔx_pos)]
    linarith [hint_diff, sq_pos_of_pos hΔx_pos]
  linarith

/-- **Asymptotic expansion `(2.2)`** (`solutions.tex:43-49`):
For a `C¹` density `u(x, τ)` on `ℝ⁺ × ℝ⁺` and `τ > 0`, the probability
`P(A) = ∫_{x+Δx}^{x+2Δx} u(y, τ - Δx) dy` has the second-order expansion
`u(x, τ) Δx - ∂_τ u(x, τ) (Δx)² + (3/2) ∂_x u(x, τ) (Δx)² + o((Δx)²)` as `Δx → 0⁺`. -/
theorem asymptotic_prob_eventA {u : ℝ → ℝ → ℝ} {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Ici 0)) :
    Tendsto (fun Δx : ℝ ↦
      ((∫ y in (x + Δx)..(x + 2 * Δx), u y (τ - Δx)) -
        (u x τ * Δx - partialTau u x τ * Δx ^ 2 +
          (3 / 2 : ℝ) * partialX u x τ * Δx ^ 2)) / Δx ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  have hU_unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
  have hp0 : (x, τ) ∈ S := ⟨hx, hτ.le⟩
  have hU_diff : DifferentiableOn ℝ U S := hu.differentiableOn one_ne_zero
  have hU_cont_fderiv : ContinuousOn (fderivWithin ℝ U S) S :=
    hu.continuousOn_fderivWithin hU_unique le_rfl
  let L : ℝ × ℝ →L[ℝ] ℝ := fderivWithin ℝ U S (x, τ)
  have hLx : L (1, 0) = partialX u x τ := by
    have hcomp : HasDerivWithinAt (fun x' ↦ U (x', τ)) (L (1, 0)) (Ici 0) x := by
      have h1 : HasFDerivWithinAt U L S (x, τ) := (hU_diff (x, τ) hp0).hasFDerivWithinAt
      have h2 : HasDerivWithinAt (fun x' : ℝ ↦ (x', τ)) (1, (0 : ℝ)) (Ici 0) x :=
        ((hasDerivAt_id x).hasDerivWithinAt).prodMk ((hasDerivAt_const x τ).hasDerivWithinAt)
      exact h1.comp_hasDerivWithinAt x h2 (fun x' (hx' : 0 ≤ x') ↦ (⟨hx', hτ.le⟩ : (x', τ) ∈ S))
    exact (hcomp.derivWithin (uniqueDiffOn_Ici 0 x hx)).symm
  have hLτ : L (0, 1) = partialTau u x τ := by
    have hcomp : HasDerivWithinAt (fun τ' ↦ U (x, τ')) (L (0, 1)) (Ici 0) τ := by
      have h1 : HasFDerivWithinAt U L S (x, τ) := (hU_diff (x, τ) hp0).hasFDerivWithinAt
      have h2 : HasDerivWithinAt (fun τ' : ℝ ↦ (x, τ')) ((0 : ℝ), 1) (Ici 0) τ :=
        ((hasDerivAt_const τ x).hasDerivWithinAt).prodMk ((hasDerivAt_id τ).hasDerivWithinAt)
      exact h1.comp_hasDerivWithinAt τ h2 (fun τ' (hτ' : 0 ≤ τ') ↦ (⟨hx, hτ'⟩ : (x, τ') ∈ S))
    exact (hcomp.derivWithin (uniqueDiffOn_Ici 0 τ hτ.le)).symm
  have hL_apply : ∀ a b : ℝ, L (a, b) = a * partialX u x τ + b * partialTau u x τ := by
    intro a b
    have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, hLx, hLτ, smul_eq_mul, smul_eq_mul]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hU_cont_fderiv.continuousWithinAt hp0) (ε / 6) (by linarith)
  refine ⟨min (τ / 2) (δ₁ / 3), lt_min (half_pos hτ) (by linarith),
    fun Δx hΔx_pos hΔx_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hΔx_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hΔx_pos] at hΔx_dist
  have hΔx_τ : Δx < τ / 2 := lt_of_lt_of_le hΔx_dist (min_le_left _ _)
  have hΔx_δ : Δx < δ₁ / 3 := lt_of_lt_of_le hΔx_dist (min_le_right _ _)
  have hlip : ∀ y ∈ Icc (x + Δx) (x + 2 * Δx),
      |u y (τ - Δx) - (u x τ + (y - x) * partialX u x τ - Δx * partialTau u x τ)| ≤
        (ε / 2) * Δx := by
    intro y hy
    have hy1 : x + Δx ≤ y := hy.1
    have hy2 : y ≤ x + 2 * Δx := hy.2
    let G : ℝ × ℝ → ℝ := fun q ↦ U q - U (x, τ) - L (q - (x, τ))
    have hconv : Convex ℝ (Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ) :=
      (convex_Icc _ _).prod (convex_Icc _ _)
    have hsubS : Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ ⊆ S := by
      rintro ⟨z, s⟩ ⟨⟨hz1, _⟩, ⟨hs1, _⟩⟩
      exact ⟨hx.trans hz1, show 0 ≤ s by linarith⟩
    have hG_diff : ∀ q ∈ Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ,
        HasFDerivWithinAt G (fderivWithin ℝ U S q - L)
          (Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ) q := by
      intro q hq
      have h1 : HasFDerivWithinAt U (fderivWithin ℝ U S q)
          (Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ) q :=
        ((hU_diff q (hsubS hq)).hasFDerivWithinAt).mono hsubS
      have h2 : HasFDerivWithinAt (fun q' ↦ L (q' - (x, τ))) L
          (Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ) q := by
        have hcomp := L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const (x, τ))
        rw [ContinuousLinearMap.comp_id] at hcomp
        exact hcomp.hasFDerivWithinAt
      exact (h1.sub_const (U (x, τ))).sub h2
    have hG_bound : ∀ q ∈ Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ,
        ‖fderivWithin ℝ U S q - L‖ ≤ ε / 6 := by
      intro q hq
      have hq11 : x ≤ q.1 := hq.1.1
      have hq12 : q.1 ≤ x + 2 * Δx := hq.1.2
      have hq21 : τ - Δx ≤ q.2 := hq.2.1
      have hq22 : q.2 ≤ τ := hq.2.2
      have hdist : dist q (x, τ) < δ₁ := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith
        · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
      exact (dist_eq_norm (fderivWithin ℝ U S q) L ▸ (hδ₁ (hsubS hq) hdist).le)
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hG_diff hG_bound
      (⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩ :
        (x, τ) ∈ Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ)
      (⟨⟨by linarith, hy2⟩, ⟨le_rfl, by linarith⟩⟩ :
        (y, τ - Δx) ∈ Icc x (x + 2 * Δx) ×ˢ Icc (τ - Δx) τ)
    have hG_zero : G (x, τ) = 0 := by simp [G]
    have hG_y : G (y, τ - Δx) =
        u y (τ - Δx) - (u x τ + (y - x) * partialX u x τ - Δx * partialTau u x τ) := by
      have hsub_pair : (y, τ - Δx) - (x, τ) = (y - x, -Δx) := by ext <;> simp
      simp only [G, U, Function.uncurry_apply_pair, hsub_pair, hL_apply]
      ring
    have hnorm_diff : ‖(y, τ - Δx) - (x, τ)‖ ≤ 3 * Δx := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [Prod.fst_sub, Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · simp only [Prod.snd_sub, Real.norm_eq_abs]
        rw [show τ - Δx - τ = -Δx by ring, abs_neg, abs_of_pos hΔx_pos]
        linarith
    rw [hG_zero, sub_zero, hG_y, Real.norm_eq_abs] at hmvt
    refine hmvt.trans ?_
    nlinarith
  have hu_cont : ContinuousOn (fun y ↦ u y (τ - Δx)) (uIcc (x + Δx) (x + 2 * Δx)) := by
    rw [uIcc_of_le (by linarith)]
    have hcomp : (fun y ↦ u y (τ - Δx)) = fun y ↦ U (y, τ - Δx) := rfl
    rw [hcomp]
    refine hu.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro y hy
    have hy1 : x + Δx ≤ y := hy.1
    exact ⟨show 0 ≤ y by linarith, show 0 ≤ τ - Δx by linarith⟩
  have hint_linear :
      (∫ y in (x + Δx)..(x + 2 * Δx),
        (u x τ + (y - x) * partialX u x τ - Δx * partialTau u x τ)) =
        u x τ * Δx - partialTau u x τ * Δx ^ 2 +
          (3 / 2 : ℝ) * partialX u x τ * Δx ^ 2 := by
    have hrew : (fun y ↦ u x τ + (y - x) * partialX u x τ - Δx * partialTau u x τ) =
        fun y ↦ (u x τ - Δx * partialTau u x τ) + partialX u x τ * (y - x) := by
      ext y; ring
    rw [hrew, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun z ↦ z) x, integral_id]
    ring
  have hint_diff :
      |(∫ y in (x + Δx)..(x + 2 * Δx), u y (τ - Δx)) -
        (u x τ * Δx - partialTau u x τ * Δx ^ 2 +
          (3 / 2 : ℝ) * partialX u x τ * Δx ^ 2)| ≤ (ε / 2) * Δx ^ 2 := by
    rw [← hint_linear, ← intervalIntegral.integral_sub hu_cont.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hle :
        ‖∫ y in (x + Δx)..(x + 2 * Δx),
          (u y (τ - Δx) -
            (u x τ + (y - x) * partialX u x τ - Δx * partialTau u x τ))‖ ≤
        ∫ _ in (x + Δx)..(x + 2 * Δx), (ε / 2) * Δx := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        intervalIntegrable_const
      refine Eventually.of_forall fun y hy ↦ ?_
      rw [Real.norm_eq_abs]
      exact hlip y ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const]
    ring
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hΔx_pos)]
  have hdiv :
      |(∫ y in (x + Δx)..(x + 2 * Δx), u y (τ - Δx)) -
        (u x τ * Δx - partialTau u x τ * Δx ^ 2 +
          (3 / 2 : ℝ) * partialX u x τ * Δx ^ 2)| / Δx ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hΔx_pos)]
    exact hint_diff
  linarith

/-- **Asymptotic expansion `(2.3)`** (`solutions.tex:56-63`):
For continuous `u` on `ℝ⁺ × ℝ⁺`, continuous `p` on `ℝ⁺`, `x ≥ 0`, and `τ > 0`, the one-jump
reassignment integral
`∫₀^{Δx} u(s, τ - Δx) (∫_{x+Δx-s}^{x+2Δx-s} p(y) dy) ds` has the second-order asymptotic expansion
`u(0, τ) p(x) (Δx)² + o((Δx)²)` as `Δx → 0⁺`. -/
theorem asymptotic_prob_eventB {u : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ)
    (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Ici 0))
    (hp : ContinuousOn p (Ici 0)) :
    Tendsto (fun Δx : ℝ ↦
      ((∫ s in (0 : ℝ)..Δx, u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y)) -
        u 0 τ * p x * Δx ^ 2) / Δx ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hu0 : ContinuousWithinAt (Function.uncurry u) (Ici 0 ×ˢ Ici 0) (0, τ) :=
    hu.continuousWithinAt ⟨le_rfl, hτ.le⟩
  have hp0 : ContinuousWithinAt p (Ici 0) x := hp.continuousWithinAt hx
  let M : ℝ := |u 0 τ| + |p x| + 2
  have hM_pos : 0 < M := by
    have : 0 ≤ |u 0 τ| + |p x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp [M]; linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hη_pos : 0 < min 1 (ε / (4 * M)) :=
    lt_min zero_lt_one (div_pos hε (by linarith))
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ :=
    Metric.continuousWithinAt_iff.mp hu0 (min 1 (ε / (4 * M))) hη_pos
  obtain ⟨δ_p, hδ_p_pos, hδ_p⟩ :=
    Metric.continuousWithinAt_iff.mp hp0 (min 1 (ε / (4 * M))) hη_pos
  let δ₁ : ℝ := min δ_u δ_p
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_u_pos hδ_p_pos
  refine ⟨min (τ / 2) (δ₁ / 3), lt_min (half_pos hτ) (by linarith),
    fun Δx hΔx_pos hΔx_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hΔx_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hΔx_pos] at hΔx_dist
  have hΔx_τ : Δx < τ / 2 := lt_of_lt_of_le hΔx_dist (min_le_left _ _)
  have hΔx_δ : Δx < δ₁ / 3 := lt_of_lt_of_le hΔx_dist (min_le_right _ _)
  have hΔx_δu : Δx < δ_u / 3 :=
    lt_of_lt_of_le hΔx_δ (by dsimp [δ₁]; linarith [min_le_left δ_u δ_p])
  have hΔx_δp : Δx < δ_p / 3 :=
    lt_of_lt_of_le hΔx_δ (by dsimp [δ₁]; linarith [min_le_right δ_u δ_p])
  have hpt_bound : ∀ s ∈ Icc 0 Δx, ∀ y ∈ Icc (x + Δx - s) (x + 2 * Δx - s),
      |u s (τ - Δx) * p y - u 0 τ * p x| ≤ ε / 2 := by
    intro s hs y hy
    have hs1 : 0 ≤ s := hs.1
    have hs2 : s ≤ Δx := hs.2
    have hy1 : x + Δx - s ≤ y := hy.1
    have hy2 : y ≤ x + 2 * Δx - s := hy.2
    have hmem_u : (s, τ - Δx) ∈ Ici 0 ×ˢ Ici 0 :=
      ⟨hs1, show 0 ≤ τ - Δx by linarith⟩
    have hmem_p : y ∈ Ici 0 := show 0 ≤ y by linarith
    have hdist_u : dist (s, τ - Δx) (0, τ) < δ_u := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs1]
        linarith
      · rw [Real.dist_eq, show τ - Δx - τ = -Δx by ring, abs_neg, abs_of_pos hΔx_pos]
        linarith
    have hdist_p : dist y x < δ_p := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hu_diff : |u s (τ - Δx) - u 0 τ| ≤ min 1 (ε / (4 * M)) :=
      (Real.dist_eq _ _ ▸ (hδ_u hmem_u hdist_u).le)
    have hp_diff : |p y - p x| ≤ min 1 (ε / (4 * M)) :=
      (Real.dist_eq _ _ ▸ (hδ_p hmem_p hdist_p).le)
    have hpy_abs : |p y| ≤ |p x| + 1 := by
      have h1 : |p y| - |p x| ≤ |p y - p x| := abs_sub_abs_le_abs_sub (p y) (p x)
      have h2 : |p y - p x| ≤ 1 := hp_diff.trans (min_le_left _ _)
      linarith
    have hdecomp : u s (τ - Δx) * p y - u 0 τ * p x =
        (u s (τ - Δx) - u 0 τ) * p y + u 0 τ * (p y - p x) := by ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |u s (τ - Δx) - u 0 τ| * |p y| ≤ (ε / (4 * M)) * M := by
      refine mul_le_mul (hu_diff.trans (min_le_right _ _)) ?_ (abs_nonneg _)
        (div_nonneg hε.le (by linarith))
      dsimp [M]; linarith [abs_nonneg (u 0 τ)]
    have h2 : |u 0 τ| * |p y - p x| ≤ M * (ε / (4 * M)) := by
      refine mul_le_mul ?_ (hp_diff.trans (min_le_right _ _)) (abs_nonneg _) hM_pos.le
      dsimp [M]; linarith [abs_nonneg (p x)]
    have h3 : (ε / (4 * M)) * M + M * (ε / (4 * M)) = ε / 2 := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      field_simp
      ring
    linarith
  have hp_int : ∀ s ∈ Icc 0 Δx,
      IntervalIntegrable p volume (x + Δx - s) (x + 2 * Δx - s) := by
    intro s hs
    have hs2 : s ≤ Δx := hs.2
    refine (hp.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    intro y hy
    have hy1 : x + Δx - s ≤ y := hy.1
    change 0 ≤ y
    linarith
  have dinner_bound : ∀ s ∈ Icc 0 Δx,
      |u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y) -
        u 0 τ * p x * Δx| ≤ (ε / 2) * Δx := by
    intro s hs
    have hconst_int : u 0 τ * p x * Δx =
        ∫ _ in (x + Δx - s)..(x + 2 * Δx - s), u 0 τ * p x := by
      rw [intervalIntegral.integral_const]
      ring
    rw [hconst_int, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hp_int s hs).const_mul _) intervalIntegrable_const]
    have hle :
        ‖∫ y in (x + Δx - s)..(x + 2 * Δx - s), (u s (τ - Δx) * p y - u 0 τ * p x)‖ ≤
          ∫ _ in (x + Δx - s)..(x + 2 * Δx - s), (ε / 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        intervalIntegrable_const
      refine Eventually.of_forall fun y hy ↦ ?_
      rw [Real.norm_eq_abs]
      exact hpt_bound s hs y ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const]
    ring
  have houter_cont : ContinuousOn
      (fun s ↦ u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y))
      (uIcc 0 Δx) := by
    rw [uIcc_of_le hΔx_pos.le]
    refine ContinuousOn.mul ?_ ?_
    · have hcomp : (fun s ↦ u s (τ - Δx)) = fun s ↦ Function.uncurry u (s, τ - Δx) := rfl
      rw [hcomp]
      refine hu.comp (continuous_id.prodMk continuous_const).continuousOn ?_
      intro s hs
      have hs1 : 0 ≤ s := hs.1
      exact ⟨hs1, show 0 ≤ τ - Δx by linarith⟩
    · have hp_Icc : IntervalIntegrable p volume x (x + 2 * Δx) := by
        refine (hp.mono ?_).intervalIntegrable
        rw [uIcc_of_le (by linarith)]
        intro y hy
        exact hx.trans hy.1
      have hprim : ContinuousOn (fun b ↦ ∫ y in x..b, p y) (Icc x (x + 2 * Δx)) := by
        rw [← uIcc_of_le (by linarith : x ≤ x + 2 * Δx)]
        refine intervalIntegral.continuousOn_primitive_interval' hp_Icc ?_
        rw [uIcc_of_le (by linarith)]
        exact ⟨le_rfl, by linarith⟩
      have hsub_on : EqOn (fun s ↦ ∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y)
          (fun s ↦ (∫ y in x..(x + 2 * Δx - s), p y) - (∫ y in x..(x + Δx - s), p y))
          (Icc 0 Δx) := by
        intro s hs
        have hs1 : 0 ≤ s := hs.1
        have hs2 : s ≤ Δx := hs.2
        have hi1 : IntervalIntegrable p volume x (x + Δx - s) := by
          refine (hp.mono ?_).intervalIntegrable
          rw [uIcc_of_le (by linarith)]
          intro y hy
          exact hx.trans hy.1
        have hi2 : IntervalIntegrable p volume (x + Δx - s) (x + 2 * Δx - s) :=
          hp_int s hs
        dsimp only
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        ring
      refine ContinuousOn.congr ?_ hsub_on
      refine (hprim.comp (by fun_prop) ?_).sub (hprim.comp (by fun_prop) ?_)
      · intro s hs
        have hs1 : 0 ≤ s := hs.1
        have hs2 : s ≤ Δx := hs.2
        exact ⟨by linarith, by linarith⟩
      · intro s hs
        have hs1 : 0 ≤ s := hs.1
        have hs2 : s ≤ Δx := hs.2
        exact ⟨by linarith, by linarith⟩
  have houter_diff :
      |(∫ s in (0 : ℝ)..Δx,
          u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y)) -
        u 0 τ * p x * Δx ^ 2| ≤ (ε / 2) * Δx ^ 2 := by
    have hconst_outer : u 0 τ * p x * Δx ^ 2 = ∫ _ in (0 : ℝ)..Δx, u 0 τ * p x * Δx := by
      rw [intervalIntegral.integral_const]
      ring
    rw [hconst_outer,
      ← intervalIntegral.integral_sub houter_cont.intervalIntegrable intervalIntegrable_const]
    have hle :
        ‖∫ s in (0 : ℝ)..Δx,
          (u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y) -
            u 0 τ * p x * Δx)‖ ≤
        ∫ _ in (0 : ℝ)..Δx, (ε / 2) * Δx := by
      refine intervalIntegral.norm_integral_le_of_norm_le hΔx_pos.le ?_ intervalIntegrable_const
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [Real.norm_eq_abs]
      exact dinner_bound s ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs] at hle
    refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const]
    ring
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hΔx_pos)]
  have hdiv :
      |(∫ s in (0 : ℝ)..Δx,
          u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y)) -
        u 0 τ * p x * Δx ^ 2| / Δx ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hΔx_pos)]
    exact houter_diff
  linarith

/-- **Derivation of Kolmogorov forward equation `(1.3)` by comparing `(Δx)²` terms in `(2.1)`,
`(2.2)`, and `(2.3)`** (`solutions.tex:64-65`):
If `P(R(τ) ∈ [x, x + Δx]) = P(A) + P(B) + o((Δx)²)` where `P(R(τ) ∈ [x, x + Δx])`, `P(A)`, and
`P(B)` satisfy the asymptotic expansions `(2.1)`, `(2.2)`, and `(2.3)`, then comparing the `(Δx)²`
coefficients yields the Kolmogorov forward equation `∂_τ u(x, τ) - ∂_x u(x, τ) = p(x) u(0, τ)`. -/
theorem kolmogorov_forward_eq_of_asymptotic_balance {u : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {x τ : ℝ}
    (hx : 0 ≤ x) (hτ : 0 < τ)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Ici 0))
    (hp : ContinuousOn p (Ici 0))
    (hbalance : Tendsto (fun Δx : ℝ ↦
      ((∫ y in x..(x + Δx), u y τ) -
        ((∫ y in (x + Δx)..(x + 2 * Δx), u y (τ - Δx)) +
          (∫ s in (0 : ℝ)..Δx,
            u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y)))) / Δx ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    partialTau u x τ - partialX u x τ = p x * u 0 τ := by
  have hu_x : ContDiffOn ℝ 1 (fun y ↦ u y τ) (Ici 0) := by
    have hcomp : (fun y ↦ u y τ) = fun y ↦ Function.uncurry u (y, τ) := rfl
    rw [hcomp]
    exact hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy ↦ ⟨hy, hτ.le⟩)
  have h1 := asymptotic_prob_interval hx hu_x
  have h2 := asymptotic_prob_eventA hx hτ hu
  have h3 := asymptotic_prob_eventB hx hτ hu.continuousOn hp
  have hcomb : Tendsto (fun Δx : ℝ ↦
      (((∫ y in x..(x + Δx), u y τ) -
        ((∫ y in (x + Δx)..(x + 2 * Δx), u y (τ - Δx)) +
          (∫ s in (0 : ℝ)..Δx,
            u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y)))) / Δx ^ 2) -
      (((∫ y in x..(x + Δx), u y τ) -
        (u x τ * Δx + (1 / 2 : ℝ) * partialX u x τ * Δx ^ 2)) / Δx ^ 2 -
      (((∫ y in (x + Δx)..(x + 2 * Δx), u y (τ - Δx)) -
        (u x τ * Δx - partialTau u x τ * Δx ^ 2 +
          (3 / 2 : ℝ) * partialX u x τ * Δx ^ 2)) / Δx ^ 2 +
      ((∫ s in (0 : ℝ)..Δx,
          u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y)) -
        u 0 τ * p x * Δx ^ 2) / Δx ^ 2)))
      (𝓝[>] 0) (𝓝 (0 - (0 - (0 + 0)))) :=
    hbalance.sub (h1.sub (h2.add h3))
  have hconst : Tendsto (fun _ : ℝ ↦ (partialTau u x τ - partialX u x τ) - p x * u 0 τ)
      (𝓝[>] 0) (𝓝 0) := by
    have hzero : (0 : ℝ) - (0 - (0 + 0)) = 0 := by ring
    rw [hzero] at hcomb
    refine hcomb.congr' (eventually_nhdsWithin_of_forall fun Δx (hΔx : 0 < Δx) ↦ ?_)
    have hne : Δx ^ 2 ≠ 0 := (sq_pos_of_pos hΔx).ne'
    dsimp only
    field_simp
    ring
  have heq : (partialTau u x τ - partialX u x τ) - p x * u 0 τ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  linarith

end Papers.arxiv_1807_01819
