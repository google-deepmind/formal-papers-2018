module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Defs

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Model B: Wiener Processes and the Continuous Space Process (Section 4.A)

This module formalizes Section 4.A ("The space process",
Definition 6, Equation (22), Definition 7) and the Wiener interval
transition probabilities of Section 4.C of Luca Curcuraci, *"On non-commutativity in quantum theory
(II): toy models for non-commutative kinematics"*, `arXiv:1803.04916v1`, and bridges them to
Mathlib's `ProbabilityTheory.IsPreBrownianReal`, `ProbabilityTheory.IsBrownianReal`, and finite
product measures `MeasureTheory.Measure.pi`.

## Main declarations

* `Papers.«arxiv-1803.04916».wienerTransitionDensity`: the 1-D Wiener transition density
  $p(x, t; y, 0) = (2\pi t)^{-1/2} \exp(-(x - y)^2 / (2t))$, together with
  `wienerTransitionDensity_eq_gaussianPDFReal`, `integrable_wienerTransitionDensity`,
  `integral_wienerTransitionDensity_eq_one`, `setIntegral_wienerTransitionDensity_nonneg`, and
  `setIntegral_wienerTransitionDensity_le_one`.
* `Papers.«arxiv-1803.04916».wienerMarginalProb`: the marginal distribution
  $P[W_t \in A] = \int_A \int_{\mathbb{R}} p(x, t; y, 0)\, \pi(dy)\, dx$ for an initial
  distribution $\pi$, reducing to $\int_A p(x, t; y_0, 0)\, dx$ for $\pi = \delta_{y_0}$
  (`wienerMarginalProb_dirac`, `wienerMarginalProb_dirac_univ`).
* `Papers.«arxiv-1803.04916».covariance_wiener_eq_left`,
  `Papers.«arxiv-1803.04916».covariance_wiener_eq_min`,
  `Papers.«arxiv-1803.04916».expectation_mul_wiener_eq_sq_add_min`,
  `Papers.«arxiv-1803.04916».expectation_mul_isBrownianReal_eq_min`: the Wiener covariance and
  uncentered product expectation identities $\mathbb{E}[(W_t - y)(W_s - y)] = \min(t, s)$ and
  $\mathbb{E}[W_t W_s] = y^2 + \min(t, s)$ (reducing to $\min(t, s)$ for $y = 0$).
* `Papers.«arxiv-1803.04916».continuousSpaceDensity`,
  `Papers.«arxiv-1803.04916».continuousSpaceProcessEval`,
  `Papers.«arxiv-1803.04916».measureReal_pi_univ_pi`,
  `Papers.«arxiv-1803.04916».wienerIntervalTransitionProb`: product density
  $\rho_{\mathbb{S}^B_t}(\mathbf{x}) = \prod_{i=1}^M \rho_{W_t^{(i)}}(x_i)$, coordinate evaluation,
  product-measure box factorization, and interval transition probability.
* `Papers.«arxiv-1803.04916».hasLaw_add_isPreBrownianReal`,
  `Papers.«arxiv-1803.04916».integral_add_isPreBrownianReal`,
  `Papers.«arxiv-1803.04916».covariance_add_isPreBrownianReal_eq_min`,
  `Papers.«arxiv-1803.04916».expectation_mul_add_isPreBrownianReal_eq_sq_add_min`,
  `Papers.«arxiv-1803.04916».measureReal_map_add_isPreBrownianReal_eq_wienerMarginalProb`,
  `Papers.«arxiv-1803.04916».measureReal_map_add_isPreBrownianReal_of_indepFun`, and their
  `IsBrownianReal` counterparts (`hasLaw_add_isBrownianReal`, `integral_add_isBrownianReal`,
  `covariance_add_isBrownianReal_eq_min`, `expectation_mul_add_isBrownianReal_eq_sq_add_min`,
  `measureReal_map_add_isBrownianReal_eq_wienerMarginalProb`,
  `measureReal_map_add_isBrownianReal_of_indepFun`): rigorous bridges from Mathlib's
  `IsPreBrownianReal` / `IsBrownianReal` to the paper's marginal and covariance formulas.
* `Papers.«arxiv-1803.04916».measurePi_withDensity_eq_withDensity_continuousSpaceDensity`,
  `Papers.«arxiv-1803.04916».setIntegral_univ_pi_continuousSpaceDensity`,
  `Papers.«arxiv-1803.04916».measureReal_pi_withDensity_eq_integral_continuousSpaceDensity`,
  `Papers.«arxiv-1803.04916».measureReal_pi_withDensity_eq_prod_integral`: density and box-integral
  identities for `M` independent continuous space coordinates (Equation (22)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1803_04916

/-! ### Section 4.A: 1-D Wiener Process and Transition Density -/

section WienerProcess

/-- The one-dimensional Wiener transition probability density (Gaussian heat kernel) at time `t`
for a particle starting at position `y` and evaluated at position `x`, defined by
`(√(2πt))⁻¹ * exp(-(x - y)² / (2t))`. -/
noncomputable def wienerTransitionDensity (t y x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * t))

/-- Definitional unfolding of `wienerTransitionDensity`. -/
theorem wienerTransitionDensity_def (t y x : ℝ) :
    wienerTransitionDensity t y x =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * t)) :=
  rfl

@[simp, grind =]
theorem wienerTransitionDensity_zero_left (y x : ℝ) :
    wienerTransitionDensity 0 y x = 0 := by
  simp [wienerTransitionDensity]

@[simp, grind =]
theorem wienerTransitionDensity_self (t y : ℝ) :
    wienerTransitionDensity t y y = (Real.sqrt (2 * Real.pi * t))⁻¹ := by
  simp [wienerTransitionDensity]

/-- For `0 ≤ t`, the Wiener transition density `wienerTransitionDensity t y x` coincides with
Mathlib's real Gaussian probability density `ProbabilityTheory.gaussianPDFReal y ⟨t, ht⟩ x`. -/
theorem wienerTransitionDensity_eq_gaussianPDFReal {t : ℝ} (ht : 0 ≤ t) (y x : ℝ) :
    wienerTransitionDensity t y x = gaussianPDFReal y ⟨t, ht⟩ x :=
  rfl

/-- The Wiener transition density is everywhere nonnegative. -/
theorem wienerTransitionDensity_nonneg (t y x : ℝ) :
    0 ≤ wienerTransitionDensity t y x := by
  rw [wienerTransitionDensity_def]
  positivity

/-- For strictly positive time `0 < t`, the Wiener transition density is strictly positive at
every pair of spatial points `(y, x)`. -/
theorem wienerTransitionDensity_pos {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    0 < wienerTransitionDensity t y x := by
  rw [wienerTransitionDensity_def]
  positivity

/-- The Wiener transition density is symmetric in the initial position `y` and final position
`x`. -/
theorem wienerTransitionDensity_symm (t y x : ℝ) :
    wienerTransitionDensity t y x = wienerTransitionDensity t x y := by
  have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  rw [wienerTransitionDensity_def, wienerTransitionDensity_def, hsq]

/-- For `0 ≤ t`, the Wiener transition density `x ↦ wienerTransitionDensity t y x` is integrable
with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_wienerTransitionDensity {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Integrable (wienerTransitionDensity t y) := by
  change Integrable (gaussianPDFReal y ⟨t, ht⟩)
  exact integrable_gaussianPDFReal y ⟨t, ht⟩

/-- For strictly positive time `0 < t`, the Wiener transition density integrates to `1` over `ℝ`. -/
theorem integral_wienerTransitionDensity_eq_one {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∫ x : ℝ, wienerTransitionDensity t y x = 1 := by
  have hne : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact ht.ne' (congr_arg Subtype.val h)
  exact integral_gaussianPDFReal_eq_one y hne

/-- The integral of the Wiener transition density over any subset `A ⊆ ℝ` is nonnegative. -/
theorem setIntegral_wienerTransitionDensity_nonneg (t y : ℝ) (A : Set ℝ) :
    0 ≤ ∫ x in A, wienerTransitionDensity t y x :=
  integral_nonneg (fun x ↦ wienerTransitionDensity_nonneg t y x)

/-- For `0 < t`, the integral of the Wiener transition density over any subset `A ⊆ ℝ` is at
most `1`. -/
theorem setIntegral_wienerTransitionDensity_le_one {t : ℝ} (ht : 0 < t) (y : ℝ) (A : Set ℝ) :
    ∫ x in A, wienerTransitionDensity t y x ≤ 1 := by
  rw [← integral_wienerTransitionDensity_eq_one ht y]
  exact setIntegral_le_integral (integrable_wienerTransitionDensity ht.le y)
    (ae_of_all _ (fun x ↦ wienerTransitionDensity_nonneg t y x))

/-- The marginal probability `P[W_t ∈ A]` of a one-dimensional Wiener process at time `t` whose
initial position is distributed according to a measure `π` on `ℝ`. -/
noncomputable def wienerMarginalProb (t : ℝ) (π : Measure ℝ) (A : Set ℝ) : ℝ :=
  ∫ x in A, ∫ y, wienerTransitionDensity t y x ∂π

/-- Definitional unfolding of `wienerMarginalProb`. -/
theorem wienerMarginalProb_def (t : ℝ) (π : Measure ℝ) (A : Set ℝ) :
    wienerMarginalProb t π A = ∫ x in A, ∫ y, wienerTransitionDensity t y x ∂π :=
  rfl

@[simp, grind =]
theorem wienerMarginalProb_empty (t : ℝ) (π : Measure ℝ) :
    wienerMarginalProb t π ∅ = 0 := by
  simp [wienerMarginalProb]

/-- The marginal Wiener probability `wienerMarginalProb t π A` is always nonnegative. -/
theorem wienerMarginalProb_nonneg (t : ℝ) (π : Measure ℝ) (A : Set ℝ) :
    0 ≤ wienerMarginalProb t π A :=
  integral_nonneg (fun x ↦ integral_nonneg (fun y ↦ wienerTransitionDensity_nonneg t y x))

/-- When the initial distribution is a Dirac point mass at `y₀`, the marginal probability
`wienerMarginalProb t (Measure.dirac y₀) A` reduces to the transition integral over `A`. -/
@[simp, grind =]
theorem wienerMarginalProb_dirac (t y₀ : ℝ) (A : Set ℝ) :
    wienerMarginalProb t (Measure.dirac y₀) A = ∫ x in A, wienerTransitionDensity t y₀ x := by
  simp only [wienerMarginalProb_def]
  congr 1
  ext x
  exact integral_dirac (fun y ↦ wienerTransitionDensity t y x) y₀

/-- For `0 < t` and a deterministic starting point `y₀`, the marginal probability of `Set.univ`
under `wienerMarginalProb` equals `1`. -/
theorem wienerMarginalProb_dirac_univ {t : ℝ} (ht : 0 < t) (y₀ : ℝ) :
    wienerMarginalProb t (Measure.dirac y₀) Set.univ = 1 := by
  rw [wienerMarginalProb_dirac, Measure.restrict_univ, integral_wienerTransitionDensity_eq_one ht]

/-- For a stochastic process `W : ℝ → Ω → ℝ` starting at mean `y` with variance `Var(W_t) = t`
and uncorrelated increment `E[(W_t - y)(W_s - W_t)] = 0` for `t ≤ s`, the covariance
`E[(W_t - y)(W_s - y)]` equals `t`. -/
theorem covariance_wiener_eq_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ → Ω → ℝ) (y t s : ℝ)
    (h_var : Integrable (fun ω ↦ (W t ω - y) ^ 2) P)
    (h_inc : Integrable (fun ω ↦ (W t ω - y) * (W s ω - W t ω)) P)
    (h_var_eq : ∫ ω, (W t ω - y) ^ 2 ∂P = t)
    (h_inc_eq : ∫ ω, (W t ω - y) * (W s ω - W t ω) ∂P = 0) :
    ∫ ω, (W t ω - y) * (W s ω - y) ∂P = t := by
  have h_decomp : (fun ω ↦ (W t ω - y) * (W s ω - y)) =
      (fun ω ↦ (W t ω - y) ^ 2 + (W t ω - y) * (W s ω - W t ω)) := by
    ext ω
    ring
  rw [h_decomp, integral_add h_var h_inc, h_var_eq, h_inc_eq, add_zero]

/-- For a stochastic process `W : ℝ → Ω → ℝ` starting at mean `y` whose variance at time `u` is `u`
and whose increment `W_v - W_u` is uncorrelated with `W_u - y` whenever `u ≤ v`, the covariance
`E[(W_t - y)(W_s - y)]` equals `min t s`. -/
theorem covariance_wiener_eq_min {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ → Ω → ℝ) (y t s : ℝ)
    (h_var_t : Integrable (fun ω ↦ (W t ω - y) ^ 2) P)
    (h_var_s : Integrable (fun ω ↦ (W s ω - y) ^ 2) P)
    (h_var_t_eq : ∫ ω, (W t ω - y) ^ 2 ∂P = t)
    (h_var_s_eq : ∫ ω, (W s ω - y) ^ 2 ∂P = s)
    (h_inc : ∀ u v, u ≤ v → Integrable (fun ω ↦ (W u ω - y) * (W v ω - W u ω)) P ∧
      ∫ ω, (W u ω - y) * (W v ω - W u ω) ∂P = 0) :
    ∫ ω, (W t ω - y) * (W s ω - y) ∂P = min t s := by
  rcases le_total t s with hts | hst
  · rw [min_eq_left hts]
    exact covariance_wiener_eq_left P W y t s h_var_t (h_inc t s hts).1 h_var_t_eq (h_inc t s hts).2
  · rw [min_eq_right hst]
    have h_comm : (fun ω ↦ (W t ω - y) * (W s ω - y)) =
        (fun ω ↦ (W s ω - y) * (W t ω - y)) := by
      ext ω
      ring
    rw [h_comm]
    exact covariance_wiener_eq_left P W y s t h_var_s (h_inc s t hst).1 h_var_s_eq (h_inc s t hst).2

/-- On a probability space `(Ω, P)`, if `E[W_t] = y`, `E[W_s] = y`, and the centered covariance
is `E[(W_t - y)(W_s - y)] = min t s`, then the uncentered product expectation is
`E[W_t W_s] = y² + min t s`. -/
theorem expectation_mul_wiener_eq_sq_add_min {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ → Ω → ℝ) (y t s : ℝ)
    (hWt : Integrable (W t) P) (hWs : Integrable (W s) P)
    (hcov : Integrable (fun ω ↦ (W t ω - y) * (W s ω - y)) P)
    (hEt : ∫ ω, W t ω ∂P = y) (hEs : ∫ ω, W s ω ∂P = y)
    (hcov_eq : ∫ ω, (W t ω - y) * (W s ω - y) ∂P = min t s) :
    ∫ ω, W t ω * W s ω ∂P = y ^ 2 + min t s := by
  have h_id : (fun ω ↦ W t ω * W s ω) =
      (fun ω ↦ ((W t ω - y) * (W s ω - y) + y * W t ω) + (y * W s ω - y ^ 2)) := by
    ext ω
    ring
  have h1 : Integrable (fun ω ↦ (W t ω - y) * (W s ω - y) + y * W t ω) P :=
    hcov.add (hWt.const_mul y)
  have h2 : Integrable (fun ω ↦ y * W s ω - y ^ 2) P :=
    (hWs.const_mul y).sub (integrable_const (y ^ 2))
  rw [h_id, integral_add h1 h2, integral_add hcov (hWt.const_mul y),
    integral_sub (hWs.const_mul y) (integrable_const (y ^ 2)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hcov_eq, hEt, hEs]
  ring

end WienerProcess

section ContinuousSpaceProcess

/-- The joint probability density `ρ_{S^B_t}(x) = ∏ i : Fin M, ρ_i (x_i)` of the continuous space
process at time `t`, formed by `M` independent one-dimensional Wiener processes with marginal
densities `ρ i`. -/
def continuousSpaceDensity (M : ℕ) (ρ : Fin M → ℝ → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∏ i : Fin M, ρ i (x i)

/-- Definitional unfolding of `continuousSpaceDensity`. -/
theorem continuousSpaceDensity_def (M : ℕ) (ρ : Fin M → ℝ → ℝ) (x : Fin M → ℝ) :
    continuousSpaceDensity M ρ x = ∏ i : Fin M, ρ i (x i) :=
  rfl

@[simp, grind =]
theorem continuousSpaceDensity_zero (ρ : Fin 0 → ℝ → ℝ) (x : Fin 0 → ℝ) :
    continuousSpaceDensity 0 ρ x = 1 :=
  rfl

/-- If each marginal density `ρ i` is nonnegative at `x i`, then the product space-process density
`continuousSpaceDensity M ρ x` is nonnegative. -/
theorem continuousSpaceDensity_nonneg {M : ℕ} {ρ : Fin M → ℝ → ℝ} {x : Fin M → ℝ}
    (hρ : ∀ i : Fin M, 0 ≤ ρ i (x i)) :
    0 ≤ continuousSpaceDensity M ρ x :=
  Finset.prod_nonneg (fun i _ ↦ hρ i)

/-- If each marginal density `ρ i` is strictly positive at `x i`, then the product space-process
density `continuousSpaceDensity M ρ x` is strictly positive. -/
theorem continuousSpaceDensity_pos {M : ℕ} {ρ : Fin M → ℝ → ℝ} {x : Fin M → ℝ}
    (hρ : ∀ i : Fin M, 0 < ρ i (x i)) :
    0 < continuousSpaceDensity M ρ x :=
  Finset.prod_pos (fun i _ ↦ hρ i)

/-- Evaluation of the `M`-component continuous space process `S^B_t` on a product sample tuple
`ω : ∀ i : Fin M, Ω i` at time `t` and coordinate index `i`. -/
def continuousSpaceProcessEval {M : ℕ} {Ω : Fin M → Type*}
    (W : ∀ i : Fin M, ℝ → Ω i → ℝ) (t : ℝ) (ω : ∀ i : Fin M, Ω i) (i : Fin M) : ℝ :=
  W i t (ω i)

/-- Definitional unfolding of `continuousSpaceProcessEval`. -/
theorem continuousSpaceProcessEval_def {M : ℕ} {Ω : Fin M → Type*}
    (W : ∀ i : Fin M, ℝ → Ω i → ℝ) (t : ℝ) (ω : ∀ i : Fin M, Ω i) (i : Fin M) :
    continuousSpaceProcessEval W t ω i = W i t (ω i) :=
  rfl

@[simp, grind =]
theorem continuousSpaceProcessEval_apply {M : ℕ} {Ω : Fin M → Type*}
    (W : ∀ i : Fin M, ℝ → Ω i → ℝ) (t : ℝ) (ω : ∀ i : Fin M, Ω i) (i : Fin M) :
    continuousSpaceProcessEval W t ω i = W i t (ω i) :=
  rfl

/-- Under the product probability measure `Measure.pi P` on the `M`-fold Wiener space
`∀ i : Fin M, Ω i`, the real-valued probability of a rectangular box `Set.pi Set.univ A` factors
into the product of the marginal probabilities `(P i).real (A i)`. -/
theorem measureReal_pi_univ_pi {M : ℕ} {Ω : Fin M → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i : Fin M, Measure (Ω i)) [∀ i, SigmaFinite (P i)]
    (A : ∀ i : Fin M, Set (Ω i)) :
    (Measure.pi P).real (Set.pi Set.univ A) = ∏ i : Fin M, (P i).real (A i) := by
  simp only [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]

/-- The conditional transition probability `P[S_{t+1}^{(i)} = k | S_t^{(i)} = j]` between two
spatial partition intervals `Δ_j` and `Δ_k` for a Wiener process with transition density
`p_trans(x, y)` and time-`t` marginal density `ρ_W(y)`. -/
noncomputable def wienerIntervalTransitionProb
    (p_trans : ℝ → ℝ → ℝ) (ρ_W : ℝ → ℝ) (Δ_k Δ_j : Set ℝ) : ℝ :=
  (∫ x in Δ_k, ∫ y in Δ_j, p_trans x y * ρ_W y) / (∫ y in Δ_j, ρ_W y)

/-- Definitional unfolding of `wienerIntervalTransitionProb`. -/
theorem wienerIntervalTransitionProb_def
    (p_trans : ℝ → ℝ → ℝ) (ρ_W : ℝ → ℝ) (Δ_k Δ_j : Set ℝ) :
    wienerIntervalTransitionProb p_trans ρ_W Δ_k Δ_j =
      (∫ x in Δ_k, ∫ y in Δ_j, p_trans x y * ρ_W y) / (∫ y in Δ_j, ρ_W y) :=
  rfl

/-- If the transition density `p_trans` and marginal density `ρ_W` are nonnegative, then the
discretized interval transition probability `wienerIntervalTransitionProb` is nonnegative. -/
theorem wienerIntervalTransitionProb_nonneg
    {p_trans : ℝ → ℝ → ℝ} {ρ_W : ℝ → ℝ} (Δ_k Δ_j : Set ℝ)
    (hp : ∀ x y, 0 ≤ p_trans x y) (hρ : ∀ y, 0 ≤ ρ_W y) :
    0 ≤ wienerIntervalTransitionProb p_trans ρ_W Δ_k Δ_j := by
  rw [wienerIntervalTransitionProb_def]
  exact div_nonneg
    (integral_nonneg (fun x ↦ integral_nonneg (fun y ↦ mul_nonneg (hp x y) (hρ y))))
    (integral_nonneg (fun y ↦ hρ y))

end ContinuousSpaceProcess

/-! ### Mathlib Brownian Motion and Product-Measure Bridges -/

section BrownianMotionBridges

/-- Shifting a Mathlib pre-Brownian motion `W` by a deterministic initial point `y : ℝ` gives a
process whose marginal at time `t : ℝ≥0` has law `gaussianReal y t`. -/
theorem hasLaw_add_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (y : ℝ) (t : ℝ≥0) :
    HasLaw (fun ω ↦ y + W t ω) (gaussianReal y t) P := by
  simpa only [zero_add] using gaussianReal_const_add (hW.hasLaw_eval t) y

/-- The expectation of a pre-Brownian motion started at `y : ℝ` equals `y` at every time
`t : ℝ≥0`. -/
theorem integral_add_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (y : ℝ) (t : ℝ≥0) :
    ∫ ω, (y + W t ω) ∂P = y := by
  rw [(hasLaw_add_isPreBrownianReal hW y t).integral_eq, integral_id_gaussianReal]

/-- The centered covariance of a pre-Brownian motion started at `y : ℝ` is
`E[((y + W t) - y)((y + W s) - y)] = min t s`. -/
theorem covariance_add_isPreBrownianReal_eq_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (y : ℝ) (t s : ℝ≥0) :
    ∫ ω, ((y + W t ω) - y) * ((y + W s ω) - y) ∂P = min (t : ℝ) (s : ℝ) := by
  have hcov : cov[W t, W s; P] = min (t : ℝ) (s : ℝ) := by
    simpa [NNReal.coe_min] using hW.covariance_eval t s
  simpa [ProbabilityTheory.covariance, hW.integral_eval t, hW.integral_eval s] using hcov

/-- The uncentered second-moment cross expectation of a pre-Brownian motion started at `y : ℝ` is
`E[(y + W t)(y + W s)] = y² + min t s`. -/
theorem expectation_mul_add_isPreBrownianReal_eq_sq_add_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (y : ℝ) (t s : ℝ≥0) :
    ∫ ω, (y + W t ω) * (y + W s ω) ∂P = y ^ 2 + min (t : ℝ) (s : ℝ) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval t).isProbabilityMeasure
  let X : ℝ → Ω → ℝ := fun r ω ↦ y + W r.toNNReal ω
  have hXt : Integrable (X (t : ℝ)) P := by
    simpa [X] using (integrable_const y).add (hW.integrable_eval t)
  have hXs : Integrable (X (s : ℝ)) P := by
    simpa [X] using (integrable_const y).add (hW.integrable_eval s)
  have hcov_int : Integrable (fun ω ↦ (X (t : ℝ) ω - y) * (X (s : ℝ) ω - y)) P := by
    simpa [X, Real.toNNReal_coe, Pi.mul_def] using
      (hW.hasLaw_eval t).hasGaussianLaw.memLp_two.integrable_mul
        (hW.hasLaw_eval s).hasGaussianLaw.memLp_two
  have hEt : ∫ ω, X (t : ℝ) ω ∂P = y := by
    simpa [X] using integral_add_isPreBrownianReal hW y t
  have hEs : ∫ ω, X (s : ℝ) ω ∂P = y := by
    simpa [X] using integral_add_isPreBrownianReal hW y s
  have hcov_eq : ∫ ω, (X (t : ℝ) ω - y) * (X (s : ℝ) ω - y) ∂P = min (t : ℝ) (s : ℝ) := by
    simpa [X] using covariance_add_isPreBrownianReal_eq_min hW y t s
  simpa [X] using expectation_mul_wiener_eq_sq_add_min P X y t s hXt hXs hcov_int hEt hEs hcov_eq

/-- For `0 < t`, the pushforward probability of `A ⊆ ℝ` under `ω ↦ y + W t ω` for a pre-Brownian
motion `W` equals `wienerMarginalProb t (Measure.dirac y) A`. -/
theorem measureReal_map_add_isPreBrownianReal_eq_wienerMarginalProb {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) (y : ℝ) (A : Set ℝ) :
    (P.map (fun ω ↦ y + W t ω)).real A = wienerMarginalProb (t : ℝ) (Measure.dirac y) A := by
  have ht_ne : t ≠ 0 := by
    intro h
    rw [h] at ht
    exact lt_irrefl 0 ht
  rw [(hasLaw_add_isPreBrownianReal hW y t).map_eq, Measure.real_def,
    gaussianReal_apply_eq_integral y ht_ne A,
    ENNReal.toReal_ofReal (integral_nonneg (fun x ↦ gaussianPDFReal_nonneg y t x)),
    wienerMarginalProb_dirac]
  rfl

/-- For `0 < t` and a measurable initial position `Y₀` independent of `W t`, the pushforward
probability of a measurable set `A ⊆ ℝ` under `Y₀ + W t` equals the initial-distribution marginal
`wienerMarginalProb t (P.map Y₀) A`. -/
theorem measureReal_map_add_isPreBrownianReal_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {Y₀ : Ω → ℝ} (hY₀ : Measurable Y₀)
    (h_indep : IndepFun Y₀ (W t) P) {A : Set ℝ} (hA : MeasurableSet A) :
    (P.map (fun ω ↦ Y₀ ω + W t ω)).real A = wienerMarginalProb (t : ℝ) (P.map Y₀) A := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval t).isProbabilityMeasure
  have ht_ne : t ≠ 0 := by
    intro h
    rw [h] at ht
    exact lt_irrefl 0 ht
  have h_map : P.map (fun ω ↦ Y₀ ω + W t ω) = (P.map Y₀) ∗ (gaussianReal 0 t) := by
    change P.map (Y₀ + W t) = _
    rw [h_indep.map_add_eq_map_conv_map₀' hY₀.aemeasurable (hW.aemeasurable t)
      inferInstance inferInstance, (hW.hasLaw_eval t).map_eq]
  have h_conv_eq : ((P.map Y₀) ∗ (gaussianReal 0 t)) A =
      ∫⁻ y, gaussianReal 0 t ((y + ·) ⁻¹' A) ∂(P.map Y₀) := by
    rw [Measure.conv, Measure.map_apply measurable_add hA, Measure.prod_apply (measurable_add hA)]
    rfl
  have h_shift : ∀ y : ℝ,
      gaussianReal 0 t ((y + ·) ⁻¹' A) = ∫⁻ x in A, gaussianPDF y t x := by
    intro y
    rw [← Measure.map_apply (measurable_const_add y) hA, gaussianReal_map_const_add, zero_add,
      gaussianReal_apply_eq_integral y ht_ne A,
      ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal y t).restrict
        (ae_of_all _ (gaussianPDFReal_nonneg y t))]
    rfl
  have h_meas_pdf :
      Measurable (fun p : ℝ × ℝ ↦ gaussianPDF p.1 t p.2) :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h_meas_pdf_real :
      Measurable (fun p : ℝ × ℝ ↦ wienerTransitionDensity (t : ℝ) p.1 p.2) := by
    have h_eq : (fun p : ℝ × ℝ ↦ wienerTransitionDensity (t : ℝ) p.1 p.2) =
        fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 t p.2 := rfl
    rw [h_eq]
    exact measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h_int_y : ∀ x : ℝ, Integrable (fun y ↦ wienerTransitionDensity (t : ℝ) y x) (P.map Y₀) := by
    intro x
    have h_meas_slice : Measurable (fun y ↦ wienerTransitionDensity (t : ℝ) y x) :=
      h_meas_pdf_real.comp (measurable_id.prodMk measurable_const)
    refine (integrable_const ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹)).mono'
      h_meas_slice.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (wienerTransitionDensity_nonneg _ _ _), wienerTransitionDensity_def]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have h_x_eq : ∀ x : ℝ,
      ∫⁻ y, gaussianPDF y t x ∂(P.map Y₀) =
        ENNReal.ofReal (∫ y, wienerTransitionDensity (t : ℝ) y x ∂(P.map Y₀)) := by
    intro x
    exact (ofReal_integral_eq_lintegral_ofReal (h_int_y x)
      (ae_of_all _ (fun y ↦ wienerTransitionDensity_nonneg _ _ _))).symm
  let g : ℝ → ℝ := fun x ↦ ∫ y, wienerTransitionDensity (t : ℝ) y x ∂(P.map Y₀)
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x :=
    fun x ↦ integral_nonneg (fun y ↦ wienerTransitionDensity_nonneg _ _ _)
  have hg_sm : StronglyMeasurable g :=
    h_meas_pdf_real.stronglyMeasurable.integral_prod_left
  have hg_fin : HasFiniteIntegral g volume := by
    rw [hasFiniteIntegral_iff_eNorm]
    have h_enorm : (fun x ↦ ‖g x‖ₑ) = fun x ↦ ENNReal.ofReal (g x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg x)]
    rw [h_enorm]
    dsimp only [g]
    simp_rw [← h_x_eq]
    rw [← lintegral_lintegral_swap h_meas_pdf.aemeasurable]
    have h_one : (∫⁻ y, ∫⁻ x, gaussianPDF y t x ∂volume ∂(P.map Y₀)) = 1 := by
      rw [lintegral_congr (fun y ↦ lintegral_gaussianPDF_eq_one y ht_ne), lintegral_const,
        one_mul, measure_univ]
    rw [h_one]
    exact ENNReal.one_lt_top
  have hg_int : Integrable g volume := ⟨hg_sm.aestronglyMeasurable, hg_fin⟩
  have h_meas_eq : (P.map (fun ω ↦ Y₀ ω + W t ω)) A =
      ENNReal.ofReal (wienerMarginalProb (t : ℝ) (P.map Y₀) A) := by
    rw [h_map, h_conv_eq]
    simp_rw [h_shift]
    rw [lintegral_lintegral_swap h_meas_pdf.aemeasurable]
    simp_rw [h_x_eq]
    change ∫⁻ x in A, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in A, g x)
    exact (ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
      (ae_of_all _ hg_nonneg)).symm
  rw [Measure.real_def, h_meas_eq, ENNReal.toReal_ofReal (wienerMarginalProb_nonneg _ _ _)]

/-- Shifting a Mathlib Brownian motion `B` by a deterministic initial point `y : ℝ` gives a
process whose marginal at time `t : ℝ≥0` has law `gaussianReal y t`. -/
theorem hasLaw_add_isBrownianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (y : ℝ) (t : ℝ≥0) :
    HasLaw (fun ω ↦ y + B t ω) (gaussianReal y t) P :=
  hasLaw_add_isPreBrownianReal hB.toIsPreBrownianReal y t

/-- The expectation of a Brownian motion started at `y : ℝ` equals `y` at every time
`t : ℝ≥0`. -/
theorem integral_add_isBrownianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (y : ℝ) (t : ℝ≥0) :
    ∫ ω, (y + B t ω) ∂P = y :=
  integral_add_isPreBrownianReal hB.toIsPreBrownianReal y t

/-- The centered covariance of a Brownian motion started at `y : ℝ` is
`E[((y + B t) - y)((y + B s) - y)] = min t s`. -/
theorem covariance_add_isBrownianReal_eq_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (y : ℝ) (t s : ℝ≥0) :
    ∫ ω, ((y + B t ω) - y) * ((y + B s ω) - y) ∂P = min (t : ℝ) (s : ℝ) :=
  covariance_add_isPreBrownianReal_eq_min hB.toIsPreBrownianReal y t s

/-- The uncentered second-moment cross expectation of a Brownian motion started at `y : ℝ` is
`E[(y + B t)(y + B s)] = y² + min t s`. -/
theorem expectation_mul_add_isBrownianReal_eq_sq_add_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (y : ℝ) (t s : ℝ≥0) :
    ∫ ω, (y + B t ω) * (y + B s ω) ∂P = y ^ 2 + min (t : ℝ) (s : ℝ) :=
  expectation_mul_add_isPreBrownianReal_eq_sq_add_min hB.toIsPreBrownianReal y t s

/-- For a standard Brownian motion starting at `0`, the uncentered cross-moment equals
`E[B_t B_s] = min t s`. -/
theorem expectation_mul_isBrownianReal_eq_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t s : ℝ≥0) :
    ∫ ω, B t ω * B s ω ∂P = min (t : ℝ) (s : ℝ) := by
  simpa using expectation_mul_add_isBrownianReal_eq_sq_add_min hB 0 t s

/-- For `0 < t`, the pushforward probability of `A ⊆ ℝ` under `ω ↦ y + B t ω` for a Brownian
motion `B` equals `wienerMarginalProb t (Measure.dirac y) A`. -/
theorem measureReal_map_add_isBrownianReal_eq_wienerMarginalProb {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) (y : ℝ) (A : Set ℝ) :
    (P.map (fun ω ↦ y + B t ω)).real A = wienerMarginalProb (t : ℝ) (Measure.dirac y) A :=
  measureReal_map_add_isPreBrownianReal_eq_wienerMarginalProb hB.toIsPreBrownianReal ht y A

/-- For `0 < t` and a measurable initial position `Y₀` independent of `B t`, the pushforward
probability of a measurable set `A ⊆ ℝ` under `Y₀ + B t` equals `wienerMarginalProb t (P.map Y₀) A`.
-/
theorem measureReal_map_add_isBrownianReal_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {Y₀ : Ω → ℝ} (hY₀ : Measurable Y₀)
    (h_indep : IndepFun Y₀ (B t) P) {A : Set ℝ} (hA : MeasurableSet A) :
    (P.map (fun ω ↦ Y₀ ω + B t ω)).real A = wienerMarginalProb (t : ℝ) (P.map Y₀) A :=
  measureReal_map_add_isPreBrownianReal_of_indepFun hB.toIsPreBrownianReal ht hY₀ h_indep hA

/-- The product of `M` one-dimensional probability measures on `ℝ` with nonnegative measurable
densities `ρ i` equals the `M`-dimensional product Lebesgue measure weighted by
`continuousSpaceDensity M ρ`. -/
theorem measurePi_withDensity_eq_withDensity_continuousSpaceDensity {M : ℕ}
    (ρ : Fin M → ℝ → ℝ) (hρ_nonneg : ∀ i x, 0 ≤ ρ i x) (hρ_meas : ∀ i, Measurable (ρ i))
    (hρ_prob : ∀ i, ∫⁻ x, ENNReal.ofReal (ρ i x) = 1) :
    Measure.pi (fun i ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ρ i x))) =
      (Measure.pi (fun _ : Fin M ↦ volume)).withDensity
        (fun x ↦ ENNReal.ofReal (continuousSpaceDensity M ρ x)) := by
  have : ∀ i, IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ i x))) :=
    fun i ↦ ⟨by rw [withDensity_apply' _ Set.univ, setLIntegral_univ]; exact hρ_prob i⟩
  rw [TauCeti.pi_withDensity (fun _ ↦ volume) (fun i ↦ (hρ_meas i).ennreal_ofReal)]
  congr 1
  ext x
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hρ_nonneg i (x i))).symm

/-- For measurable coordinate sets `A : Fin M → Set ℝ`, the box integral of
`continuousSpaceDensity M ρ` with respect to `Measure.pi (fun _ ↦ volume)` factors into the
product of the one-dimensional set integrals `∫ x in A i, ρ i x`. -/
theorem setIntegral_univ_pi_continuousSpaceDensity {M : ℕ}
    (ρ : Fin M → ℝ → ℝ) (A : Fin M → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    ∫ x in Set.univ.pi A, continuousSpaceDensity M ρ x
        ∂(Measure.pi (fun _ : Fin M ↦ volume)) =
      ∏ i : Fin M, ∫ x in A i, ρ i x := by
  have hbox : (Set.univ.pi A).indicator (continuousSpaceDensity M ρ) =
      fun x : Fin M → ℝ ↦ ∏ i : Fin M, (A i).indicator (ρ i) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi A
    · rw [Set.indicator_of_mem hx, continuousSpaceDensity_def]
      exact Finset.prod_congr rfl (fun i _ ↦
        (Set.indicator_of_mem (Set.mem_univ_pi.1 hx i) (ρ i)).symm)
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ := not_forall.1 (fun h ↦ hx (Set.mem_univ_pi.2 h))
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi (ρ i))).symm
  rw [← integral_indicator (MeasurableSet.univ_pi hA), hbox,
    MeasureTheory.integral_fintype_prod_eq_prod (fun i ↦ (A i).indicator (ρ i))]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  exact integral_indicator (hA i)

/-- For `M` nonnegative measurable probability densities `ρ i`, the real-valued product measure
of a measurable box `Set.univ.pi A` equals the box integral of `continuousSpaceDensity M ρ`. -/
theorem measureReal_pi_withDensity_eq_integral_continuousSpaceDensity {M : ℕ}
    (ρ : Fin M → ℝ → ℝ) (hρ_nonneg : ∀ i x, 0 ≤ ρ i x) (hρ_meas : ∀ i, Measurable (ρ i))
    (hρ_prob : ∀ i, ∫⁻ x, ENNReal.ofReal (ρ i x) = 1)
    (A : Fin M → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi (fun i ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ρ i x)))).real
        (Set.univ.pi A) =
      ∫ x in Set.univ.pi A, continuousSpaceDensity M ρ x
        ∂(Measure.pi (fun _ : Fin M ↦ volume)) := by
  have h_int_factor : ∀ i : Fin M, Integrable (ρ i) volume := by
    intro i
    refine ⟨(hρ_meas i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_eq : (fun x ↦ ‖ρ i x‖ₑ) = fun x ↦ ENNReal.ofReal (ρ i x) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hρ_nonneg i x)]
    rw [h_eq, hρ_prob i]
    exact ENNReal.one_lt_top
  have h_int_prod :
      Integrable (continuousSpaceDensity M ρ) (Measure.pi (fun _ : Fin M ↦ volume)) :=
    Integrable.fintype_prod h_int_factor
  have h_meas_eq :
      (Measure.pi (fun i ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ρ i x))))
          (Set.univ.pi A) =
        ENNReal.ofReal (∫ x in Set.univ.pi A, continuousSpaceDensity M ρ x
          ∂(Measure.pi (fun _ : Fin M ↦ volume))) := by
    rw [measurePi_withDensity_eq_withDensity_continuousSpaceDensity ρ hρ_nonneg hρ_meas hρ_prob,
      withDensity_apply _ (MeasurableSet.univ_pi hA)]
    exact (ofReal_integral_eq_lintegral_ofReal h_int_prod.integrableOn
      (ae_of_all _ (fun x ↦ continuousSpaceDensity_nonneg (fun i ↦ hρ_nonneg i (x i))))).symm
  rw [Measure.real_def, h_meas_eq, ENNReal.toReal_ofReal
    (setIntegral_nonneg (MeasurableSet.univ_pi hA)
      (fun x _ ↦ continuousSpaceDensity_nonneg (fun i ↦ hρ_nonneg i (x i))))]

/-- For `M` nonnegative measurable probability densities `ρ i`, the real-valued product measure
of a measurable box `Set.univ.pi A` factors into `∏ i : Fin M, ∫ x in A i, ρ i x`. -/
theorem measureReal_pi_withDensity_eq_prod_integral {M : ℕ}
    (ρ : Fin M → ℝ → ℝ) (hρ_nonneg : ∀ i x, 0 ≤ ρ i x) (hρ_meas : ∀ i, Measurable (ρ i))
    (hρ_prob : ∀ i, ∫⁻ x, ENNReal.ofReal (ρ i x) = 1)
    (A : Fin M → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi (fun i ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ρ i x)))).real
        (Set.univ.pi A) =
      ∏ i : Fin M, ∫ x in A i, ρ i x := by
  rw [measureReal_pi_withDensity_eq_integral_continuousSpaceDensity
      ρ hρ_nonneg hρ_meas hρ_prob A hA,
    setIntegral_univ_pi_continuousSpaceDensity ρ A hA]

/-- For `M` independent one-dimensional Wiener processes starting at `y : Fin M → ℝ` and
time `0 < t`, the product Gaussian probability of a measurable box `Set.univ.pi A` equals both
the box integral of `continuousSpaceDensity M (fun i ↦ wienerTransitionDensity t (y i))` and the
product of the marginal transition integrals. -/
theorem measureReal_pi_gaussianReal_eq_integral_continuousSpaceDensity {M : ℕ}
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) (y : Fin M → ℝ)
    (A : Fin M → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi (fun i ↦ gaussianReal (y i) t)).real (Set.univ.pi A) =
      ∫ x in Set.univ.pi A, continuousSpaceDensity M
        (fun i ↦ wienerTransitionDensity (t : ℝ) (y i)) x
        ∂(Measure.pi (fun _ : Fin M ↦ volume)) := by
  have ht_ne : t ≠ 0 := by
    intro h
    rw [h] at ht
    exact lt_irrefl 0 ht
  have h_eq : (fun i : Fin M ↦ gaussianReal (y i) t) =
      fun i ↦ volume.withDensity
        (fun x ↦ ENNReal.ofReal (wienerTransitionDensity (t : ℝ) (y i) x)) := by
    ext i
    rw [gaussianReal_of_var_ne_zero (y i) ht_ne]
    rfl
  rw [h_eq]
  exact measureReal_pi_withDensity_eq_integral_continuousSpaceDensity
    (fun i ↦ wienerTransitionDensity (t : ℝ) (y i))
    (fun i x ↦ wienerTransitionDensity_nonneg _ _ _)
    (fun i ↦ measurable_gaussianPDFReal (y i) t)
    (fun i ↦ lintegral_gaussianPDFReal_eq_one (y i) ht_ne) A hA

/-- **Section 4.A covariance formula discrepancy (`b2.tex`, line 864)**: for a Wiener process
$W_t = y + B_t$ starting at $y \neq 0$, the printed uncentered cross-moment $\mathbb{E}[W_t W_s]
= y^2 + \min(t, s)$ strictly exceeds $\min(t, s)$, whereas the centered covariance
$\mathbb{E}[(W_t - y)(W_s - y)] = \min(t, s)$ holds (`covariance_add_isBrownianReal_eq_min`). -/
theorem expectation_mul_add_isBrownianReal_ne_min_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {y : ℝ} (hy : y ≠ 0)
    (t s : ℝ≥0) :
    ∫ ω, (y + B t ω) * (y + B s ω) ∂P ≠ min (t : ℝ) (s : ℝ) := by
  rw [expectation_mul_add_isBrownianReal_eq_sq_add_min hB y t s]
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  linarith

/-- **Section 4.A, Definition 7 (`b2.tex`, lines 882–890)**: the single-particle Wiener path space
$C(\mathbb{R}_{\ge 0}, \mathbb{R})$ of continuous trajectories on $\mathbb{R}_{\ge 0}$. -/
abbrev WienerPathSpace := C(ℝ≥0, ℝ)

/-- **Section 4.A, Definition 7 (`b2.tex`, lines 882–890)**: the $M$-fold product Wiener sample
space $\Omega_{\mathbb{S}^B} = \Omega_1 \times \cdots \times \Omega_M$ of $M$ continuous
trajectories, on which the space process $\mathbb{S}^B$ is the identity map. -/
abbrev ContinuousSpaceProduct (M : ℕ) := Fin M → WienerPathSpace

/-- The canonical identity space process $\mathbb{S}^B(\omega_1, \dots, \omega_M) =
(\omega_1, \dots, \omega_M)$ on $\Omega_{\mathbb{S}^B}$ (Definition 7, `b2.tex`, line 889). -/
def continuousSpaceProcessId (M : ℕ) : ContinuousSpaceProduct M → ContinuousSpaceProduct M := id

@[simp]
theorem continuousSpaceProcessId_apply (M : ℕ) (ω : ContinuousSpaceProduct M) :
    continuousSpaceProcessId M ω = ω := rfl

/-- Evaluating the identity space process `continuousSpaceProcessId M` at time `t : ℝ≥0` yields
the configuration tuple `fun i ↦ ω i t` in $\mathbb{R}^M$ (`b2.tex`, lines 889–891). -/
def continuousSpaceProcessIdEval (M : ℕ) (t : ℝ≥0) (ω : ContinuousSpaceProduct M) : Fin M → ℝ :=
  fun i ↦ continuousSpaceProcessId M ω i t

@[simp]
theorem continuousSpaceProcessIdEval_apply (M : ℕ) (t : ℝ≥0) (ω : ContinuousSpaceProduct M)
    (i : Fin M) : continuousSpaceProcessIdEval M t ω i = ω i t := rfl

end BrownianMotionBridges

end Papers.arxiv_1803_04916
