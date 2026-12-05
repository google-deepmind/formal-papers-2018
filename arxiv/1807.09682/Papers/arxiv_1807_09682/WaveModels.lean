module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Daniel Appelo,
   "Wasserstein metric-driven Bayesian inversion with applications to signal processing",
   arXiv:1807.09682 (v3), https://arxiv.org/abs/1807.09682. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.PDE.Wave.DAlembert

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# One-Dimensional and Two-Dimensional Elastodynamic Wave Forward Models

This module formalizes the one-dimensional scalar wave and two-dimensional elastodynamic forward
models, material parameterizations, source terms, acquisition geometries, and PDE operators from
Sections 5.1 and 5.2 of Motamed and Appelö (`arXiv:1807.09682v3`):

1. **One-dimensional source inversion (Section 5.1)**: the triple-Gaussian initial pulse
   `waveInitialPulse`, its `C²` regularity and positivity, the d'Alembert Cauchy solution
   `wave1DSolution` via `TauCeti.PDE.dAlembert`, classical PDE and initial-condition satisfaction,
   uniqueness, energy conservation, and the 7-receiver / 101-time-step discrete grids for
   Examples 1A and 1B.
2. **Two-dimensional elastodynamic source inversion (Section 5.2)**: the two-layer elastic domain
   `elasticDomain = [-10000, 10000] × [-15000, 0]`, piecewise density and wave speeds, Lamé
   parameter recovery `lameMu` and `lameLambda` with exact P- and S-wave speed verification, the
   isotropic Hooke stress tensor `isotropicStress`, the elastodynamic residual
   `elastodynamicResidual` via `Elasticity.tensorDiv`, planar P- and S-wave consistency, the
   Gaussian source time function, positive-definite moment tensor `seismicMomentTensor`, and the
   90-receiver surface array over 641 time steps.

The two-dimensional acoustic material inversion model from Section 5.3 is formalized in
`Papers/arxiv_1807_09682/AcousticModel.lean`.

## Main declarations

* `Papers.arxiv_1807_09682.waveInitialPulse`, `wave1DSolution`, `wave1DSolution_eq`,
  `contDiff_wave1DSolution`, `wave1DSolution_pde`, `eq_wave1DSolution_of_pde`,
  `wave1DSolution_energy_eq`, `wave1DTimeGrid`, `wave1DReceiver`, `wave1DSimSignal1A`,
  `wave1DSimSignal1B`.
* `Papers.arxiv_1807_09682.elasticDomain`, `elasticTopLayer`, `elasticBottomLayer`,
  `elasticFreeSurface`, `elasticDensity`, `elasticCp`, `elasticCs`, `lameMu`, `lameLambda`,
  `isotropicStress`, `isotropicStress_isSymm`, `isotropicStress_eq_deformationMatrix`,
  `elastodynamicResidual`, `seismicSourceTime`, `seismicMomentTensor`,
  `seismicMomentTensor_posDef`, `elasticReceiver`, `elasticTimeGrid`.

## Source correspondence

* Section 5.1 (lines 644–992 of `Revised_paper.tex`, `arXiv:1807.09682v3`): Eqs. (8)–(10)
  (`\eqref{dalembert}`, `wave1DSolution_eq`), initial pulse (`waveInitialPulse`), and synthetic
  observation grids (`wave1DReceiver`, `wave1DTimeGrid`, `wave1DTrueParam1A`,
  `wave1DTrueParam1B`).
* Section 5.2 (lines 995–1200 of `Revised_paper.tex`, `arXiv:1807.09682v3`): Eqs. (11)–(13)
  (`\eqref{elastic}`, `\eqref{elastic_1st}`–`\eqref{elastic_4th}`, `\eqref{stress}`,
  `\eqref{source}`), Lamé recovery, moment tensor `M`, and `N_r = 90` surface receivers
  (`elasticReceiver`).
-/

public section

noncomputable section

namespace Papers.arxiv_1807_09682

open Set Function MeasureTheory
open scoped Real InnerProductSpace Matrix

/-! ### Section 5.1: One-Dimensional Source Inversion Problem -/

section OneDimensionalWave

/-- Triple-Gaussian initial displacement profile for the 1D wave Cauchy problem with source center
`x₀` and amplitude `a`. -/
@[expose] def waveInitialPulse (x₀ a x : ℝ) : ℝ :=
  a * (Real.exp (-100 * (x - x₀ - 0.5) ^ 2) +
    Real.exp (-100 * (x - x₀) ^ 2) + Real.exp (-100 * (x - x₀ + 0.5) ^ 2))

/-- Unfolding equation for `waveInitialPulse`. -/
theorem waveInitialPulse_def (x₀ a x : ℝ) :
    waveInitialPulse x₀ a x =
      a * (Real.exp (-100 * (x - x₀ - 0.5) ^ 2) +
        Real.exp (-100 * (x - x₀) ^ 2) + Real.exp (-100 * (x - x₀ + 0.5) ^ 2)) := rfl

/-- Strict positivity of `waveInitialPulse x₀ a x` whenever `0 < a`. -/
theorem waveInitialPulse_pos {x₀ a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < waveInitialPulse x₀ a x :=
  mul_pos ha (add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _))

/-- Nonnegativity of `waveInitialPulse x₀ a x` whenever `0 ≤ a`. -/
theorem waveInitialPulse_nonneg {x₀ a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ waveInitialPulse x₀ a x :=
  mul_nonneg ha (add_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (Real.exp_pos _).le)

/-- The triple-Gaussian initial pulse is smooth of arbitrary order `n : WithTop ℕ∞`. -/
theorem contDiff_waveInitialPulse_top {n : WithTop ℕ∞} (x₀ a : ℝ) :
    ContDiff ℝ n (waveInitialPulse x₀ a) := by
  have h1 : ContDiff ℝ n fun x : ℝ ↦ Real.exp (-100 * (x - x₀ - 0.5) ^ 2) :=
    Real.contDiff_exp.comp
      (contDiff_const.mul (((contDiff_id.sub contDiff_const).sub contDiff_const).pow 2))
  have h2 : ContDiff ℝ n fun x : ℝ ↦ Real.exp (-100 * (x - x₀) ^ 2) :=
    Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  have h3 : ContDiff ℝ n fun x : ℝ ↦ Real.exp (-100 * (x - x₀ + 0.5) ^ 2) :=
    Real.contDiff_exp.comp
      (contDiff_const.mul (((contDiff_id.sub contDiff_const).add contDiff_const).pow 2))
  exact contDiff_const.mul ((h1.add h2).add h3)

/-- The triple-Gaussian initial pulse is of class `C²`. -/
theorem contDiff_waveInitialPulse (x₀ a : ℝ) : ContDiff ℝ 2 (waveInitialPulse x₀ a) :=
  contDiff_waveInitialPulse_top x₀ a

/-- Classical d'Alembert forward solution to the 1D wave Cauchy problem with initial displacement
`waveInitialPulse x₀ a` and zero initial velocity. -/
@[expose] def wave1DSolution (x₀ a t x : ℝ) : ℝ :=
  TauCeti.PDE.dAlembert (waveInitialPulse x₀ a) 0 t x

/-- Unfolding equation for `wave1DSolution`. -/
theorem wave1DSolution_def (x₀ a t x : ℝ) :
    wave1DSolution x₀ a t x = TauCeti.PDE.dAlembert (waveInitialPulse x₀ a) 0 t x := rfl

/-- Closed-form d'Alembert representation of `wave1DSolution` as the half-sum of left- and
right-moving copies of `waveInitialPulse x₀ a`. -/
theorem wave1DSolution_eq (x₀ a t x : ℝ) :
    wave1DSolution x₀ a t x =
      (1 / 2 : ℝ) * waveInitialPulse x₀ a (x - t) +
        (1 / 2 : ℝ) * waveInitialPulse x₀ a (x + t) := by
  rw [wave1DSolution_def, TauCeti.PDE.dAlembert_zero_right, smul_eq_mul]; ring

/-- The d'Alembert forward solution `wave1DSolution x₀ a` is `C²` jointly in space-time. -/
theorem contDiff_wave1DSolution (x₀ a : ℝ) : ContDiff ℝ 2 (uncurry (wave1DSolution x₀ a)) :=
  TauCeti.PDE.contDiff_dAlembert (contDiff_waveInitialPulse x₀ a) contDiff_const

/-- `wave1DSolution x₀ a` solves the 1D wave equation `∂ₜ² u = ∂ₓ² u` everywhere on `ℝ × ℝ`. -/
theorem wave1DSolution_pde (x₀ a t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ wave1DSolution x₀ a r x) s) t =
      deriv (deriv (wave1DSolution x₀ a t)) x :=
  TauCeti.PDE.deriv_deriv_dAlembert (contDiff_waveInitialPulse x₀ a) contDiff_const t x

/-- Initial displacement condition `u(0, x) = waveInitialPulse x₀ a x`. -/
@[simp]
theorem wave1DSolution_time_zero (x₀ a x : ℝ) :
    wave1DSolution x₀ a 0 x = waveInitialPulse x₀ a x :=
  TauCeti.PDE.dAlembert_time_zero (waveInitialPulse x₀ a) 0 x

/-- Initial velocity condition `∂ₜ u(0, x) = 0`. -/
@[simp]
theorem deriv_wave1DSolution_time_zero (x₀ a x : ℝ) :
    deriv (fun t ↦ wave1DSolution x₀ a t x) 0 = 0 :=
  TauCeti.PDE.deriv_dAlembert_zero
    ((contDiff_waveInitialPulse x₀ a).differentiable two_ne_zero) continuous_const x

/-- Positivity of the 1D forward wave field whenever `a > 0`. -/
theorem wave1DSolution_pos {x₀ a : ℝ} (ha : 0 < a) (t x : ℝ) :
    0 < wave1DSolution x₀ a t x := by
  rw [wave1DSolution_eq]
  exact add_pos (mul_pos (by norm_num) (waveInitialPulse_pos ha (x - t)))
    (mul_pos (by norm_num) (waveInitialPulse_pos ha (x + t)))

/-- Uniqueness for the 1D Cauchy problem: any `C²` solution to `∂ₜ² u = ∂ₓ² u` with initial data
`(waveInitialPulse x₀ a, 0)` equals `wave1DSolution x₀ a`. -/
theorem eq_wave1DSolution_of_pde {x₀ a : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (uncurry u))
    (hpde : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x)
    (h0 : u 0 = waveInitialPulse x₀ a)
    (h1 : ∀ x, deriv (fun t ↦ u t x) 0 = 0) :
    u = wave1DSolution x₀ a :=
  TauCeti.PDE.eq_of_deriv_deriv_eq_of_eq_initial hu (contDiff_wave1DSolution x₀ a) hpde
    (wave1DSolution_pde x₀ a) (by rw [h0]; funext x; exact (wave1DSolution_time_zero x₀ a x).symm)
    fun x ↦ by rw [h1 x, deriv_wave1DSolution_time_zero]

/-- Energy conservation for `wave1DSolution x₀ a` in time-zero comparison form. -/
theorem wave1DSolution_energy_eq_time_zero (x₀ a t : ℝ) :
    ∫⁻ x, (‖deriv (fun s ↦ wave1DSolution x₀ a s x) t‖ₑ ^ 2 +
        ‖deriv (wave1DSolution x₀ a t) x‖ₑ ^ 2) =
      ∫⁻ x, (‖deriv (fun s ↦ wave1DSolution x₀ a s x) 0‖ₑ ^ 2 +
        ‖deriv (wave1DSolution x₀ a 0) x‖ₑ ^ 2) :=
  TauCeti.PDE.lintegral_enorm_deriv_sq_add_enorm_deriv_sq_eq (contDiff_wave1DSolution x₀ a)
    (wave1DSolution_pde x₀ a) t

/-- Energy conservation for `wave1DSolution x₀ a` in terms of the initial pulse gradient energy. -/
theorem wave1DSolution_energy_eq (x₀ a t : ℝ) :
    ∫⁻ x, (‖deriv (fun s ↦ wave1DSolution x₀ a s x) t‖ₑ ^ 2 +
        ‖deriv (wave1DSolution x₀ a t) x‖ₑ ^ 2) =
      ∫⁻ x, ‖deriv (waveInitialPulse x₀ a) x‖ₑ ^ 2 := by
  rw [wave1DSolution_energy_eq_time_zero]
  refine lintegral_congr fun x ↦ ?_
  have hz : deriv (fun s ↦ wave1DSolution x₀ a s x) 0 = 0 := deriv_wave1DSolution_time_zero x₀ a x
  have h0 : wave1DSolution x₀ a 0 = waveInitialPulse x₀ a :=
    funext (wave1DSolution_time_zero x₀ a)
  rw [hz, h0, eNorm_zero]; simp

/-- Final observation horizon `T = 5` in Section 5.1. -/
@[expose] def wave1DFinalTime : ℝ := 5

/-- Number of discrete time levels `N = 101` in Section 5.1. -/
@[expose] def wave1DNumTimeSteps : ℕ := 101

/-- Number of receivers `N_r = 7` in Section 5.1. -/
@[expose] def wave1DNumReceivers : ℕ := 7

/-- Time step `Δt = T / (N - 1) = 0.05` in the 1D examples. -/
@[expose] def wave1DTimeStep : ℝ := wave1DFinalTime / ((wave1DNumTimeSteps : ℝ) - 1)

/-- Numerical value `wave1DTimeStep = 0.05`. -/
theorem wave1DTimeStep_eq : wave1DTimeStep = 0.05 := by
  rw [wave1DTimeStep, wave1DFinalTime, wave1DNumTimeSteps]; norm_num

/-- Discrete time level `t_k = k * Δt` (`k : Fin 101`, 0-indexed) over `[0, 5]`. -/
@[expose] def wave1DTimeGrid (k : Fin 101) : ℝ := (k : ℝ) * wave1DTimeStep

/-- Initial time node `wave1DTimeGrid 0 = 0`. -/
@[simp] theorem wave1DTimeGrid_zero : wave1DTimeGrid 0 = 0 := by simp [wave1DTimeGrid]

/-- Final time node `wave1DTimeGrid 100 = 5`. -/
@[simp] theorem wave1DTimeGrid_last : wave1DTimeGrid (Fin.last 100) = 5 := by
  simp [wave1DTimeGrid, wave1DTimeStep_eq]; norm_num

/-- Strict monotonicity of the discrete 1D time grid `wave1DTimeGrid`. -/
theorem wave1DTimeGrid_strictMono : StrictMono wave1DTimeGrid := by
  intro i j hij; rw [wave1DTimeGrid, wave1DTimeGrid, wave1DTimeStep_eq]
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith

/-- Every discrete time level `wave1DTimeGrid k` lies in `[0, wave1DFinalTime]`. -/
theorem wave1DTimeGrid_mem_Icc (k : Fin 101) :
    wave1DTimeGrid k ∈ Set.Icc 0 wave1DFinalTime := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk100 : (k : ℝ) ≤ 100 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  rw [wave1DTimeGrid, wave1DTimeStep_eq, wave1DFinalTime]
  exact ⟨by linarith, by linarith⟩

/-- Uniform receiver array `x_r = -3 + r` (`r : Fin 7`, 0-indexed) at `{-3, -2, ..., 3}`. -/
@[expose] def wave1DReceiver (r : Fin 7) : ℝ := -3 + (r : ℝ)

/-- Coordinate of the leftmost 1D receiver `wave1DReceiver 0 = -3`. -/
@[simp] theorem wave1DReceiver_zero : wave1DReceiver 0 = -3 := by simp [wave1DReceiver]

/-- Coordinate of the rightmost 1D receiver `wave1DReceiver 6 = 3`. -/
@[simp] theorem wave1DReceiver_last : wave1DReceiver (Fin.last 6) = 3 := by
  simp [wave1DReceiver]; norm_num

/-- Strict monotonicity of the 1D receiver array `wave1DReceiver`. -/
theorem wave1DReceiver_strictMono : StrictMono wave1DReceiver := by
  intro i j hij; rw [wave1DReceiver, wave1DReceiver]
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith

/-- Every 1D receiver coordinate `wave1DReceiver r` lies in `[-3, 3]`. -/
theorem wave1DReceiver_mem_Icc (r : Fin 7) : wave1DReceiver r ∈ Set.Icc (-3) 3 := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hr6 : (r : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  rw [wave1DReceiver]; exact ⟨by linarith, by linarith⟩

/-- True amplitude parameter `θ* = 5` for Example 1A (with fixed `x₀ = 0`). -/
@[expose] def wave1DTrueParam1A : ℝ := 5

/-- True parameter pair `θ* = (0, 5)` for Example 1B. -/
@[expose] def wave1DTrueParam1B : ℝ × ℝ := (0, 5)

/-- Simulated discrete-time signal at receiver `r` and time index `k` for Example 1A (`x₀ = 0`). -/
@[expose] def wave1DSimSignal1A (a : ℝ) (r : Fin 7) (k : Fin 101) : ℝ :=
  wave1DSolution 0 a (wave1DTimeGrid k) (wave1DReceiver r)

/-- Simulated discrete-time signal at receiver `r` and time index `k` for Example 1B. -/
@[expose] def wave1DSimSignal1B (θ : ℝ × ℝ) (r : Fin 7) (k : Fin 101) : ℝ :=
  wave1DSolution θ.1 θ.2 (wave1DTimeGrid k) (wave1DReceiver r)

/-- Compatibility identity `wave1DSimSignal1A a = wave1DSimSignal1B (0, a)`. -/
theorem wave1DSimSignal1A_eq_1B (a : ℝ) (r : Fin 7) (k : Fin 101) :
    wave1DSimSignal1A a r k = wave1DSimSignal1B (0, a) r k := rfl

/-- Strict positivity of `wave1DSimSignal1A a r k` whenever `0 < a`. -/
theorem wave1DSimSignal1A_pos {a : ℝ} (ha : 0 < a) (r : Fin 7) (k : Fin 101) :
    0 < wave1DSimSignal1A a r k :=
  wave1DSolution_pos ha (wave1DTimeGrid k) (wave1DReceiver r)

/-- Strict positivity of `wave1DSimSignal1B θ r k` whenever `0 < θ.2`. -/
theorem wave1DSimSignal1B_pos {θ : ℝ × ℝ} (ha : 0 < θ.2) (r : Fin 7) (k : Fin 101) :
    0 < wave1DSimSignal1B θ r k :=
  wave1DSolution_pos ha (wave1DTimeGrid k) (wave1DReceiver r)

/-- The true Example 1A amplitude `5` lies in the open prior interval `(2, 8)`. -/
theorem wave1DTrueParam1A_mem_prior : wave1DTrueParam1A ∈ Set.Ioo 2 8 := by
  rw [wave1DTrueParam1A]; norm_num

/-- The true Example 1B parameter pair `(0, 5)` lies in `(-3, 3) × (2, 8)`. -/
theorem wave1DTrueParam1B_mem_prior :
    wave1DTrueParam1B.1 ∈ Set.Ioo (-3) 3 ∧ wave1DTrueParam1B.2 ∈ Set.Ioo 2 8 := by
  rw [wave1DTrueParam1B]; norm_num

end OneDimensionalWave

/-! ### Section 5.2: Two-Dimensional Elastodynamic Source Inversion -/

section Elastodynamic2D

/-- Computational domain `[-10000, 10000] × [-15000, 0]` for the 2D seismic problem. -/
@[expose] def elasticDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-10000) 10000 ∧ x 1 ∈ Set.Icc (-15000) 0}

/-- Top elastic layer `D_I = {x ∈ D | -1000 ≤ x₁}` (depth `0` down to `-1000`). -/
@[expose] def elasticTopLayer : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ elasticDomain ∧ -1000 ≤ x 1}

/-- Closed bottom elastic layer `D_II = {x ∈ D | x₁ ≤ -1000}` (depth `-1000` down to `-15000`). -/
@[expose] def elasticBottomLayer : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ elasticDomain ∧ x 1 ≤ -1000}

/-- Strict bottom elastic layer `{x ∈ D | x₁ < -1000}` away from the `x₁ = -1000` interface. -/
@[expose] def elasticBottomInterior : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ elasticDomain ∧ x 1 < -1000}

/-- Free surface `∂D_0 = {x ∈ D | x₁ = 0}` where stress-free Neumann conditions hold. -/
@[expose] def elasticFreeSurface : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ elasticDomain ∧ x 1 = 0}

/-- Boundary of the rectangular domain `elasticDomain`. -/
@[expose] def elasticBoxBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ elasticDomain ∧ (x 0 = -10000 ∨ x 0 = 10000 ∨ x 1 = -15000 ∨ x 1 = 0)}

/-- Non-reflecting Clayton–Engquist boundary `∂D_1 = ∂D \ ∂D_0`. -/
@[expose] def elasticAbsorbingBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  elasticBoxBoundary \ elasticFreeSurface

/-- Inclusion of the top elastic layer `elasticTopLayer` in `elasticDomain`. -/
theorem elasticTopLayer_subset_domain : elasticTopLayer ⊆ elasticDomain := fun _ hx ↦ hx.1

/-- Inclusion of the closed bottom elastic layer `elasticBottomLayer` in `elasticDomain`. -/
theorem elasticBottomLayer_subset_domain : elasticBottomLayer ⊆ elasticDomain := fun _ hx ↦ hx.1

/-- Inclusion of the strict bottom interior `elasticBottomInterior` in `elasticBottomLayer`. -/
theorem elasticBottomInterior_subset_bottomLayer : elasticBottomInterior ⊆ elasticBottomLayer :=
  fun _ hx ↦ ⟨hx.1, hx.2.le⟩

/-- Covering of `elasticDomain` by the union of `elasticTopLayer` and `elasticBottomLayer`. -/
theorem elasticTopLayer_union_bottomLayer :
    elasticTopLayer ∪ elasticBottomLayer = elasticDomain := by
  ext x; simp only [mem_union, elasticTopLayer, elasticBottomLayer, mem_ofPred_eq]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
  rcases le_total (-1000 : ℝ) (x 1) with htop | hbot
  · exact Or.inl ⟨hx, htop⟩
  · exact Or.inr ⟨hx, hbot⟩

/-- Inclusion of the free surface `elasticFreeSurface` in `elasticDomain`. -/
theorem elasticFreeSurface_subset_domain : elasticFreeSurface ⊆ elasticDomain := fun _ hx ↦ hx.1

/-- Inclusion of the free surface `elasticFreeSurface` in `elasticTopLayer`. -/
theorem elasticFreeSurface_subset_topLayer : elasticFreeSurface ⊆ elasticTopLayer :=
  fun _ hx ↦ ⟨hx.1, by rw [hx.2]; norm_num⟩

/-- Inclusion of the free surface `elasticFreeSurface` in `elasticBoxBoundary`. -/
theorem elasticFreeSurface_subset_boundary : elasticFreeSurface ⊆ elasticBoxBoundary :=
  fun _ hx ↦ ⟨hx.1, Or.inr (Or.inr (Or.inr hx.2))⟩

/-- Partition of `elasticBoxBoundary` as `elasticFreeSurface ∪ elasticAbsorbingBoundary`. -/
theorem elasticFreeSurface_union_absorbing :
    elasticFreeSurface ∪ elasticAbsorbingBoundary = elasticBoxBoundary :=
  union_sdiff_cancel elasticFreeSurface_subset_boundary

/-- Disjointness of `elasticFreeSurface` and `elasticAbsorbingBoundary`. -/
theorem elasticFreeSurface_disjoint_absorbing :
    Disjoint elasticFreeSurface elasticAbsorbingBoundary :=
  disjoint_sdiff_self_right

/-- Layered material density `ν(x)`: `2600` on `D_I` (`-1000 ≤ x₁`) and `2700` below `-1000`. -/
@[expose] def elasticDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if -1000 ≤ x 1 then 2600 else 2700

/-- Layered P-wave speed `c_p(x)`: `4000` on `D_I` (`-1000 ≤ x₁`) and `6000` below `-1000`. -/
@[expose] def elasticCp (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if -1000 ≤ x 1 then 4000 else 6000

/-- Layered S-wave speed `c_s(x)`: `2000` on `D_I` (`-1000 ≤ x₁`) and `3464` below `-1000`. -/
@[expose] def elasticCs (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical exact if -1000 ≤ x 1 then 2000 else 3464

/-- Constant density `2600` on `elasticTopLayer`. -/
theorem elasticDensity_eq_top {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ elasticTopLayer) :
    elasticDensity x = 2600 := by
  have hx1 : -1000 ≤ x 1 := hx.2
  classical rw [elasticDensity]; split_ifs <;> linarith

/-- Constant density `2700` below the interface `x 1 < -1000`. -/
theorem elasticDensity_eq_bottom {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 < -1000) :
    elasticDensity x = 2700 := by
  classical rw [elasticDensity]; split_ifs <;> linarith

/-- Constant P-wave speed `4000` on `elasticTopLayer`. -/
theorem elasticCp_eq_top {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ elasticTopLayer) :
    elasticCp x = 4000 := by
  have hx1 : -1000 ≤ x 1 := hx.2
  classical rw [elasticCp]; split_ifs <;> linarith

/-- Constant P-wave speed `6000` below the interface `x 1 < -1000`. -/
theorem elasticCp_eq_bottom {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 < -1000) :
    elasticCp x = 6000 := by
  classical rw [elasticCp]; split_ifs <;> linarith

/-- Constant S-wave speed `2000` on `elasticTopLayer`. -/
theorem elasticCs_eq_top {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ elasticTopLayer) :
    elasticCs x = 2000 := by
  have hx1 : -1000 ≤ x 1 := hx.2
  classical rw [elasticCs]; split_ifs <;> linarith

/-- Constant S-wave speed `3464` below the interface `x 1 < -1000`. -/
theorem elasticCs_eq_bottom {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 < -1000) :
    elasticCs x = 3464 := by
  classical rw [elasticCs]; split_ifs <;> linarith

/-- Strict positivity of `elasticDensity x` everywhere. -/
theorem elasticDensity_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < elasticDensity x := by
  classical rw [elasticDensity]; split_ifs <;> norm_num

/-- Strict positivity of `elasticCp x` everywhere. -/
theorem elasticCp_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < elasticCp x := by
  classical rw [elasticCp]; split_ifs <;> norm_num

/-- Strict positivity of `elasticCs x` everywhere. -/
theorem elasticCs_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < elasticCs x := by
  classical rw [elasticCs]; split_ifs <;> norm_num

/-- Shear modulus `μ = ν * c_s ^ 2` recovered from density `ν` and S-wave speed `c_s`. -/
@[expose] def lameMu (ν cs : ℝ) : ℝ := ν * cs ^ 2

/-- First Lamé parameter `λ = ν * (c_p ^ 2 - 2 * c_s ^ 2)` recovered from `(ν, c_p, c_s)`. -/
@[expose] def lameLambda (ν cp cs : ℝ) : ℝ := ν * (cp ^ 2 - 2 * cs ^ 2)

/-- Unfolding equation for `lameMu`. -/
theorem lameMu_def (ν cs : ℝ) : lameMu ν cs = ν * cs ^ 2 := rfl

/-- Unfolding equation for `lameLambda`. -/
theorem lameLambda_def (ν cp cs : ℝ) : lameLambda ν cp cs = ν * (cp ^ 2 - 2 * cs ^ 2) := rfl

/-- Recovery of the shear wave speed `√(μ / ν) = c_s`. -/
theorem sqrt_lameMu_div {ν cs : ℝ} (hν : 0 < ν) (hcs : 0 ≤ cs) :
    √(lameMu ν cs / ν) = cs := by
  rw [lameMu_def, mul_div_cancel_left₀ _ hν.ne', Real.sqrt_sq hcs]

/-- Recovery of the longitudinal wave speed `√((2 * μ + λ) / ν) = c_p`. -/
theorem sqrt_two_mul_lameMu_add_lameLambda_div {ν cp cs : ℝ} (hν : 0 < ν) (hcp : 0 ≤ cp) :
    √((2 * lameMu ν cs + lameLambda ν cp cs) / ν) = cp := by
  have hnum : 2 * lameMu ν cs + lameLambda ν cp cs = ν * cp ^ 2 := by
    rw [lameMu_def, lameLambda_def]; ring
  rw [hnum, mul_div_cancel_left₀ _ hν.ne', Real.sqrt_sq hcp]

/-- Positivity of `lameMu ν cs` whenever `0 < ν` and `0 < cs`. -/
theorem lameMu_pos {ν cs : ℝ} (hν : 0 < ν) (hcs : 0 < cs) : 0 < lameMu ν cs :=
  mul_pos hν (sq_pos_of_pos hcs)

/-- Nonnegativity of `lameLambda ν cp cs` whenever `0 < ν` and `2 * cs ^ 2 ≤ cp ^ 2`. -/
theorem lameLambda_nonneg {ν cp cs : ℝ} (hν : 0 < ν) (h : 2 * cs ^ 2 ≤ cp ^ 2) :
    0 ≤ lameLambda ν cp cs :=
  mul_nonneg hν.le (sub_nonneg.mpr h)

/-- Positivity of `lameLambda ν cp cs` whenever `0 < ν` and `2 * cs ^ 2 < cp ^ 2`. -/
theorem lameLambda_pos {ν cp cs : ℝ} (hν : 0 < ν) (h : 2 * cs ^ 2 < cp ^ 2) :
    0 < lameLambda ν cp cs :=
  mul_pos hν (sub_pos.mpr h)

/-- Explicit numerical Lamé parameters in the top and bottom layers of Section 5.2. -/
theorem lame_layer_values :
    lameMu 2600 2000 = 10400000000 ∧ lameLambda 2600 4000 2000 = 20800000000 ∧
      lameMu 2700 3464 = 32398099200 ∧ lameLambda 2700 6000 3464 = 32403801600 := by
  simp only [lameMu_def, lameLambda_def]; norm_num

/-- Spatially varying shear modulus `μ(x)` in the two-layer elastic medium. -/
@[expose]
def elasticMu (x : EuclideanSpace ℝ (Fin 2)) : ℝ := lameMu (elasticDensity x) (elasticCs x)

/-- Spatially varying first Lamé parameter `λ(x)` in the two-layer elastic medium. -/
@[expose] def elasticLambda (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lameLambda (elasticDensity x) (elasticCp x) (elasticCs x)

/-- Positivity of `elasticMu x` everywhere. -/
theorem elasticMu_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < elasticMu x :=
  lameMu_pos (elasticDensity_pos x) (elasticCs_pos x)

/-- Positivity of `elasticLambda x` everywhere. -/
theorem elasticLambda_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < elasticLambda x := by
  rw [elasticLambda]; refine lameLambda_pos (elasticDensity_pos x) ?_
  classical rw [elasticCp, elasticCs]; split_ifs <;> norm_num

/-- Shear modulus `10400000000` on `elasticTopLayer`. -/
theorem elasticMu_eq_top {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ elasticTopLayer) :
    elasticMu x = 10400000000 := by
  rw [elasticMu, elasticDensity_eq_top hx, elasticCs_eq_top hx, lame_layer_values.1]

/-- First Lamé parameter `20800000000` on `elasticTopLayer`. -/
theorem elasticLambda_eq_top {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ elasticTopLayer) :
    elasticLambda x = 20800000000 := by
  rw [elasticLambda, elasticDensity_eq_top hx, elasticCp_eq_top hx, elasticCs_eq_top hx,
    lame_layer_values.2.1]

/-- Shear modulus `32398099200` below the interface `x 1 < -1000`. -/
theorem elasticMu_eq_bottom {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 < -1000) :
    elasticMu x = 32398099200 := by
  rw [elasticMu, elasticDensity_eq_bottom hx, elasticCs_eq_bottom hx, lame_layer_values.2.2.1]

/-- First Lamé parameter `32403801600` below the interface `x 1 < -1000`. -/
theorem elasticLambda_eq_bottom {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 < -1000) :
    elasticLambda x = 32403801600 := by
  rw [elasticLambda, elasticDensity_eq_bottom hx, elasticCp_eq_bottom hx, elasticCs_eq_bottom hx,
    lame_layer_values.2.2.2]

/-- Consistency identity `√(μ(x) / ν(x)) = c_s(x)` across the two-layer elastic medium. -/
theorem elastic_cs_eq_sqrt (x : EuclideanSpace ℝ (Fin 2)) :
    √(elasticMu x / elasticDensity x) = elasticCs x :=
  sqrt_lameMu_div (elasticDensity_pos x) (elasticCs_pos x).le

/-- Consistency identity `√((2 μ(x) + λ(x)) / ν(x)) = c_p(x)` across the two-layer medium. -/
theorem elastic_cp_eq_sqrt (x : EuclideanSpace ℝ (Fin 2)) :
    √((2 * elasticMu x + elasticLambda x) / elasticDensity x) = elasticCp x :=
  sqrt_two_mul_lameMu_add_lameLambda_div (elasticDensity_pos x) (elasticCp_pos x).le

/-- Isotropic Hooke stress tensor `λ (div u) I + 2 μ ε(∇u)` at `x`, constructed from
`Elasticity.vectorDiv`, `Matrix.infinitesimalStrain`, and `Matrix.deformationMatrix`. -/
@[expose] def isotropicStress (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (lam * Elasticity.vectorDiv u x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (2 * mu) • Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

/-- Unfolding equation for `isotropicStress`. -/
theorem isotropicStress_def (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    isotropicStress lam mu u x =
      (lam * Elasticity.vectorDiv u x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * mu) • Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := rfl

/-- The isotropic Hooke stress tensor is symmetric everywhere. -/
theorem isotropicStress_isSymm (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (isotropicStress lam mu u x).IsSymm := by
  rw [isotropicStress_def]
  exact ((Matrix.isSymm_one).smul _).add
    ((Matrix.isSymm_infinitesimalStrain (Matrix.deformationMatrix u x)).smul _)

/-- Equivalence between `isotropicStress` and `λ (div u) I + μ (∇u + (∇u)ᵀ)`. -/
theorem isotropicStress_eq_deformationMatrix (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    isotropicStress lam mu u x =
      (lam * Elasticity.vectorDiv u x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        mu • (Matrix.deformationMatrix u x + (Matrix.deformationMatrix u x)ᵀ) := by
  rw [isotropicStress_def, Matrix.infinitesimalStrain_def, smul_smul]
  have h2 : (2 * mu) * (1 / 2 : ℝ) = mu := by ring
  rw [h2]

/-- Vanishing of `isotropicStress` on the zero displacement field. -/
@[simp]
theorem isotropicStress_zero (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isotropicStress lam mu 0 x = 0 := by
  have h0 : HasFDerivAt (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 0) x := by
    convert hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x; simp
  have hdef : Matrix.deformationMatrix (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      x = 0 := Matrix.deformationMatrix_eq_of_hasFDerivAt h0
  have hdiv : Elasticity.vectorDiv (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x =
      0 := by rw [Elasticity.vectorDiv_def, hdef, Matrix.trace_zero]
  rw [isotropicStress_def, hdiv, hdef, Matrix.infinitesimalStrain_zero, mul_zero, zero_smul,
    smul_zero, add_zero]

/-- Infinitesimal rigid motions `x ↦ A x + b` with skew-symmetric `Aᵀ = -A` induce zero isotropic
Hooke stress. -/
theorem isotropicStress_affine_skew {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : Aᵀ = -A)
    (b : EuclideanSpace ℝ (Fin 2)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    isotropicStress lam mu (fun y ↦ A.toEuclideanLin y + b) x = 0 := by
  have hdef : Matrix.deformationMatrix (fun y ↦ A.toEuclideanLin y + b) x = A :=
    Matrix.deformationMatrix_affine A b x
  have htr : A.trace = 0 := by
    have hneg : A.trace = -A.trace := by
      calc A.trace = Aᵀ.trace := (Matrix.trace_transpose A).symm
        _ = (-A).trace := by rw [hA]
        _ = -A.trace := Matrix.trace_neg A
    linarith
  have hdiv : Elasticity.vectorDiv (fun y ↦ A.toEuclideanLin y + b) x = 0 := by
    rw [Elasticity.vectorDiv_def, hdef, htr]
  rw [isotropicStress_def, hdiv, hdef, Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hA,
    mul_zero, zero_smul, smul_zero, add_zero]

/-- Spatially varying isotropic stress tensor `σ(u)(x)` on the layered elastic domain. -/
@[expose] def elasticStress (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  isotropicStress (elasticLambda x) (elasticMu x) u x

/-- Symmetry of the layered isotropic stress tensor `elasticStress u x`. -/
theorem elasticStress_isSymm (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : (elasticStress u x).IsSymm :=
  isotropicStress_isSymm (elasticLambda x) (elasticMu x) u x

/-- Elastodynamic PDE residual `ν(x) ∂ₜ² u(t, x) - ∇ · σ(u(t, ·))(x)`. -/
@[expose] def elastodynamicResidual
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  elasticDensity x • deriv (fun s ↦ deriv (fun r ↦ u r x) s) t -
    Elasticity.tensorDiv (fun y ↦ elasticStress (u t) y) x

/-- Unfolding equation for `elastodynamicResidual`. -/
theorem elastodynamicResidual_def
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    elastodynamicResidual u t x =
      elasticDensity x • deriv (fun s ↦ deriv (fun r ↦ u r x) s) t -
        Elasticity.tensorDiv (fun y ↦ elasticStress (u t) y) x := rfl

/-- The elastodynamic PDE residual vanishes on the zero displacement field. -/
@[simp]
theorem elastodynamicResidual_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    elastodynamicResidual 0 t x = 0 := by
  have ht : deriv (fun s ↦ deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) s) t = 0 := by
    simp
  have hx : Elasticity.tensorDiv (fun y ↦ elasticStress 0 y) x = 0 := by
    ext i; rw [Elasticity.tensorDiv_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hz : (fun y ↦ elasticStress 0 y i j) = 0 := by
      funext y; simp only [elasticStress, isotropicStress_zero, Matrix.zero_apply, Pi.zero_apply]
    rw [hz]; simp
  rw [elastodynamicResidual_def]
  change elasticDensity x •
      deriv (fun s ↦ deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) s) t -
    Elasticity.tensorDiv (fun y ↦ elasticStress 0 y) x = 0
  rw [ht, hx, smul_zero, sub_zero]

/-- Free-surface traction vector `σ(u)(x) · e₂` on the top boundary `x₁ = 0`. -/
@[expose] def elasticFreeSurfaceTraction
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (elasticStress u x).toEuclideanLin (EuclideanSpace.single 1 (1 : ℝ))

/-- Component evaluation of the free-surface traction vector `elasticFreeSurfaceTraction u x`. -/
@[simp]
theorem elasticFreeSurfaceTraction_apply
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    elasticFreeSurfaceTraction u x i = elasticStress u x i 1 := by
  rw [elasticFreeSurfaceTraction]
  change ((elasticStress u x).mulVec (EuclideanSpace.single 1 (1 : ℝ))) i = elasticStress u x i 1
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

/-- Vanishing of the free-surface traction on the zero displacement field. -/
@[simp]
theorem elasticFreeSurfaceTraction_zero (x : EuclideanSpace ℝ (Fin 2)) :
    elasticFreeSurfaceTraction 0 x = 0 := by ext i; simp [elasticStress]

private lemma hasDerivAt_planeWave {ϕ : ℝ → ℝ} (hϕ : Differentiable ℝ ϕ) (c t z : ℝ) :
    HasDerivAt (fun s ↦ ϕ (z - c * s)) (-c * deriv ϕ (z - c * t)) t := by
  have harg : HasDerivAt (fun s ↦ z - c * s) (-c) t := by
    simpa only [sub_eq_add_neg, zero_add, mul_one] using
      (hasDerivAt_const t z).fun_sub ((hasDerivAt_id' t).const_mul c)
  simpa only [Function.comp_def, mul_comm] using (hϕ (z - c * t)).hasDerivAt.comp t harg

private lemma second_deriv_planeWave_vec {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ 2 ϕ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (t z : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ ϕ (z - c * r) • v) s) t =
      (c ^ 2 * deriv (deriv ϕ) (z - c * t)) • v := by
  have h1 := hϕ.differentiable two_ne_zero
  have h2 := hϕ.differentiable_deriv_two
  have ht1 : (fun s ↦ deriv (fun r ↦ ϕ (z - c * r) • v) s) =
      fun s ↦ (-c * deriv ϕ (z - c * s)) • v :=
    funext fun s ↦ ((hasDerivAt_planeWave h1 c s z).smul_const v).deriv
  rw [ht1, (((hasDerivAt_planeWave h2 c t z).const_mul (-c)).smul_const v).deriv]; ring_nf

private lemma fderiv_planeWave_e0_mul {ϕ : ℝ → ℝ} (hϕ2 : Differentiable ℝ (deriv ϕ))
    (k c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ k * deriv ϕ (y 0 - c * t)) x =
      (k * deriv (deriv ϕ) (x 0 - c * t)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - c * t)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const (c * t)
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv ϕ (y 0 - c * t))
      (deriv (deriv ϕ) (x 0 - c * t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa only [Function.comp_def] using (hϕ2 (x 0 - c * t)).hasDerivAt.comp_hasFDerivAt x harg
  rw [(hcomp.const_mul k).fderiv, smul_smul]

private lemma deformationMatrix_planeWave_e0 {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 0) • v) x =
      Matrix.of fun i j : Fin 2 ↦ if j = 0 then deriv ψ (x 0) * v i else 0 := by
  have hp0 := (hψ (x 0)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp0' : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 0) • v) =
      fun y ↦ (ψ ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) y • v := rfl
  rw [hp0', Matrix.deformationMatrix_def, (hp0.smul_const v).fderiv]
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin.apply_symm_apply]
  ext z i
  change ((ContinuousLinearMap.smulRight (deriv ψ (x 0) •
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v) z) i =
    ((Matrix.of fun i j : Fin 2 ↦
      if j = 0 then deriv ψ (x 0) * v i else 0).mulVec z) i
  fin_cases i
  · change (deriv ψ (x 0) * z 0) * v 0 = _
    simp [Matrix.mulVec, dotProduct]; ring
  · change (deriv ψ (x 0) * z 0) * v 1 = _
    simp [Matrix.mulVec, dotProduct]; ring

private lemma deriv_shift_const {ϕ : ℝ → ℝ} (hϕ1 : Differentiable ℝ ϕ) (a y : ℝ) :
    deriv (fun z ↦ ϕ (z - a)) y = deriv ϕ (y - a) := by
  have harg : HasDerivAt (fun z ↦ z - a) 1 y := (hasDerivAt_id' y).sub_const a
  have hd : HasDerivAt (fun z ↦ ϕ (z - a)) (deriv ϕ (y - a)) y := by
    simpa only [Function.comp_def, mul_one] using (hϕ1 (y - a)).hasDerivAt.comp y harg
  exact hd.deriv

/-- Homogeneous isotropic P-wave solution: for any `C²` profile `ϕ`, `0 < ν`, `0 ≤ 2 * μ + λ`,
and `c_p = √((2 * μ + λ) / ν)`, the longitudinal plane wave `u(t, x) = ϕ(x₀ - c_p t) e₀`
solves `ν ∂ₜ² u - ∇ · σ(u) = 0` everywhere. -/
theorem homogeneous_elastodynamic_pWave {ν lam mu : ℝ} (hν : 0 < ν) (hmod : 0 ≤ 2 * mu + lam)
    {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ 2 ϕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let cp : ℝ := √((2 * mu + lam) / ν)
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun s y ↦ ϕ (y 0 - cp * s) • EuclideanSpace.single 0 (1 : ℝ)
    ν • deriv (fun s ↦ deriv (fun r ↦ u r x) s) t -
      Elasticity.tensorDiv (fun y ↦ isotropicStress lam mu (u t) y) x = 0 := by
  intro cp u
  have hϕ1 := hϕ.differentiable two_ne_zero
  have hϕ2 := hϕ.differentiable_deriv_two
  have hcp_sq : ν * cp ^ 2 = 2 * mu + lam := by
    rw [show cp = √((2 * mu + lam) / ν) from rfl, Real.sq_sqrt (div_nonneg hmod hν.le),
      mul_div_cancel₀ _ hν.ne']
  have ht2 := second_deriv_planeWave_vec hϕ cp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t (x 0)
  have hstress : ∀ y : EuclideanSpace ℝ (Fin 2), isotropicStress lam mu (u t) y =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then lam + 2 * mu else lam) * deriv ϕ (y 0 - cp * t)
        else 0 := by
    intro y
    let ψ : ℝ → ℝ := fun z ↦ ϕ (z - cp * t)
    have hψ : Differentiable ℝ ψ := hϕ1.comp (differentiable_id.sub_const (cp * t))
    have hdef : Matrix.deformationMatrix (u t) y =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then deriv ψ (y 0) else 0 := by
      have hdm := deformationMatrix_planeWave_e0 hψ
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y
      change Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 0) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y = _
      rw [hdm]; ext i j; fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]
    have hdψ : deriv ψ (y 0) = deriv ϕ (y 0 - cp * t) := deriv_shift_const hϕ1 (cp * t) (y 0)
    have hdiv : Elasticity.vectorDiv (u t) y = deriv ϕ (y 0 - cp * t) := by
      rw [Elasticity.vectorDiv_def, hdef, Matrix.trace_fin_two]; simp [hdψ]
    rw [isotropicStress_eq_deformationMatrix, hdiv, hdef, hdψ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
  have hdivσ : Elasticity.tensorDiv (fun y ↦ isotropicStress lam mu (u t) y) x =
      ((lam + 2 * mu) * deriv (deriv ϕ) (x 0 - cp * t)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; rw [Elasticity.tensorDiv_apply]; simp_rw [hstress]
    fin_cases i
    · simp [Fin.sum_univ_two, fderiv_planeWave_e0_mul hϕ2 (lam + 2 * mu) cp t x,
        EuclideanSpace.single]
    · simp [Fin.sum_univ_two, fderiv_planeWave_e0_mul hϕ2 lam cp t x, EuclideanSpace.single]
  change ν • deriv (fun s ↦ deriv (fun r ↦ ϕ (x 0 - cp * r) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) s) t -
    Elasticity.tensorDiv (fun y ↦ isotropicStress lam mu (u t) y) x = 0
  rw [ht2, hdivσ, smul_smul]
  have hcoeff : ν * (cp ^ 2 * deriv (deriv ϕ) (x 0 - cp * t)) =
      (lam + 2 * mu) * deriv (deriv ϕ) (x 0 - cp * t) := by
    calc ν * (cp ^ 2 * deriv (deriv ϕ) (x 0 - cp * t))
        = (ν * cp ^ 2) * deriv (deriv ϕ) (x 0 - cp * t) := by ring
      _ = (lam + 2 * mu) * deriv (deriv ϕ) (x 0 - cp * t) := by rw [hcp_sq]; ring
  rw [hcoeff, sub_self]

/-- Homogeneous isotropic S-wave solution: for any `C²` profile `ϕ`, `0 < ν`, `0 ≤ μ`, and
`c_s = √(μ / ν)`, the transverse plane wave `u(t, x) = ϕ(x₀ - c_s t) e₁` solves
`ν ∂ₜ² u - ∇ · σ(u) = 0` everywhere. -/
theorem homogeneous_elastodynamic_sWave {ν lam mu : ℝ} (hν : 0 < ν) (hmu : 0 ≤ mu)
    {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ 2 ϕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let cs : ℝ := √(mu / ν)
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun s y ↦ ϕ (y 0 - cs * s) • EuclideanSpace.single 1 (1 : ℝ)
    ν • deriv (fun s ↦ deriv (fun r ↦ u r x) s) t -
      Elasticity.tensorDiv (fun y ↦ isotropicStress lam mu (u t) y) x = 0 := by
  intro cs u
  have hϕ1 := hϕ.differentiable two_ne_zero
  have hϕ2 := hϕ.differentiable_deriv_two
  have hcs_sq : ν * cs ^ 2 = mu := by
    rw [show cs = √(mu / ν) from rfl, Real.sq_sqrt (div_nonneg hmu hν.le),
      mul_div_cancel₀ _ hν.ne']
  have ht2 := second_deriv_planeWave_vec hϕ cs (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t (x 0)
  have hstress : ∀ y : EuclideanSpace ℝ (Fin 2), isotropicStress lam mu (u t) y =
      Matrix.of fun i j : Fin 2 ↦ if i ≠ j then mu * deriv ϕ (y 0 - cs * t) else 0 := by
    intro y
    let ψ : ℝ → ℝ := fun z ↦ ϕ (z - cs * t)
    have hψ : Differentiable ℝ ψ := hϕ1.comp (differentiable_id.sub_const (cs * t))
    have hdef : Matrix.deformationMatrix (u t) y =
        Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then deriv ψ (y 0) else 0 := by
      have hdm := deformationMatrix_planeWave_e0 hψ
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y
      change Matrix.deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 0) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y = _
      rw [hdm]; ext i j; fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]
    have hdψ : deriv ψ (y 0) = deriv ϕ (y 0 - cs * t) := deriv_shift_const hϕ1 (cs * t) (y 0)
    have hdiv : Elasticity.vectorDiv (u t) y = 0 := by
      rw [Elasticity.vectorDiv_def, hdef, Matrix.trace_fin_two]; simp
    rw [isotropicStress_eq_deformationMatrix, hdiv, hdef, hdψ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  have hdivσ : Elasticity.tensorDiv (fun y ↦ isotropicStress lam mu (u t) y) x =
      (mu * deriv (deriv ϕ) (x 0 - cs * t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; rw [Elasticity.tensorDiv_apply]; simp_rw [hstress]
    fin_cases i <;>
      simp [Fin.sum_univ_two, fderiv_planeWave_e0_mul hϕ2 mu cs t x, EuclideanSpace.single]
  change ν • deriv (fun s ↦ deriv (fun r ↦ ϕ (x 0 - cs * r) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) s) t -
    Elasticity.tensorDiv (fun y ↦ isotropicStress lam mu (u t) y) x = 0
  rw [ht2, hdivσ, smul_smul]
  have hcoeff : ν * (cs ^ 2 * deriv (deriv ϕ) (x 0 - cs * t)) =
      mu * deriv (deriv ϕ) (x 0 - cs * t) := by
    calc ν * (cs ^ 2 * deriv (deriv ϕ) (x 0 - cs * t))
        = (ν * cs ^ 2) * deriv (deriv ϕ) (x 0 - cs * t) := by ring
      _ = mu * deriv (deriv ϕ) (x 0 - cs * t) := by rw [hcs_sq]
  rw [hcoeff, sub_self]

/-- Seismic source time function `S(t) = (ω_s / √(2π)) exp(-ω_s² (t - t_s)² / 2)`. -/
@[expose] def seismicSourceTime (ωs ts t : ℝ) : ℝ :=
  (ωs / √(2 * Real.pi)) * Real.exp (-(ωs ^ 2) * (t - ts) ^ 2 / 2)

/-- Unfolding equation for `seismicSourceTime`. -/
theorem seismicSourceTime_def (ωs ts t : ℝ) :
    seismicSourceTime ωs ts t =
      (ωs / √(2 * Real.pi)) * Real.exp (-(ωs ^ 2) * (t - ts) ^ 2 / 2) := rfl

/-- Positivity of `seismicSourceTime ωs ts t` whenever `0 < ωs`. -/
theorem seismicSourceTime_pos {ωs : ℝ} (hω : 0 < ωs) (ts t : ℝ) :
    0 < seismicSourceTime ωs ts t :=
  mul_pos (div_pos hω (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

/-- Peak value `seismicSourceTime ωs ts ts = ωs / √(2π)` at center time `t = ts`. -/
theorem seismicSourceTime_at_center (ωs ts : ℝ) :
    seismicSourceTime ωs ts ts = ωs / √(2 * Real.pi) := by simp [seismicSourceTime]

/-- Smoothness of `seismicSourceTime ωs ts` to any order `n : WithTop ℕ∞`. -/
theorem contDiff_seismicSourceTime {n : WithTop ℕ∞} (ωs ts : ℝ) :
    ContDiff ℝ n (seismicSourceTime ωs ts) :=
  contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).div_const 2))

/-- Base symmetric moment matrix with diagonal entries `10¹⁰` and off-diagonal entries
`0.8 · 10¹⁰`. -/
@[expose] def seismicMomentMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1e10 else 0.8e10

/-- Point moment tensor `M = m_s • seismicMomentMatrix`. -/
@[expose] def seismicMomentTensor (ms : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ms • seismicMomentMatrix

/-- Symmetry of the base seismic moment matrix `seismicMomentMatrix`. -/
theorem seismicMomentMatrix_isSymm : seismicMomentMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of the scaled seismic moment tensor `seismicMomentTensor ms`. -/
theorem seismicMomentTensor_isSymm (ms : ℝ) : (seismicMomentTensor ms).IsSymm :=
  seismicMomentMatrix_isSymm.smul ms

/-- Positive definiteness of the base seismic moment matrix `seismicMomentMatrix`. -/
theorem seismicMomentMatrix_posDef : seismicMomentMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos seismicMomentMatrix_isSymm ?_
  intro x hx
  have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  have hquad : star x ⬝ᵥ (seismicMomentMatrix *ᵥ x) =
      0.8e10 * (x 0 + x 1) ^ 2 + 0.2e10 * (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, seismicMomentMatrix,
      Matrix.of_apply]
    norm_num; ring
  rw [hquad]
  have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases hxne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hterm1 : 0 ≤ (0.8e10 : ℝ) * (x 0 + x 1) ^ 2 := by positivity
  have hterm2 : 0 < (0.2e10 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by positivity
  linarith

/-- Positive definiteness of `seismicMomentTensor ms` whenever `0 < ms`. -/
theorem seismicMomentTensor_posDef {ms : ℝ} (hms : 0 < ms) :
    (seismicMomentTensor ms).PosDef :=
  seismicMomentMatrix_posDef.smul hms

/-- Number of receivers `N_r = 90` on the elastic free surface. -/
@[expose] def elasticNumReceivers : ℕ := 90

/-- Uniform surface receiver array `x_r = (-8900 + 200 r, 0)` (`r : Fin 90`, 0-indexed). -/
@[expose] def elasticReceiver (r : Fin 90) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-8900 + 200 * (r : ℝ), 0]

/-- Coordinates of the first elastic surface receiver `r = 0` at `(-8900, 0)`. -/
@[simp]
theorem elasticReceiver_zero :
    elasticReceiver 0 = WithLp.toLp 2 ![-8900, 0] := by
  ext i; fin_cases i <;> simp [elasticReceiver]

/-- Coordinates of the last elastic surface receiver `r = 89` at `(8900, 0)`. -/
@[simp]
theorem elasticReceiver_last :
    elasticReceiver (Fin.last 89) = WithLp.toLp 2 ![8900, 0] := by
  ext i; fin_cases i <;> simp [elasticReceiver]; norm_num

/-- All 90 surface receiver coordinates in `elasticReceiver` are pairwise distinct. -/
theorem elasticReceiver_injective : Function.Injective elasticReceiver := by
  intro r₁ r₂ h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp only [elasticReceiver, Matrix.cons_val_zero] at h0
  have hcast : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hcast)

/-- Every surface receiver `elasticReceiver r` lies on `elasticFreeSurface`. -/
theorem elasticReceiver_mem_freeSurface (r : Fin 90) :
    elasticReceiver r ∈ elasticFreeSurface := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hr89 : (r : ℝ) ≤ 89 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · change (-10000 : ℝ) ≤ -8900 + 200 * (r : ℝ) ∧ -8900 + 200 * (r : ℝ) ≤ 10000
    constructor <;> linarith
  · change (-15000 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0; norm_num

/-- Every surface receiver `elasticReceiver r` lies in `elasticDomain`. -/
theorem elasticReceiver_mem_domain (r : Fin 90) : elasticReceiver r ∈ elasticDomain :=
  elasticFreeSurface_subset_domain (elasticReceiver_mem_freeSurface r)

/-- Every surface receiver `elasticReceiver r` lies in `elasticFreeSurface ∩ elasticDomain`. -/
theorem elasticReceiver_mem_freeSurface_inter_domain (r : Fin 90) :
    elasticReceiver r ∈ elasticFreeSurface ∩ elasticDomain :=
  ⟨elasticReceiver_mem_freeSurface r, elasticReceiver_mem_domain r⟩

/-- Total scalar trace count `2 * N_r = 180` in Section 5.2. -/
@[expose] def elasticNumTraces : ℕ := 2 * elasticNumReceivers

/-- Final observation horizon `T = 8` in Section 5.2. -/
@[expose] def elasticFinalTime : ℝ := 8

/-- Number of discrete time levels `N = 641` in Section 5.2. -/
@[expose] def elasticNumTimeSteps : ℕ := 641

/-- Time step `Δt = T / (N - 1) = 0.0125` in Section 5.2. -/
@[expose] def elasticTimeStep : ℝ := elasticFinalTime / ((elasticNumTimeSteps : ℝ) - 1)

/-- Numerical value `elasticNumTraces = 180`. -/
theorem elasticNumTraces_eq : elasticNumTraces = 180 := rfl

/-- Numerical value `elasticTimeStep = 0.0125`. -/
theorem elasticTimeStep_eq : elasticTimeStep = 0.0125 := by
  rw [elasticTimeStep, elasticFinalTime, elasticNumTimeSteps]; norm_num

/-- Discrete time grid `t_k = k * Δt` (`k : Fin 641`, 0-indexed) over `[0, 8]`. -/
@[expose] def elasticTimeGrid (k : Fin 641) : ℝ := (k : ℝ) * elasticTimeStep

/-- Initial time node `elasticTimeGrid 0 = 0`. -/
@[simp] theorem elasticTimeGrid_zero : elasticTimeGrid 0 = 0 := by simp [elasticTimeGrid]

/-- Final time node `elasticTimeGrid 640 = 8`. -/
@[simp] theorem elasticTimeGrid_last : elasticTimeGrid (Fin.last 640) = 8 := by
  simp [elasticTimeGrid, elasticTimeStep_eq]; norm_num

/-- Strict monotonicity of the discrete time grid `elasticTimeGrid`. -/
theorem elasticTimeGrid_strictMono : StrictMono elasticTimeGrid := by
  intro i j hij; rw [elasticTimeGrid, elasticTimeGrid, elasticTimeStep_eq]
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith

/-- Every discrete time level `elasticTimeGrid k` lies in `[0, elasticFinalTime]`. -/
theorem elasticTimeGrid_mem_Icc (k : Fin 641) :
    elasticTimeGrid k ∈ Set.Icc 0 elasticFinalTime := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk640 : (k : ℝ) ≤ 640 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  rw [elasticTimeGrid, elasticTimeStep_eq, elasticFinalTime]
  exact ⟨by linarith, by linarith⟩

/-- True source parameter vector `θ* = (z_s, t_s, ω_s, m_s) = (-2000, 1, 4, 10000)`. -/
@[expose] def elasticTrueParam : ℝ × ℝ × ℝ × ℝ := (-2000, 1, 4, 10000)

/-- Hypocenter coordinates `(0, z_s)` of the point moment-tensor source. -/
@[expose] def elasticSourceLocation (zs : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, zs]

/-- The true hypocenter `(0, -2000)` lies strictly in the bottom elastic layer interior. -/
theorem elasticTrueSourceLocation_mem_bottomInterior :
    elasticSourceLocation elasticTrueParam.1 ∈ elasticBottomInterior := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (-10000 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 10000; norm_num
  · change (-15000 : ℝ) ≤ -2000 ∧ (-2000 : ℝ) ≤ 0; norm_num
  · change (-2000 : ℝ) < -1000; norm_num

/-- All four coordinates of `elasticTrueParam` lie in the open prior box. -/
theorem elasticTrueParam_mem_prior :
    elasticTrueParam.1 ∈ Set.Ioo (-2200) (-1800) ∧
      elasticTrueParam.2.1 ∈ Set.Ioo 0.5 1.5 ∧
      elasticTrueParam.2.2.1 ∈ Set.Ioo 2 6 ∧
      elasticTrueParam.2.2.2 ∈ Set.Ioo 9600 10400 := by
  simp only [elasticTrueParam]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Positive definiteness of the true seismic moment tensor `seismicMomentTensor 10000`. -/
theorem elasticTrueMomentTensor_posDef :
    (seismicMomentTensor elasticTrueParam.2.2.2).PosDef :=
  seismicMomentTensor_posDef (by simp [elasticTrueParam])

end Elastodynamic2D

end Papers.arxiv_1807_09682

end

end
