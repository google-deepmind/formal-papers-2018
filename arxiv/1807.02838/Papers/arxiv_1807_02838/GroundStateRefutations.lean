module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edilberto O. Silva, "Ground state of a
   bosonic massive charged particle in the presence of external fields in a G\"odel-type
   spacetime", arXiv:1807.02838 (v1), https://arxiv.org/abs/1807.02838, DOI:
   https://doi.org/10.1140/epjp/i2018-12356-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1807_02838.SpectrumAndGroundState
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Refutations of Ground-State (`n = 0`) Branches and Unrestricted Energy Bounds

This module formalizes the refutations of the ground-state (`n = 0`) quantum-condition
branches, radial wavefunctions, and unrestricted unit energy bounds of `arXiv:1807.02838v1`
(compiled `Godell_AB_Coulomb.tex`, lines 167–225 and 240–245) using standard Lean axioms:

* `standingHypotheses_nonvacuous`: explicit joint non-vacuity witnesses on
  `somRaychaudhuriDomain` for both ground-state branches with `IsLorentzianMetric 3`.
* Branch 1 (`\label{Omega1}`, `\label{E0m1}`, `\label{cn1}`, `\label{functions}`):
  `branch1_energy_mul_vorticity_neg` proves `E * Ω < 0` for both `±groundEnergyBranch1`;
  `branch1_formal_radial_not_integrable` proves the formal radial ansatz grows to `+∞` and is not
  `IntegrableOn` `(0, ∞)` with weight `r dr`; `branch1_decaying_not_radialKGOde` proves the
  decaying replacement (`μ = |E * Ω|`) does not satisfy `radialKGOdeSolOn`.
* Branch 2 (`\label{Omega2}`, `\label{E0m2}`, `\label{cn2}`, `\label{functions}`):
  `branch2_energy_mul_vorticity_neg` proves `E * Ω < 0` for `j ≥ 0`;
  `branch2_formal_radial_not_integrable` proves blowup and non-integrability on `(0, ∞)`;
  `branch2_not_radialKGOde_of_all_signs` proves failure of `radialKGOdeSolOn` across all sign
  choices `ε_s, ε_μ, ε_lam ∈ {-1, 1}`; `branch2_fig3_counterexample` instantiates the Fig. 3(a)
  parameter tuple `(M = 1, ξ = 1, m = -3, Φ = 0)`.
* `no_normalizable_groundState_n0`: universal irreparability showing no radial exponential-Gaussian
  ansatz `r ^ s * exp(-(1/2) * μ * r² + lam * r)` with `0 < μ` solves `radialKGOdeSolOn` when
  `M ≠ 0` and `ξ ≠ 0`.
* `not_abs_groundEnergyBranch1_le_one_general` and `not_abs_groundEnergyBranch2_le_one_general`:
  counterexamples to the unrestricted claim `|[E_{0m}]_{1,2}| ≤ 1` when `|ξ| > 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_1807_02838

open Filter MeasureTheory Set TauCeti.Manifold Topology
open scoped Topology

/-! ### 1. Branch Sign Lemmas and Non-Integrability Helpers -/

private lemma branch1_den_bounds {j Φ : ℝ} {m : ℤ} (hc : branch1RealityCond j Φ m) :
    2 * (j + (m : ℝ) + Φ) + 1 < 0 ∧ 0 < 2 * (j + (m : ℝ) + Φ) + 3 := by
  have h := (branch1RealityCond_iff_between j Φ m).mp hc
  exact ⟨by linarith, by linarith⟩

private lemma branch2_den_bounds {j Φ : ℝ} {m : ℤ} (hj : 0 ≤ j)
    (hc : branch2RealityCond j Φ m) :
    2 * (-j + (m : ℝ) + Φ) - 1 < 0 ∧ 0 < 2 * (3 * j + (m : ℝ) + Φ) + 5 := by
  rw [branch2RealityCond_iff, div_neg_iff] at hc
  rcases hc with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · exfalso
    linarith
  · exact ⟨hneg, hpos⟩

private lemma branch1_energy_sq {M j Φ E : ℝ} {m : ℤ} (hc : branch1RealityCond j Φ m)
    (hE : E = groundEnergyBranch1 M j Φ m ∨ E = -groundEnergyBranch1 M j Φ m) :
    E ^ 2 = groundEnergyRatioBranch1 j Φ m * M ^ 2 := by
  rcases hE with rfl | rfl
  · exact groundEnergyBranch1_sq M j Φ m hc
  · rw [neg_sq]
    exact groundEnergyBranch1_sq M j Φ m hc

private lemma branch2_energy_sq {M j Φ E : ℝ} {m : ℤ} (hc : branch2RealityCond j Φ m)
    (hE : E = groundEnergyBranch2 M j Φ m ∨ E = -groundEnergyBranch2 M j Φ m) :
    E ^ 2 = groundEnergyRatioBranch2 j Φ m * M ^ 2 := by
  rcases hE with rfl | rfl
  · exact groundEnergyBranch2_sq M j Φ m hc
  · rw [neg_sq]
    exact groundEnergyBranch2_sq M j Φ m hc

private lemma not_integrableOn_Ioi_of_tendsto_atTop {g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop) :
    ¬ IntegrableOn g (Set.Ioi 0) := by
  intro hint
  rw [Filter.tendsto_atTop_atTop] at hg
  obtain ⟨R, hR⟩ := hg 1
  let R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : Set.Ici R₁ ⊆ Set.Ioi 0 := fun r hr ↦ lt_of_lt_of_le hR₁_pos hr
  have hint₁ : IntegrableOn g (Set.Ici R₁) := hint.mono_set hsub
  have hle : ∀ᵐ r ∂(volume.restrict (Set.Ici R₁)), ‖(1 : ℝ)‖ ≤ g r := by
    refine (ae_restrict_mem measurableSet_Ici).mono fun r hr ↦ ?_
    have hrR : R ≤ r := le_trans (le_max_left R 1) hr
    rw [Real.norm_of_nonneg zero_le_one]
    exact hR r hrR
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici R₁) :=
    hint₁.mono' aestronglyMeasurable_const hle
  have h1' := (integrableOn_const_iff (C := (1 : ℝ))).mp h1
  rcases h1' with hzero | hvol
  · simp at hzero
  · exact hvol.ne Real.volume_Ici

private lemma exp_neg_quad_radial_tendsto_and_not_integrable {j μ d : ℝ}
    (hj : 0 ≤ j) (hμ : μ < 0) :
    let g : ℝ → ℝ := fun r ↦ (r ^ j * Real.exp (-(1 / 2) * μ * r ^ 2 + d * r)) ^ 2 * r
    Tendsto g atTop atTop ∧ ¬ IntegrableOn g (Set.Ioi 0) := by
  intro g
  set c : ℝ := -μ
  have hc : 0 < c := neg_pos.mpr hμ
  have hc2 : 0 < c / 2 := half_pos hc
  have hexp_lim : Tendsto (fun r : ℝ ↦ Real.exp ((c / 2) * r)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc2)
  have hg_lim : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hexp_lim
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨max 1 (4 * |d| / c), fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
    have hrd : 4 * |d| / c ≤ r := le_trans (le_max_right _ _) hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hrpow_ge : 1 ≤ (r ^ j) ^ 2 * r := by
      have h1 : 1 ≤ r ^ j := Real.one_le_rpow hr1 hj
      have h2 : 1 ≤ (r ^ j) ^ 2 := by nlinarith
      nlinarith
    have harg : (c / 2) * r ≤ c * r ^ 2 + 2 * d * r := by
      have hsq : 0 ≤ (c / 2) * (r ^ 2 - r) := mul_nonneg hc2.le (by nlinarith)
      have hlin : 0 ≤ (c / 2) * r + 2 * d := by
        have hmul : 2 * |d| ≤ (c / 2) * r := by
          have h4 : 4 * |d| ≤ r * c := (div_le_iff₀ hc).mp hrd
          linarith
        linarith [neg_abs_le d]
      have hprod : 0 ≤ r * ((c / 2) * r + 2 * d) := mul_nonneg hr_pos.le hlin
      linarith
    have hexp_sq :
        Real.exp (-(1 / 2) * μ * r ^ 2 + d * r) ^ 2 = Real.exp (c * r ^ 2 + 2 * d * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [c]
      ring
    have hexp_ge : Real.exp ((c / 2) * r) ≤ Real.exp (c * r ^ 2 + 2 * d * r) :=
      Real.exp_le_exp.mpr harg
    have hg_eq : g r = ((r ^ j) ^ 2 * r) * Real.exp (c * r ^ 2 + 2 * d * r) := by
      dsimp only [g]
      rw [mul_pow, hexp_sq]
      ring
    rw [hg_eq]
    calc Real.exp ((c / 2) * r)
        = 1 * Real.exp ((c / 2) * r) := (one_mul _).symm
      _ ≤ ((r ^ j) ^ 2 * r) * Real.exp (c * r ^ 2 + 2 * d * r) :=
          mul_le_mul hrpow_ge hexp_ge (Real.exp_pos _).le (by positivity)
  exact ⟨hg_lim, not_integrableOn_Ioi_of_tendsto_atTop hg_lim⟩

/-! ### 2. Unified Radial Exponential-Gaussian ODE Obstruction -/

private lemma radialExpAnsatz_balance {M ξ Φ Ω E s lam μ : ℝ} {m : ℤ}
    (hξ : ξ ≠ 0) (hμ : μ ≠ 0)
    (hsol : radialKGOdeSolOn M ξ Φ Ω E m
      (fun r ↦ r ^ s * Real.exp (-(1 / 2) * μ * r ^ 2 + lam * r)) (Set.Ioi 0)) :
    E ^ 2 + M ^ 2 + μ = 0 := by
  let R : ℝ → ℝ := fun r ↦ r ^ s * Real.exp (-(1 / 2) * μ * r ^ 2 + lam * r)
  let q : ℝ → ℝ := fun r ↦ s / r - μ * r + lam
  have hR_deriv : ∀ {r : ℝ}, 0 < r → HasDerivAt R (q r * R r) r := by
    intro r hr
    have hrp : HasDerivAt (fun t : ℝ ↦ t ^ s) (s * r ^ (s - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ -(1 / 2) * μ * t ^ 2 + lam * t) (-μ * r + lam) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ -(1 / 2) * μ * t ^ 2) (-μ * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_mul (-(1 / 2) * μ)).congr_deriv (by ring)
      have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam r := by
        simpa using (hasDerivAt_id r).const_mul lam
      exact hsq.fun_add hlin
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 / 2) * μ * t ^ 2 + lam * t))
        ((-μ * r + lam) * Real.exp (-(1 / 2) * μ * r ^ 2 + lam * r)) r :=
      hexp_arg.exp.congr_deriv (mul_comm _ _)
    refine (hrp.fun_mul hexp).congr_deriv ?_
    have hsub : r * r ^ (s - 1) = r ^ s := by
      calc r * r ^ (s - 1) = r ^ (1 : ℝ) * r ^ (s - 1) := by rw [Real.rpow_one]
        _ = r ^ (1 + (s - 1)) := by rw [← Real.rpow_add hr]
        _ = r ^ s := by ring_nf
    dsimp only [R, q]
    calc s * r ^ (s - 1) * Real.exp (-(1 / 2) * μ * r ^ 2 + lam * r) +
          r ^ s * ((-μ * r + lam) * Real.exp (-(1 / 2) * μ * r ^ 2 + lam * r))
        = (s / r * (r * r ^ (s - 1)) + (-μ * r + lam) * r ^ s) *
            Real.exp (-(1 / 2) * μ * r ^ 2 + lam * r) := by field_simp [hr.ne']
      _ = _ := by rw [hsub]; ring
  let c₄ : ℝ := μ ^ 2 - (E * Ω) ^ 2
  let c₃ : ℝ := kgB E ξ Ω - 2 * lam * μ
  let c₂ : ℝ := kgK2 M ξ Ω Φ m E + lam ^ 2 - 2 * (s + 1) * μ
  let c₁ : ℝ := (2 * s + 1) * lam - kgA ξ E Ω m Φ
  let c₀ : ℝ := s ^ 2 - kgJ2 m Φ ξ
  have hpoly : ∀ r : ℝ, 0 < r → c₄ * r ^ 4 + c₃ * r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀ = 0 := by
    intro r hr
    have hev_dR : deriv R =ᶠ[𝓝 r] fun t ↦ q t * R t :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hr)) fun t ht ↦
        (hR_deriv ht).deriv
    have hq_deriv : HasDerivAt q (-s / r ^ 2 - μ) r := by
      have hinv : HasDerivAt (fun t : ℝ ↦ s / t) (-s / r ^ 2) r := by
        simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id r).inv hr.ne').const_mul s
      have hlin : HasDerivAt (fun t : ℝ ↦ μ * t) μ r := by
        simpa using (hasDerivAt_id r).const_mul μ
      exact ((hinv.fun_sub hlin).add_const lam).congr_deriv (by ring)
    have hdR2 : HasDerivAt (deriv R) ((-s / r ^ 2 - μ) * R r + q r * (q r * R r)) r :=
      (hq_deriv.fun_mul (hR_deriv hr)).congr_of_eventuallyEq hev_dR
    have hode := (radialKGOdeSolOn_iff M ξ Φ Ω E m R (Set.Ioi 0)).mp hsol r hr
    have hode_eq := hode.2.2
    rw [hdR2.deriv, (hR_deriv hr).deriv] at hode_eq
    have hfac :
        (R r / r ^ 2) * (c₄ * r ^ 4 + c₃ * r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀) = 0 := by
      rw [← hode_eq]
      dsimp only [R, q, c₄, c₃, c₂, c₁, c₀]
      field_simp [hr.ne']
      ring
    have hR_pos : 0 < R r :=
      mul_pos (Real.rpow_pos_of_pos hr s) (Real.exp_pos _)
    exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero hR_pos.ne' (pow_ne_zero 2 hr.ne'))
  have h1 := hpoly 1 (by norm_num)
  have h2 := hpoly 2 (by norm_num)
  have h3 := hpoly 3 (by norm_num)
  have h4 := hpoly 4 (by norm_num)
  have h5 := hpoly 5 (by norm_num)
  norm_num at h1 h2 h3 h4 h5
  have hc₄ : c₄ = 0 := by linarith
  have hc₃ : c₃ = 0 := by linarith
  have hc₂ : c₂ = 0 := by linarith
  have hc₁ : c₁ = 0 := by linarith
  have hEΩ2 : (E * Ω) ^ 2 = μ ^ 2 := by
    dsimp only [c₄] at hc₄
    linarith
  have hEΩ_ne : E * Ω ≠ 0 := fun h0 ↦
    pow_ne_zero 2 hμ (by rw [← hEΩ2, h0]; ring)
  have hE : E ≠ 0 := (mul_ne_zero_iff.mp hEΩ_ne).1
  have hΩ : Ω ≠ 0 := (mul_ne_zero_iff.mp hEΩ_ne).2
  have hid1 : E * Ω ^ 2 * (E * lam - ξ * μ) = 0 := by
    dsimp only [c₄, c₃] at hc₄ hc₃
    rw [kgB_def] at hc₃
    linear_combination -lam * hc₄ - (μ / 2) * hc₃
  have hElam : E * lam = ξ * μ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hid1).resolve_left (mul_ne_zero hE (pow_ne_zero 2 hΩ)))
  have hid2 : (lam ^ 2 - ξ ^ 2 * Ω ^ 2) * μ ^ 2 = 0 := by
    dsimp only [c₄, c₃] at hc₄ hc₃
    rw [kgB_def] at hc₃
    linear_combination -((lam * μ + E * ξ * Ω ^ 2) / 2) * hc₃ - (ξ ^ 2 * Ω ^ 2) * hc₄
  have hlam2 : lam ^ 2 = ξ ^ 2 * Ω ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hid2).resolve_right (pow_ne_zero 2 hμ))
  have hid3 : ξ * (E ^ 2 + M ^ 2 + μ) = 0 := by
    dsimp only [c₂, c₁] at hc₂ hc₁
    rw [kgK2_def] at hc₂
    rw [kgA_def] at hc₁
    linear_combination -ξ * hc₂ - E * hc₁ + ξ * hlam2 + (2 * s + 1) * hElam
  exact (mul_eq_zero.mp hid3).resolve_left hξ

/-- Universal irreparability theorem for `n = 0` radial exponential-Gaussian wavefunctions:
whenever `M ≠ 0`, `ξ ≠ 0`, and `0 < μ`, no function
`R(r) = r ^ s * Real.exp (-(1 / 2) * μ * r ^ 2 + lam * r)` satisfies `radialKGOdeSolOn` on
`(0, ∞)`. -/
theorem no_normalizable_groundState_n0 {M ξ : ℝ} (hM : M ≠ 0) (hξ : ξ ≠ 0)
    (E Ω Φ s lam μ : ℝ) (m : ℤ) (hμ : 0 < μ) :
    ¬ radialKGOdeSolOn M ξ Φ Ω E m
      (fun r ↦ r ^ s * Real.exp (-(1 / 2) * μ * r ^ 2 + lam * r)) (Set.Ioi 0) := by
  intro hsol
  have hbal := radialExpAnsatz_balance hξ hμ.ne' hsol
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  linarith

/-! ### 3. Joint Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Explicit joint non-vacuity witness on `somRaychaudhuriDomain` showing that all standing
hypotheses (`0 < M`, `ξ ≠ 0`, `0 < kgJ2`, `0 < j`, `j ^ 2 = kgJ2`, reality conditions,
nonvanishing energies and vorticities, and Lorentzian signature `(3, 1)`) are simultaneously
satisfied on both ground-state branches. -/
theorem standingHypotheses_nonvacuous :
    let x₀ := mkCylPt 0 1 0 0
    let j₁ := Real.sqrt (kgJ2 (-3) (9 / 5) 1)
    let E₁ := groundEnergyBranch1 1 j₁ (9 / 5) (-3)
    let Ω₁ := groundVorticityBranch1 E₁ j₁ (9 / 5) (-3)
    let j₂ := Real.sqrt (kgJ2 (-3) 0 1)
    let E₂ := groundEnergyBranch2 1 j₂ 0 (-3)
    let Ω₂ := groundVorticityBranch2 E₂ j₂ 0 (-3)
    x₀ ∈ somRaychaudhuriDomain ∧
      (0 < (1 : ℝ) ∧ (1 : ℝ) ≠ 0 ∧ 0 < kgJ2 (-3) (9 / 5) 1 ∧ 0 < j₁ ∧
        j₁ ^ 2 = kgJ2 (-3) (9 / 5) 1 ∧ branch1RealityCond j₁ (9 / 5) (-3) ∧
        E₁ ≠ 0 ∧ Ω₁ ≠ 0 ∧ IsLorentzianMetric 3 (somRaychaudhuriMetric Ω₁)) ∧
      (0 < (1 : ℝ) ∧ (1 : ℝ) ≠ 0 ∧ 0 < kgJ2 (-3) 0 1 ∧ 0 < j₂ ∧
        j₂ ^ 2 = kgJ2 (-3) 0 1 ∧ branch2RealityCond j₂ 0 (-3) ∧
        E₂ ≠ 0 ∧ Ω₂ ≠ 0 ∧ IsLorentzianMetric 3 (somRaychaudhuriMetric Ω₂)) := by
  intro x₀ j₁ E₁ Ω₁ j₂ E₂ Ω₂
  have hx₀ : x₀ ∈ somRaychaudhuriDomain := by
    rw [mem_somRaychaudhuriDomain]
    simp [x₀]
  have hJ1 : kgJ2 (-3) (9 / 5) 1 = 11 / 25 := by
    rw [kgJ2_def]
    norm_num
  have hJ1_pos : 0 < kgJ2 (-3) (9 / 5) 1 := by linarith
  have hj1_pos : 0 < j₁ := Real.sqrt_pos.mpr hJ1_pos
  have hj1_sq : j₁ ^ 2 = kgJ2 (-3) (9 / 5) 1 := Real.sq_sqrt hJ1_pos.le
  have hj1_lt : j₁ < 7 / 10 := by
    have hj1_sq_lt : j₁ ^ 2 < (7 / 10 : ℝ) ^ 2 := by linarith
    nlinarith
  have hc1 : branch1RealityCond j₁ (9 / 5) (-3) := by
    rw [branch1RealityCond_iff_between]
    constructor <;> linarith
  have hE1_ne : E₁ ≠ 0 := by
    have hr := (branch1RealityCond_iff_pos_ratio j₁ (9 / 5) (-3)).mp hc1
    dsimp only [E₁]
    rw [groundEnergyBranch1_apply, mul_one]
    exact (Real.sqrt_pos.mpr hr).ne'
  have hΩ1_ne : Ω₁ ≠ 0 := by
    dsimp only [Ω₁]
    rw [groundVorticityBranch1_apply]
    have hden : 2 * (j₁ + ((-3 : ℤ) : ℝ) + 9 / 5) + 1 ≠ 0 := by
      have := (branch1_den_bounds hc1).1
      linarith
    exact div_ne_zero (mul_ne_zero two_ne_zero hE1_ne) hden
  have hJ2 : kgJ2 (-3) 0 1 = 8 := by
    rw [kgJ2_def]
    norm_num
  have hJ2_pos : 0 < kgJ2 (-3) 0 1 := by linarith
  have hj2_pos : 0 < j₂ := Real.sqrt_pos.mpr hJ2_pos
  have hj2_sq : j₂ ^ 2 = kgJ2 (-3) 0 1 := Real.sq_sqrt hJ2_pos.le
  have hj2_gt : 2 < j₂ := by
    have : (2 : ℝ) ^ 2 < j₂ ^ 2 := by linarith
    nlinarith
  have hc2 : branch2RealityCond j₂ 0 (-3) := by
    rw [branch2RealityCond_iff]
    push_cast
    refine div_neg_of_neg_of_pos ?_ ?_ <;> linarith
  have hE2_ne : E₂ ≠ 0 := by
    have hr := (branch2RealityCond_iff_pos_ratio j₂ 0 (-3)).mp hc2
    dsimp only [E₂]
    rw [groundEnergyBranch2_apply, mul_one]
    exact (Real.sqrt_pos.mpr hr).ne'
  have hΩ2_ne : Ω₂ ≠ 0 := by
    dsimp only [Ω₂]
    rw [groundVorticityBranch2_apply]
    have hden : 2 * (-j₂ + ((-3 : ℤ) : ℝ) + 0) - 1 ≠ 0 := by
      push_cast
      linarith
    exact div_ne_zero (mul_ne_zero two_ne_zero hE2_ne) hden
  exact ⟨hx₀,
    ⟨one_pos, one_ne_zero, hJ1_pos, hj1_pos, hj1_sq, hc1, hE1_ne, hΩ1_ne,
      isLorentzianMetric_somRaychaudhuriMetric Ω₁⟩,
    ⟨one_pos, one_ne_zero, hJ2_pos, hj2_pos, hj2_sq, hc2, hE2_ne, hΩ2_ne,
      isLorentzianMetric_somRaychaudhuriMetric Ω₂⟩⟩

/-! ### 4. Refutations of Branch 1 -/

/-- Exact product identity `E * Ω = -2 M² / (2 (j + m + Φ) + 3)` on the first ground-state
branch for both energy signs `±groundEnergyBranch1`. -/
theorem branch1_energy_mul_vorticity_eq {M : ℝ} {j Φ E Ω : ℝ} {m : ℤ}
    (hc : branch1RealityCond j Φ m)
    (hE : E = groundEnergyBranch1 M j Φ m ∨ E = -groundEnergyBranch1 M j Φ m)
    (hΩ : Ω = groundVorticityBranch1 E j Φ m) :
    E * Ω = -2 * M ^ 2 / (2 * (j + (m : ℝ) + Φ) + 3) := by
  have ⟨hd₁, hd₂⟩ := branch1_den_bounds hc
  have hsq := branch1_energy_sq hc hE
  rw [groundEnergyRatioBranch1_apply] at hsq
  rw [hΩ, groundVorticityBranch1_apply]
  calc E * (2 * E / (2 * (j + (m : ℝ) + Φ) + 1))
      = 2 * E ^ 2 / (2 * (j + (m : ℝ) + Φ) + 1) := by ring
    _ = 2 * (-((2 * (j + (m : ℝ) + Φ) + 1) / (2 * (j + (m : ℝ) + Φ) + 3)) * M ^ 2) /
          (2 * (j + (m : ℝ) + Φ) + 1) := by rw [hsq]
    _ = -2 * M ^ 2 / (2 * (j + (m : ℝ) + Φ) + 3) := by
        field_simp [hd₁.ne, hd₂.ne']

/-- On the first ground-state branch, whenever `M ≠ 0` and the reality condition holds,
`E * Ω < 0` strictly for both energy signs `±groundEnergyBranch1`, violating the `ω = E Ω > 0`
assumption used in the change of variables `x = √ω r`. -/
theorem branch1_energy_mul_vorticity_neg {M : ℝ} (hM : M ≠ 0) {j Φ E Ω : ℝ} {m : ℤ}
    (hc : branch1RealityCond j Φ m)
    (hE : E = groundEnergyBranch1 M j Φ m ∨ E = -groundEnergyBranch1 M j Φ m)
    (hΩ : Ω = groundVorticityBranch1 E j Φ m) :
    E * Ω < 0 := by
  rw [branch1_energy_mul_vorticity_eq hc hE hΩ]
  have hd₂ := (branch1_den_bounds hc).2
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  exact div_neg_of_neg_of_pos (by linarith) hd₂

/-- On the first ground-state branch (`M ≠ 0`, `j ≥ 0`), the formal radial wavefunction grows to
`+∞` as `r → +∞` and is not radially square-integrable (`L²(r dr)`) on `(0, ∞)` for any real
linear-exponential coefficient `σ` (covering both the literal sign and sign-corrected ansatz). -/
theorem branch1_formal_radial_not_integrable {M : ℝ} (hM : M ≠ 0) {j : ℝ} (hj : 0 ≤ j)
    (Φ ξ σ : ℝ) {m : ℤ} {E Ω : ℝ} (hc : branch1RealityCond j Φ m)
    (hE : E = groundEnergyBranch1 M j Φ m ∨ E = -groundEnergyBranch1 M j Φ m)
    (hΩ : Ω = groundVorticityBranch1 E j Φ m) :
    let g : ℝ → ℝ := fun r ↦
      (r ^ j * Real.exp (-(1 / 2) * (E * Ω) * r ^ 2 + σ * ξ * Ω * r)) ^ 2 * r
    Tendsto g atTop atTop ∧ ¬ IntegrableOn g (Set.Ioi 0) :=
  exp_neg_quad_radial_tendsto_and_not_integrable hj
    (branch1_energy_mul_vorticity_neg hM hc hE hΩ)

/-- On the first ground-state branch (`M ≠ 0`, `ξ ≠ 0`), replacing `E * Ω < 0` by `|E * Ω| > 0` to
force Gaussian decay yields a function that fails `radialKGOdeSolOn` on `(0, ∞)` for both
energy signs and every real linear-exponential coefficient `σ`. -/
theorem branch1_decaying_not_radialKGOde {M ξ : ℝ} (hM : M ≠ 0) (hξ : ξ ≠ 0)
    (j Φ σ : ℝ) {m : ℤ} {E Ω : ℝ} (hc : branch1RealityCond j Φ m)
    (hE : E = groundEnergyBranch1 M j Φ m ∨ E = -groundEnergyBranch1 M j Φ m)
    (hΩ : Ω = groundVorticityBranch1 E j Φ m) :
    ¬ radialKGOdeSolOn M ξ Φ Ω E m
      (fun r ↦ r ^ j * Real.exp (-(1 / 2) * |E * Ω| * r ^ 2 + σ * ξ * Ω * r))
      (Set.Ioi 0) :=
  no_normalizable_groundState_n0 hM hξ E Ω Φ j (σ * ξ * Ω) |E * Ω| m
    (abs_pos.mpr (branch1_energy_mul_vorticity_neg hM hc hE hΩ).ne)

/-! ### 5. Refutations of Branch 2 and Fig. 3(a) Witness -/

/-- Exact product identity `E * Ω = -2 M² / (2 (3 j + m + Φ) + 5)` on the second ground-state
branch for both energy signs `±groundEnergyBranch2` when `0 ≤ j`. -/
theorem branch2_energy_mul_vorticity_eq {M : ℝ} {j : ℝ} (hj : 0 ≤ j) {Φ E Ω : ℝ} {m : ℤ}
    (hc : branch2RealityCond j Φ m)
    (hE : E = groundEnergyBranch2 M j Φ m ∨ E = -groundEnergyBranch2 M j Φ m)
    (hΩ : Ω = groundVorticityBranch2 E j Φ m) :
    E * Ω = -2 * M ^ 2 / (2 * (3 * j + (m : ℝ) + Φ) + 5) := by
  have ⟨hd₁, hd₂⟩ := branch2_den_bounds hj hc
  have hsq := branch2_energy_sq hc hE
  rw [groundEnergyRatioBranch2_apply] at hsq
  rw [hΩ, groundVorticityBranch2_apply]
  calc E * (2 * E / (2 * (-j + (m : ℝ) + Φ) - 1))
      = 2 * E ^ 2 / (2 * (-j + (m : ℝ) + Φ) - 1) := by ring
    _ = 2 * (-((2 * (-j + (m : ℝ) + Φ) - 1) / (2 * (3 * j + (m : ℝ) + Φ) + 5)) * M ^ 2) /
          (2 * (-j + (m : ℝ) + Φ) - 1) := by rw [hsq]
    _ = -2 * M ^ 2 / (2 * (3 * j + (m : ℝ) + Φ) + 5) := by
        field_simp [hd₁.ne, hd₂.ne']

/-- On the second ground-state branch, whenever `M ≠ 0`, `0 ≤ j`, and the reality condition holds,
`E * Ω < 0` strictly for both energy signs `±groundEnergyBranch2`. -/
theorem branch2_energy_mul_vorticity_neg {M : ℝ} (hM : M ≠ 0) {j : ℝ} (hj : 0 ≤ j)
    {Φ E Ω : ℝ} {m : ℤ} (hc : branch2RealityCond j Φ m)
    (hE : E = groundEnergyBranch2 M j Φ m ∨ E = -groundEnergyBranch2 M j Φ m)
    (hΩ : Ω = groundVorticityBranch2 E j Φ m) :
    E * Ω < 0 := by
  rw [branch2_energy_mul_vorticity_eq hj hc hE hΩ]
  have hd₂ := (branch2_den_bounds hj hc).2
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  exact div_neg_of_neg_of_pos (by linarith) hd₂

/-- On the second ground-state branch (`M ≠ 0`, `j ≥ 0`), the formal radial wavefunction grows to
`+∞` as `r → +∞` and is not radially square-integrable (`L²(r dr)`) on `(0, ∞)` for any real
linear-exponential coefficient `σ`. -/
theorem branch2_formal_radial_not_integrable {M : ℝ} (hM : M ≠ 0) {j : ℝ} (hj : 0 ≤ j)
    (Φ ξ σ : ℝ) {m : ℤ} {E Ω : ℝ} (hc : branch2RealityCond j Φ m)
    (hE : E = groundEnergyBranch2 M j Φ m ∨ E = -groundEnergyBranch2 M j Φ m)
    (hΩ : Ω = groundVorticityBranch2 E j Φ m) :
    let g : ℝ → ℝ := fun r ↦
      (r ^ j * Real.exp (-(1 / 2) * (E * Ω) * r ^ 2 + σ * ξ * Ω * r)) ^ 2 * r
    Tendsto g atTop atTop ∧ ¬ IntegrableOn g (Set.Ioi 0) :=
  exp_neg_quad_radial_tendsto_and_not_integrable hj
    (branch2_energy_mul_vorticity_neg hM hj hc hE hΩ)

/-- On the second ground-state branch (`M ≠ 0`, `ξ ≠ 0`, `j ≥ 0`), for both energy signs
`±groundEnergyBranch2`, both Gaussian signs `ε_μ ∈ {-1, 1}`, and arbitrary real exponent
multipliers `ε_s, ε_lam : ℝ` (covering all sign choices `±1`), the radial exponential-Gaussian
ansatz fails `radialKGOdeSolOn` on `(0, ∞)`. -/
theorem branch2_not_radialKGOde_of_all_signs {M ξ : ℝ} (hM : M ≠ 0) (hξ : ξ ≠ 0)
    {j : ℝ} (hj : 0 ≤ j) (Φ : ℝ) {m : ℤ} {E Ω : ℝ} (hc : branch2RealityCond j Φ m)
    (hE : E = groundEnergyBranch2 M j Φ m ∨ E = -groundEnergyBranch2 M j Φ m)
    (hΩ : Ω = groundVorticityBranch2 E j Φ m)
    (ε_s : ℝ) {ε_μ : ℝ} (hμ : ε_μ ∈ ({(-1 : ℝ), 1} : Set ℝ)) (ε_lam : ℝ) :
    ¬ radialKGOdeSolOn M ξ Φ Ω E m
      (fun r ↦ r ^ (ε_s * j) *
        Real.exp (-(1 / 2) * (ε_μ * E * Ω) * r ^ 2 + ε_lam * ξ * Ω * r))
      (Set.Ioi 0) := by
  intro hsol
  have hEΩ_eq := branch2_energy_mul_vorticity_eq hj hc hE hΩ
  have hEΩ_neg := branch2_energy_mul_vorticity_neg hM hj hc hE hΩ
  have hsq := branch2_energy_sq hc hE
  rw [groundEnergyRatioBranch2_apply] at hsq
  set d₁ : ℝ := 2 * (-j + (m : ℝ) + Φ) - 1
  set d₂ : ℝ := 2 * (3 * j + (m : ℝ) + Φ) + 5
  have hd₂ : 0 < d₂ := (branch2_den_bounds hj hc).2
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hμ_cases : ε_μ = -1 ∨ ε_μ = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hμ
  have hμ_ne : ε_μ * (E * Ω) ≠ 0 := by
    rcases hμ_cases with rfl | rfl <;> simp [hEΩ_neg.ne]
  have hsol' : radialKGOdeSolOn M ξ Φ Ω E m
      (fun r ↦ r ^ (ε_s * j) *
        Real.exp (-(1 / 2) * (ε_μ * (E * Ω)) * r ^ 2 + (ε_lam * ξ * Ω) * r))
      (Set.Ioi 0) := by
    simpa only [mul_assoc] using hsol
  have hbal := radialExpAnsatz_balance hξ hμ_ne hsol'
  have hsum : E ^ 2 + M ^ 2 = (8 * j + 6) * M ^ 2 / d₂ := by
    have hd_sub : d₂ - d₁ = 8 * j + 6 := by
      dsimp only [d₁, d₂]
      ring
    rw [hsq]
    change -(d₁ / d₂) * M ^ 2 + M ^ 2 = (8 * j + 6) * M ^ 2 / d₂
    rw [← hd_sub]
    field_simp [hd₂.ne']
    ring
  have hpos : 0 < E ^ 2 + M ^ 2 + ε_μ * (E * Ω) := by
    rw [hsum, hEΩ_eq]
    rcases hμ_cases with rfl | rfl
    · have hid : (8 * j + 6) * M ^ 2 / d₂ + (-1) * (-2 * M ^ 2 / d₂) =
          (8 * j + 8) * M ^ 2 / d₂ := by ring
      rw [hid]
      exact div_pos (mul_pos (by linarith) hM2) hd₂
    · have hid : (8 * j + 6) * M ^ 2 / d₂ + 1 * (-2 * M ^ 2 / d₂) =
          (8 * j + 4) * M ^ 2 / d₂ := by ring
      rw [hid]
      exact div_pos (mul_pos (by linarith) hM2) hd₂
  linarith

/-- Explicit counterexample on the second ground-state branch at the parameter tuple
`(M = 1, ξ = 1, m = -3, Φ = 0)`: `E * Ω < 0`, the formal radial wavefunction is non-integrable
on `(0, ∞)`, and no Gaussian sign `ε_μ ∈ {-1, 1}` with arbitrary real multipliers
`ε_s, ε_lam : ℝ` solves `radialKGOdeSolOn`. -/
theorem branch2_fig3_counterexample :
    let M : ℝ := 1
    let ξ : ℝ := 1
    let Φ : ℝ := 0
    let m : ℤ := -3
    let j : ℝ := Real.sqrt (kgJ2 m Φ ξ)
    0 < kgJ2 m Φ ξ ∧ 0 < j ∧ j ^ 2 = kgJ2 m Φ ξ ∧ branch2RealityCond j Φ m ∧
      ∀ E : ℝ, E = groundEnergyBranch2 M j Φ m ∨ E = -groundEnergyBranch2 M j Φ m →
        let Ω := groundVorticityBranch2 E j Φ m
        E * Ω < 0 ∧
          (∀ σ : ℝ,
            Tendsto (fun r : ℝ ↦
                (r ^ j * Real.exp (-(1 / 2) * (E * Ω) * r ^ 2 + σ * ξ * Ω * r)) ^ 2 * r)
              atTop atTop ∧
            ¬ IntegrableOn (fun r : ℝ ↦
                (r ^ j * Real.exp (-(1 / 2) * (E * Ω) * r ^ 2 + σ * ξ * Ω * r)) ^ 2 * r)
              (Set.Ioi 0)) ∧
          (∀ (ε_s ε_μ ε_lam : ℝ), ε_μ ∈ ({(-1 : ℝ), 1} : Set ℝ) →
            ¬ radialKGOdeSolOn M ξ Φ Ω E m
              (fun r ↦ r ^ (ε_s * j) *
                Real.exp (-(1 / 2) * (ε_μ * E * Ω) * r ^ 2 + ε_lam * ξ * Ω * r))
              (Set.Ioi 0)) := by
  intro M ξ Φ m j
  have hJ : kgJ2 m Φ ξ = 8 := by
    rw [kgJ2_def]
    norm_num [m, Φ, ξ]
  have hJ_pos : 0 < kgJ2 m Φ ξ := by linarith
  have hj_pos : 0 < j := Real.sqrt_pos.mpr hJ_pos
  have hj_sq : j ^ 2 = kgJ2 m Φ ξ := Real.sq_sqrt hJ_pos.le
  have hj_gt : 2 < j := by
    have : (2 : ℝ) ^ 2 < j ^ 2 := by linarith
    nlinarith
  have hc : branch2RealityCond j Φ m := by
    rw [branch2RealityCond_iff]
    dsimp only [m, Φ]
    push_cast
    refine div_neg_of_neg_of_pos ?_ ?_ <;> linarith
  refine ⟨hJ_pos, hj_pos, hj_sq, hc, fun E hE ↦ ?_⟩
  refine ⟨branch2_energy_mul_vorticity_neg one_ne_zero hj_pos.le hc hE rfl,
    fun σ ↦ branch2_formal_radial_not_integrable one_ne_zero hj_pos.le Φ ξ σ hc hE rfl,
    fun ε_s _ε_μ ε_lam hμ ↦
      branch2_not_radialKGOde_of_all_signs one_ne_zero one_ne_zero hj_pos.le Φ hc hE rfl
        ε_s hμ ε_lam⟩

/-! ### 6. Refutation of Unrestricted Unit Energy Bounds (`|ξ| > 1`) -/

/-- Counterexample to the unrestricted unit-interval energy bound on the first ground-state
branch when `|ξ| > 1`: for `M = 1, m = -2, Φ = 0, ξ = √(55 / 16), j = 3 / 4`, all ground-state
hypotheses hold, yet `groundEnergyBranch1 M j Φ m = √3`, so `1 < |±groundEnergyBranch1 M j Φ m|`. -/
theorem not_abs_groundEnergyBranch1_le_one_general :
    let M : ℝ := 1
    let m : ℤ := -2
    let Φ : ℝ := 0
    let ξ : ℝ := Real.sqrt (55 / 16)
    let j : ℝ := 3 / 4
    0 < M ∧ ξ ≠ 0 ∧ 0 ≤ j ∧ j ^ 2 = kgJ2 m Φ ξ ∧ branch1RealityCond j Φ m ∧
      groundEnergyBranch1 M j Φ m = Real.sqrt 3 ∧
      1 < |groundEnergyBranch1 M j Φ m| ∧ 1 < |-groundEnergyBranch1 M j Φ m| := by
  intro M m Φ ξ j
  have hξ_pos : 0 < ξ := Real.sqrt_pos.mpr (by norm_num)
  have hj2 : j ^ 2 = kgJ2 m Φ ξ := by
    rw [kgJ2_def]
    have hsq : ξ ^ 2 = 55 / 16 := Real.sq_sqrt (by norm_num)
    dsimp only [m, Φ, j]
    push_cast
    linarith
  have hc : branch1RealityCond j Φ m := by
    rw [branch1RealityCond_iff_between]
    dsimp only [m, Φ, j]
    norm_num
  have hval : groundEnergyBranch1 M j Φ m = Real.sqrt 3 := by
    rw [groundEnergyBranch1_apply, groundEnergyRatioBranch1_apply]
    dsimp only [M, m, Φ, j]
    norm_num
  have hlt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have habs : 1 < |groundEnergyBranch1 M j Φ m| := by
    rw [hval, abs_of_pos (by linarith)]
    exact hlt
  refine ⟨one_pos, hξ_pos.ne', by norm_num, hj2, hc, hval, habs, ?_⟩
  rw [abs_neg]
  exact habs

/-- Counterexample to the unrestricted unit-interval energy bound on the second ground-state
branch when `|ξ| > 1`: for `M = 1, m = -2, Φ = 0, ξ = √(15 / 4), j = 1 / 2`, all ground-state
hypotheses hold, yet `groundEnergyBranch2 M j Φ m = √(3 / 2)`, so
`1 < |±groundEnergyBranch2 M j Φ m|`. -/
theorem not_abs_groundEnergyBranch2_le_one_general :
    let M : ℝ := 1
    let m : ℤ := -2
    let Φ : ℝ := 0
    let ξ : ℝ := Real.sqrt (15 / 4)
    let j : ℝ := 1 / 2
    0 < M ∧ ξ ≠ 0 ∧ 0 ≤ j ∧ j ^ 2 = kgJ2 m Φ ξ ∧ branch2RealityCond j Φ m ∧
      groundEnergyBranch2 M j Φ m = Real.sqrt (3 / 2) ∧
      1 < |groundEnergyBranch2 M j Φ m| ∧ 1 < |-groundEnergyBranch2 M j Φ m| := by
  intro M m Φ ξ j
  have hξ_pos : 0 < ξ := Real.sqrt_pos.mpr (by norm_num)
  have hj2 : j ^ 2 = kgJ2 m Φ ξ := by
    rw [kgJ2_def]
    have hsq : ξ ^ 2 = 15 / 4 := Real.sq_sqrt (by norm_num)
    dsimp only [m, Φ, j]
    push_cast
    linarith
  have hc : branch2RealityCond j Φ m := by
    rw [branch2RealityCond_iff]
    dsimp only [m, Φ, j]
    norm_num
  have hval : groundEnergyBranch2 M j Φ m = Real.sqrt (3 / 2) := by
    rw [groundEnergyBranch2_apply, groundEnergyRatioBranch2_apply]
    dsimp only [M, m, Φ, j]
    norm_num
  have hlt : 1 < Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have habs : 1 < |groundEnergyBranch2 M j Φ m| := by
    rw [hval, abs_of_pos (by linarith)]
    exact hlt
  refine ⟨one_pos, hξ_pos.ne', by norm_num, hj2, hc, hval, habs, ?_⟩
  rw [abs_neg]
  exact habs

end Papers.arxiv_1807_02838

end
