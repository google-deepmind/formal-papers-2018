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

public import Papers.arxiv_1807_02838.KleinGordon
public import PaperLib.Analysis.ODE.BiconfluentHeunSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Energy Spectrum, Ground-State Quantum Conditions, and Null-Field Limit

This module formalizes the polynomial truncation, relativistic energy spectrum, ground-state
(`n = 0`) quantum conditions, sharp energy-magnitude bounds, and external-field-null limit
of `arXiv:1807.02838v1` (compiled `Godell_AB_Coulomb.tex`, lines 131–191 and 208–239) using
standard Lean axioms:

* Polynomial truncation degree `biconfluentHeunCoeffPoly_natDegree_eq` showing `A_{n+1}` has
  degree `n + 1` in `δ` (documenting the line 139–140 typo claiming degree `n`), together with
  series collapse under Eqs. `\ref{cndA}` and `\ref{cndB}`.
* Energy quadratic `energyQuad` (Eq. `\ref{Eqenergy}`), positive-branch equivalence
  `truncCondA_iff_energyQuad_of_pos_branch`, eigenvalues `energyQuad_eq_zero_iff_eigen`
  (Eq. `\ref{eigen}`), and the signed-branch dichotomy `truncCondA_iff_signed_branch` for
  `ω = |E * Ω| > 0`.
* Ground-state (`n = 0`) quantum conditions `groundVorticityBranch1`, `groundVorticityBranch2`
  (Eqs. `\ref{Omega1}`, `\ref{Omega2}`), algebraic energy branches `groundEnergyBranch1`,
  `groundEnergyBranch2` (Eqs. `\ref{E0m1}`, `\ref{E0m2}`), reality criteria
  `branch1RealityCond`, `branch2RealityCond` (Eqs. `\ref{cn1}`, `\ref{cn2}`), massless and
  non-intersection properties, and sharp bounds `|E| ≤ |M|` for `|ξ| ≤ 1`.
* External-field-null limit (`ξ = Φ = 0`, Eq. `\ref{Eq_Energy_Extern_Null}`): even-polynomial
  truncation `nullField_trunc_even`, Frobenius polynomial ODE solutions and radial `L^2(r dr)`
  integrability (`nullField_even_poly_solves_radialKGOde`,
  `nullField_groundState_plus_solves_radialKGOde`), refutation of the positive-`ω` branch formula
  at negative energy `E_- = 1 - √2` (`nullField_groundState_minus_not_pos_branch`), and the
  repaired negative-energy ground-state solution
  (`nullField_groundState_repaired_neg_solves_radialKGOde`).
-/

public section

noncomputable section

namespace Papers.arxiv_1807_02838

open Filter MeasureTheory Set

/-! ### 1. Polynomial Truncation and Energy Quantization -/

/-- The `(n + 1)`-th Frobenius coefficient polynomial `P_{n+1}(δ)` in `δ` has exact degree
`n + 1` over any field of characteristic zero (correcting the degree-`n` prose statement after
Eq. `\ref{cndB}`). -/
theorem biconfluentHeunCoeffPoly_natDegree_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (α β γ : 𝕜) (n : ℕ) :
    (ODE.biconfluentHeunCoeffPoly α β γ (n + 1)).natDegree = n + 1 :=
  ODE.natDegree_biconfluentHeunCoeffPoly α β γ (n + 1)

/-- In particular, `P_{n+1}(δ)` never has degree `n` over a characteristic-zero field. -/
theorem biconfluentHeunCoeffPoly_natDegree_ne {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (α β γ : 𝕜) (n : ℕ) :
    (ODE.biconfluentHeunCoeffPoly α β γ (n + 1)).natDegree ≠ n := by
  rw [biconfluentHeunCoeffPoly_natDegree_eq]
  omega

/-- Under the truncation conditions `\ref{cndA}` (`γ - α - 2 = 2 n`) and `\ref{cndB}`
(`A_{n+1} = 0`), all subsequent coefficients vanish and the Frobenius series collapses to a
polynomial of degree at most `n`. -/
theorem biconfluentHeun_trunc_of_cnd {𝕜 : Type*} [NormedField 𝕜] {α β γ δ : 𝕜} {n : ℕ}
    (hA : γ - α - 2 = 2 * (n : 𝕜)) (hB : ODE.biconfluentHeunCoeff α β γ δ (n + 1) = 0) :
    (∀ υ ≥ n + 1, ODE.biconfluentHeunCoeff α β γ δ υ = 0) ∧
      ∀ x : 𝕜, ODE.biconfluentHeunSeries α β γ δ x =
        ∑ υ ∈ Finset.range (n + 1), ODE.biconfluentHeunTerm α β γ δ x υ :=
  ⟨ODE.biconfluentHeunCoeff_eq_zero_of_ge_of_trunc hA hB,
    ODE.biconfluentHeunSeries_eq_sum_range_of_trunc hA hB⟩

/-- Energy quadratic expression (Eq. `\ref{Eqenergy}`):
`E² - 2 Ω (n + j + m + Φ + 1) E - M²`. -/
def energyQuad (M Φ Ω E : ℝ) (m : ℤ) (n : ℕ) (j : ℝ) : ℝ :=
  E ^ 2 - 2 * Ω * ((n : ℝ) + j + (m : ℝ) + Φ + 1) * E - M ^ 2

/-- Definitional unfolding of `energyQuad`. -/
theorem energyQuad_def :
    energyQuad = fun M Φ Ω E (m : ℤ) (n : ℕ) j ↦
      E ^ 2 - 2 * Ω * ((n : ℝ) + j + (m : ℝ) + Φ + 1) * E - M ^ 2 := by
  rfl

/-- Pointwise evaluation of `energyQuad`. -/
@[simp, grind =]
theorem energyQuad_apply (M Φ Ω E : ℝ) (m : ℤ) (n : ℕ) (j : ℝ) :
    energyQuad M Φ Ω E m n j =
      E ^ 2 - 2 * Ω * ((n : ℝ) + j + (m : ℝ) + Φ + 1) * E - M ^ 2 := by
  rfl

private lemma truncCondA_lhs_eq (M ξ Φ Ω E : ℝ) (m : ℤ) {ω : ℝ}
    (hω : 0 < ω) (hω_sq : ω ^ 2 = (E * Ω) ^ 2) :
    kgK2 M ξ Ω Φ m E / ω + (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ^ 2 / 4 =
      (E ^ 2 - M ^ 2 - 2 * ((m : ℝ) + Φ) * Ω * E) / ω := by
  have hsq : Real.sqrt (ω ^ 3) ^ 2 = ω ^ 3 := Real.sq_sqrt (pow_nonneg hω.le 3)
  rw [kgK2_def, kgB_def, div_pow, hsq]
  have hB : (2 * E * ξ * Ω ^ 2) ^ 2 / ω ^ 3 / 4 = ξ ^ 2 * Ω ^ 2 / ω := by
    have hnum : (2 * E * ξ * Ω ^ 2) ^ 2 = 4 * ω ^ 2 * ξ ^ 2 * Ω ^ 2 := by
      linear_combination -(4 * ξ ^ 2 * Ω ^ 2) * hω_sq
    rw [hnum]
    field_simp [hω.ne']
  rw [hB]
  field_simp [hω.ne']
  ring

/-- Equivalence between Eq. `\ref{cndA}` and Eq. `\ref{Eqenergy}` on the positive-frequency
branch `ω = E * Ω > 0`. -/
theorem truncCondA_iff_energyQuad_of_pos_branch (M ξ Φ Ω E : ℝ) (m : ℤ) (n : ℕ) (j : ℝ)
    {ω : ℝ} (hω_eq : ω = E * Ω) (hω : 0 < ω) :
    (kgK2 M ξ Ω Φ m E / ω + (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ^ 2 / 4) - 2 * j - 2 =
        2 * (n : ℝ) ↔
      energyQuad M Φ Ω E m n j = 0 := by
  have hω_sq : ω ^ 2 = (E * Ω) ^ 2 := by rw [hω_eq]
  rw [truncCondA_lhs_eq M ξ Φ Ω E m hω hω_sq, energyQuad_apply]
  constructor
  · intro h
    have hmul := congrArg (fun t ↦ t * ω) h
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hω.ne', hω_eq] at hmul
    linarith
  · intro h
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, div_eq_iff hω.ne', hω_eq]
    linarith

/-- Solutions of the energy quadratic Eq. `\ref{Eqenergy}` yielding the energy eigenvalue
branches of Eq. `\ref{eigen}`. -/
theorem energyQuad_eq_zero_iff_eigen (M Φ Ω E : ℝ) (m : ℤ) (n : ℕ) (j : ℝ) :
    energyQuad M Φ Ω E m n j = 0 ↔
      E = ((n : ℝ) + j + (m : ℝ) + Φ + 1) * Ω +
          Real.sqrt (Ω ^ 2 * ((n : ℝ) + j + (m : ℝ) + Φ + 1) ^ 2 + M ^ 2) ∨
        E = ((n : ℝ) + j + (m : ℝ) + Φ + 1) * Ω -
          Real.sqrt (Ω ^ 2 * ((n : ℝ) + j + (m : ℝ) + Φ + 1) ^ 2 + M ^ 2) := by
  let c : ℝ := ((n : ℝ) + j + (m : ℝ) + Φ + 1) * Ω
  let d : ℝ := Ω ^ 2 * ((n : ℝ) + j + (m : ℝ) + Φ + 1) ^ 2 + M ^ 2
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
  have hfac : energyQuad M Φ Ω E m n j =
      (E - (c + Real.sqrt d)) * (E - (c - Real.sqrt d)) := by
    rw [energyQuad_apply]
    dsimp only [c]
    linear_combination hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Complete signed-branch dichotomy for Eq. `\ref{cndA}` with `ω = |E * Ω| > 0`, separating
the positive branch `0 < E * Ω` (Eq. `\ref{Eqenergy}`) from the negative branch `E * Ω < 0`. -/
theorem truncCondA_iff_signed_branch (M ξ Φ Ω E : ℝ) (m : ℤ) (n : ℕ) (j : ℝ)
    {ω : ℝ} (hω_eq : ω = |E * Ω|) (hω : 0 < ω) :
    (kgK2 M ξ Ω Φ m E / ω + (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ^ 2 / 4) - 2 * j - 2 =
        2 * (n : ℝ) ↔
      (0 < E * Ω ∧ energyQuad M Φ Ω E m n j = 0) ∨
        (E * Ω < 0 ∧
          E ^ 2 + 2 * Ω * ((n : ℝ) + j + 1 - (m : ℝ) - Φ) * E - M ^ 2 = 0) := by
  have hω_sq : ω ^ 2 = (E * Ω) ^ 2 := by rw [hω_eq, sq_abs]
  have hne : E * Ω ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hω_eq; linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hω_neg : ω = -(E * Ω) := by rw [hω_eq, abs_of_neg hneg]
    have hlhs := truncCondA_lhs_eq M ξ Φ Ω E m hω hω_sq
    constructor
    · intro h
      refine Or.inr ⟨hneg, ?_⟩
      rw [hlhs] at h
      have hmul := congrArg (fun t ↦ t * ω) h
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hω.ne', hω_neg] at hmul
      linarith
    · rintro (⟨hpos', _⟩ | ⟨_, hquad⟩)
      · linarith
      · rw [hlhs, sub_eq_iff_eq_add, sub_eq_iff_eq_add, div_eq_iff hω.ne', hω_neg]
        linarith
  · have hω_pos : ω = E * Ω := by rw [hω_eq, abs_of_pos hpos]
    rw [truncCondA_iff_energyQuad_of_pos_branch M ξ Φ Ω E m n j hω_pos hω]
    constructor
    · intro h; exact Or.inl ⟨hpos, h⟩
    · rintro (⟨_, h⟩ | ⟨hneg', _⟩)
      · exact h
      · linarith

/-! ### 2. Ground-State (`n = 0`) Quantum Conditions and Energy Branches -/

/-- First ground-state (`n = 0`) vorticity branch (Eq. `\ref{Omega1}`). -/
def groundVorticityBranch1 (E j Φ : ℝ) (m : ℤ) : ℝ :=
  2 * E / (2 * (j + (m : ℝ) + Φ) + 1)

/-- Definitional unfolding of `groundVorticityBranch1`. -/
theorem groundVorticityBranch1_def :
    groundVorticityBranch1 = fun E j Φ (m : ℤ) ↦ 2 * E / (2 * (j + (m : ℝ) + Φ) + 1) := by
  rfl

/-- Pointwise evaluation of `groundVorticityBranch1`. -/
@[simp, grind =]
theorem groundVorticityBranch1_apply (E j Φ : ℝ) (m : ℤ) :
    groundVorticityBranch1 E j Φ m = 2 * E / (2 * (j + (m : ℝ) + Φ) + 1) := by
  rfl

/-- Second ground-state (`n = 0`) vorticity branch as written in Eq. `\ref{Omega2}`. -/
def groundVorticityBranch2 (E j Φ : ℝ) (m : ℤ) : ℝ :=
  2 * E / (2 * (-j + (m : ℝ) + Φ) - 1)

/-- Definitional unfolding of `groundVorticityBranch2`. -/
theorem groundVorticityBranch2_def :
    groundVorticityBranch2 = fun E j Φ (m : ℤ) ↦ 2 * E / (2 * (-j + (m : ℝ) + Φ) - 1) := by
  rfl

/-- Pointwise evaluation of `groundVorticityBranch2`. -/
@[simp, grind =]
theorem groundVorticityBranch2_apply (E j Φ : ℝ) (m : ℤ) :
    groundVorticityBranch2 E j Φ m = 2 * E / (2 * (-j + (m : ℝ) + Φ) - 1) := by
  rfl

/-- Squared mass-normalized energy ratio on branch 1 (radicand of Eq. `\ref{E0m1}`). -/
def groundEnergyRatioBranch1 (j Φ : ℝ) (m : ℤ) : ℝ :=
  -((2 * (j + (m : ℝ) + Φ) + 1) / (2 * (j + (m : ℝ) + Φ) + 3))

/-- Definitional unfolding of `groundEnergyRatioBranch1`. -/
theorem groundEnergyRatioBranch1_def :
    groundEnergyRatioBranch1 =
      fun j Φ (m : ℤ) ↦ -((2 * (j + (m : ℝ) + Φ) + 1) / (2 * (j + (m : ℝ) + Φ) + 3)) := by
  rfl

/-- Pointwise evaluation of `groundEnergyRatioBranch1`. -/
@[simp, grind =]
theorem groundEnergyRatioBranch1_apply (j Φ : ℝ) (m : ℤ) :
    groundEnergyRatioBranch1 j Φ m =
      -((2 * (j + (m : ℝ) + Φ) + 1) / (2 * (j + (m : ℝ) + Φ) + 3)) := by
  rfl

/-- Squared mass-normalized energy ratio on branch 2 (radicand of Eq. `\ref{E0m2}`). -/
def groundEnergyRatioBranch2 (j Φ : ℝ) (m : ℤ) : ℝ :=
  -((2 * (-j + (m : ℝ) + Φ) - 1) / (2 * (3 * j + (m : ℝ) + Φ) + 5))

/-- Definitional unfolding of `groundEnergyRatioBranch2`. -/
theorem groundEnergyRatioBranch2_def :
    groundEnergyRatioBranch2 =
      fun j Φ (m : ℤ) ↦ -((2 * (-j + (m : ℝ) + Φ) - 1) / (2 * (3 * j + (m : ℝ) + Φ) + 5)) := by
  rfl

/-- Pointwise evaluation of `groundEnergyRatioBranch2`. -/
@[simp, grind =]
theorem groundEnergyRatioBranch2_apply (j Φ : ℝ) (m : ℤ) :
    groundEnergyRatioBranch2 j Φ m =
      -((2 * (-j + (m : ℝ) + Φ) - 1) / (2 * (3 * j + (m : ℝ) + Φ) + 5)) := by
  rfl

/-- Ground-state energy magnitude on branch 1 (Eq. `\ref{E0m1}`). -/
def groundEnergyBranch1 (M j Φ : ℝ) (m : ℤ) : ℝ :=
  Real.sqrt (groundEnergyRatioBranch1 j Φ m) * M

/-- Definitional unfolding of `groundEnergyBranch1`. -/
theorem groundEnergyBranch1_def :
    groundEnergyBranch1 =
      fun M j Φ (m : ℤ) ↦ Real.sqrt (groundEnergyRatioBranch1 j Φ m) * M := by
  rfl

/-- Pointwise evaluation of `groundEnergyBranch1`. -/
@[simp, grind =]
theorem groundEnergyBranch1_apply (M j Φ : ℝ) (m : ℤ) :
    groundEnergyBranch1 M j Φ m = Real.sqrt (groundEnergyRatioBranch1 j Φ m) * M := by
  rfl

/-- Ground-state energy magnitude on branch 2 (Eq. `\ref{E0m2}`). -/
def groundEnergyBranch2 (M j Φ : ℝ) (m : ℤ) : ℝ :=
  Real.sqrt (groundEnergyRatioBranch2 j Φ m) * M

/-- Definitional unfolding of `groundEnergyBranch2`. -/
theorem groundEnergyBranch2_def :
    groundEnergyBranch2 =
      fun M j Φ (m : ℤ) ↦ Real.sqrt (groundEnergyRatioBranch2 j Φ m) * M := by
  rfl

/-- Pointwise evaluation of `groundEnergyBranch2`. -/
@[simp, grind =]
theorem groundEnergyBranch2_apply (M j Φ : ℝ) (m : ℤ) :
    groundEnergyBranch2 M j Φ m = Real.sqrt (groundEnergyRatioBranch2 j Φ m) * M := by
  rfl

/-- Reality condition (Eq. `\ref{cn1}`) ensuring positive radicand for branch 1. -/
def branch1RealityCond (j Φ : ℝ) (m : ℤ) : Prop :=
  (2 * (j + (m : ℝ) + Φ) + 1) / (2 * (j + (m : ℝ) + Φ) + 3) < 0

/-- Definitional unfolding of `branch1RealityCond`. -/
theorem branch1RealityCond_def :
    branch1RealityCond =
      fun j Φ (m : ℤ) ↦ (2 * (j + (m : ℝ) + Φ) + 1) / (2 * (j + (m : ℝ) + Φ) + 3) < 0 := by
  rfl

/-- Pointwise characterization of `branch1RealityCond`. -/
@[simp, grind =]
theorem branch1RealityCond_iff (j Φ : ℝ) (m : ℤ) :
    branch1RealityCond j Φ m ↔
      (2 * (j + (m : ℝ) + Φ) + 1) / (2 * (j + (m : ℝ) + Φ) + 3) < 0 :=
  Iff.rfl

/-- Reality condition (Eq. `\ref{cn2}`) ensuring positive radicand for branch 2. -/
def branch2RealityCond (j Φ : ℝ) (m : ℤ) : Prop :=
  (2 * (-j + (m : ℝ) + Φ) - 1) / (2 * (3 * j + (m : ℝ) + Φ) + 5) < 0

/-- Definitional unfolding of `branch2RealityCond`. -/
theorem branch2RealityCond_def :
    branch2RealityCond =
      fun j Φ (m : ℤ) ↦ (2 * (-j + (m : ℝ) + Φ) - 1) / (2 * (3 * j + (m : ℝ) + Φ) + 5) < 0 := by
  rfl

/-- Pointwise characterization of `branch2RealityCond`. -/
@[simp, grind =]
theorem branch2RealityCond_iff (j Φ : ℝ) (m : ℤ) :
    branch2RealityCond j Φ m ↔
      (2 * (-j + (m : ℝ) + Φ) - 1) / (2 * (3 * j + (m : ℝ) + Φ) + 5) < 0 :=
  Iff.rfl

private lemma coeffOne_pos_branch_eq (M ξ Φ Ω E : ℝ) (m : ℤ) (α : ℝ) {ω : ℝ}
    (hω_eq : ω = E * Ω) (hω : 0 < ω) :
    ODE.biconfluentHeunCoeff α (-(kgB E ξ Ω / Real.sqrt (ω ^ 3)))
        (kgK2 M ξ Ω Φ m E / ω + (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ^ 2 / 4)
        (2 * (kgA ξ E Ω m Φ / Real.sqrt ω)) 1 =
      (ξ / Real.sqrt ω) * (2 * E - Ω * (2 * ((m : ℝ) + Φ) + 1 + α)) := by
  have ⟨hE, hΩ⟩ := mul_ne_zero_iff.mp (hω_eq ▸ hω.ne')
  have hs_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have hcube : Real.sqrt (ω ^ 3) = ω * Real.sqrt ω := by
    rw [show ω ^ 3 = ω ^ 2 * ω by ring, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
  rw [ODE.biconfluentHeunCoeff_one, kgA_def, kgB_def, hcube, hω_eq]
  field_simp [hs_pos.ne', hE, hΩ]
  ring

/-- On the positive-frequency branch `ω = E * Ω > 0`, the ground-state truncation condition
`A_1 = 0` for the first Frobenius solution (`α = 2 j`) holds iff `Ω = groundVorticityBranch1`
(Eq. `\ref{Omega1}`). -/
theorem coeffOne_eq_zero_iff_groundVorticityBranch1 (M ξ Φ Ω E j : ℝ) (m : ℤ) {ω : ℝ}
    (hω_eq : ω = E * Ω) (hω : 0 < ω) (hξ : ξ ≠ 0)
    (hd : 2 * (j + (m : ℝ) + Φ) + 1 ≠ 0) :
    ODE.biconfluentHeunCoeff (2 * j) (-(kgB E ξ Ω / Real.sqrt (ω ^ 3)))
        (kgK2 M ξ Ω Φ m E / ω + (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ^ 2 / 4)
        (2 * (kgA ξ E Ω m Φ / Real.sqrt ω)) 1 = 0 ↔
      Ω = groundVorticityBranch1 E j Φ m := by
  rw [coeffOne_pos_branch_eq M ξ Φ Ω E m (2 * j) hω_eq hω, mul_eq_zero,
    or_iff_right (div_ne_zero hξ (Real.sqrt_pos.mpr hω).ne'),
    groundVorticityBranch1_apply]
  have hlin : 2 * ((m : ℝ) + Φ) + 1 + 2 * j = 2 * (j + (m : ℝ) + Φ) + 1 := by ring
  rw [hlin, sub_eq_zero, eq_comm, eq_div_iff hd]

/-- For the second Frobenius solution (`α = -2 j`) on the positive-frequency branch
`ω = E * Ω > 0`, `A_1 = 0` gives `Ω = 2 E / (2 (-j + m + Φ) + 1)` (explaining the `-1` vs
`+1` sign discrepancy in Eq. `\ref{Omega2}`). -/
theorem coeffOne_second_eq_zero_iff (M ξ Φ Ω E j : ℝ) (m : ℤ) {ω : ℝ}
    (hω_eq : ω = E * Ω) (hω : 0 < ω) (hξ : ξ ≠ 0)
    (hd : 2 * (-j + (m : ℝ) + Φ) + 1 ≠ 0) :
    ODE.biconfluentHeunCoeff (-(2 * j)) (-(kgB E ξ Ω / Real.sqrt (ω ^ 3)))
        (kgK2 M ξ Ω Φ m E / ω + (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ^ 2 / 4)
        (2 * (kgA ξ E Ω m Φ / Real.sqrt ω)) 1 = 0 ↔
      Ω = 2 * E / (2 * (-j + (m : ℝ) + Φ) + 1) := by
  rw [coeffOne_pos_branch_eq M ξ Φ Ω E m (-(2 * j)) hω_eq hω, mul_eq_zero,
    or_iff_right (div_ne_zero hξ (Real.sqrt_pos.mpr hω).ne')]
  have hlin : 2 * ((m : ℝ) + Φ) + 1 + -(2 * j) = 2 * (-j + (m : ℝ) + Φ) + 1 := by ring
  rw [hlin, sub_eq_zero, eq_comm, eq_div_iff hd]

/-- Discrepancy lemma for Eq. `\ref{Omega2}`: whenever `E ≠ 0` and both denominators are nonzero,
`groundVorticityBranch2` differs from the second-Frobenius-branch root of `A_1 = 0`. -/
theorem groundVorticityBranch2_ne_second_branch_root {E : ℝ} (hE : E ≠ 0) (j Φ : ℝ) (m : ℤ)
    (hm : 2 * (-j + (m : ℝ) + Φ) - 1 ≠ 0) (hp : 2 * (-j + (m : ℝ) + Φ) + 1 ≠ 0) :
    groundVorticityBranch2 E j Φ m ≠ 2 * E / (2 * (-j + (m : ℝ) + Φ) + 1) := by
  rw [groundVorticityBranch2_apply]
  intro h
  have h2E : 2 * E ≠ 0 := mul_ne_zero two_ne_zero hE
  have hmul : (2 * E) * (2 * (-j + (m : ℝ) + Φ) + 1) =
      (2 * E) * (2 * (-j + (m : ℝ) + Φ) - 1) := by
    field_simp [hm, hp] at h
    linarith
  have hcon := mul_left_cancel₀ h2E hmul
  linarith

/-- On the negative signed branch `ω = -(E * Ω) > 0`, the first Frobenius condition
`A_1(2 j) = 0` matches Eq. `\ref{Omega2}` (`groundVorticityBranch2`). -/
theorem coeffOne_eq_zero_iff_groundVorticityBranch2_of_neg_branch (M ξ Φ Ω E j : ℝ) (m : ℤ)
    {ω : ℝ} (hω_eq : ω = -(E * Ω)) (hω : 0 < ω) (hξ : ξ ≠ 0)
    (hd : 2 * (-j + (m : ℝ) + Φ) - 1 ≠ 0) :
    ODE.biconfluentHeunCoeff (2 * j) (-(kgB E ξ Ω / Real.sqrt (ω ^ 3)))
        (kgK2 M ξ Ω Φ m E / ω + (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ^ 2 / 4)
        (2 * (kgA ξ E Ω m Φ / Real.sqrt ω)) 1 = 0 ↔
      Ω = groundVorticityBranch2 E j Φ m := by
  have hne : E * Ω ≠ 0 := fun h0 ↦ by rw [h0, neg_zero] at hω_eq; linarith
  have ⟨hE, hΩ⟩ := mul_ne_zero_iff.mp hne
  have hs_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have hcube : Real.sqrt (ω ^ 3) = ω * Real.sqrt ω := by
    rw [show ω ^ 3 = ω ^ 2 * ω by ring, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
  have hA1 :
      ODE.biconfluentHeunCoeff (2 * j) (-(kgB E ξ Ω / Real.sqrt (ω ^ 3)))
          (kgK2 M ξ Ω Φ m E / ω + (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ^ 2 / 4)
          (2 * (kgA ξ E Ω m Φ / Real.sqrt ω)) 1 =
        (ξ / Real.sqrt ω) * (2 * E - Ω * (2 * (-j + (m : ℝ) + Φ) - 1)) := by
    rw [ODE.biconfluentHeunCoeff_one, kgA_def, kgB_def, hcube, hω_eq]
    field_simp [hs_pos.ne', hE, hΩ]
    ring
  rw [hA1, mul_eq_zero, or_iff_right (div_ne_zero hξ hs_pos.ne'), groundVorticityBranch2_apply,
    sub_eq_zero, eq_comm, eq_div_iff hd]

/-- Substituting `Ω = groundVorticityBranch1` into `energyQuad` at `n = 0` gives
Eq. `\ref{E0m1}`. -/
theorem energyQuad_zero_groundVorticityBranch1_iff (M E j Φ : ℝ) (m : ℤ)
    (h1 : 2 * (j + (m : ℝ) + Φ) + 1 ≠ 0) (h3 : 2 * (j + (m : ℝ) + Φ) + 3 ≠ 0) :
    energyQuad M Φ (groundVorticityBranch1 E j Φ m) E m 0 j = 0 ↔
      E ^ 2 = groundEnergyRatioBranch1 j Φ m * M ^ 2 := by
  rw [energyQuad_apply, groundVorticityBranch1_apply, groundEnergyRatioBranch1_apply]
  have hid :
      E ^ 2 - 2 * (2 * E / (2 * (j + (m : ℝ) + Φ) + 1)) *
          ((0 : ℕ) + j + (m : ℝ) + Φ + 1) * E - M ^ 2 =
        -((2 * (j + (m : ℝ) + Φ) + 3) / (2 * (j + (m : ℝ) + Φ) + 1)) *
          (E ^ 2 - -((2 * (j + (m : ℝ) + Φ) + 1) / (2 * (j + (m : ℝ) + Φ) + 3)) * M ^ 2) := by
    push_cast
    field_simp [h1, h3]
    ring
  rw [hid, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (div_ne_zero h3 h1)), sub_eq_zero]

/-- Substituting `Ω = groundVorticityBranch2` into `energyQuad` at `n = 0` gives
Eq. `\ref{E0m2}`. -/
theorem energyQuad_zero_groundVorticityBranch2_iff (M E j Φ : ℝ) (m : ℤ)
    (h1 : 2 * (-j + (m : ℝ) + Φ) - 1 ≠ 0) (h5 : 2 * (3 * j + (m : ℝ) + Φ) + 5 ≠ 0) :
    energyQuad M Φ (groundVorticityBranch2 E j Φ m) E m 0 j = 0 ↔
      E ^ 2 = groundEnergyRatioBranch2 j Φ m * M ^ 2 := by
  rw [energyQuad_apply, groundVorticityBranch2_apply, groundEnergyRatioBranch2_apply]
  let d₁ : ℝ := 2 * (-j + (m : ℝ) + Φ) - 1
  let d₂ : ℝ := 2 * (3 * j + (m : ℝ) + Φ) + 5
  have h1' : d₁ ≠ 0 := h1
  have h5' : d₂ ≠ 0 := h5
  have hsum : 4 * ((0 : ℕ) + j + (m : ℝ) + Φ + 1) = d₁ + d₂ := by
    push_cast
    dsimp only [d₁, d₂]
    ring
  have hid :
      E ^ 2 - 2 * (2 * E / d₁) * ((0 : ℕ) + j + (m : ℝ) + Φ + 1) * E - M ^ 2 =
        -(d₂ / d₁) * (E ^ 2 - -(d₁ / d₂) * M ^ 2) := by
    calc E ^ 2 - 2 * (2 * E / d₁) * ((0 : ℕ) + j + (m : ℝ) + Φ + 1) * E - M ^ 2
        = E ^ 2 - (4 * ((0 : ℕ) + j + (m : ℝ) + Φ + 1)) * E ^ 2 / d₁ - M ^ 2 := by ring
      _ = E ^ 2 - (d₁ + d₂) * E ^ 2 / d₁ - M ^ 2 := by rw [hsum]
      _ = -(d₂ / d₁) * (E ^ 2 - -(d₁ / d₂) * M ^ 2) := by
          field_simp [h1', h5']
          ring
  change E ^ 2 - 2 * (2 * E / d₁) * ((0 : ℕ) + j + (m : ℝ) + Φ + 1) * E - M ^ 2 = 0 ↔
    E ^ 2 = -(d₁ / d₂) * M ^ 2
  rw [hid, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (div_ne_zero h5' h1')), sub_eq_zero]

/-- Branch 1 reality condition (Eq. `\ref{cn1}`) holds iff `groundEnergyRatioBranch1 > 0`. -/
theorem branch1RealityCond_iff_pos_ratio (j Φ : ℝ) (m : ℤ) :
    branch1RealityCond j Φ m ↔ 0 < groundEnergyRatioBranch1 j Φ m := by
  rw [branch1RealityCond_iff, groundEnergyRatioBranch1_apply, neg_pos]

/-- Branch 2 reality condition (Eq. `\ref{cn2}`) holds iff `groundEnergyRatioBranch2 > 0`. -/
theorem branch2RealityCond_iff_pos_ratio (j Φ : ℝ) (m : ℤ) :
    branch2RealityCond j Φ m ↔ 0 < groundEnergyRatioBranch2 j Φ m := by
  rw [branch2RealityCond_iff, groundEnergyRatioBranch2_apply, neg_pos]

/-- Explicit interval characterization of the branch-1 reality condition:
`-3/2 < j + m + Φ < -1/2`. -/
theorem branch1RealityCond_iff_between (j Φ : ℝ) (m : ℤ) :
    branch1RealityCond j Φ m ↔
      -3 / 2 < j + (m : ℝ) + Φ ∧ j + (m : ℝ) + Φ < -1 / 2 := by
  rw [branch1RealityCond_iff, div_neg_iff]
  constructor
  · rintro (⟨hpos, hneg⟩ | ⟨hneg, hpos⟩)
    · linarith
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact Or.inr ⟨by linarith, by linarith⟩

/-- Under `branch1RealityCond`, `groundEnergyBranch1` squares to `ratio * M²`. -/
theorem groundEnergyBranch1_sq (M j Φ : ℝ) (m : ℤ) (hc : branch1RealityCond j Φ m) :
    groundEnergyBranch1 M j Φ m ^ 2 = groundEnergyRatioBranch1 j Φ m * M ^ 2 := by
  have hr : 0 ≤ groundEnergyRatioBranch1 j Φ m :=
    ((branch1RealityCond_iff_pos_ratio j Φ m).mp hc).le
  rw [groundEnergyBranch1_apply, mul_pow, Real.sq_sqrt hr]

/-- Under `branch2RealityCond`, `groundEnergyBranch2` squares to `ratio * M²`. -/
theorem groundEnergyBranch2_sq (M j Φ : ℝ) (m : ℤ) (hc : branch2RealityCond j Φ m) :
    groundEnergyBranch2 M j Φ m ^ 2 = groundEnergyRatioBranch2 j Φ m * M ^ 2 := by
  have hr : 0 ≤ groundEnergyRatioBranch2 j Φ m :=
    ((branch2RealityCond_iff_pos_ratio j Φ m).mp hc).le
  rw [groundEnergyBranch2_apply, mul_pow, Real.sq_sqrt hr]

/-- Both `±groundEnergyBranch1` solve `energyQuad` at `n = 0` under `branch1RealityCond`. -/
theorem energyQuad_groundEnergyBranch1 (M j Φ : ℝ) (m : ℤ) (hc : branch1RealityCond j Φ m) :
    energyQuad M Φ (groundVorticityBranch1 (groundEnergyBranch1 M j Φ m) j Φ m)
        (groundEnergyBranch1 M j Φ m) m 0 j = 0 ∧
      energyQuad M Φ (groundVorticityBranch1 (-groundEnergyBranch1 M j Φ m) j Φ m)
        (-groundEnergyBranch1 M j Φ m) m 0 j = 0 := by
  have hlt := (branch1RealityCond_iff_between j Φ m).mp hc
  have h1 : 2 * (j + (m : ℝ) + Φ) + 1 ≠ 0 := by linarith
  have h3 : 2 * (j + (m : ℝ) + Φ) + 3 ≠ 0 := by linarith
  have hsq := groundEnergyBranch1_sq M j Φ m hc
  refine ⟨(energyQuad_zero_groundVorticityBranch1_iff M _ j Φ m h1 h3).mpr hsq,
    (energyQuad_zero_groundVorticityBranch1_iff M _ j Φ m h1 h3).mpr ?_⟩
  rw [neg_sq]
  exact hsq

/-- Both `±groundEnergyBranch2` solve `energyQuad` at `n = 0` under `branch2RealityCond` when
the denominator factors are nonzero. -/
theorem energyQuad_groundEnergyBranch2 (M j Φ : ℝ) (m : ℤ) (hc : branch2RealityCond j Φ m)
    (h1 : 2 * (-j + (m : ℝ) + Φ) - 1 ≠ 0) (h5 : 2 * (3 * j + (m : ℝ) + Φ) + 5 ≠ 0) :
    energyQuad M Φ (groundVorticityBranch2 (groundEnergyBranch2 M j Φ m) j Φ m)
        (groundEnergyBranch2 M j Φ m) m 0 j = 0 ∧
      energyQuad M Φ (groundVorticityBranch2 (-groundEnergyBranch2 M j Φ m) j Φ m)
        (-groundEnergyBranch2 M j Φ m) m 0 j = 0 := by
  have hsq := groundEnergyBranch2_sq M j Φ m hc
  refine ⟨(energyQuad_zero_groundVorticityBranch2_iff M _ j Φ m h1 h5).mpr hsq,
    (energyQuad_zero_groundVorticityBranch2_iff M _ j Φ m h1 h5).mpr ?_⟩
  rw [neg_sq]
  exact hsq

/-- Zero-mass degeneracy on branch 1: `M = 0` yields `groundEnergyBranch1 = 0`. -/
theorem groundEnergyBranch1_massless (j Φ : ℝ) (m : ℤ) :
    groundEnergyBranch1 0 j Φ m = 0 := by
  simp [groundEnergyBranch1_apply]

/-- Zero-mass degeneracy on branch 2: `M = 0` yields `groundEnergyBranch2 = 0`. -/
theorem groundEnergyBranch2_massless (j Φ : ℝ) (m : ℤ) :
    groundEnergyBranch2 0 j Φ m = 0 := by
  simp [groundEnergyBranch2_apply]

/-- Non-intersection of positive and negative ground-state levels on branch 1 when `M ≠ 0` and
`branch1RealityCond` holds. -/
theorem groundEnergyBranch1_nonintersect {M : ℝ} (hM : M ≠ 0) (j Φ : ℝ) (m : ℤ)
    (hc : branch1RealityCond j Φ m) :
    groundEnergyBranch1 M j Φ m ≠ -groundEnergyBranch1 M j Φ m := by
  have hpos : 0 < groundEnergyRatioBranch1 j Φ m :=
    (branch1RealityCond_iff_pos_ratio j Φ m).mp hc
  have hne : groundEnergyBranch1 M j Φ m ≠ 0 := by
    rw [groundEnergyBranch1_apply]
    exact mul_ne_zero (Real.sqrt_pos.mpr hpos).ne' hM
  intro heq
  apply hne
  linarith

/-- Non-intersection of positive and negative ground-state levels on branch 2 when `M ≠ 0` and
`branch2RealityCond` holds. -/
theorem groundEnergyBranch2_nonintersect {M : ℝ} (hM : M ≠ 0) (j Φ : ℝ) (m : ℤ)
    (hc : branch2RealityCond j Φ m) :
    groundEnergyBranch2 M j Φ m ≠ -groundEnergyBranch2 M j Φ m := by
  have hpos : 0 < groundEnergyRatioBranch2 j Φ m :=
    (branch2RealityCond_iff_pos_ratio j Φ m).mp hc
  have hne : groundEnergyBranch2 M j Φ m ≠ 0 := by
    rw [groundEnergyBranch2_apply]
    exact mul_ne_zero (Real.sqrt_pos.mpr hpos).ne' hM
  intro heq
  apply hne
  linarith

private lemma neg_one_le_j_add_m_add_phi {j Φ ξ : ℝ} {m : ℤ} (hj : 0 ≤ j)
    (hj2 : j ^ 2 = kgJ2 m Φ ξ) (hξ : |ξ| ≤ 1) :
    -1 ≤ j + (m : ℝ) + Φ := by
  have hξ2 : ξ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_one₀ (abs_nonneg ξ) hξ).trans (by norm_num)
  have hu2 : ((m : ℝ) + Φ) ^ 2 ≤ (j + 1) ^ 2 := by
    rw [kgJ2_def] at hj2
    have h1 : ((m : ℝ) + Φ) ^ 2 = j ^ 2 + ξ ^ 2 := by linarith
    rw [h1]
    nlinarith
  linarith [(abs_le_of_sq_le_sq' hu2 (by linarith)).1]

/-- Sharp ratio bound `groundEnergyRatioBranch1 ≤ 1` when `0 ≤ j`, `j² = kgJ2 m Φ ξ`, `|ξ| ≤ 1`,
and `branch1RealityCond` holds. -/
theorem groundEnergyRatioBranch1_le_one_of_abs_xi_le_one {j Φ ξ : ℝ} {m : ℤ}
    (hj : 0 ≤ j) (hj2 : j ^ 2 = kgJ2 m Φ ξ) (hξ : |ξ| ≤ 1)
    (hc : branch1RealityCond j Φ m) :
    groundEnergyRatioBranch1 j Φ m ≤ 1 := by
  have hge := neg_one_le_j_add_m_add_phi hj hj2 hξ
  have hden_pos : 0 < 2 * (j + (m : ℝ) + Φ) + 3 := by
    have := ((branch1RealityCond_iff_between j Φ m).mp hc).1
    linarith
  rw [groundEnergyRatioBranch1_apply, ← neg_div, div_le_iff₀ hden_pos]
  linarith

/-- Sharp energy magnitude bound `|groundEnergyBranch1| ≤ |M|` for `|ξ| ≤ 1`. -/
theorem abs_groundEnergyBranch1_le_of_abs_xi_le_one (M : ℝ) {j Φ ξ : ℝ} {m : ℤ}
    (hj : 0 ≤ j) (hj2 : j ^ 2 = kgJ2 m Φ ξ) (hξ : |ξ| ≤ 1)
    (hc : branch1RealityCond j Φ m) :
    |groundEnergyBranch1 M j Φ m| ≤ |M| := by
  have hr1 : groundEnergyRatioBranch1 j Φ m ≤ 1 :=
    groundEnergyRatioBranch1_le_one_of_abs_xi_le_one hj hj2 hξ hc
  have hsqrt_le : Real.sqrt (groundEnergyRatioBranch1 j Φ m) ≤ 1 :=
    (Real.sqrt_le_sqrt hr1).trans_eq Real.sqrt_one
  rw [groundEnergyBranch1_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg M) hsqrt_le

/-- Sharp energy magnitude bound `|-groundEnergyBranch1| ≤ |M|` for `|ξ| ≤ 1`. -/
theorem abs_neg_groundEnergyBranch1_le_of_abs_xi_le_one (M : ℝ) {j Φ ξ : ℝ} {m : ℤ}
    (hj : 0 ≤ j) (hj2 : j ^ 2 = kgJ2 m Φ ξ) (hξ : |ξ| ≤ 1)
    (hc : branch1RealityCond j Φ m) :
    |-groundEnergyBranch1 M j Φ m| ≤ |M| := by
  rw [abs_neg]
  exact abs_groundEnergyBranch1_le_of_abs_xi_le_one M hj hj2 hξ hc

/-- Sharp ratio bound `groundEnergyRatioBranch2 ≤ 1` when `0 ≤ j`, `j² = kgJ2 m Φ ξ`, `|ξ| ≤ 1`,
and `branch2RealityCond` holds. -/
theorem groundEnergyRatioBranch2_le_one_of_abs_xi_le_one {j Φ ξ : ℝ} {m : ℤ}
    (hj : 0 ≤ j) (hj2 : j ^ 2 = kgJ2 m Φ ξ) (hξ : |ξ| ≤ 1)
    (hc : branch2RealityCond j Φ m) :
    groundEnergyRatioBranch2 j Φ m ≤ 1 := by
  have hge := neg_one_le_j_add_m_add_phi hj hj2 hξ
  rw [branch2RealityCond_iff] at hc
  have hden_pos : 0 < 2 * (3 * j + (m : ℝ) + Φ) + 5 := by
    rcases div_neg_iff.mp hc with ⟨hnum, hden⟩ | ⟨_, hden⟩
    · exfalso
      linarith
    · exact hden
  rw [groundEnergyRatioBranch2_apply, ← neg_div, div_le_iff₀ hden_pos]
  linarith

/-- Sharp energy magnitude bound `|groundEnergyBranch2| ≤ |M|` for `|ξ| ≤ 1`. -/
theorem abs_groundEnergyBranch2_le_of_abs_xi_le_one (M : ℝ) {j Φ ξ : ℝ} {m : ℤ}
    (hj : 0 ≤ j) (hj2 : j ^ 2 = kgJ2 m Φ ξ) (hξ : |ξ| ≤ 1)
    (hc : branch2RealityCond j Φ m) :
    |groundEnergyBranch2 M j Φ m| ≤ |M| := by
  have hr1 : groundEnergyRatioBranch2 j Φ m ≤ 1 :=
    groundEnergyRatioBranch2_le_one_of_abs_xi_le_one hj hj2 hξ hc
  have hsqrt_le : Real.sqrt (groundEnergyRatioBranch2 j Φ m) ≤ 1 :=
    (Real.sqrt_le_sqrt hr1).trans_eq Real.sqrt_one
  rw [groundEnergyBranch2_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg M) hsqrt_le

/-- Sharp energy magnitude bound `|-groundEnergyBranch2| ≤ |M|` for `|ξ| ≤ 1`. -/
theorem abs_neg_groundEnergyBranch2_le_of_abs_xi_le_one (M : ℝ) {j Φ ξ : ℝ} {m : ℤ}
    (hj : 0 ≤ j) (hj2 : j ^ 2 = kgJ2 m Φ ξ) (hξ : |ξ| ≤ 1)
    (hc : branch2RealityCond j Φ m) :
    |-groundEnergyBranch2 M j Φ m| ≤ |M| := by
  rw [abs_neg]
  exact abs_groundEnergyBranch2_le_of_abs_xi_le_one M hj hj2 hξ hc

/-! ### 3. External-Field-Null Limit (`ξ = Φ = 0`) -/

/-- Even-degree polynomial truncation in the external-field-null limit (`ξ = Φ = 0`): all odd
Frobenius coefficients vanish identically, and `γ - α - 2 = 4 nbar` on `ω = E * Ω > 0`
characterizes the energy spectrum of Eq. `\ref{Eq_Energy_Extern_Null}`. -/
theorem nullField_trunc_even (M Ω E : ℝ) (m : ℤ) (nbar : ℕ) {ω : ℝ}
    (hω_eq : ω = E * Ω) (hω : 0 < ω) :
    (∀ k : ℕ,
      ODE.biconfluentHeunCoeff (2 * |(m : ℝ)|) 0 (kgK2 M 0 Ω 0 m E / ω) 0 (2 * k + 1) = 0) ∧
      (kgK2 M 0 Ω 0 m E / ω - 2 * |(m : ℝ)| - 2 = 4 * (nbar : ℝ) ↔
        E ^ 2 - 2 * Ω * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * E - M ^ 2 = 0) := by
  refine ⟨fun k ↦ ODE.biconfluentHeunCoeff_odd_zero (2 * |(m : ℝ)|) (kgK2 M 0 Ω 0 m E / ω) k,
    ?_⟩
  have h := truncCondA_iff_energyQuad_of_pos_branch M 0 0 Ω E m (2 * nbar) |(m : ℝ)| hω_eq hω
  rw [kgB_def, energyQuad_apply] at h
  simpa only [mul_zero, zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Nat.cast_mul, Nat.cast_ofNat, show (2 : ℝ) * (2 * (nbar : ℝ)) =
      4 * (nbar : ℝ) by ring, show ((2 : ℝ) * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 0 + 1) =
      2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1 by ring] using h

/-- Positive-energy branch of Eq. `\ref{Eq_Energy_Extern_Null}` in the null-field limit. -/
def nullFieldEnergyPlus (Ω M : ℝ) (m : ℤ) (nbar : ℕ) : ℝ :=
  (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * Ω +
    Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) ^ 2 + M ^ 2)

/-- Definitional unfolding of `nullFieldEnergyPlus`. -/
theorem nullFieldEnergyPlus_def :
    nullFieldEnergyPlus = fun Ω M (m : ℤ) (nbar : ℕ) ↦
      (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * Ω +
        Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) ^ 2 + M ^ 2) := by
  rfl

/-- Pointwise evaluation of `nullFieldEnergyPlus`. -/
@[simp, grind =]
theorem nullFieldEnergyPlus_apply (Ω M : ℝ) (m : ℤ) (nbar : ℕ) :
    nullFieldEnergyPlus Ω M m nbar =
      (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * Ω +
        Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) ^ 2 + M ^ 2) := by
  rfl

/-- Negative-sign branch of Eq. `\ref{Eq_Energy_Extern_Null}` as written in the paper. -/
def nullFieldEnergyMinus (Ω M : ℝ) (m : ℤ) (nbar : ℕ) : ℝ :=
  (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * Ω -
    Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) ^ 2 + M ^ 2)

/-- Definitional unfolding of `nullFieldEnergyMinus`. -/
theorem nullFieldEnergyMinus_def :
    nullFieldEnergyMinus = fun Ω M (m : ℤ) (nbar : ℕ) ↦
      (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * Ω -
        Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) ^ 2 + M ^ 2) := by
  rfl

/-- Pointwise evaluation of `nullFieldEnergyMinus`. -/
@[simp, grind =]
theorem nullFieldEnergyMinus_apply (Ω M : ℝ) (m : ℤ) (nbar : ℕ) :
    nullFieldEnergyMinus Ω M m nbar =
      (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * Ω -
        Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) ^ 2 + M ^ 2) := by
  rfl

/-- Repaired negative-energy branch (`E * Ω < 0`, `ω = |E * Ω|`) in the null-field limit. -/
def nullFieldRepairedNegEnergy (Ω M : ℝ) (m : ℤ) (nbar : ℕ) : ℝ :=
  -((2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1) * Ω +
    Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1) ^ 2 + M ^ 2))

/-- Definitional unfolding of `nullFieldRepairedNegEnergy`. -/
theorem nullFieldRepairedNegEnergy_def :
    nullFieldRepairedNegEnergy = fun Ω M (m : ℤ) (nbar : ℕ) ↦
      -((2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1) * Ω +
        Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1) ^ 2 + M ^ 2)) := by
  rfl

/-- Pointwise evaluation of `nullFieldRepairedNegEnergy`. -/
@[simp, grind =]
theorem nullFieldRepairedNegEnergy_apply (Ω M : ℝ) (m : ℤ) (nbar : ℕ) :
    nullFieldRepairedNegEnergy Ω M m nbar =
      -((2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1) * Ω +
        Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1) ^ 2 + M ^ 2)) := by
  rfl

/-- When `0 < Ω`, `nullFieldEnergyPlus Ω M m nbar` is strictly positive. -/
theorem nullFieldEnergyPlus_pos {Ω : ℝ} (hΩ : 0 < Ω) (M : ℝ) (m : ℤ) (nbar : ℕ) :
    0 < nullFieldEnergyPlus Ω M m nbar := by
  have hc : 0 < 2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1 := by
    linarith [neg_le_abs (m : ℝ), (Nat.cast_nonneg nbar : (0 : ℝ) ≤ nbar)]
  have h1 : 0 < (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * Ω := mul_pos hc hΩ
  have h2 : 0 ≤ Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) ^ 2 + M ^ 2) :=
    Real.sqrt_nonneg _
  rw [nullFieldEnergyPlus_apply]
  linarith

/-- When `0 < Ω`, `nullFieldRepairedNegEnergy Ω M m nbar` is strictly negative. -/
theorem nullFieldRepairedNegEnergy_neg {Ω : ℝ} (hΩ : 0 < Ω) (M : ℝ) (m : ℤ) (nbar : ℕ) :
    nullFieldRepairedNegEnergy Ω M m nbar < 0 := by
  have hd : 0 < 2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1 := by
    linarith [le_abs_self (m : ℝ), (Nat.cast_nonneg nbar : (0 : ℝ) ≤ nbar)]
  have h1 : 0 < (2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1) * Ω := mul_pos hd hΩ
  have h2 : 0 ≤ Real.sqrt (Ω ^ 2 * (2 * (nbar : ℝ) + |(m : ℝ)| - (m : ℝ) + 1) ^ 2 + M ^ 2) :=
    Real.sqrt_nonneg _
  rw [nullFieldRepairedNegEnergy_apply]
  linarith

private lemma eval_even_poly (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.X ^ (2 * k)).eval x =
      ∑ k ∈ Finset.range (n + 1), c k * x ^ (2 * k) := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp

private lemma integrableOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) S) :
    MeasureTheory.IntegrableOn (fun r ↦ ∑ i ∈ s, f i r) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.integrableOn_zero
  | @insert i s hi ih =>
      have hf' : ∀ j ∈ s, MeasureTheory.IntegrableOn (f j) S :=
        fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      rw [show (fun r ↦ ∑ j ∈ insert i s, f j r) = f i + fun r ↦ ∑ j ∈ s, f j r from
        funext fun r ↦ Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add (ih hf')

private lemma nullField_poly_solves_and_integrable (M Ω E : ℝ) (m : ℤ) (nbar : ℕ) {ω : ℝ}
    (hω : 0 < ω) (hω_sq : ω ^ 2 = (E * Ω) ^ 2)
    (hγ : kgK2 M 0 Ω 0 m E / ω - 2 * |(m : ℝ)| - 2 = 4 * (nbar : ℝ)) :
    let R : ℝ → ℝ := fun r ↦
      (Real.sqrt ω * r) ^ |(m : ℝ)| * Real.exp (-(1 / 2) * ω * r ^ 2) *
        ODE.biconfluentHeunSeries (2 * |(m : ℝ)|) 0 (kgK2 M 0 Ω 0 m E / ω) 0 (Real.sqrt ω * r)
    (∃ P : Polynomial ℝ, P.natDegree ≤ 2 * nbar ∧ (∀ r, P.eval (-r) = P.eval r) ∧
        ∀ r, 0 ≤ r → R r = P.eval r * (r ^ |(m : ℝ)| * Real.exp (-(1 / 2) * ω * r ^ 2))) ∧
      radialKGOdeSolOn M 0 0 Ω E m R (Set.Ioi 0) ∧
      MeasureTheory.IntegrableOn (fun r ↦ R r ^ 2 * r) (Set.Ioi 0) := by
  intro R
  let s : ℝ := Real.sqrt ω
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hω
  have hs_sq : s ^ 2 = ω := Real.sq_sqrt hω.le
  let c : ℕ → ℝ := fun k ↦
    s ^ |(m : ℝ)| *
      ODE.biconfluentHeunNormCoeff (2 * |(m : ℝ)|) 0 (kgK2 M 0 Ω 0 m E / ω) 0 (2 * k) *
      ω ^ k
  let P : Polynomial ℝ :=
    ∑ k ∈ Finset.range (nbar + 1), Polynomial.C (c k) * Polynomial.X ^ (2 * k)
  have hP_deg : P.natDegree ≤ 2 * nbar := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ nbar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_C_mul_X_pow_le (c k) (2 * k)).trans (by omega)
  have hP_even : ∀ r : ℝ, P.eval (-r) = P.eval r := fun r ↦ by
    dsimp only [P]
    rw [eval_even_poly, eval_even_poly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul, neg_sq, ← pow_mul]
  have hR_eq : ∀ r : ℝ, 0 ≤ r →
      R r = P.eval r * (r ^ |(m : ℝ)| * Real.exp (-(1 / 2) * ω * r ^ 2)) := fun r hr ↦ by
    have hseries := ODE.biconfluentHeunSeries_eq_sum_even_of_trunc hγ (s * r)
    have hP_eval : P.eval r = ∑ k ∈ Finset.range (nbar + 1), c k * r ^ (2 * k) :=
      eval_even_poly c nbar r
    have hsum :
        s ^ |(m : ℝ)| * ∑ k ∈ Finset.range (nbar + 1),
            ODE.biconfluentHeunTerm (2 * |(m : ℝ)|) 0 (kgK2 M 0 Ω 0 m E / ω) 0 (s * r) (2 * k) =
          P.eval r := by
      rw [hP_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ODE.biconfluentHeunTerm_eq_normCoeff_mul_pow, mul_pow, pow_mul s 2 k, hs_sq]
      dsimp only [c]
      ring
    dsimp only [R]
    rw [hseries, Real.mul_rpow hs_pos.le hr, ← hsum]
    ring
  have hsol : radialKGOdeSolOn M 0 0 Ω E m R (Set.Ioi 0) := by
    have hj₁ : ∀ υ : ℕ, 1 + 2 * |(m : ℝ)| + (υ : ℝ) ≠ 0 := fun υ ↦ by positivity
    have hf := repaired_frobenius_solves_schrodingerKGOde |(m : ℝ)| 0 0 hω
      (kgK2 M 0 Ω 0 m E) hj₁ ((Real.sqrt s)⁻¹)
    simp only [sub_zero, mul_zero] at hf
    let f₀ : ℝ → ℝ := fun x ↦
      (Real.sqrt s)⁻¹ * (x ^ (|(m : ℝ)| + 1 / 2) * Real.exp (-((1 / 2) * x * (x - 0))) *
        ODE.biconfluentHeunSeries (2 * |(m : ℝ)|) (-0)
          (kgK2 M 0 Ω 0 m E / ω + 0 ^ 2 / 4) 0 x)
    have hschr : schrodingerKGOdeSolOn (kgJ2 m 0 0) (kgA 0 E Ω m 0 / Real.sqrt ω)
        (kgB E 0 Ω / Real.sqrt (ω ^ 3)) ω (kgK2 M 0 Ω 0 m E) f₀ (Set.Ioi 0) := by
      simpa only [f₀, kgJ2_def, kgA_def, kgB_def, add_zero, zero_pow two_ne_zero, sub_zero,
        sq_abs, mul_zero, zero_mul, zero_div] using hf
    have hrad := (radialKGOdeSolOn_iff_schrodingerKGOdeSolOn M 0 0 Ω E m hω hω_sq f₀).mpr hschr
    rw [radialKGOdeSolOn_def] at hrad ⊢
    refine hrad.congr isOpen_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    have hsqrt_prod : Real.sqrt s * Real.sqrt r = (s * r) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_mul hs_pos.le, Real.sqrt_eq_rpow]
    have hrpow : (s * r) ^ (|(m : ℝ)| + 1 / 2) = (s * r) ^ |(m : ℝ)| * (s * r) ^ (1 / 2 : ℝ) :=
      Real.rpow_add (mul_pos hs_pos hr_pos) _ _
    have hinv_s : (Real.sqrt s)⁻¹ * Real.sqrt s = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne'
    have hdiv_r : Real.sqrt r / Real.sqrt r = 1 :=
      div_self (Real.sqrt_pos.mpr hr_pos).ne'
    dsimp only [f₀, R]
    have hexp_eq : -(1 / 2 * (Real.sqrt ω * r) * (Real.sqrt ω * r)) = -(1 / 2) * ω * r ^ 2 := by
      linear_combination -(1 / 2 : ℝ) * r ^ 2 * hs_sq
    rw [sub_zero, hrpow, ← hsqrt_prod, hexp_eq]
    simp only [neg_zero, zero_pow two_ne_zero, zero_div, add_zero]
    calc (Real.sqrt s)⁻¹ * ((s * r) ^ |(m : ℝ)| * (Real.sqrt s * Real.sqrt r) *
            Real.exp (-(1 / 2) * ω * r ^ 2) *
            ODE.biconfluentHeunSeries (2 * |(m : ℝ)|) 0 (kgK2 M 0 Ω 0 m E / ω) 0 (s * r)) /
          Real.sqrt r
        = ((Real.sqrt s)⁻¹ * Real.sqrt s) * (Real.sqrt r / Real.sqrt r) *
            ((s * r) ^ |(m : ℝ)| * Real.exp (-(1 / 2) * ω * r ^ 2) *
              ODE.biconfluentHeunSeries (2 * |(m : ℝ)|) 0 (kgK2 M 0 Ω 0 m E / ω) 0 (s * r)) := by
          ring
      _ = _ := by rw [hinv_s, hdiv_r, one_mul, one_mul]
  have hint : MeasureTheory.IntegrableOn (fun r ↦ R r ^ 2 * r) (Set.Ioi 0) := by
    let idx := Finset.range (nbar + 1) ×ˢ Finset.range (nbar + 1)
    let g : ℕ × ℕ → ℝ → ℝ := fun kl r ↦
      (c kl.1 * c kl.2) *
        (r ^ (2 * |(m : ℝ)| + ((2 * kl.1 + 2 * kl.2 + 1 : ℕ) : ℝ)) * Real.exp (-ω * r ^ 2))
    have hg : ∀ kl ∈ idx, MeasureTheory.IntegrableOn (g kl) (Set.Ioi 0) := fun kl _ ↦
      (integrableOn_rpow_mul_exp_neg_mul_sq hω
        (by linarith [abs_nonneg (m : ℝ)] :
          (-1 : ℝ) < 2 * |(m : ℝ)| + ((2 * kl.1 + 2 * kl.2 + 1 : ℕ) : ℝ))).const_mul
        (c kl.1 * c kl.2)
    have hsum_int : MeasureTheory.IntegrableOn (fun r ↦ ∑ kl ∈ idx, g kl r) (Set.Ioi 0) :=
      integrableOn_sum idx g (Set.Ioi 0) hg
    refine hsum_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr_pos : 0 < r := hr
    rw [hR_eq r hr_pos.le]
    have hP_eval : P.eval r = ∑ k ∈ Finset.range (nbar + 1), c k * r ^ (2 * k) :=
      eval_even_poly c nbar r
    have hP_sq : P.eval r ^ 2 =
        ∑ kl ∈ idx, (c kl.1 * c kl.2) * r ^ (2 * kl.1 + 2 * kl.2) := by
      rw [hP_eval, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      rw [pow_add]
      ring
    have hexp_sq : Real.exp (-(1 / 2) * ω * r ^ 2) ^ 2 = Real.exp (-ω * r ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hrpow_sq : (r ^ |(m : ℝ)|) ^ 2 = r ^ (2 * |(m : ℝ)|) := by
      rw [← Real.rpow_natCast (r ^ |(m : ℝ)|) 2, ← Real.rpow_mul hr_pos.le]
      congr 1
      ring
    rw [mul_pow, mul_pow, hexp_sq, hrpow_sq, hP_sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    have hr_comb : r ^ (2 * kl.1 + 2 * kl.2) * r ^ (2 * |(m : ℝ)|) * r =
        r ^ (2 * |(m : ℝ)| + ((2 * kl.1 + 2 * kl.2 + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_add hr_pos, Real.rpow_natCast,
        show 2 * kl.1 + 2 * kl.2 + 1 = (2 * kl.1 + 2 * kl.2) + 1 by omega, pow_succ]
      ring
    dsimp only [g]
    rw [← hr_comb]
    ring
  exact ⟨⟨P, hP_deg, hP_even, hR_eq⟩, hsol, hint⟩

private lemma nullField_groundState_solves_and_integrable (M Ω E : ℝ) (m : ℤ) {ω : ℝ}
    (hω : 0 < ω) (hω_sq : ω ^ 2 = (E * Ω) ^ 2)
    (hγ : kgK2 M 0 Ω 0 m E / ω - 2 * |(m : ℝ)| - 2 = 0) :
    let R : ℝ → ℝ := fun r ↦ r ^ |(m : ℝ)| * Real.exp (-(1 / 2) * ω * r ^ 2)
    radialKGOdeSolOn M 0 0 Ω E m R (Set.Ioi 0) ∧
      MeasureTheory.IntegrableOn (fun r ↦ R r ^ 2 * r) (Set.Ioi 0) := by
  intro R
  obtain ⟨_, hsol, _⟩ :=
    nullField_poly_solves_and_integrable M Ω E m 0 hω hω_sq (by simpa using hγ)
  have hser : ∀ x : ℝ, ODE.biconfluentHeunSeries (2 * |(m : ℝ)|) 0
      (kgK2 M 0 Ω 0 m E / ω) 0 x = 1 := fun x ↦ by
    simpa using ODE.biconfluentHeunSeries_eq_sum_range_of_trunc (n := 0) (by simpa using hγ)
      (by simp) x
  have hsmul : radialKGOdeSolOn M 0 0 Ω E m R (Set.Ioi 0) := by
    rw [radialKGOdeSolOn_def] at hsol ⊢
    refine (hsol.smul ((Real.sqrt ω) ^ |(m : ℝ)|)⁻¹).congr isOpen_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    dsimp only [Pi.smul_apply, smul_eq_mul, R]
    rw [hser _, mul_one, Real.mul_rpow (Real.sqrt_nonneg ω) hr_pos.le, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hω) _).ne', one_mul]
  have hintR : MeasureTheory.IntegrableOn (fun r ↦ R r ^ 2 * r) (Set.Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hω
      (by linarith [abs_nonneg (m : ℝ)] : (-1 : ℝ) < 2 * |(m : ℝ)| + 1)).congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioi
    have hr_pos : 0 < r := hr
    dsimp only [R]
    symm
    calc (r ^ |(m : ℝ)| * Real.exp (-(1 / 2) * ω * r ^ 2)) ^ 2 * r
        = ((r ^ |(m : ℝ)|) ^ 2 * r) * Real.exp (-(1 / 2) * ω * r ^ 2) ^ 2 := by ring
      _ = (r ^ (2 * |(m : ℝ)|) * r ^ (1 : ℝ)) * Real.exp (-ω * r ^ 2) := by
          rw [← Real.rpow_natCast (r ^ |(m : ℝ)|) 2, ← Real.rpow_mul hr_pos.le,
            ← Real.exp_nat_mul, Real.rpow_one]
          congr 1
          · rw [mul_comm |(m : ℝ)| (2 : ℕ)]
            norm_num
          · congr 1
            ring
      _ = r ^ (2 * |(m : ℝ)| + 1) * Real.exp (-ω * r ^ 2) := by
          rw [Real.rpow_add hr_pos]
  exact ⟨hsmul, hintR⟩

/-- In the null-field limit (`ξ = Φ = 0`) with `Ω > 0`, for every `nbar : ℕ` and
`E = nullFieldEnergyPlus Ω M m nbar`, `ω = E * Ω > 0`, the Frobenius solution collapses to an even
polynomial of degree `≤ 2 * nbar` times `r^|m| exp(-ω r² / 2)`, solves `radialKGOdeSolOn` on
`(0, ∞)`, and is radially square-integrable (`L^2(r dr)`). -/
theorem nullField_even_poly_solves_radialKGOde {Ω : ℝ} (hΩ : 0 < Ω) (M : ℝ) (m : ℤ)
    (nbar : ℕ) :
    let E := nullFieldEnergyPlus Ω M m nbar
    let ω := E * Ω
    let R : ℝ → ℝ := fun r ↦
      (Real.sqrt ω * r) ^ |(m : ℝ)| * Real.exp (-(1 / 2) * ω * r ^ 2) *
        ODE.biconfluentHeunSeries (2 * |(m : ℝ)|) 0 (kgK2 M 0 Ω 0 m E / ω) 0 (Real.sqrt ω * r)
    0 < ω ∧
      (∃ P : Polynomial ℝ, P.natDegree ≤ 2 * nbar ∧ (∀ r, P.eval (-r) = P.eval r) ∧
        ∀ r, 0 ≤ r → R r = P.eval r * (r ^ |(m : ℝ)| * Real.exp (-(1 / 2) * ω * r ^ 2))) ∧
      radialKGOdeSolOn M 0 0 Ω E m R (Set.Ioi 0) ∧
      MeasureTheory.IntegrableOn (fun r ↦ R r ^ 2 * r) (Set.Ioi 0) := by
  intro E ω R
  have hE_pos : 0 < E := nullFieldEnergyPlus_pos hΩ M m nbar
  have hω_pos : 0 < ω := mul_pos hE_pos hΩ
  have hquad : E ^ 2 - 2 * Ω * (2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * E - M ^ 2 = 0 := by
    have heig := (energyQuad_eq_zero_iff_eigen M 0 Ω E m (2 * nbar) |(m : ℝ)|).mpr (Or.inl (by
      dsimp only [E, nullFieldEnergyPlus]
      push_cast
      ring_nf))
    rw [energyQuad_apply] at heig
    simpa only [Nat.cast_mul, Nat.cast_ofNat, add_zero, show (2 : ℝ) * (nbar : ℝ) + |(m : ℝ)| +
      (m : ℝ) + 0 + 1 = 2 * (nbar : ℝ) + |(m : ℝ)| + (m : ℝ) + 1 by ring] using heig
  have hγ : kgK2 M 0 Ω 0 m E / ω - 2 * |(m : ℝ)| - 2 = 4 * (nbar : ℝ) :=
    (nullField_trunc_even M Ω E m nbar rfl hω_pos).2.mpr hquad
  exact ⟨hω_pos, nullField_poly_solves_and_integrable M Ω E m nbar hω_pos rfl hγ⟩

/-- Clean `nbar = 0` ground-state specialization of `nullField_even_poly_solves_radialKGOde`:
`R(r) = r^|m| exp(-(1/2) E Ω r²)` solves `radialKGOdeSolOn` and lies in `L^2(r dr)` on
`(0, ∞)`. -/
theorem nullField_groundState_plus_solves_radialKGOde {Ω : ℝ} (hΩ : 0 < Ω) (M : ℝ) (m : ℤ) :
    let E := nullFieldEnergyPlus Ω M m 0
    let R : ℝ → ℝ := fun r ↦ r ^ |(m : ℝ)| * Real.exp (-(1 / 2) * (E * Ω) * r ^ 2)
    0 < E * Ω ∧
      radialKGOdeSolOn M 0 0 Ω E m R (Set.Ioi 0) ∧
      MeasureTheory.IntegrableOn (fun r ↦ R r ^ 2 * r) (Set.Ioi 0) := by
  intro E R
  have hE_pos : 0 < E := nullFieldEnergyPlus_pos hΩ M m 0
  have hω_pos : 0 < E * Ω := mul_pos hE_pos hΩ
  have hquad : E ^ 2 - 2 * Ω * (2 * ((0 : ℕ) : ℝ) + |(m : ℝ)| + (m : ℝ) + 1) * E - M ^ 2 = 0 := by
    have heig := (energyQuad_eq_zero_iff_eigen M 0 Ω E m 0 |(m : ℝ)|).mpr (Or.inl (by
      dsimp only [E, nullFieldEnergyPlus]
      push_cast
      ring_nf))
    rw [energyQuad_apply] at heig
    simpa only [Nat.cast_zero, mul_zero, zero_add, add_zero] using heig
  have hγ : kgK2 M 0 Ω 0 m E / (E * Ω) - 2 * |(m : ℝ)| - 2 = 0 := by
    simpa using (nullField_trunc_even M Ω E m 0 rfl hω_pos).2.mpr hquad
  exact ⟨hω_pos, nullField_groundState_solves_and_integrable M Ω E m hω_pos rfl hγ⟩

/-- Refutation of the positive-`ω` branch formula (Eq. `\ref{Eq_Energy_Extern_Null}`) for the
negative-sign energy `E_- = 1 - √2 < 0` at `M = 1, Ω = 1, m = -1, nbar = 0`. -/
theorem nullField_groundState_minus_not_pos_branch :
    let E := nullFieldEnergyMinus 1 1 (-1) 0
    let R : ℝ → ℝ := fun r ↦ r ^ (1 : ℝ) * Real.exp (-(1 / 2) * |E * 1| * r ^ 2)
    E = 1 - Real.sqrt 2 ∧
      E * 1 < 0 ∧
      ¬ radialKGOdeSolOn 1 0 0 1 E (-1) R (Set.Ioi 0) := by
  intro E R
  have hE_eq : E = 1 - Real.sqrt 2 := by
    dsimp only [E, nullFieldEnergyMinus]
    norm_num
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hEΩ_neg : E * 1 < 0 := by
    rw [hE_eq, mul_one]
    linarith
  refine ⟨hE_eq, hEΩ_neg, fun hsol ↦ ?_⟩
  rw [radialKGOdeSolOn_iff] at hsol
  obtain ⟨_, _, hode⟩ := hsol 1 zero_lt_one
  set ω : ℝ := |E * 1|
  have hω_eq : ω = Real.sqrt 2 - 1 := by
    dsimp only [ω]
    rw [hE_eq, mul_one, abs_of_neg (by linarith)]
    ring
  have hR_eq : R = fun r ↦ r * Real.exp (-(1 / 2) * ω * r ^ 2) := by
    ext r
    simp [R, Real.rpow_one, ω]
  have hd1 : ∀ t : ℝ, HasDerivAt R ((1 - ω * t ^ 2) * Real.exp (-(1 / 2) * ω * t ^ 2)) t := by
    intro t
    rw [hR_eq]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 2) * ω * s ^ 2))
        ((-ω * t) * Real.exp (-(1 / 2) * ω * t ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ -(1 / 2) * ω * s ^ 2) (-ω * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2) * ω)).congr_deriv (by ring)
      simpa [mul_comm] using hp.exp
    exact ((hasDerivAt_id t).fun_mul hexp).congr_deriv (by simp only [id_eq]; ring)
  have hderiv_R : deriv R = fun t ↦ (1 - ω * t ^ 2) * Real.exp (-(1 / 2) * ω * t ^ 2) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (deriv R)
      ((-3 * ω * 1 + ω ^ 2 * 1 ^ 3) * Real.exp (-(1 / 2) * ω * 1 ^ 2)) 1 := by
    rw [hderiv_R]
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - ω * s ^ 2) (-2 * ω * 1) 1 := by
      simpa using ((hasDerivAt_pow 2 1).const_mul ω).const_sub 1 |>.congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 2) * ω * s ^ 2))
        ((-ω * 1) * Real.exp (-(1 / 2) * ω * 1 ^ 2)) 1 := by
      have hp : HasDerivAt (fun s : ℝ ↦ -(1 / 2) * ω * s ^ 2) (-ω * 1) 1 := by
        simpa using ((hasDerivAt_pow 2 1).const_mul (-(1 / 2) * ω)).congr_deriv (by ring)
      simpa [mul_comm] using hp.exp
    exact (hpoly.fun_mul hexp).congr_deriv (by ring)
  have hR1 : R 1 = Real.exp (-(1 / 2) * ω * 1 ^ 2) := by rw [hR_eq]; simp
  rw [hd2.deriv, (hd1 1).deriv, hR1, kgJ2_def, kgA_def, kgB_def, kgK2_def] at hode
  have hω_sq : (E * 1) ^ 2 = ω ^ 2 := (sq_abs (E * 1)).symm
  rw [hω_sq] at hode
  push_cast at hode
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hE2 : E ^ 2 = 3 - 2 * Real.sqrt 2 := by
    rw [hE_eq]
    linear_combination hsq2
  have hω_sq2 : ω ^ 2 = 3 - 2 * Real.sqrt 2 := by
    rw [hω_eq]
    linear_combination hsq2
  have hzero : (8 - 8 * Real.sqrt 2) * Real.exp (-(1 / 2) * ω * 1 ^ 2) = 0 := by
    rw [hE2, hω_sq2, hE_eq, hω_eq] at hode
    rw [hω_eq]
    linear_combination hode
  rw [mul_eq_zero, or_iff_left (Real.exp_pos _).ne'] at hzero
  linarith

/-- On the repaired negative-energy branch `E = nullFieldRepairedNegEnergy Ω M m 0` (`Ω > 0`),
`E * Ω < 0`, `R(r) = r^|m| exp(-(1/2) |E Ω| r²)` solves `radialKGOdeSolOn` on `(0, ∞)`, and
`R` is radially square-integrable (`L^2(r dr)`). -/
theorem nullField_groundState_repaired_neg_solves_radialKGOde {Ω : ℝ} (hΩ : 0 < Ω)
    (M : ℝ) (m : ℤ) :
    let E := nullFieldRepairedNegEnergy Ω M m 0
    let R : ℝ → ℝ := fun r ↦ r ^ |(m : ℝ)| * Real.exp (-(1 / 2) * |E * Ω| * r ^ 2)
    E * Ω < 0 ∧
      radialKGOdeSolOn M 0 0 Ω E m R (Set.Ioi 0) ∧
      MeasureTheory.IntegrableOn (fun r ↦ R r ^ 2 * r) (Set.Ioi 0) := by
  intro E R
  have hE_neg : E < 0 := nullFieldRepairedNegEnergy_neg hΩ M m 0
  have hEΩ_neg : E * Ω < 0 := mul_neg_of_neg_of_pos hE_neg hΩ
  let ω : ℝ := |E * Ω|
  have hω_pos : 0 < ω := abs_pos.mpr hEΩ_neg.ne
  have hω_sq : ω ^ 2 = (E * Ω) ^ 2 := sq_abs (E * Ω)
  have hquad : E ^ 2 + 2 * Ω * ((0 : ℕ) + |(m : ℝ)| + 1 - (m : ℝ) - 0) * E - M ^ 2 = 0 := by
    let d : ℝ := |(m : ℝ)| - (m : ℝ) + 1
    have hE_def : E = -(d * Ω + Real.sqrt (Ω ^ 2 * d ^ 2 + M ^ 2)) := by
      dsimp only [E, nullFieldRepairedNegEnergy, d]
      norm_num
    have hrad : Real.sqrt (Ω ^ 2 * d ^ 2 + M ^ 2) ^ 2 = Ω ^ 2 * d ^ 2 + M ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hE_def]
    push_cast
    dsimp only [d]
    linear_combination hrad
  have hγ : kgK2 M 0 Ω 0 m E / ω - 2 * |(m : ℝ)| - 2 = 0 := by
    have hsb := (truncCondA_iff_signed_branch M 0 0 Ω E m 0 |(m : ℝ)| rfl hω_pos).mpr
      (Or.inr ⟨hEΩ_neg, hquad⟩)
    rw [kgB_def] at hsb
    simpa only [mul_zero, zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Nat.cast_zero] using hsb
  exact ⟨hEΩ_neg, nullField_groundState_solves_and_integrable M Ω E m hω_pos hω_sq hγ⟩

end Papers.arxiv_1807_02838

end
