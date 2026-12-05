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

public import Papers.arxiv_1807_02838.Spacetime
public import PaperLib.Analysis.ODE.BiconfluentHeunSeries
public import PaperLib.Analysis.QDifference.HeunODE
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Minimal-Coupling Klein-Gordon Equation, Separation of Variables, and Biconfluent Heun Bridge

This module formalizes Section 2 (through Eq. `\ref{endsolution}`) of `arXiv:1807.02838v1`
(compiled `Godell_AB_Coulomb.tex`, lines 61–151) using standard Lean axioms:

* Physical/radial parameters `kgJ2`, `kgA`, `kgB`, `kgK2`.
* Coordinate partial derivatives `coordPartial`, minimal-coupling covariant derivative
  `kgCovDeriv`, covariant Klein-Gordon operator `covariantKGOperator` (Eq. `\ref{kg}`), and
  expanded cylindrical Klein-Gordon operator `cylindricalKGOperator` (Eq. `\ref{KGa}`).
* Proof of `covariantKGOperator_eq_cylindricalKGOperator` for `C^2` functions independent of `z`,
  and discrepancy lemmas (`literal_aharonovBohm_covDeriv_ne` and
  `literal_aharonovBohm_ne_cylindricalKGOperator`) for the line-68 typo `e A_φ = -Φ / r` vs. the
  correct covariant component `e A_φ = Φ`.
* Separation ansatz `kgAnsatzWavefunction` (Eq. `\ref{ansatz}`) and equivalence with the radial
  ODE `radialKGOdeSolOn` (Eq. `\ref{eqh}`) on `somRaychaudhuriDomain`.
* Schrödinger reduction `schrodingerKGOdeSolOn` (Eq. `\ref{Schr}`) under `R(r) = f(√ω r) / √r`.
* Refutation of the literal ansatz `x^(j + 1/2) e^{-(1/2) x (x + b')} y(x)` (Eq. `\ref{solution}`)
  when `b' ≠ 0`, together with the sharp repair `x^(j + 1/2) e^{-(1/2) x (x - b')} y(x)`,
  the equivalence with Ronveaux's biconfluent Heun ODE (Eq. `\ref{Heun-equation}`), and Frobenius
  series solutions (Eqs. `\ref{Hs}`, `\ref{solHeun}`, `\ref{endsolution}`).
-/

public section

noncomputable section

namespace Papers.arxiv_1807_02838

open Filter Matrix Set Topology
open scoped Topology

/-! ### 1. Physical and Radial Parameter Definitions -/

/-- Effective azimuthal-Coulomb angular parameter `j² = (m + Φ)² - ξ²`. -/
def kgJ2 (m : ℤ) (Φ ξ : ℝ) : ℝ :=
  ((m : ℝ) + Φ) ^ 2 - ξ ^ 2

/-- Definitional unfolding of `kgJ2`. -/
@[simp, grind =]
theorem kgJ2_def (m : ℤ) (Φ ξ : ℝ) :
    kgJ2 m Φ ξ = ((m : ℝ) + Φ) ^ 2 - ξ ^ 2 := by rfl

/-- Linear `1 / r` potential coefficient `a = 2 ξ (E - Ω (m + Φ))`. -/
def kgA (ξ E Ω : ℝ) (m : ℤ) (Φ : ℝ) : ℝ :=
  2 * ξ * (E - Ω * ((m : ℝ) + Φ))

/-- Definitional unfolding of `kgA`. -/
@[simp, grind =]
theorem kgA_def (ξ E Ω : ℝ) (m : ℤ) (Φ : ℝ) :
    kgA ξ E Ω m Φ = 2 * ξ * (E - Ω * ((m : ℝ) + Φ)) := by rfl

/-- Linear `r` potential coefficient `b = 2 E ξ Ω²`. -/
def kgB (E ξ Ω : ℝ) : ℝ :=
  2 * E * ξ * Ω ^ 2

/-- Definitional unfolding of `kgB`. -/
@[simp, grind =]
theorem kgB_def (E ξ Ω : ℝ) :
    kgB E ξ Ω = 2 * E * ξ * Ω ^ 2 := by rfl

/-- Constant spectral shift `k² = E² - M² - ξ² Ω² - 2 Φ Ω E - 2 m Ω E`. -/
def kgK2 (M ξ Ω Φ : ℝ) (m : ℤ) (E : ℝ) : ℝ :=
  E ^ 2 - M ^ 2 - ξ ^ 2 * Ω ^ 2 - 2 * Φ * Ω * E - 2 * (m : ℝ) * Ω * E

/-- Definitional unfolding of `kgK2`. -/
@[simp, grind =]
theorem kgK2_def (M ξ Ω Φ : ℝ) (m : ℤ) (E : ℝ) :
    kgK2 M ξ Ω Φ m E =
      E ^ 2 - M ^ 2 - ξ ^ 2 * Ω ^ 2 - 2 * Φ * Ω * E - 2 * (m : ℝ) * Ω * E := by rfl

/-! ### 2. Covariant Minimal-Coupling Klein-Gordon Operator -/

/-- Partial derivative `∂_i ψ(x)` along the `i`-th cylindrical coordinate
(`0 ↦ ∂_t`, `1 ↦ ∂_r`, `2 ↦ ∂_φ`, `3 ↦ ∂_z`) of a complex-valued function on
`EuclideanSpace ℝ (Fin 4)`. -/
def coordPartial (i : Fin 4) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 4) ℝ i)

/-- Definitional unfolding of `coordPartial`. -/
theorem coordPartial_def (i : Fin 4) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial i ψ x = fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 4) ℝ i) := by rfl

private lemma differentiableAt_coordPartial {j : Fin 4} {ψ : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hψ : ContDiffAt ℝ 2 ψ x) :
    DifferentiableAt ℝ (coordPartial j ψ) x := by
  let ev : (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.basisFun (Fin 4) ℝ j)
  have hf' : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change DifferentiableAt ℝ (fun y ↦ ev (fderiv ℝ ψ y)) x
  exact (ev.hasFDerivAt.comp x hf'.hasFDerivAt).differentiableAt

private lemma coordPartial_coordPartial_eq_sndFDeriv {i j : Fin 4}
    {ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    coordPartial i (coordPartial j ψ) x =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  let ev : (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.basisFun (Fin 4) ℝ j)
  have hf' : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ ev (fderiv ℝ ψ y)) (ev.comp (fderiv ℝ (fderiv ℝ ψ) x)) x :=
    ev.hasFDerivAt.comp x hf'.hasFDerivAt
  rw [coordPartial_def, show coordPartial j ψ = fun y ↦ ev (fderiv ℝ ψ y) from rfl, hcomp.fderiv]
  rfl

/-- Symmetry of mixed coordinate partial derivatives `∂_i ∂_j ψ = ∂_j ∂_i ψ` for `C^2`
functions. -/
theorem coordPartial_comm {i j : Fin 4} {ψ : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hψ : ContDiffAt ℝ 2 ψ x) :
    coordPartial i (coordPartial j ψ) x = coordPartial j (coordPartial i ψ) x := by
  rw [coordPartial_coordPartial_eq_sndFDeriv hψ, coordPartial_coordPartial_eq_sndFDeriv hψ]
  exact (hψ.isSymmSndFDerivAt (by simp)).eq _ _

/-- Minimal-coupling covariant derivative `D_i = ∂_i + i e A_i` with Coulomb potential
`e A_0 = ξ / r` and repaired Aharonov-Bohm covariant component `e A_φ = Φ`. -/
def kgCovDeriv (ξ Φ : ℝ) (i : Fin 4) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ![coordPartial 0 ψ x + Complex.I * ((ξ / x 1 : ℝ) : ℂ) * ψ x,
    coordPartial 1 ψ x,
    coordPartial 2 ψ x + Complex.I * (Φ : ℂ) * ψ x,
    coordPartial 3 ψ x] i

/-- Definitional unfolding of `kgCovDeriv`. -/
theorem kgCovDeriv_def (ξ Φ : ℝ) (i : Fin 4) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv ξ Φ i ψ x =
      ![coordPartial 0 ψ x + Complex.I * ((ξ / x 1 : ℝ) : ℂ) * ψ x,
        coordPartial 1 ψ x,
        coordPartial 2 ψ x + Complex.I * (Φ : ℂ) * ψ x,
        coordPartial 3 ψ x] i := by rfl

/-- Time component `D_0 ψ = ∂_t ψ + i (ξ / r) ψ`. -/
@[simp, grind =]
theorem kgCovDeriv_zero (ξ Φ : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv ξ Φ 0 ψ x = coordPartial 0 ψ x + Complex.I * ((ξ / x 1 : ℝ) : ℂ) * ψ x := by
  rfl

/-- Radial component `D_1 ψ = ∂_r ψ`. -/
@[simp, grind =]
theorem kgCovDeriv_one (ξ Φ : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv ξ Φ 1 ψ x = coordPartial 1 ψ x := by rfl

/-- Azimuthal component `D_2 ψ = ∂_φ ψ + i Φ ψ`. -/
@[simp, grind =]
theorem kgCovDeriv_two (ξ Φ : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv ξ Φ 2 ψ x = coordPartial 2 ψ x + Complex.I * (Φ : ℂ) * ψ x := by rfl

/-- Axial component `D_3 ψ = ∂_z ψ`. -/
@[simp, grind =]
theorem kgCovDeriv_three (ξ Φ : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv ξ Φ 3 ψ x = coordPartial 3 ψ x := by rfl

/-- Covariant minimal-coupling Klein-Gordon operator (Eq. `\ref{kg}`) on the Som-Raychaudhuri
background: `(1 / √(-g)) D_μ (√(-g) g^{μν} D_ν ψ) - M² ψ` with `√(-g) = r`. -/
def covariantKGOperator (Ω Φ ξ M : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (1 / (x 1 : ℂ)) *
    ∑ μ : Fin 4, kgCovDeriv ξ Φ μ
      (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y μ ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x -
    (M : ℂ) ^ 2 * ψ x

/-- Definitional unfolding of `covariantKGOperator`. -/
theorem covariantKGOperator_def (Ω Φ ξ M : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    covariantKGOperator Ω Φ ξ M ψ x =
      (1 / (x 1 : ℂ)) *
        ∑ μ : Fin 4, kgCovDeriv ξ Φ μ
          (fun y ↦ (y 1 : ℂ) *
            ∑ ν : Fin 4,
              (somRaychaudhuriInvMetricMatrix Ω y μ ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x -
        (M : ℂ) ^ 2 * ψ x := by rfl

/-- Expanded cylindrical Klein-Gordon operator (Eq. `\ref{KGa}`):
`∂_r² ψ + (1/r) ∂_r ψ + (1/r²) (∂_φ + i Φ - Ω r² (∂_t + i ξ/r))² ψ - (∂_t + i ξ/r)² ψ - M² ψ`. -/
def cylindricalKGOperator (Ω Φ ξ M : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  let r : ℂ := (x 1 : ℂ)
  let L₀ : (EuclideanSpace ℝ (Fin 4) → ℂ) → (EuclideanSpace ℝ (Fin 4) → ℂ) := kgCovDeriv ξ Φ 0
  let Lφ : (EuclideanSpace ℝ (Fin 4) → ℂ) → (EuclideanSpace ℝ (Fin 4) → ℂ) :=
    fun ϕ y ↦ kgCovDeriv ξ Φ 2 ϕ y - ((Ω * y 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 ϕ y
  coordPartial 1 (coordPartial 1 ψ) x + (1 / r) * coordPartial 1 ψ x +
    (1 / r ^ 2) * Lφ (Lφ ψ) x - L₀ (L₀ ψ) x - (M : ℂ) ^ 2 * ψ x

/-- Definitional unfolding of `cylindricalKGOperator`. -/
theorem cylindricalKGOperator_def (Ω Φ ξ M : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    cylindricalKGOperator Ω Φ ξ M ψ x =
      coordPartial 1 (coordPartial 1 ψ) x + (1 / (x 1 : ℂ)) * coordPartial 1 ψ x +
        (1 / (x 1 : ℂ) ^ 2) *
          (kgCovDeriv ξ Φ 2 (fun y ↦ kgCovDeriv ξ Φ 2 ψ y -
            ((Ω * y 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 ψ y) x -
            ((Ω * x 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 (fun y ↦ kgCovDeriv ξ Φ 2 ψ y -
              ((Ω * y 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 ψ y) x) -
        kgCovDeriv ξ Φ 0 (kgCovDeriv ξ Φ 0 ψ) x - (M : ℂ) ^ 2 * ψ x := by rfl

private lemma coordPartial_const {i : Fin 4} (c : ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial i (fun _ ↦ c) x = 0 := by
  simp [coordPartial_def]

private lemma coordPartial_sub {i : Fin 4} {f g : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    coordPartial i (fun y ↦ f y - g y) x = coordPartial i f x - coordPartial i g x := by
  rw [coordPartial_def, fderiv_fun_sub hf hg]; rfl

private lemma coordPartial_const_mul {i : Fin 4} (c : ℂ) {f : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f x) :
    coordPartial i (fun y ↦ c * f y) x = c * coordPartial i f x := by
  have h : HasFDerivAt (fun y ↦ c * f y)
      ((ContinuousLinearMap.mul ℝ ℂ c).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.comp x hf.hasFDerivAt
  rw [coordPartial_def, h.fderiv]; rfl

private lemma coordPartial_mul {i : Fin 4} {f g : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    coordPartial i (fun y ↦ f y * g y) x =
      coordPartial i f x * g x + f x * coordPartial i g x := by
  rw [coordPartial_def, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, coordPartial_def]
  ring

private lemma hasDerivAt_comp_coord {j : Fin 4} {h : ℝ → ℂ} {d : ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hh : HasDerivAt h d (x j)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ h (y j))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
        (EuclideanSpace.proj (𝕜 := ℝ) j)) x :=
  hh.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt

private lemma coordPartial_comp_coord {i j : Fin 4} {h : ℝ → ℂ} {d : ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hh : HasDerivAt h d (x j)) :
    coordPartial i (fun y ↦ h (y j)) x = if j = i then d else 0 := by
  rw [coordPartial_def, (hasDerivAt_comp_coord hh).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, PiLp.proj_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, EuclideanSpace.basisFun_apply]
  split_ifs with hji
  · simp [hji]
  · simp [Ne.symm hji]

private lemma hasDerivAt_ofReal_comp {h : ℝ → ℝ} {t d : ℝ} (hh : HasDerivAt h d t) :
    HasDerivAt (fun r : ℝ ↦ (h r : ℂ)) (d : ℂ) t :=
  ((Complex.ofRealCLM.hasDerivAt (x := h t)).scomp t hh).congr_deriv (by simp [Complex.real_smul])

private lemma differentiableAt_coord_ofReal_comp {j : Fin 4} {h : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hh : DifferentiableAt ℝ h (x j)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ (h (y j) : ℂ)) x := by
  let t : ℝ := x j
  have hht : DifferentiableAt ℝ h t := hh
  exact (hasDerivAt_comp_coord (hasDerivAt_ofReal_comp hht.hasDerivAt)).differentiableAt

private lemma coordPartial_coord_ofReal_comp {i j : Fin 4} {h : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hh : DifferentiableAt ℝ h (x j)) :
    coordPartial i (fun y : EuclideanSpace ℝ (Fin 4) ↦ (h (y j) : ℂ)) x =
      if i = j then ((deriv h (x j) : ℝ) : ℂ) else 0 := by
  let t : ℝ := x j
  have hht : DifferentiableAt ℝ h t := hh
  simpa [eq_comm, t] using
    coordPartial_comp_coord (i := i) (j := j) (hasDerivAt_ofReal_comp hht.hasDerivAt)

private lemma kgCovDeriv_eq_coordPartial_add (ξ Φ : ℝ) (i : Fin 4)
    (ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv ξ Φ i ψ x =
      coordPartial i ψ x +
        ![Complex.I * ((ξ / x 1 : ℝ) : ℂ), 0, Complex.I * (Φ : ℂ), 0] i * ψ x := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩ <;> simp [kgCovDeriv_def]
  omega

private lemma kgCovDeriv_mul_of_coordPartial_eq_zero {ξ Φ : ℝ} {i : Fin 4}
    {a f : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (ha : DifferentiableAt ℝ a x) (ha0 : coordPartial i a x = 0)
    (hf : DifferentiableAt ℝ f x) :
    kgCovDeriv ξ Φ i (fun y ↦ a y * f y) x = a x * kgCovDeriv ξ Φ i f x := by
  rw [kgCovDeriv_eq_coordPartial_add, kgCovDeriv_eq_coordPartial_add,
    coordPartial_mul ha hf, ha0, zero_mul, zero_add]
  ring

private lemma kgCovDeriv_sub_of_differentiableAt {ξ Φ : ℝ} {i : Fin 4}
    {f g : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    kgCovDeriv ξ Φ i (fun y ↦ f y - g y) x =
      kgCovDeriv ξ Φ i f x - kgCovDeriv ξ Φ i g x := by
  rw [kgCovDeriv_eq_coordPartial_add, kgCovDeriv_eq_coordPartial_add,
    kgCovDeriv_eq_coordPartial_add, coordPartial_sub hf hg]
  ring

private lemma differentiableAt_kgCovDeriv_gen {ξ : ℝ} {Aφ : ℝ → ℝ}
    (hAφ : ∀ {x : EuclideanSpace ℝ (Fin 4)}, x 1 ≠ 0 →
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Complex.I * (Aφ (y 1) : ℂ)) x)
    {D : Fin 4 → (EuclideanSpace ℝ (Fin 4) → ℂ) → EuclideanSpace ℝ (Fin 4) → ℂ}
    (hD : ∀ i ψ y, D i ψ y = coordPartial i ψ y +
      ![Complex.I * ((ξ / y 1 : ℝ) : ℂ), 0, Complex.I * (Aφ (y 1) : ℂ), 0] i * ψ y)
    {i : Fin 4} {ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) (hψ : ContDiffAt ℝ 2 ψ x) :
    DifferentiableAt ℝ (D i ψ) x := by
  rw [show D i ψ = fun y ↦ coordPartial i ψ y +
      ![Complex.I * ((ξ / y 1 : ℝ) : ℂ), 0, Complex.I * (Aφ (y 1) : ℂ), 0] i * ψ y from
    funext fun y ↦ hD i ψ y]
  have hgauge : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
      ![Complex.I * ((ξ / y 1 : ℝ) : ℂ), 0, Complex.I * (Aφ (y 1) : ℂ), 0] i) x := by
    rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · exact (differentiableAt_coord_ofReal_comp
        ((differentiableAt_const ξ).div differentiableAt_id hx)).const_mul Complex.I
    · exact differentiableAt_const 0
    · exact hAφ hx
    · exact differentiableAt_const 0
    · omega
  exact (differentiableAt_coordPartial hψ).add (hgauge.mul (hψ.differentiableAt two_ne_zero))

private lemma differentiableAt_kgCovDeriv {ξ Φ : ℝ} {i : Fin 4}
    {ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) (hψ : ContDiffAt ℝ 2 ψ x) :
    DifferentiableAt ℝ (kgCovDeriv ξ Φ i ψ) x :=
  differentiableAt_kgCovDeriv_gen (Aφ := fun _ ↦ Φ) (fun _ ↦ differentiableAt_const _)
    (fun i ψ y ↦ kgCovDeriv_eq_coordPartial_add ξ Φ i ψ y) hx hψ

private lemma invMetric_row_sum (Ω : ℝ) (D : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℂ)
    (y : EuclideanSpace ℝ (Fin 4)) :
    (∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 0 ν : ℂ) * D ν y =
        ((Ω ^ 2 * y 1 ^ 2 - 1 : ℝ) : ℂ) * D 0 y - (Ω : ℂ) * D 2 y) ∧
    (∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 1 ν : ℂ) * D ν y = D 1 y) ∧
    (∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 2 ν : ℂ) * D ν y =
        ((1 / y 1 ^ 2 : ℝ) : ℂ) * D 2 y - (Ω : ℂ) * D 0 y) ∧
    (∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 3 ν : ℂ) * D ν y = D 3 y) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.isValue, somRaychaudhuriInvMetricMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma differentiableAt_radial_invMetric_mul (Ω : ℝ) (μ : Fin 4)
    {D : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) (hD : ∀ ν, DifferentiableAt ℝ (D ν) x) :
    DifferentiableAt ℝ (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y μ ν : ℂ) * D ν y) x := by
  have hr := differentiableAt_coord_ofReal_comp (j := 1) (differentiableAt_id (x := x 1))
  rcases (by fin_cases μ <;> simp : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3) with rfl | rfl | rfl | rfl
  · have heq : (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 0 ν : ℂ) * D ν y) =
        fun y ↦ (y 1 : ℂ) * (((Ω ^ 2 * y 1 ^ 2 - 1 : ℝ) : ℂ) * D 0 y - (Ω : ℂ) * D 2 y) :=
      funext fun y ↦ by rw [(invMetric_row_sum Ω D y).1]
    have hc := differentiableAt_coord_ofReal_comp (j := 1)
      (((differentiableAt_id.pow 2).const_mul (Ω ^ 2)).sub_const 1 :
        DifferentiableAt ℝ _ (x 1))
    rw [heq]; exact hr.fun_mul ((hc.fun_mul (hD 0)).fun_sub ((hD 2).const_mul (Ω : ℂ)))
  · have heq : (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 1 ν : ℂ) * D ν y) =
        fun y ↦ (y 1 : ℂ) * D 1 y :=
      funext fun y ↦ by rw [(invMetric_row_sum Ω D y).2.1]
    rw [heq]; exact hr.fun_mul (hD 1)
  · have heq : (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 2 ν : ℂ) * D ν y) =
        fun y ↦ (y 1 : ℂ) * (((1 / y 1 ^ 2 : ℝ) : ℂ) * D 2 y - (Ω : ℂ) * D 0 y) :=
      funext fun y ↦ by rw [(invMetric_row_sum Ω D y).2.2.1]
    have hc := differentiableAt_coord_ofReal_comp (j := 1)
      ((differentiableAt_const 1).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hx) :
        DifferentiableAt ℝ _ (x 1))
    rw [heq]; exact hr.fun_mul ((hc.fun_mul (hD 2)).fun_sub ((hD 0).const_mul (Ω : ℂ)))
  · have heq : (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 3 ν : ℂ) * D ν y) =
        fun y ↦ (y 1 : ℂ) * D 3 y :=
      funext fun y ↦ by rw [(invMetric_row_sum Ω D y).2.2.2]
    rw [heq]; exact hr.fun_mul (hD 3)

private lemma kgCovDeriv_zero_radial_mul {ξ Φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) {Ω : ℝ} {ψ : EuclideanSpace ℝ (Fin 4) → ℂ} (hψ : ContDiffAt ℝ 2 ψ x) :
    kgCovDeriv ξ Φ 0
      (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 0 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x =
      (x 1 : ℂ) *
        (((Ω ^ 2 * x 1 ^ 2 - 1 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 (kgCovDeriv ξ Φ 0 ψ) x -
          (Ω : ℂ) * kgCovDeriv ξ Φ 0 (kgCovDeriv ξ Φ 2 ψ) x) := by
  have hd0 := differentiableAt_kgCovDeriv (ξ := ξ) (Φ := Φ) (i := 0) hx hψ
  have hd2 := differentiableAt_kgCovDeriv (ξ := ξ) (Φ := Φ) (i := 2) hx hψ
  have hsum : (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 0 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) =
      fun y ↦ (y 1 : ℂ) * (((Ω ^ 2 * y 1 ^ 2 - 1 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 ψ y -
        (Ω : ℂ) * kgCovDeriv ξ Φ 2 ψ y) :=
    funext fun y ↦ by rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).1]
  have hcoef_d : DifferentiableAt ℝ (fun r : ℝ ↦ Ω ^ 2 * r ^ 2 - 1) (x 1) :=
    ((differentiableAt_id.pow 2).const_mul (Ω ^ 2)).sub_const 1
  have hcoef := differentiableAt_coord_ofReal_comp (j := 1) hcoef_d
  have hcoef0 : coordPartial 0 (fun y : EuclideanSpace ℝ (Fin 4) ↦
      ((Ω ^ 2 * y 1 ^ 2 - 1 : ℝ) : ℂ)) x = 0 := by
    rw [coordPartial_coord_ofReal_comp hcoef_d]; simp
  have hr_d : DifferentiableAt ℝ (fun r : ℝ ↦ r) (x 1) := differentiableAt_id
  have hr0 : coordPartial 0 (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℂ)) x = 0 := by
    rw [coordPartial_coord_ofReal_comp hr_d]; simp
  rw [hsum, kgCovDeriv_mul_of_coordPartial_eq_zero (differentiableAt_coord_ofReal_comp hr_d) hr0
    ((hcoef.fun_mul hd0).fun_sub (hd2.const_mul (Ω : ℂ)))]
  rw [kgCovDeriv_sub_of_differentiableAt (hcoef.fun_mul hd0) (hd2.const_mul (Ω : ℂ)),
    kgCovDeriv_mul_of_coordPartial_eq_zero hcoef hcoef0 hd0,
    kgCovDeriv_mul_of_coordPartial_eq_zero (differentiableAt_const (Ω : ℂ))
      (coordPartial_const _ _) hd2]

private lemma kgCovDeriv_two_radial_mul {ξ Φ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) {Ω : ℝ} {ψ : EuclideanSpace ℝ (Fin 4) → ℂ} (hψ : ContDiffAt ℝ 2 ψ x) :
    kgCovDeriv ξ Φ 2
      (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 2 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x =
      (x 1 : ℂ) *
        (-((Ω : ℂ) * kgCovDeriv ξ Φ 2 (kgCovDeriv ξ Φ 0 ψ) x) +
          ((1 / x 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 2 (kgCovDeriv ξ Φ 2 ψ) x) := by
  have hd0 := differentiableAt_kgCovDeriv (ξ := ξ) (Φ := Φ) (i := 0) hx hψ
  have hd2 := differentiableAt_kgCovDeriv (ξ := ξ) (Φ := Φ) (i := 2) hx hψ
  have hsum : (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 2 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) =
      fun y ↦ (y 1 : ℂ) * (((1 / y 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 2 ψ y -
        (Ω : ℂ) * kgCovDeriv ξ Φ 0 ψ y) :=
    funext fun y ↦ by rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.2.1]
  have hinv_d : DifferentiableAt ℝ (fun r : ℝ ↦ 1 / r ^ 2) (x 1) :=
    (differentiableAt_const 1).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hx)
  have hinv := differentiableAt_coord_ofReal_comp (j := 1) hinv_d
  have hinv0 : coordPartial 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦
      ((1 / y 1 ^ 2 : ℝ) : ℂ)) x = 0 := by
    rw [coordPartial_coord_ofReal_comp hinv_d]; simp
  have hr_d : DifferentiableAt ℝ (fun r : ℝ ↦ r) (x 1) := differentiableAt_id
  have hr2 : coordPartial 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℂ)) x = 0 := by
    rw [coordPartial_coord_ofReal_comp hr_d]; simp
  rw [hsum, kgCovDeriv_mul_of_coordPartial_eq_zero (differentiableAt_coord_ofReal_comp hr_d) hr2
    ((hinv.fun_mul hd2).fun_sub (hd0.const_mul (Ω : ℂ)))]
  rw [kgCovDeriv_sub_of_differentiableAt (hinv.fun_mul hd2) (hd0.const_mul (Ω : ℂ)),
    kgCovDeriv_mul_of_coordPartial_eq_zero hinv hinv0 hd2,
    kgCovDeriv_mul_of_coordPartial_eq_zero (differentiableAt_const (Ω : ℂ))
      (coordPartial_const _ _) hd0]
  ring

/-- On `somRaychaudhuriDomain` (`r = x 1 > 0`), for any `C^2` wavefunction `ψ` satisfying
`∂_z ψ = 0` near `x`, the covariant Klein-Gordon operator (`\ref{kg}`) equals the expanded
cylindrical Klein-Gordon operator (`\ref{KGa}`). -/
theorem covariantKGOperator_eq_cylindricalKGOperator (Ω Φ ξ M : ℝ)
    {ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ somRaychaudhuriDomain) (hψ : ContDiffAt ℝ 2 ψ x)
    (hz : ∀ᶠ y in 𝓝 x, coordPartial 3 ψ y = 0) :
    covariantKGOperator Ω Φ ξ M ψ x = cylindricalKGOperator Ω Φ ξ M ψ x := by
  have hr_pos : 0 < x 1 := mem_somRaychaudhuriDomain.mp hx
  have hr_ne : x 1 ≠ 0 := hr_pos.ne'
  have hr_cne : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have h0 := kgCovDeriv_zero_radial_mul (ξ := ξ) (Φ := Φ) (Ω := Ω) hr_ne hψ
  have h2 := kgCovDeriv_two_radial_mul (ξ := ξ) (Φ := Φ) (Ω := Ω) hr_ne hψ
  have hr_d : DifferentiableAt ℝ (fun r : ℝ ↦ r) (x 1) := differentiableAt_id
  have h1 : kgCovDeriv ξ Φ 1 (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 1 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x =
      coordPartial 1 ψ x + (x 1 : ℂ) * coordPartial 1 (coordPartial 1 ψ) x := by
    have hsum : (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 1 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) =
        fun y ↦ (y 1 : ℂ) * coordPartial 1 ψ y :=
      funext fun y ↦ by rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.1]; rfl
    rw [hsum, kgCovDeriv_one, coordPartial_mul (differentiableAt_coord_ofReal_comp hr_d)
      (differentiableAt_coordPartial hψ), coordPartial_coord_ofReal_comp hr_d]
    simp
  have h3 : kgCovDeriv ξ Φ 3 (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 3 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x = 0 := by
    have hev : (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 3 ν : ℂ) *
          kgCovDeriv ξ Φ ν ψ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hz] with y hy
      rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.2.2, kgCovDeriv_three, hy, mul_zero]; rfl
    rw [kgCovDeriv_three, coordPartial_def, hev.fderiv_eq, fderiv_zero]; simp
  have hd0 := differentiableAt_kgCovDeriv (ξ := ξ) (Φ := Φ) (i := 0) hr_ne hψ
  have hd2 := differentiableAt_kgCovDeriv (ξ := ξ) (Φ := Φ) (i := 2) hr_ne hψ
  have hsq_d : DifferentiableAt ℝ (fun r : ℝ ↦ Ω * r ^ 2) (x 1) :=
    (differentiableAt_id.pow 2).const_mul Ω
  have hsq := differentiableAt_coord_ofReal_comp (j := 1) hsq_d
  have hmul_0 := hsq.fun_mul hd0
  have hcoef_sq : ∀ i, i ≠ 1 →
      coordPartial i (fun y : EuclideanSpace ℝ (Fin 4) ↦ ((Ω * y 1 ^ 2 : ℝ) : ℂ)) x = 0 := by
    intro i hi; rw [coordPartial_coord_ofReal_comp hsq_d, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
  have hLφ2 : kgCovDeriv ξ Φ 2 (fun y ↦ kgCovDeriv ξ Φ 2 ψ y -
      ((Ω * y 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 ψ y) x =
      kgCovDeriv ξ Φ 2 (kgCovDeriv ξ Φ 2 ψ) x -
        ((Ω * x 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 2 (kgCovDeriv ξ Φ 0 ψ) x := by
    rw [kgCovDeriv_sub_of_differentiableAt hd2 hmul_0,
      kgCovDeriv_mul_of_coordPartial_eq_zero hsq (hcoef_sq 2 (by decide)) hd0]
  have hLφ0 : kgCovDeriv ξ Φ 0 (fun y ↦ kgCovDeriv ξ Φ 2 ψ y -
      ((Ω * y 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 ψ y) x =
      kgCovDeriv ξ Φ 0 (kgCovDeriv ξ Φ 2 ψ) x -
        ((Ω * x 1 ^ 2 : ℝ) : ℂ) * kgCovDeriv ξ Φ 0 (kgCovDeriv ξ Φ 0 ψ) x := by
    rw [kgCovDeriv_sub_of_differentiableAt hd2 hmul_0,
      kgCovDeriv_mul_of_coordPartial_eq_zero hsq (hcoef_sq 0 (by decide)) hd0]
  rw [covariantKGOperator_def, Fin.sum_univ_four, h0, h1, h2, h3,
    cylindricalKGOperator_def, hLφ2, hLφ0]
  push_cast
  field_simp [hr_cne]
  ring

/-- Literal line-68 minimal-coupling covariant derivative using `e A_φ = -Φ / r` instead of the
repaired coordinate component `e A_φ = Φ`. -/
def kgCovDerivLiteral (ξ Φ : ℝ) (i : Fin 4) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ![coordPartial 0 ψ x + Complex.I * ((ξ / x 1 : ℝ) : ℂ) * ψ x,
    coordPartial 1 ψ x,
    coordPartial 2 ψ x + Complex.I * ((-Φ / x 1 : ℝ) : ℂ) * ψ x,
    coordPartial 3 ψ x] i

/-- Definitional unfolding of `kgCovDerivLiteral`. -/
theorem kgCovDerivLiteral_def (ξ Φ : ℝ) (i : Fin 4) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDerivLiteral ξ Φ i ψ x =
      ![coordPartial 0 ψ x + Complex.I * ((ξ / x 1 : ℝ) : ℂ) * ψ x,
        coordPartial 1 ψ x,
        coordPartial 2 ψ x + Complex.I * ((-Φ / x 1 : ℝ) : ℂ) * ψ x,
        coordPartial 3 ψ x] i := by rfl

/-- Azimuthal component of `kgCovDerivLiteral`. -/
@[simp, grind =]
theorem kgCovDerivLiteral_two (ξ Φ : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDerivLiteral ξ Φ 2 ψ x =
      coordPartial 2 ψ x + Complex.I * ((-Φ / x 1 : ℝ) : ℂ) * ψ x := by rfl

/-- Covariant Klein-Gordon operator formed using the literal line-68 `kgCovDerivLiteral`. -/
def covariantKGOperatorLiteral (Ω Φ ξ M : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (1 / (x 1 : ℂ)) *
    ∑ μ : Fin 4, kgCovDerivLiteral ξ Φ μ
      (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4,
          (somRaychaudhuriInvMetricMatrix Ω y μ ν : ℂ) * kgCovDerivLiteral ξ Φ ν ψ y) x -
    (M : ℂ) ^ 2 * ψ x

/-- Definitional unfolding of `covariantKGOperatorLiteral`. -/
theorem covariantKGOperatorLiteral_def (Ω Φ ξ M : ℝ) (ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    covariantKGOperatorLiteral Ω Φ ξ M ψ x =
      (1 / (x 1 : ℂ)) *
        ∑ μ : Fin 4, kgCovDerivLiteral ξ Φ μ
          (fun y ↦ (y 1 : ℂ) *
            ∑ ν : Fin 4,
              (somRaychaudhuriInvMetricMatrix Ω y μ ν : ℂ) *
                kgCovDerivLiteral ξ Φ ν ψ y) x -
        (M : ℂ) ^ 2 * ψ x := by rfl

/-- Discrepancy on the covariant derivative: literal line-68 `e A_φ = -Φ / r` differs
from the repaired coordinate component `e A_φ = Φ` on `ψ = 1` whenever `Φ ≠ 0`, `x 1 ≠ 0`, and
`x 1 ≠ -1`. -/
theorem literal_aharonovBohm_covDeriv_ne (ξ : ℝ) {Φ : ℝ} (hΦ : Φ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 4)} (hx0 : x 1 ≠ 0) (hx1 : x 1 ≠ -1) :
    kgCovDerivLiteral ξ Φ 2 (fun _ ↦ 1) x ≠ kgCovDeriv ξ Φ 2 (fun _ ↦ 1) x := by
  simp only [kgCovDerivLiteral_two, kgCovDeriv_two, coordPartial_const, zero_add, mul_one]
  intro heq
  have h2 : -Φ / x 1 = Φ := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero heq)
  have h3 : Φ * (x 1 + 1) = 0 := by
    have := congrArg (fun t ↦ t * x 1) h2
    dsimp only at this
    rw [div_mul_cancel₀ _ hx0] at this
    linarith
  rcases mul_eq_zero.mp h3 with hΦ0 | hx10
  · exact hΦ hΦ0
  · exact hx1 (by linarith)

/-- Operator discrepancy: using literal line-68 `e A_φ = -Φ / r` produces a different
Klein-Gordon operator from `cylindricalKGOperator` whenever `Φ ≠ 0` and `x ∈ somRaychaudhuriDomain`
(witnessed on the smooth `z`-independent function `ψ(y) = y 2 - x 2`). -/
theorem literal_aharonovBohm_ne_cylindricalKGOperator (Ω ξ M : ℝ) {Φ : ℝ} (hΦ : Φ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ somRaychaudhuriDomain) :
    ∃ ψ : EuclideanSpace ℝ (Fin 4) → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ y, coordPartial 3 ψ y = 0) ∧
        covariantKGOperatorLiteral Ω Φ ξ M ψ x ≠ cylindricalKGOperator Ω Φ ξ M ψ x := by
  let ψ : EuclideanSpace ℝ (Fin 4) → ℂ := fun y ↦ ((y 2 - x 2 : ℝ) : ℂ)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have hproj : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ ((y 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    simpa [ψ] using hproj.sub contDiff_const
  have hψ_c2 : ContDiffAt ℝ 2 ψ x := (hψ_smooth.of_le (by simp)).contDiffAt
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ_c2.differentiableAt two_ne_zero
  have hcp : ∀ (i : Fin 4) (y : EuclideanSpace ℝ (Fin 4)),
      coordPartial i ψ y = if i = 2 then 1 else 0 := by
    intro i y
    have hd : DifferentiableAt ℝ (fun φ : ℝ ↦ φ - x 2) (y 2) := differentiableAt_id.sub_const (x 2)
    simpa [ψ, deriv_sub_const, deriv_id''] using coordPartial_coord_ofReal_comp (i := i) (j := 2) hd
  have hr_pos : 0 < x 1 := mem_somRaychaudhuriDomain.mp hx
  have hr_ne : x 1 ≠ 0 := hr_pos.ne'
  have hr_cne : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  refine ⟨ψ, hψ_smooth, fun y ↦ hcp 3 y, ?_⟩
  rw [(covariantKGOperator_eq_cylindricalKGOperator Ω Φ ξ M hx hψ_c2
    (Filter.Eventually.of_forall fun y ↦ hcp 3 y)).symm]
  have hDL_eq : ∀ i ψ' y, kgCovDerivLiteral ξ Φ i ψ' y = coordPartial i ψ' y +
      ![Complex.I * ((ξ / y 1 : ℝ) : ℂ), 0, Complex.I * ((-Φ / y 1 : ℝ) : ℂ), 0] i * ψ' y := by
    intro i ψ' y; rcases i with ⟨_ | _ | _ | _ | k, hk⟩ <;> simp [kgCovDerivLiteral_def]
    omega
  have hDL_diff : ∀ ν, DifferentiableAt ℝ (kgCovDerivLiteral ξ Φ ν ψ) x := fun ν ↦
    differentiableAt_kgCovDeriv_gen (Aφ := fun r ↦ -Φ / r)
      (fun hy ↦ (differentiableAt_coord_ofReal_comp
        ((differentiableAt_const (-Φ)).div differentiableAt_id hy)).const_mul Complex.I)
      hDL_eq hr_ne hψ_c2
  have hD_diff : ∀ ν, DifferentiableAt ℝ (kgCovDeriv ξ Φ ν ψ) x := fun ν ↦
    differentiableAt_kgCovDeriv hr_ne hψ_c2
  let F : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℂ := fun μ y ↦ (y 1 : ℂ) *
    ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y μ ν : ℂ) * kgCovDeriv ξ Φ ν ψ y
  let FL : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℂ := fun μ y ↦ (y 1 : ℂ) *
    ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y μ ν : ℂ) * kgCovDerivLiteral ξ Φ ν ψ y
  have hF_d : ∀ μ, DifferentiableAt ℝ (F μ) x :=
    fun μ ↦ differentiableAt_radial_invMetric_mul Ω μ hr_ne hD_diff
  have hFL_d : ∀ μ, DifferentiableAt ℝ (FL μ) x :=
    fun μ ↦ differentiableAt_radial_invMetric_mul Ω μ hr_ne hDL_diff
  have hμ1 : kgCovDerivLiteral ξ Φ 1 (FL 1) x = kgCovDeriv ξ Φ 1 (F 1) x := by
    have h1 : FL 1 = F 1 := funext fun y ↦ by
      dsimp only [FL, F]
      rw [(invMetric_row_sum Ω (kgCovDerivLiteral ξ Φ · ψ) y).2.1,
        (invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.1]
      rfl
    rw [h1]; rfl
  have hμ3 : kgCovDerivLiteral ξ Φ 3 (FL 3) x = kgCovDeriv ξ Φ 3 (F 3) x := by
    have h3 : FL 3 = F 3 := funext fun y ↦ by
      dsimp only [FL, F]
      rw [(invMetric_row_sum Ω (kgCovDerivLiteral ξ Φ · ψ) y).2.2.2,
        (invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.2.2]
      rfl
    rw [h3]; rfl
  have hμ0 : kgCovDerivLiteral ξ Φ 0 (FL 0) x - kgCovDeriv ξ Φ 0 (F 0) x = 0 := by
    have hdiff : (fun y ↦ FL 0 y - F 0 y) =
        fun y ↦ (Complex.I * (((-Ω * y 1) * (-Φ / y 1 - Φ) : ℝ) : ℂ)) * ψ y := by
      ext y; dsimp only [FL, F]
      rw [(invMetric_row_sum Ω (kgCovDerivLiteral ξ Φ · ψ) y).1,
        (invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).1]
      simp [kgCovDerivLiteral_def, kgCovDeriv_def]; ring
    have hc_d : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
        Complex.I * (((-Ω * y 1) * (-Φ / y 1 - Φ) : ℝ) : ℂ)) x :=
      (differentiableAt_coord_ofReal_comp ((differentiableAt_id.const_mul (-Ω)).mul
        (((differentiableAt_const (-Φ)).div differentiableAt_id hr_ne).sub_const Φ))).const_mul
        Complex.I
    have hcp0 : coordPartial 0 (FL 0) x - coordPartial 0 (F 0) x = 0 := by
      rw [← coordPartial_sub (hFL_d 0) (hF_d 0), hdiff, coordPartial_mul hc_d hψ_diff, hcp 0 x]
      simp [ψ]
    have h0_at : FL 0 x - F 0 x = 0 := by rw [congrFun hdiff x]; simp [ψ]
    simp only [kgCovDerivLiteral_def, kgCovDeriv_zero, Matrix.cons_val_zero, Fin.isValue]
    linear_combination hcp0 + Complex.I * ((ξ / x 1 : ℝ) : ℂ) * h0_at
  have hμ2 : kgCovDerivLiteral ξ Φ 2 (FL 2) x - kgCovDeriv ξ Φ 2 (F 2) x =
      2 * Complex.I * ((-Φ / x 1 - Φ : ℝ) : ℂ) / (x 1 : ℂ) := by
    have hev_diff : (fun y ↦ FL 2 y - F 2 y) =ᶠ[𝓝 x]
        fun y ↦ (Complex.I * (((-Φ / y 1 - Φ) / y 1 : ℝ) : ℂ)) * ψ y := by
      filter_upwards [(PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hr_pos))] with y hy
      dsimp only [FL, F]
      rw [(invMetric_row_sum Ω (kgCovDerivLiteral ξ Φ · ψ) y).2.2.1,
        (invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.2.1]
      simp [kgCovDerivLiteral_def, kgCovDeriv_def]
      field_simp [Complex.ofReal_ne_zero.mpr hy.ne']; ring
    have hc_d : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
        Complex.I * (((-Φ / y 1 - Φ) / y 1 : ℝ) : ℂ)) x :=
      (differentiableAt_coord_ofReal_comp
        ((((differentiableAt_const (-Φ)).div differentiableAt_id hr_ne).sub_const Φ).div
          differentiableAt_id hr_ne)).const_mul Complex.I
    have hcp2 : coordPartial 2 (FL 2) x - coordPartial 2 (F 2) x =
        Complex.I * (((-Φ / x 1 - Φ) / x 1 : ℝ) : ℂ) := by
      rw [← coordPartial_sub (hFL_d 2) (hF_d 2), coordPartial_def, hev_diff.fderiv_eq,
        ← coordPartial_def, coordPartial_mul hc_d hψ_diff, hcp 2 x]
      simp [ψ]
    have hψx : ψ x = 0 := by simp [ψ]
    have hFx : F 2 x = ((1 / x 1 : ℝ) : ℂ) := by
      dsimp only [F]
      rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) x).2.2.1,
        kgCovDeriv_zero, kgCovDeriv_two, hcp 0 x, hcp 2 x, hψx,
        show (if (0 : Fin 4) = 2 then (1 : ℂ) else 0) = 0 from by simp,
        show (if (2 : Fin 4) = 2 then (1 : ℂ) else 0) = 1 from by simp]
      push_cast; field_simp [hr_cne]; ring
    have hdiff_x : FL 2 x - F 2 x = 0 := by
      have h := hev_diff.self_of_nhds; dsimp only at h; rw [h, hψx, mul_zero]
    have hFLx : FL 2 x = ((1 / x 1 : ℝ) : ℂ) := by rw [sub_eq_zero.mp hdiff_x, hFx]
    rw [kgCovDerivLiteral_two, kgCovDeriv_two, hFLx, hFx, add_sub_add_comm, hcp2]
    push_cast; field_simp [hr_cne]; ring
  intro heq
  have hsub : covariantKGOperatorLiteral Ω Φ ξ M ψ x - covariantKGOperator Ω Φ ξ M ψ x = 0 :=
    sub_eq_zero.mpr heq
  rw [covariantKGOperatorLiteral_def, covariantKGOperator_def,
    Fin.sum_univ_four, Fin.sum_univ_four] at hsub
  have hsimp : (1 / (x 1 : ℂ)) * (2 * Complex.I * ((-Φ / x 1 - Φ : ℝ) : ℂ) / (x 1 : ℂ)) = 0 := by
    linear_combination hsub - (1 / (x 1 : ℂ)) * (hμ0 + hμ2) -
      (1 / (x 1 : ℂ)) * (hμ1 + hμ3)
  push_cast at hsimp
  have hfac : -(2 * Complex.I) * ((Φ : ℂ) * ((x 1 : ℂ) + 1)) / (x 1 : ℂ) ^ 3 = 0 := by
    rw [← hsimp]; field_simp [hr_cne]; ring
  rcases div_eq_zero_iff.mp hfac with hnum | hden
  · have hmul0 := (mul_eq_zero.mp hnum).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    rcases mul_eq_zero.mp hmul0 with hΦ0 | hx1
    · exact hΦ (Complex.ofReal_injective hΦ0)
    · have : x 1 + 1 = 0 := Complex.ofReal_injective (by simpa using hx1)
      linarith
  · exact pow_ne_zero 3 hr_cne hden

/-! ### 3. Separation Ansatz and Radial Klein-Gordon ODE -/

/-- Solution predicate for the radial Klein-Gordon ODE (Eq. `\ref{eqh}`):
`R'' + (1/r) R' + (-j²/r² - a/r + b r - (E Ω)² r² + k²) R = 0` on `S ⊆ ℝ`. -/
def radialKGOdeSolOn (M ξ Φ Ω E : ℝ) (m : ℤ) (R : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun r ↦ 1 / r)
    (fun r ↦ -(kgJ2 m Φ ξ / r ^ 2) - kgA ξ E Ω m Φ / r + kgB E ξ Ω * r -
      (E * Ω) ^ 2 * r ^ 2 + kgK2 M ξ Ω Φ m E) R S

/-- Definitional unfolding of `radialKGOdeSolOn`. -/
theorem radialKGOdeSolOn_def (M ξ Φ Ω E : ℝ) (m : ℤ) (R : ℝ → ℝ) (S : Set ℝ) :
    radialKGOdeSolOn M ξ Φ Ω E m R S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun r ↦ 1 / r)
        (fun r ↦ -(kgJ2 m Φ ξ / r ^ 2) - kgA ξ E Ω m Φ / r + kgB E ξ Ω * r -
          (E * Ω) ^ 2 * r ^ 2 + kgK2 M ξ Ω Φ m E) R S := by rfl

/-- Pointwise characterization of `radialKGOdeSolOn`. -/
@[simp, grind =]
theorem radialKGOdeSolOn_iff (M ξ Φ Ω E : ℝ) (m : ℤ) (R : ℝ → ℝ) (S : Set ℝ) :
    radialKGOdeSolOn M ξ Φ Ω E m R S ↔
      ∀ r ∈ S, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
        deriv (deriv R) r + (1 / r) * deriv R r +
          (-(kgJ2 m Φ ξ / r ^ 2) - kgA ξ E Ω m Φ / r + kgB E ξ Ω * r -
            (E * Ω) ^ 2 * r ^ 2 + kgK2 M ξ Ω Φ m E) * R r = 0 := by
  simp [radialKGOdeSolOn_def, ODE.isSecondOrderLinearODESolOn_iff]

/-- Separation-of-variables wavefunction ansatz (Eq. `\ref{ansatz}`):
`ψ(t, r, φ, z) = e^{-i E t + i m φ} R(r)`. -/
def kgAnsatzWavefunction (E : ℝ) (m : ℤ) (R : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) + Complex.I * (m : ℂ) * (x 2 : ℂ)) *
    (R (x 1) : ℂ)

/-- Definitional unfolding of `kgAnsatzWavefunction`. -/
theorem kgAnsatzWavefunction_def (E : ℝ) (m : ℤ) (R : ℝ → ℝ) :
    kgAnsatzWavefunction E m R =
      fun x ↦ Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) +
        Complex.I * (m : ℂ) * (x 2 : ℂ)) * (R (x 1) : ℂ) := by rfl

/-- Pointwise evaluation of `kgAnsatzWavefunction`. -/
@[simp, grind =]
theorem kgAnsatzWavefunction_apply (E : ℝ) (m : ℤ) (R : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgAnsatzWavefunction E m R x =
      Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) + Complex.I * (m : ℂ) * (x 2 : ℂ)) *
        (R (x 1) : ℂ) := by rfl

private lemma hasDerivAt_exp_coord (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
      (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa [Complex.real_smul] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  exact h1.cexp.congr_deriv (mul_comm _ _)

private lemma differentiableAt_kgPhase (E : ℝ) (m : ℤ) (x : EuclideanSpace ℝ (Fin 4)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
      Complex.exp (-Complex.I * (E : ℂ) * (y 0 : ℂ) + Complex.I * (m : ℂ) * (y 2 : ℂ))) x := by
  have hsplit : (fun y : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp (-Complex.I * (E : ℂ) * (y 0 : ℂ) + Complex.I * (m : ℂ) * (y 2 : ℂ))) =
      fun y ↦ Complex.exp ((-Complex.I * (E : ℂ)) * (y 0 : ℂ)) *
        Complex.exp ((Complex.I * (m : ℂ)) * (y 2 : ℂ)) :=
    funext fun y ↦ by rw [← Complex.exp_add]
  have h0 := (hasDerivAt_comp_coord
    (hasDerivAt_exp_coord (-Complex.I * (E : ℂ)) (x 0))).differentiableAt
  have h2 := (hasDerivAt_comp_coord
    (hasDerivAt_exp_coord (Complex.I * (m : ℂ)) (x 2))).differentiableAt
  rw [hsplit]
  exact h0.mul h2

private lemma coordPartial_kgPhase (i : Fin 4) (E : ℝ) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial i (fun y : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp (-Complex.I * (E : ℂ) * (y 0 : ℂ) + Complex.I * (m : ℂ) * (y 2 : ℂ))) x =
      (![(-Complex.I * (E : ℂ)), 0, Complex.I * (m : ℂ), 0] i) *
        Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) + Complex.I * (m : ℂ) * (x 2 : ℂ)) := by
  have hsplit : (fun y : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp (-Complex.I * (E : ℂ) * (y 0 : ℂ) + Complex.I * (m : ℂ) * (y 2 : ℂ))) =
      fun y ↦ Complex.exp ((-Complex.I * (E : ℂ)) * (y 0 : ℂ)) *
        Complex.exp ((Complex.I * (m : ℂ)) * (y 2 : ℂ)) :=
    funext fun y ↦ by rw [← Complex.exp_add]
  have h0d := (hasDerivAt_comp_coord
    (hasDerivAt_exp_coord (-Complex.I * (E : ℂ)) (x 0))).differentiableAt
  have h2d := (hasDerivAt_comp_coord
    (hasDerivAt_exp_coord (Complex.I * (m : ℂ)) (x 2))).differentiableAt
  have h0cp := coordPartial_comp_coord (i := i) (j := 0)
    (hasDerivAt_exp_coord (-Complex.I * (E : ℂ)) (x 0))
  have h2cp := coordPartial_comp_coord (i := i) (j := 2)
    (hasDerivAt_exp_coord (Complex.I * (m : ℂ)) (x 2))
  rw [hsplit, coordPartial_mul h0d h2d]
  have hexp : Complex.exp ((-Complex.I * (E : ℂ)) * (x 0 : ℂ)) *
      Complex.exp ((Complex.I * (m : ℂ)) * (x 2 : ℂ)) =
      Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) + Complex.I * (m : ℂ) * (x 2 : ℂ)) := by
    rw [← Complex.exp_add]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [h0cp, h2cp, ← hexp]; simp [mul_assoc]
  · rw [h0cp, h2cp]; simp
  · rw [h0cp, h2cp, ← hexp]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val, zero_mul, zero_add]
    ring
  · rw [h0cp, h2cp]; simp

private lemma coordPartial_kgAnsatzWavefunction (i : Fin 4) (E : ℝ) (m : ℤ)
    {R : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 4)} (hR : DifferentiableAt ℝ R (y 1)) :
    coordPartial i (kgAnsatzWavefunction E m R) y =
      ![(-Complex.I * (E : ℂ)) * kgAnsatzWavefunction E m R y,
        Complex.exp (-Complex.I * (E : ℂ) * (y 0 : ℂ) + Complex.I * (m : ℂ) * (y 2 : ℂ)) *
          ((deriv R (y 1) : ℝ) : ℂ),
        (Complex.I * (m : ℂ)) * kgAnsatzWavefunction E m R y,
        0] i := by
  have hfun : kgAnsatzWavefunction E m R =
      fun z ↦ Complex.exp (-Complex.I * (E : ℂ) * (z 0 : ℂ) + Complex.I * (m : ℂ) * (z 2 : ℂ)) *
        (R (z 1) : ℂ) := rfl
  rw [hfun, coordPartial_mul (differentiableAt_kgPhase E m y)
      (differentiableAt_coord_ofReal_comp hR),
    coordPartial_kgPhase i E m y, coordPartial_coord_ofReal_comp hR]
  fin_cases i <;> simp [mul_assoc]

private lemma kgCovDeriv_radial_I_mul_ansatz {ξ Φ E : ℝ} {m : ℤ} {i : Fin 4} (hi : i ≠ 1)
    {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} {F : EuclideanSpace ℝ (Fin 4) → ℂ} {c : ℝ → ℝ}
    (hc : DifferentiableAt ℝ c (x 1)) (hR : DifferentiableAt ℝ R (x 1))
    (hev : F =ᶠ[𝓝 x] fun y ↦ Complex.I * (c (y 1) : ℂ) * kgAnsatzWavefunction E m R y) :
    kgCovDeriv ξ Φ i F x =
      Complex.I * (c (x 1) : ℂ) *
        kgCovDeriv ξ Φ i (kgAnsatzWavefunction E m R) x := by
  have hc0 : coordPartial i (fun y : EuclideanSpace ℝ (Fin 4) ↦ Complex.I * (c (y 1) : ℂ)) x =
      0 := by
    rw [coordPartial_const_mul _ (differentiableAt_coord_ofReal_comp hc),
      coordPartial_coord_ofReal_comp hc, ite_eq_right_iff.mpr fun h ↦ (hi h).elim, mul_zero]
  have hψd : DifferentiableAt ℝ (kgAnsatzWavefunction E m R) x :=
    (differentiableAt_kgPhase E m x).fun_mul (differentiableAt_coord_ofReal_comp hR)
  rw [kgCovDeriv_eq_coordPartial_add, coordPartial_def, hev.fderiv_eq, ← coordPartial_def,
    coordPartial_mul ((differentiableAt_coord_ofReal_comp hc).const_mul Complex.I) hψd,
    hc0, zero_mul, zero_add, hev.self_of_nhds, kgCovDeriv_eq_coordPartial_add]
  ring

/-- Evaluation of the covariant Klein-Gordon operator on `kgAnsatzWavefunction E m R` at any
point `x ∈ somRaychaudhuriDomain` where `R` is twice differentiable near `x 1`. -/
theorem covariantKGOperator_kgAnsatzWavefunction_eq (Ω Φ ξ M E : ℝ) (m : ℤ)
    {R : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ somRaychaudhuriDomain)
    (hR1 : ∀ᶠ r in 𝓝 (x 1), DifferentiableAt ℝ R r)
    (hR2 : DifferentiableAt ℝ (deriv R) (x 1)) :
    covariantKGOperator Ω Φ ξ M (kgAnsatzWavefunction E m R) x =
      Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) + Complex.I * (m : ℂ) * (x 2 : ℂ)) *
        ((deriv (deriv R) (x 1) + (1 / x 1) * deriv R (x 1) +
          (-(kgJ2 m Φ ξ / x 1 ^ 2) - kgA ξ E Ω m Φ / x 1 + kgB E ξ Ω * x 1 -
            (E * Ω) ^ 2 * x 1 ^ 2 + kgK2 M ξ Ω Φ m E) * R (x 1) : ℝ) : ℂ) := by
  have hr_pos : 0 < x 1 := mem_somRaychaudhuriDomain.mp hx
  have hr_ne : x 1 ≠ 0 := hr_pos.ne'
  have hr_cne : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  let ψ := kgAnsatzWavefunction E m R
  let g₁ : EuclideanSpace ℝ (Fin 4) → ℂ := fun y ↦
    Complex.exp (-Complex.I * (E : ℂ) * (y 0 : ℂ) + Complex.I * (m : ℂ) * (y 2 : ℂ))
  have hnhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ R (y 1) ∧ 0 < y 1 := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
    exact (hcont.continuousAt.eventually hR1).and
      (hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hr_pos))
  have hD0_ev : ∀ᶠ y in 𝓝 x,
      kgCovDeriv ξ Φ 0 ψ y = Complex.I * ((-E + ξ / y 1 : ℝ) : ℂ) * ψ y := by
    filter_upwards [hnhds] with y hy
    rw [kgCovDeriv_zero, coordPartial_kgAnsatzWavefunction 0 E m hy.1]
    simp only [Fin.isValue, Matrix.cons_val_zero]; push_cast; ring
  have hD2_ev : ∀ᶠ y in 𝓝 x, kgCovDeriv ξ Φ 2 ψ y = Complex.I * (((m : ℝ) + Φ : ℝ) : ℂ) * ψ y := by
    filter_upwards [hnhds] with y hy
    rw [kgCovDeriv_two, coordPartial_kgAnsatzWavefunction 2 E m hy.1]
    simp only [Fin.isValue, Matrix.cons_val]; push_cast; ring
  have hD1_ev : ∀ᶠ y in 𝓝 x, kgCovDeriv ξ Φ 1 ψ y = g₁ y * ((deriv R (y 1) : ℝ) : ℂ) := by
    filter_upwards [hnhds] with y hy
    rw [kgCovDeriv_one, coordPartial_kgAnsatzWavefunction 1 E m hy.1]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, g₁]
  have hD3_ev : ∀ᶠ y in 𝓝 x, kgCovDeriv ξ Φ 3 ψ y = 0 := by
    filter_upwards [hnhds] with y hy
    rw [kgCovDeriv_three, coordPartial_kgAnsatzWavefunction 3 E m hy.1]
    simp only [Fin.isValue, Matrix.cons_val]
  let c₀ : ℝ → ℝ := fun r ↦ r * ((Ω ^ 2 * r ^ 2 - 1) * (-E + ξ / r) - Ω * ((m : ℝ) + Φ))
  have hc0_d : DifferentiableAt ℝ c₀ (x 1) :=
    differentiableAt_id.fun_mul
      (((((differentiableAt_id.pow 2).const_mul _).sub_const 1).fun_mul
        ((differentiableAt_const (-E)).fun_add
          ((differentiableAt_const ξ).div differentiableAt_id hr_ne))).sub_const _)
  have hμ0 : kgCovDeriv ξ Φ 0 (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 0 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x =
      Complex.I * (c₀ (x 1) : ℂ) * kgCovDeriv ξ Φ 0 ψ x :=
    kgCovDeriv_radial_I_mul_ansatz (i := 0) (by decide) hc0_d hR1.self_of_nhds (by
      filter_upwards [hD0_ev, hD2_ev] with y hy0 hy2
      rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).1, hy0, hy2]
      dsimp only [c₀]; push_cast; ring)
  rw [hD0_ev.self_of_nhds] at hμ0
  let c₂ : ℝ → ℝ := fun r ↦ r * (-Ω * (-E + ξ / r) + (1 / r ^ 2) * ((m : ℝ) + Φ))
  have hc2_inv : DifferentiableAt ℝ (fun r : ℝ ↦ 1 / r ^ 2) (x 1) :=
    (differentiableAt_const (1 : ℝ)).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hr_ne)
  have hc2_d : DifferentiableAt ℝ c₂ (x 1) :=
    differentiableAt_id.fun_mul
      ((((differentiableAt_const (-E)).fun_add
        ((differentiableAt_const ξ).div differentiableAt_id hr_ne)).const_mul (-Ω)).fun_add
        (hc2_inv.mul_const _))
  have hμ2 : kgCovDeriv ξ Φ 2 (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 2 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x =
      Complex.I * (c₂ (x 1) : ℂ) * kgCovDeriv ξ Φ 2 ψ x :=
    kgCovDeriv_radial_I_mul_ansatz (i := 2) (by decide) hc2_d hR1.self_of_nhds (by
      filter_upwards [hD0_ev, hD2_ev] with y hy0 hy2
      rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.2.1, hy0, hy2]
      dsimp only [c₂]; push_cast; ring)
  rw [hD2_ev.self_of_nhds] at hμ2
  have hμ1 : kgCovDeriv ξ Φ 1 (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 1 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x =
      g₁ x * ((deriv R (x 1) + x 1 * deriv (deriv R) (x 1) : ℝ) : ℂ) := by
    let rd : ℝ → ℝ := fun r ↦ r * deriv R r
    have hrd_d : DifferentiableAt ℝ rd (x 1) := differentiableAt_id.fun_mul hR2
    have hrd_deriv : deriv rd (x 1) = deriv R (x 1) + x 1 * deriv (deriv R) (x 1) := by
      simpa [rd] using ((hasDerivAt_id (x 1)).fun_mul hR2.hasDerivAt).deriv
    have hev : (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 1 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) =ᶠ[𝓝 x]
        fun y ↦ g₁ y * (rd (y 1) : ℂ) := by
      filter_upwards [hD1_ev] with y hy1
      rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.1, hy1]
      dsimp only [rd]; push_cast; ring
    rw [kgCovDeriv_one, coordPartial_def, hev.fderiv_eq, ← coordPartial_def,
      coordPartial_mul (differentiableAt_kgPhase E m x) (differentiableAt_coord_ofReal_comp hrd_d),
      coordPartial_kgPhase 1 E m x, coordPartial_coord_ofReal_comp hrd_d, hrd_deriv]
    simp [g₁]
  have hμ3 : kgCovDeriv ξ Φ 3 (fun y ↦ (y 1 : ℂ) *
      ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 3 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) x = 0 := by
    have hev : (fun y ↦ (y 1 : ℂ) *
        ∑ ν : Fin 4, (somRaychaudhuriInvMetricMatrix Ω y 3 ν : ℂ) * kgCovDeriv ξ Φ ν ψ y) =ᶠ[𝓝 x]
        0 := by
      filter_upwards [hD3_ev] with y hy3
      rw [(invMetric_row_sum Ω (kgCovDeriv ξ Φ · ψ) y).2.2.2, hy3, mul_zero]; rfl
    rw [kgCovDeriv_three, coordPartial_def, hev.fderiv_eq, fderiv_zero]; simp
  rw [covariantKGOperator_def, Fin.sum_univ_four, hμ0, hμ1, hμ2, hμ3]
  dsimp only [ψ, g₁, c₀, c₂]
  rw [kgAnsatzWavefunction_apply, kgJ2_def, kgA_def, kgB_def, kgK2_def]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hr_cne]
  linear_combination
    ((E ^ 2 : ℂ) * (x 1 : ℂ) ^ 4 * Ω ^ 2 - (E ^ 2 : ℂ) * (x 1 : ℂ) ^ 2 -
      2 * E * ξ * (x 1 : ℂ) ^ 3 * Ω ^ 2 + 2 * E * ξ * (x 1 : ℂ) +
      2 * E * ((m : ℂ) + Φ) * (x 1 : ℂ) ^ 2 * Ω + ξ ^ 2 * (x 1 : ℂ) ^ 2 * Ω ^ 2 - ξ ^ 2 -
      2 * ξ * ((m : ℂ) + Φ) * (x 1 : ℂ) * Ω + ((m : ℂ) + Φ) ^ 2) *
      Complex.exp _ * R (x 1) * hi2

/-- On `somRaychaudhuriDomain`, the separation ansatz `kgAnsatzWavefunction E m R` satisfies the
covariant Klein-Gordon equation everywhere iff `R` solves `radialKGOdeSolOn` on `(0, ∞)`. -/
theorem covariantKGOperator_kgAnsatzWavefunction_eq_zero_iff (Ω Φ ξ M E : ℝ) (m : ℤ)
    {R : ℝ → ℝ} (hR : ∀ r ∈ Set.Ioi 0, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r) :
    (∀ x ∈ somRaychaudhuriDomain,
        covariantKGOperator Ω Φ ξ M (kgAnsatzWavefunction E m R) x = 0) ↔
      radialKGOdeSolOn M ξ Φ Ω E m R (Set.Ioi 0) := by
  have hev_R : ∀ r ∈ Set.Ioi 0, ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ R t := fun r hr ↦
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hr) fun t ht ↦ (hR t ht).1
  constructor
  · intro h
    rw [radialKGOdeSolOn_iff]
    intro r hr
    refine ⟨(hR r hr).1, (hR r hr).2, ?_⟩
    let x := mkCylPt 0 r 0 0
    have hx_mem : x ∈ somRaychaudhuriDomain := by
      rw [mem_somRaychaudhuriDomain]; simpa [x] using hr
    have heq := covariantKGOperator_kgAnsatzWavefunction_eq Ω Φ ξ M E m hx_mem
      (by simpa [x] using hev_R r hr) (by simpa [x] using (hR r hr).2)
    have h0 := h x hx_mem
    rw [heq] at h0
    have hreal : ((deriv (deriv R) (x 1) + (1 / x 1) * deriv R (x 1) +
        (-(kgJ2 m Φ ξ / x 1 ^ 2) - kgA ξ E Ω m Φ / x 1 + kgB E ξ Ω * x 1 -
          (E * Ω) ^ 2 * x 1 ^ 2 + kgK2 M ξ Ω Φ m E) * R (x 1) : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
    simpa [x] using Complex.ofReal_injective hreal
  · intro hsol x hx
    rw [radialKGOdeSolOn_iff] at hsol
    have hr_pos : 0 < x 1 := mem_somRaychaudhuriDomain.mp hx
    rw [covariantKGOperator_kgAnsatzWavefunction_eq Ω Φ ξ M E m hx
      (hev_R (x 1) hr_pos) (hR (x 1) hr_pos).2, (hsol (x 1) hr_pos).2.2]
    simp

/-- Smooth `C^2` specialization of `covariantKGOperator_kgAnsatzWavefunction_eq_zero_iff`. -/
theorem covariantKGOperator_kgAnsatzWavefunction_eq_zero_iff_of_contDiffOn
    (Ω Φ ξ M E : ℝ) (m : ℤ) {R : ℝ → ℝ} (hR : ContDiffOn ℝ 2 R (Set.Ioi 0)) :
    (∀ x ∈ somRaychaudhuriDomain,
        covariantKGOperator Ω Φ ξ M (kgAnsatzWavefunction E m R) x = 0) ↔
      radialKGOdeSolOn M ξ Φ Ω E m R (Set.Ioi 0) := by
  have hd1 : ContDiffOn ℝ 1 (deriv R) (Set.Ioi 0) :=
    hR.deriv_of_isOpen isOpen_Ioi (by norm_num)
  refine covariantKGOperator_kgAnsatzWavefunction_eq_zero_iff Ω Φ ξ M E m fun r hr ↦ ?_
  exact ⟨(hR.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt two_ne_zero,
    (hd1.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt one_ne_zero⟩

/-! ### 4. Schrödinger Reduction -/

/-- Solution predicate for the Schrödinger-type radial ODE (Eq. `\ref{Schr}`):
`f''(x) + (-(j² - 1/4)/x² - a'/x + b' x - x² + k²/ω) f(x) = 0` on `S ⊆ ℝ`. -/
def schrodingerKGOdeSolOn (j2 a' b' ω k2 : ℝ) (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
    (fun x ↦ -(j2 - 1 / 4) / x ^ 2 - a' / x + b' * x - x ^ 2 + k2 / ω) f S

/-- Definitional unfolding of `schrodingerKGOdeSolOn`. -/
theorem schrodingerKGOdeSolOn_def (j2 a' b' ω k2 : ℝ) (f : ℝ → ℝ) (S : Set ℝ) :
    schrodingerKGOdeSolOn j2 a' b' ω k2 f S =
      ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
        (fun x ↦ -(j2 - 1 / 4) / x ^ 2 - a' / x + b' * x - x ^ 2 + k2 / ω) f S := by rfl

/-- Pointwise characterization of `schrodingerKGOdeSolOn`. -/
@[simp, grind =]
theorem schrodingerKGOdeSolOn_iff (j2 a' b' ω k2 : ℝ) (f : ℝ → ℝ) (S : Set ℝ) :
    schrodingerKGOdeSolOn j2 a' b' ω k2 f S ↔
      ∀ x ∈ S, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
        deriv (deriv f) x +
          (-(j2 - 1 / 4) / x ^ 2 - a' / x + b' * x - x ^ 2 + k2 / ω) * f x = 0 := by
  simp [schrodingerKGOdeSolOn_def, ODE.isSecondOrderLinearODESolOn_iff]

private lemma radial_schrodinger_deriv_identity {ω : ℝ} (hω : 0 < ω) (j2 a b k2 : ℝ)
    (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hf1 : ∀ᶠ y in 𝓝 (Real.sqrt ω * r), DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (deriv f) (Real.sqrt ω * r)) :
    let s := Real.sqrt ω
    let R : ℝ → ℝ := fun t ↦ f (s * t) / Real.sqrt t
    DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
      deriv (deriv R) r + (1 / r) * deriv R r +
        (-(j2 / r ^ 2) - a / r + b * r - ω ^ 2 * r ^ 2 + k2) * R r =
        (ω / Real.sqrt r) * (deriv (deriv f) (s * r) +
          (-(j2 - 1 / 4) / (s * r) ^ 2 - (a / s) / (s * r) + (b / Real.sqrt (ω ^ 3)) * (s * r) -
            (s * r) ^ 2 + k2 / ω) * f (s * r)) := by
  intro s R
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hω
  have hs_sq : s ^ 2 = ω := Real.sq_sqrt hω.le
  have hs_cube : Real.sqrt (ω ^ 3) = ω * s := by
    rw [show ω ^ 3 = ω ^ 2 * ω by ring, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
  have hlin : Continuous (fun t : ℝ ↦ s * t) := continuous_const.mul continuous_id
  have hnhds : ∀ᶠ t in 𝓝 r, 0 < t ∧ DifferentiableAt ℝ f (s * t) :=
    Filter.Eventually.and (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hr))
      (hlin.continuousAt.eventually hf1)
  have hg_deriv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (-(1 / (2 * t * Real.sqrt t))) t := fun {t} ht ↦
    ((Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_ne_zero'.mpr ht)).congr_deriv (by
      field_simp [ht.ne', Real.sqrt_ne_zero'.mpr ht]; rw [Real.sq_sqrt ht.le])
  have hdR_at : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ f (s * t) →
      HasDerivAt R (-(1 / (2 * t * Real.sqrt t)) * f (s * t) +
        (Real.sqrt t)⁻¹ * (s * deriv f (s * t))) t := by
    intro t ht hft
    have hscale : HasDerivAt (fun u ↦ s * u) s t :=
      ((hasDerivAt_id t).const_mul s).congr_deriv (mul_one s)
    have hfc : HasDerivAt (fun u ↦ f (s * u)) (s * deriv f (s * t)) t :=
      (hft.hasDerivAt.comp t hscale).congr_deriv (mul_comm _ _)
    rw [show R = fun u ↦ (Real.sqrt u)⁻¹ * f (s * u) from funext fun u ↦ div_eq_inv_mul _ _]
    exact (hg_deriv ht).fun_mul hfc
  have hR1 : DifferentiableAt ℝ R r := (hdR_at hr hf1.self_of_nhds).differentiableAt
  have hev_dR : deriv R =ᶠ[𝓝 r] fun t ↦
      -(1 / (2 * t * Real.sqrt t)) * f (s * t) + (Real.sqrt t)⁻¹ * (s * deriv f (s * t)) :=
    hnhds.mono fun t ⟨ht, hft⟩ ↦ (hdR_at ht hft).deriv
  have hd1_inv : HasDerivAt (fun t ↦ -(1 / (2 * t * Real.sqrt t)))
      (3 / (4 * r ^ 2 * Real.sqrt r)) r := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r :=
      ((hasDerivAt_id r).const_mul 2).congr_deriv (mul_one 2)
    have hden := h2.fun_mul (Real.hasDerivAt_sqrt hr.ne')
    have hden_ne : 2 * r * Real.sqrt r ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') (Real.sqrt_ne_zero'.mpr hr)
    refine ((hden.inv hden_ne).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv ?_
    have hsq_r : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    field_simp [hr.ne', Real.sqrt_ne_zero'.mpr hr]; rw [hsq_r]; ring
  have hscale_r : HasDerivAt (fun u ↦ s * u) s r :=
    ((hasDerivAt_id r).const_mul s).congr_deriv (mul_one s)
  have hfc_r : HasDerivAt (fun u ↦ f (s * u)) (s * deriv f (s * r)) r :=
    (hf1.self_of_nhds.hasDerivAt.comp r hscale_r).congr_deriv (mul_comm _ _)
  have hdfc_r : HasDerivAt (fun u ↦ s * deriv f (s * u)) (ω * deriv (deriv f) (s * r)) r :=
    ((hf2.hasDerivAt.comp r hscale_r).const_mul s).congr_deriv
      (by linear_combination deriv (deriv f) (s * r) * hs_sq)
  have hdR2 : HasDerivAt (deriv R) _ r :=
    ((hd1_inv.fun_mul hfc_r).fun_add ((hg_deriv hr).fun_mul hdfc_r)).congr_of_eventuallyEq hev_dR
  refine ⟨hR1, hdR2.differentiableAt, ?_⟩
  rw [hdR2.deriv, (hdR_at hr hf1.self_of_nhds).deriv]
  dsimp only [R]
  rw [hs_cube, mul_pow, hs_sq,
    show (a / s) / (s * r) = a / (ω * r) by rw [div_div, ← mul_assoc, ← sq, hs_sq]]
  field_simp [hr.ne', Real.sqrt_ne_zero'.mpr hr, hω.ne']
  ring

/-- Equivalence between `radialKGOdeSolOn` for `R(r) = f(√ω r) / √r` and `schrodingerKGOdeSolOn`
for `f(x)` on `(0, ∞)` when `ω > 0` and `ω² = (E Ω)²`. -/
theorem radialKGOdeSolOn_iff_schrodingerKGOdeSolOn (M ξ Φ Ω E : ℝ) (m : ℤ)
    {ω : ℝ} (hω : 0 < ω) (hω_sq : ω ^ 2 = (E * Ω) ^ 2) (f : ℝ → ℝ) :
    radialKGOdeSolOn M ξ Φ Ω E m (fun r ↦ f (Real.sqrt ω * r) / Real.sqrt r) (Set.Ioi 0) ↔
      schrodingerKGOdeSolOn (kgJ2 m Φ ξ) (kgA ξ E Ω m Φ / Real.sqrt ω)
        (kgB E ξ Ω / Real.sqrt (ω ^ 3)) ω (kgK2 M ξ Ω Φ m E) f (Set.Ioi 0) := by
  let s := Real.sqrt ω
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hω
  let R : ℝ → ℝ := fun r ↦ f (s * r) / Real.sqrt r
  rw [radialKGOdeSolOn_iff, schrodingerKGOdeSolOn_iff]
  constructor
  · intro hR x hx
    have hx_pos : 0 < x := hx
    let r : ℝ := x / s
    have hr_pos : 0 < r := div_pos hx_pos hs_pos
    have hsr : s * r = x := mul_div_cancel₀ x hs_pos.ne'
    have hdiv_cont : Continuous (fun t : ℝ ↦ t / s) := continuous_id.div_const s
    have hR_nhds : ∀ᶠ u in 𝓝 r, DifferentiableAt ℝ R u :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hr_pos)) fun u hu ↦ (hR u hu).1
    have hR2 : DifferentiableAt ℝ (deriv R) r := (hR r hr_pos).2.1
    have hd_back : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ R (t / s) →
        HasDerivAt (fun u ↦ Real.sqrt (u / s) * R (u / s))
          ((1 / (2 * Real.sqrt (t / s)) * s⁻¹) * R (t / s) +
            Real.sqrt (t / s) * (s⁻¹ * deriv R (t / s))) t := by
      intro t ht hRt
      have hsc : HasDerivAt (fun u ↦ u / s) s⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const s
      have hsq : HasDerivAt (fun u ↦ Real.sqrt (u / s))
          ((1 / (2 * Real.sqrt (t / s))) * s⁻¹) t :=
        (Real.hasDerivAt_sqrt (div_pos ht hs_pos).ne').comp t hsc
      have hRc : HasDerivAt (fun u ↦ R (u / s)) (deriv R (t / s) * s⁻¹) t :=
        show HasDerivAt (R ∘ fun u ↦ u / s) (deriv R (t / s) * s⁻¹) t from hRt.hasDerivAt.comp t hsc
      exact (hsq.fun_mul hRc).congr_deriv (by ring)
    have hrecover : ∀ {t : ℝ}, 0 < t → f =ᶠ[𝓝 t] fun u ↦ Real.sqrt (u / s) * R (u / s) := by
      intro t ht
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)] with u hu
      dsimp only [R]
      rw [mul_div_cancel₀ u hs_pos.ne',
        mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (div_pos hu hs_pos))]
    have hf1_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx_pos),
        hdiv_cont.continuousAt.eventually hR_nhds] with t ht hRt
      exact (hd_back ht hRt).differentiableAt.congr_of_eventuallyEq (hrecover ht)
    have hev_df : deriv f =ᶠ[𝓝 x] fun t ↦
        (1 / (2 * Real.sqrt (t / s)) * s⁻¹) * R (t / s) +
          Real.sqrt (t / s) * (s⁻¹ * deriv R (t / s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx_pos),
        hdiv_cont.continuousAt.eventually hR_nhds] with t ht hRt
      rw [(hrecover ht).deriv_eq]; exact (hd_back ht hRt).deriv
    have hf2 : DifferentiableAt ℝ (deriv f) x := by
      have hsc : DifferentiableAt ℝ (fun u ↦ u / s) x := differentiableAt_id.div_const s
      have hsq : DifferentiableAt ℝ (fun t ↦ Real.sqrt (t / s)) x :=
        ((Real.hasDerivAt_sqrt hr_pos.ne').comp x
          (by simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const s)).differentiableAt
      have h1 : DifferentiableAt ℝ (fun t ↦ 1 / (2 * Real.sqrt (t / s)) * s⁻¹) x :=
        ((differentiableAt_const 1).div (hsq.const_mul 2)
          (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr hr_pos))).mul_const s⁻¹
      have h2 : DifferentiableAt ℝ (fun t ↦ R (t / s)) x :=
        show DifferentiableAt ℝ (R ∘ fun t ↦ t / s) x from (hR r hr_pos).1.comp x hsc
      have h4 : DifferentiableAt ℝ (fun t ↦ s⁻¹ * deriv R (t / s)) x :=
        (show DifferentiableAt ℝ (deriv R ∘ fun t ↦ t / s) x from hR2.comp x hsc).const_mul s⁻¹
      exact ((h1.fun_mul h2).fun_add (hsq.fun_mul h4)).congr_of_eventuallyEq hev_df
    have hfw := radial_schrodinger_deriv_identity hω (kgJ2 m Φ ξ) (kgA ξ E Ω m Φ) (kgB E ξ Ω)
      (kgK2 M ξ Ω Φ m E) f hr_pos (by rw [hsr]; exact hf1_ev) (by rw [hsr]; exact hf2)
    rw [hω_sq] at hfw
    have hzero : (ω / Real.sqrt r) * (deriv (deriv f) (s * r) +
        (-(kgJ2 m Φ ξ - 1 / 4) / (s * r) ^ 2 - (kgA ξ E Ω m Φ / s) / (s * r) +
          (kgB E ξ Ω / Real.sqrt (ω ^ 3)) * (s * r) - (s * r) ^ 2 +
          kgK2 M ξ Ω Φ m E / ω) * f (s * r)) = 0 := by
      rw [← hfw.2.2]; exact (hR r hr_pos).2.2
    rw [hsr] at hzero
    exact ⟨hf1_ev.self_of_nhds, hf2, (mul_eq_zero.mp hzero).resolve_left
      (div_ne_zero hω.ne' (Real.sqrt_ne_zero'.mpr hr_pos))⟩
  · intro hf r hr
    have hr_pos : 0 < r := hr
    have hf1_ev : ∀ᶠ y in 𝓝 (s * r), DifferentiableAt ℝ f y :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (mul_pos hs_pos hr_pos)))
        fun y hy ↦ (hf y hy).1
    have hfw := radial_schrodinger_deriv_identity hω (kgJ2 m Φ ξ) (kgA ξ E Ω m Φ) (kgB E ξ Ω)
      (kgK2 M ξ Ω Φ m E) f hr_pos hf1_ev (hf (s * r) (mul_pos hs_pos hr_pos)).2.1
    refine ⟨hfw.1, hfw.2.1, ?_⟩
    have hfode := (hf (s * r) (mul_pos hs_pos hr_pos)).2.2
    have hfw2 := hfw.2.2; dsimp only at hfw2
    rw [← hω_sq, hfw2, hfode, mul_zero]

/-! ### 5. Disproof of Eq. `(\ref{solution})`, Case-1 Repair, and Frobenius Bridge -/

private lemma exp_gauge_schrodinger_identity (j a' b' ω k2 c : ℝ) (y : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) (hy1 : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ y t)
    (hy2 : DifferentiableAt ℝ (deriv y) x) :
    let f : ℝ → ℝ := fun t ↦ t ^ (j + 1 / 2) * Real.exp (-((1 / 2) * t * (t - c))) * y t
    DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x + (-(j ^ 2 - 1 / 4) / x ^ 2 - a' / x + b' * x - x ^ 2 + k2 / ω) * f x =
        (x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x - c))) / x) *
          (x * deriv (deriv y) x + (1 + 2 * j + c * x - 2 * x ^ 2) * deriv y x +
            ((k2 / ω + c ^ 2 / 4 - 2 * j - 2) * x - (a' - (1 + 2 * j) * c / 2) +
              (b' - c) * x ^ 2) * y x) := by
  intro f
  let p : ℝ := j + 1 / 2
  let E : ℝ → ℝ := fun t ↦ Real.exp (-((1 / 2) * t * (t - c)))
  let u : ℝ → ℝ := fun t ↦ t ^ p * E t
  let q : ℝ → ℝ := fun t ↦ p / t + c / 2 - t
  have hE : ∀ {t : ℝ}, HasDerivAt E ((c / 2 - t) * E t) t := fun {t} ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ -((1 / 2) * s * (s - c))) (c / 2 - t) t :=
      (((hasDerivAt_id t).const_mul (1 / 2)).fun_mul
        ((hasDerivAt_id t).sub_const c)).neg.congr_deriv (by simp; ring)
    simpa [E, mul_comm] using hpoly.exp
  have hu : ∀ {t : ℝ}, 0 < t → HasDerivAt u (q t * u t) t := fun {t} ht ↦ by
    refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).fun_mul
      (hE (t := t))).congr_deriv ?_
    have hsub : t * t ^ (p - 1) = t ^ p := by
      calc t * t ^ (p - 1) = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
        _ = t ^ (1 + (p - 1)) := by rw [← Real.rpow_add ht]
        _ = t ^ p := by ring_nf
    dsimp only [u, q]
    calc p * t ^ (p - 1) * E t + t ^ p * ((c / 2 - t) * E t)
        = (p / t * (t * t ^ (p - 1)) + (c / 2 - t) * t ^ p) * E t := by field_simp [ht.ne']
      _ = (p / t + c / 2 - t) * (t ^ p * E t) := by rw [hsub]; ring
  have hq : HasDerivAt q (-p / x ^ 2 - 1) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ p / t) (-p / x ^ 2) x := by
      simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_id x).inv hx.ne').const_mul p
    exact ((h1.add_const (c / 2)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hf_at : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ y t →
      HasDerivAt f (u t * (q t * y t + deriv y t)) t := fun {t} ht hyt ↦
    ((hu ht).fun_mul hyt.hasDerivAt).congr_deriv (by dsimp only [u]; ring)
  have hf1 : DifferentiableAt ℝ f x := (hf_at hx hy1.self_of_nhds).differentiableAt
  have hev_df : deriv f =ᶠ[𝓝 x] fun t ↦ u t * (q t * y t + deriv y t) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx), hy1] with t ht hyt
    exact (hf_at ht hyt).deriv
  have hinner : HasDerivAt (fun t ↦ q t * y t + deriv y t)
      ((-p / x ^ 2 - 1) * y x + q x * deriv y x + deriv (deriv y) x) x :=
    (hq.fun_mul hy1.self_of_nhds.hasDerivAt).fun_add hy2.hasDerivAt
  have hf2 : HasDerivAt (deriv f) _ x :=
    ((hu hx).fun_mul hinner).congr_of_eventuallyEq hev_df
  refine ⟨hf1, hf2.differentiableAt, ?_⟩
  rw [hf2.deriv]; dsimp only [f, u, q, p, E]; field_simp [hx.ne']; ring

/-- Exact Schrödinger ODE residual for the literal paper ansatz
`f(x) = x^(j + 1/2) e^{-(1/2) x (x + b')} y(x)` (Eq. `\ref{solution}`), exposing the spurious
`-2 b' x y'(x) + (2 b' x² - (1 + 2j) b') y(x)` discrepancy relative to Ronveaux's BHE. -/
theorem literal_ansatz_schrodingerKGOde_residual (j a' b' ω k2 : ℝ) (y : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) (hy1 : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ y t)
    (hy2 : DifferentiableAt ℝ (deriv y) x) :
    let f : ℝ → ℝ := fun t ↦ t ^ (j + 1 / 2) * Real.exp (-((1 / 2) * t * (t + b'))) * y t
    deriv (deriv f) x + (-(j ^ 2 - 1 / 4) / x ^ 2 - a' / x + b' * x - x ^ 2 + k2 / ω) * f x =
      (x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x + b'))) / x) *
        ((x * deriv (deriv y) x + (1 + 2 * j - (-b') * x - 2 * x ^ 2) * deriv y x +
          ((k2 / ω + b' ^ 2 / 4 - 2 * j - 2) * x -
            (2 * a' + (1 + 2 * j) * (-b')) / 2) * y x) +
          (-2 * b' * x * deriv y x + (2 * b' * x ^ 2 - (1 + 2 * j) * b') * y x)) := by
  have hid := (exp_gauge_schrodinger_identity j a' b' ω k2 (-b') y hx hy1 hy2).2.2
  dsimp only at hid ⊢
  simp only [sub_neg_eq_add] at hid
  rw [hid]
  ring

/-- Refutation of Eq. `(\ref{solution})`: whenever `b' ≠ 0`, `ω ≠ 0`, and `y ≡ 1` solves the
target Ronveaux biconfluent Heun ODE, the literal ansatz
`f(x) = x^(j + 1/2) e^{-(1/2) x (x + b')} * 1` fails `schrodingerKGOdeSolOn` on `(0, ∞)`. -/
theorem not_ronveauxBiconfluentHeun_of_literal_ansatz {j a' b' ω k2 : ℝ}
    (hb : b' ≠ 0) (hω : ω ≠ 0)
    (hy : ODE.IsRonveauxBiconfluentHeunODESolOn (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a')
      (fun _ ↦ 1) (Set.Ioi 0)) :
    ¬ schrodingerKGOdeSolOn (j ^ 2) a' b' ω k2
      (fun x ↦ x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x + b'))) * 1) (Set.Ioi 0) := by
  intro hf
  have hres (x : ℝ) (hx : 0 < x) : 2 * b' * x ^ 2 - (1 + 2 * j) * b' = 0 := by
    have h1 := (schrodingerKGOdeSolOn_iff _ _ _ _ _ _ _).mp hf x hx
    have h2 := (ODE.isRonveauxBiconfluentHeunODESolOn_iff _ _ _ _ _ _).mp hy x hx
    have hid := literal_ansatz_schrodingerKGOde_residual j a' b' ω k2 (fun _ ↦ 1) hx
      (Filter.Eventually.of_forall fun _ ↦ differentiableAt_const 1) (by simp [deriv_const'])
    dsimp only at hid
    have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun t ↦ deriv_const t 1
    rw [hd1] at hid h2
    simp only [deriv_const', mul_zero, add_zero, zero_add, mul_one, mul_neg] at hid h2
    have hpos : x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x + b'))) / x ≠ 0 :=
      div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' (Real.exp_pos _).ne') hx.ne'
    have hprod : (x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x + b'))) / x) *
        (2 * b' * x ^ 2 - (1 + 2 * j) * b') = 0 := by
      have heq1 := h1.2.2
      simp only [mul_one] at hid heq1
      rw [hid] at heq1
      have hronv : (k2 / ω + b' ^ 2 / 4 - 2 * j - 2) * x -
          (2 * a' + (1 + 2 * j) * -b') / 2 = 0 := by
        have h0 := h2.2.2; field_simp [hω] at h0 ⊢; linarith
      linear_combination heq1 -
        (x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x + b'))) / x) * hronv
    exact (mul_eq_zero.mp hprod).resolve_left hpos
  have ha := hres 1 zero_lt_one
  have hb2 := hres 2 (by norm_num)
  apply hb; linarith

/-- Concrete counterexample to Eq. `(\ref{solution})`: for any `ω > 0`, taking `j = 0`, `b' = 1`,
`a' = 1/2`, `k2 = ω * (2 - 1/4)`, the constant function `y = 1` solves Ronveaux's biconfluent Heun
ODE, yet the literal ansatz `x^(1/2) e^{-(1/2) x (x + 1)}` fails `schrodingerKGOdeSolOn`. -/
theorem literal_ansatz_counterexample {ω : ℝ} (hω : 0 < ω) :
    ODE.IsRonveauxBiconfluentHeunODESolOn (2 * (0 : ℝ)) (-1) ((ω * (2 - 1 / 4)) / ω + 1 ^ 2 / 4)
        (2 * (1 / 2)) (fun _ ↦ 1) (Set.Ioi 0) ∧
      ¬ schrodingerKGOdeSolOn ((0 : ℝ) ^ 2) (1 / 2) 1 ω (ω * (2 - 1 / 4))
        (fun x ↦ x ^ ((0 : ℝ) + 1 / 2) * Real.exp (-((1 / 2) * x * (x + 1))) * 1) (Set.Ioi 0) := by
  have hy : ODE.IsRonveauxBiconfluentHeunODESolOn (2 * (0 : ℝ)) (-1)
      ((ω * (2 - 1 / 4)) / ω + 1 ^ 2 / 4) (2 * (1 / 2)) (fun _ ↦ 1) (Set.Ioi 0) := by
    rw [ODE.isRonveauxBiconfluentHeunODESolOn_iff]
    intro x _
    have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun t ↦ deriv_const t 1
    refine ⟨differentiableAt_const 1, by rw [hd1]; exact differentiableAt_const 0, ?_⟩
    rw [hd1, deriv_const']; field_simp [hω.ne']; ring
  exact ⟨hy, not_ronveauxBiconfluentHeun_of_literal_ansatz one_ne_zero hω.ne' hy⟩

/-- Sharp repair of Eq. `(\ref{solution})` and Eq. `(\ref{Heun-equation})`: for `ω > 0`,
the repaired ansatz `f(x) = x^(j + 1/2) e^{-(1/2) x (x - b')} y(x)` satisfies
`schrodingerKGOdeSolOn` on `(0, ∞)` iff `y` solves Ronveaux's biconfluent Heun ODE with parameters
`(2 j, -b', k²/ω + b'²/4, 2 a')`. -/
theorem schrodingerKGOdeSolOn_iff_ronveauxBiconfluentHeun_of_repaired
    (j a' b' : ℝ) {ω : ℝ} (hω : 0 < ω) (k2 : ℝ) (y : ℝ → ℝ) :
    schrodingerKGOdeSolOn (j ^ 2) a' b' ω k2
        (fun x ↦ x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x - b'))) * y x) (Set.Ioi 0) ↔
      ODE.IsRonveauxBiconfluentHeunODESolOn (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a')
        y (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x - b'))) * y x
  rw [schrodingerKGOdeSolOn_iff, ODE.isRonveauxBiconfluentHeunODESolOn_iff]
  constructor
  · intro hf x hx
    have hx_pos : 0 < x := hx
    let w : ℝ → ℝ := fun t ↦ t ^ (-(j + 1 / 2)) * Real.exp ((1 / 2) * t * (t - b'))
    let dw : ℝ → ℝ := fun t ↦
      (-(j + 1 / 2)) * t ^ (-(j + 1 / 2) - 1) * Real.exp ((1 / 2) * t * (t - b')) +
        t ^ (-(j + 1 / 2)) * ((t - b' / 2) * Real.exp ((1 / 2) * t * (t - b')))
    have hw_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt w (dw t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-(j + 1 / 2)))
          ((-(j + 1 / 2)) * t ^ (-(j + 1 / 2) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.ne')
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((1 / 2) * s * (s - b')))
          ((t - b' / 2) * Real.exp ((1 / 2) * t * (t - b'))) t := by
        have hp := ((hasDerivAt_id t).const_mul (1 / 2)).fun_mul ((hasDerivAt_id t).sub_const b')
        simpa [mul_comm] using (hp.congr_deriv (by simp; ring)).exp
      exact h1.fun_mul h2
    have hy_eq : ∀ {t : ℝ}, 0 < t → y t = w t * f t := fun {t} ht ↦ by
      dsimp only [w, f]
      have hrp : t ^ (-(j + 1 / 2)) * t ^ (j + 1 / 2) = 1 := by
        rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
      have hexp : Real.exp ((1 / 2) * t * (t - b')) *
          Real.exp (-((1 / 2) * t * (t - b'))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -y t * hexp -
        Real.exp ((1 / 2) * t * (t - b')) * Real.exp (-((1 / 2) * t * (t - b'))) * y t * hrp
    have hy1_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ y t := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx_pos)] with t ht
      have hev_t : y =ᶠ[𝓝 t] fun s ↦ w s * f s :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)) fun s hs ↦ hy_eq hs
      exact ((hw_deriv ht).differentiableAt.fun_mul (hf t ht).1).congr_of_eventuallyEq hev_t
    have hev_dy : deriv y =ᶠ[𝓝 x] fun t ↦ dw t * f t + w t * deriv f t := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx_pos)] with t ht
      have hev_t : y =ᶠ[𝓝 t] fun s ↦ w s * f s :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)) fun s hs ↦ hy_eq hs
      rw [hev_t.deriv_eq]; exact ((hw_deriv ht).fun_mul (hf t ht).1.hasDerivAt).deriv
    have hdw_diff : DifferentiableAt ℝ dw x := by
      have hpow1 : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (-(j + 1 / 2))) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).differentiableAt
      have hpow2 : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (-(j + 1 / 2) - 1)) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).differentiableAt
      have hexp : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp ((1 / 2) * t * (t - b'))) x :=
        ((differentiableAt_id.const_mul (1 / 2)).fun_mul (differentiableAt_id.sub_const b')).exp
      exact ((hpow2.const_mul _).fun_mul hexp).fun_add
        (hpow1.fun_mul ((differentiableAt_id.sub_const (b' / 2)).fun_mul hexp))
    have hy2 : DifferentiableAt ℝ (deriv y) x :=
      ((hdw_diff.fun_mul (hf x hx_pos).1).fun_add
        ((hw_deriv hx_pos).differentiableAt.fun_mul (hf x hx_pos).2.1)).congr_of_eventuallyEq
        hev_dy
    have hid := (exp_gauge_schrodinger_identity j a' b' ω k2 b' y hx_pos hy1_ev hy2).2.2
    dsimp only at hid
    rw [(hf x hx_pos).2.2] at hid
    have hpos : x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x - b'))) / x ≠ 0 :=
      div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hx_pos _).ne' (Real.exp_pos _).ne')
        hx_pos.ne'
    refine ⟨hy1_ev.self_of_nhds, hy2, ?_⟩
    linear_combination (mul_eq_zero.mp hid.symm).resolve_left hpos
  · intro hy x hx
    have hx_pos : 0 < x := hx
    have hy1_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ y t :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx_pos)) fun t ht ↦ (hy t ht).1
    have hid := exp_gauge_schrodinger_identity j a' b' ω k2 b' y hx_pos hy1_ev (hy x hx_pos).2.1
    refine ⟨hid.1, hid.2.1, ?_⟩
    have hid2 := hid.2.2
    dsimp only at hid2
    have hcoeff : x * deriv (deriv y) x + (1 + 2 * j + b' * x - 2 * x ^ 2) * deriv y x +
        ((k2 / ω + b' ^ 2 / 4 - 2 * j - 2) * x - (a' - (1 + 2 * j) * b' / 2) +
          (b' - b') * x ^ 2) * y x = 0 := by
      have h0 := (hy x hx_pos).2.2; field_simp [hω.ne'] at h0 ⊢; linarith
    rw [hid2, hcoeff, mul_zero]

/-- Regular Frobenius series solution (Eqs. `\ref{Hs}`, `\ref{endsolution}`, first branch) to the
Schrödinger-type Klein-Gordon equation on `(0, ∞)` under the repaired exponential factor
whenever `1 + 2 j ∉ ℤ_{≤ 0}` and `ω > 0`. -/
theorem repaired_frobenius_solves_schrodingerKGOde (j a' b' : ℝ) {ω : ℝ} (hω : 0 < ω)
    (k2 : ℝ) (hj₁ : ∀ υ : ℕ, 1 + 2 * j + (υ : ℝ) ≠ 0) (c₁ : ℝ) :
    schrodingerKGOdeSolOn (j ^ 2) a' b' ω k2
      (fun x ↦ c₁ * (x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x - b'))) *
        ODE.biconfluentHeunSeries (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a') x))
      (Set.Ioi 0) := by
  have hy₁ : ODE.IsRonveauxBiconfluentHeunODESolOn (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a')
      (c₁ • ODE.biconfluentHeunSeries (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a'))
      (Set.Ioi 0) :=
    ((ODE.biconfluentHeunSeries_isODESolOn hj₁ (-b') (k2 / ω + b' ^ 2 / 4) (2 * a')).mono
      (Set.subset_univ _)).smul c₁
  have hf :=
    (schrodingerKGOdeSolOn_iff_ronveauxBiconfluentHeun_of_repaired j a' b' hω k2 _).mpr hy₁
  refine hf.congr isOpen_Ioi fun x _ ↦ ?_
  dsimp only [Pi.smul_apply, smul_eq_mul]; ring

/-- General Frobenius linear-combination solution (Eqs. `\ref{solHeun}`, `\ref{endsolution}`) to
the Schrödinger-type Klein-Gordon equation on `(0, ∞)` under the repaired exponential
factor whenever `1 ± 2 j ∉ ℤ_{≤ 0}` and `ω > 0`. -/
theorem repaired_general_solution_solves_schrodingerKGOde (j a' b' : ℝ) {ω : ℝ} (hω : 0 < ω)
    (k2 : ℝ) (hj₁ : ∀ υ : ℕ, 1 + 2 * j + (υ : ℝ) ≠ 0)
    (hj₂ : ∀ υ : ℕ, 1 - 2 * j + (υ : ℝ) ≠ 0) (c₁ c₂ : ℝ) :
    schrodingerKGOdeSolOn (j ^ 2) a' b' ω k2
      (fun x ↦
        c₁ * (x ^ (j + 1 / 2) * Real.exp (-((1 / 2) * x * (x - b'))) *
          ODE.biconfluentHeunSeries (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a') x) +
        c₂ * (x ^ (-j + 1 / 2) * Real.exp (-((1 / 2) * x * (x - b'))) *
          ODE.biconfluentHeunSeries (-(2 * j)) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a') x))
      (Set.Ioi 0) := by
  have hy₁ : ODE.IsRonveauxBiconfluentHeunODESolOn (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a')
      (c₁ • ODE.biconfluentHeunSeries (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a'))
      (Set.Ioi 0) :=
    ((ODE.biconfluentHeunSeries_isODESolOn hj₁ (-b') (k2 / ω + b' ^ 2 / 4) (2 * a')).mono
      (Set.subset_univ _)).smul c₁
  have hj₂' : ∀ υ : ℕ, 1 + -(2 * j) + (υ : ℝ) ≠ 0 := fun υ h ↦ hj₂ υ (by linear_combination h)
  have hy₂ : ODE.IsRonveauxBiconfluentHeunODESolOn (2 * j) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a')
      (c₂ • fun x ↦ x ^ (-(2 * j)) *
        ODE.biconfluentHeunSeries (-(2 * j)) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a') x)
      (Set.Ioi 0) :=
    (ODE.rpow_mul_biconfluentHeunSeries_isODESolOn hj₂'
      (-b') (k2 / ω + b' ^ 2 / 4) (2 * a')).smul c₂
  have hy := hy₁.add isOpen_Ioi hy₂
  have hf :=
    (schrodingerKGOdeSolOn_iff_ronveauxBiconfluentHeun_of_repaired j a' b' hω k2 _).mpr hy
  refine hf.congr isOpen_Ioi fun x hx ↦ ?_
  have hrpow : x ^ (j + 1 / 2) * x ^ (-(2 * j)) = x ^ (-j + 1 / 2) := by
    rw [← Real.rpow_add (hx : 0 < x)]; congr 1; ring
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    c₂ * Real.exp (-((1 / 2) * x * (x - b'))) *
      ODE.biconfluentHeunSeries (-(2 * j)) (-b') (k2 / ω + b' ^ 2 / 4) (2 * a') x * hrpow

/-- Canonical biconfluent Heun bridge (`ODE.IsBiconfluentHeunODESolOn`) on `ℂ` via the
`z = √2 x` scaling from `ODE.IsRonveauxBiconfluentHeunODESolOn.to_isBiconfluentHeunODESolOn`. -/
theorem repaired_biconfluentHeun_complex_bridge (j a' b' k2 ω : ℝ)
    (hj₁ : ∀ υ : ℕ, 1 + (2 * j : ℂ) + (υ : ℂ) ≠ 0) :
    ODE.IsBiconfluentHeunODESolOn
      (-(((k2 / ω + b' ^ 2 / 4 : ℝ) : ℂ) - (2 * j : ℂ) - 2) / 2)
      (1 + (2 * j : ℂ))
      ((-b' : ℂ) / (Real.sqrt 2 : ℂ))
      (-((2 * a' : ℂ) + (1 + (2 * j : ℂ)) * (-b' : ℂ)) / (2 * (Real.sqrt 2 : ℂ)))
      (fun z ↦ ODE.biconfluentHeunSeries (2 * j : ℂ) (-b' : ℂ)
        ((k2 / ω + b' ^ 2 / 4 : ℝ) : ℂ) (2 * a' : ℂ) (z / (Real.sqrt 2 : ℂ)))
      Set.univ := by
  have hy := (ODE.biconfluentHeunSeries_isODESolOn hj₁ (-b' : ℂ)
    ((k2 / ω + b' ^ 2 / 4 : ℝ) : ℂ) (2 * a' : ℂ)).to_isBiconfluentHeunODESolOn isOpen_univ
  simpa [Set.preimage, Set.mem_univ] using hy

end Papers.arxiv_1807_02838

end
