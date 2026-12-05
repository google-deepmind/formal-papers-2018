module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, "Koopman-Based
   Approach to Non-intrusive Projection-Based Reduced-Order Modeling with Black-Box
   High-Fidelity Models. Part II: Application", arXiv:1811.05765 (v1),
   https://arxiv.org/abs/1811.05765v1, DOI: https://doi.org/10.2514/1.J058744. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Compressible Euler Koopman Lifting, Discrete Block Operator, and Closure

Formalization under standard Lean axioms of the governing two-dimensional steady compressible
inviscid Euler equations, the eight-observable Koopman lifting, the finite-volume discrete $4 \times
8$ block differential operator, nonlinear algebraic closure consistency and bijective state
reconstruction, aerodynamic relative error metrics, and NACA0012 / RAE2822 freestream benchmarks.

## Main declarations

- `Papers.arxiv_1811_05765.EulerPrimState`, `Papers.arxiv_1811_05765.IsIdealGasState`,
  `Papers.arxiv_1811_05765.eulerTotalEnergy`, `Papers.arxiv_1811_05765.eulerTotalEnthalpy`,
  `Papers.arxiv_1811_05765.eulerFluxX`, `Papers.arxiv_1811_05765.eulerFluxY`,
  `Papers.arxiv_1811_05765.eulerPrimToCons`,
  `Papers.arxiv_1811_05765.eulerFluxX_eq_consToFin_eulerFlux`,
  `Papers.arxiv_1811_05765.eulerFluxY_eq_consToFin_eulerFlux`
- `Papers.arxiv_1811_05765.eulerObservables`, `Papers.arxiv_1811_05765.eulerPdeResidual`,
  `Papers.arxiv_1811_05765.eulerLiftedPdeOp`,
  `Papers.arxiv_1811_05765.differentiableAt_eulerObservables`,
  `Papers.arxiv_1811_05765.eulerLiftedPdeOp_comp_observables`,
  `Papers.arxiv_1811_05765.eulerPdeResidual_eq_zero_iff`
- `Papers.arxiv_1811_05765.eulerBlockMatrix`, `Papers.arxiv_1811_05765.eulerDiscreteMatrix`,
  `Papers.arxiv_1811_05765.eulerDiscreteObs`,
  `Papers.arxiv_1811_05765.eulerDiscreteMatrix_mulVec_observables`,
  `Papers.arxiv_1811_05765.four_mul_le_finrank_ker_eulerDiscreteMatrix`,
  `Papers.arxiv_1811_05765.rank_eulerDiscreteMatrix_of_isUnit_left`,
  `Papers.arxiv_1811_05765.rank_eulerDiscreteMatrix_of_isUnit_right`
- `Papers.arxiv_1811_05765.eulerEnergyFromObs`,
  `Papers.arxiv_1811_05765.eulerClosureResidual`,
  `Papers.arxiv_1811_05765.eulerClosureResidual_observables`,
  `Papers.arxiv_1811_05765.recoverEulerState`,
  `Papers.arxiv_1811_05765.IsAdmissibleEulerState`,
  `Papers.arxiv_1811_05765.IsClosedEulerObs`,
  `Papers.arxiv_1811_05765.eulerStateObsEquiv`,
  `Papers.arxiv_1811_05765.eulerGridStateObsEquiv`
- `Papers.arxiv_1811_05765.cpRelErrorPct`, `Papers.arxiv_1811_05765.scalarRelErrorPct`,
  `Papers.arxiv_1811_05765.naca0012Freestream`, `Papers.arxiv_1811_05765.rae2822Freestream`

## Source correspondence

Corresponds to `arXiv:1811.05765v1`, Section I (ideal-gas state equation, line 95) and Section III /
Section III.A (, , Table , Equations
, lifted differential operator Eq. (16), discrete finite-volume block system
, algebraic closure constraints , and aerodynamic error
metrics , lines 303–425).

## Formalization Notes

None.
-/

public section

open scoped Matrix

noncomputable section

namespace Papers.arxiv_1811_05765

/-! ### 1. Primitive State, Ideal-Gas Thermodynamics, Fluxes, and Conservative Bridge -/

/-- Two-dimensional compressible inviscid Euler primitive state $(\rho, u, v, p)$ consisting of
fluid density $\rho$, horizontal and vertical velocity components $u, v$, and pressure $p$. -/
@[ext]
structure EulerPrimState where
  /-- Fluid mass density $\rho$. -/
  rho : ℝ
  /-- Horizontal ($x$) velocity component $u$. -/
  u : ℝ
  /-- Vertical ($y$) velocity component $v$. -/
  v : ℝ
  /-- Static thermodynamic pressure $p$. -/
  p : ℝ

namespace EulerPrimState

/-- Zero primitive state $(0, 0, 0, 0)$. -/
instance : Zero EulerPrimState := ⟨⟨0, 0, 0, 0⟩⟩
/-- Componentwise addition on `EulerPrimState`. -/
instance : Add EulerPrimState := ⟨fun a b ↦ ⟨a.rho + b.rho, a.u + b.u, a.v + b.v, a.p + b.p⟩⟩
/-- Componentwise negation on `EulerPrimState`. -/
instance : Neg EulerPrimState := ⟨fun a ↦ ⟨-a.rho, -a.u, -a.v, -a.p⟩⟩
/-- Componentwise subtraction on `EulerPrimState`. -/
instance : Sub EulerPrimState := ⟨fun a b ↦ ⟨a.rho - b.rho, a.u - b.u, a.v - b.v, a.p - b.p⟩⟩
/-- Componentwise real scalar multiplication on `EulerPrimState`. -/
instance : SMul ℝ EulerPrimState := ⟨fun c a ↦ ⟨c * a.rho, c * a.u, c * a.v, c * a.p⟩⟩

/-- Additive commutative group structure on `EulerPrimState`. -/
instance : AddCommGroup EulerPrimState where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

/-- Real vector space structure on `EulerPrimState`. -/
instance : Module ℝ EulerPrimState where
  one_smul a := by ext <;> exact one_mul _
  mul_smul c d a := by ext <;> exact mul_assoc _ _ _
  smul_zero c := by ext <;> exact mul_zero _
  smul_add c a b := by ext <;> exact mul_add _ _ _
  add_smul c d a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

end EulerPrimState

/-- Canonical $\mathbb{R}$-linear equivalence between `EulerPrimState` and `Fin 4 → ℝ`. -/
def eulerPrimStateLinearEquiv : EulerPrimState ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun s := ![s.rho, s.u, s.v, s.p]
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' c a := by ext i; fin_cases i <;> rfl
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv s := by cases s; rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- Induced sup-normed additive commutative group structure on `EulerPrimState` via `Fin 4 → ℝ`. -/
instance : NormedAddCommGroup EulerPrimState :=
  NormedAddCommGroup.induced EulerPrimState (Fin 4 → ℝ)
    eulerPrimStateLinearEquiv eulerPrimStateLinearEquiv.injective

/-- Induced real normed space structure on `EulerPrimState` via `Fin 4 → ℝ`. -/
instance : NormedSpace ℝ EulerPrimState :=
  NormedSpace.induced ℝ EulerPrimState (Fin 4 → ℝ) eulerPrimStateLinearEquiv

/-- Canonical linear isometric equivalence between `EulerPrimState` and `Fin 4 → ℝ`. -/
def eulerPrimStateLinearIsometryEquiv : EulerPrimState ≃ₗᵢ[ℝ] (Fin 4 → ℝ) where
  toLinearEquiv := eulerPrimStateLinearEquiv
  norm_map' _ := rfl

/-- Componentwise characterization of Fréchet differentiability into `EulerPrimState`. -/
theorem differentiableAt_eulerPrimState_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → EulerPrimState} {x : E} :
    DifferentiableAt ℝ s x ↔
      DifferentiableAt ℝ (fun z ↦ (s z).rho) x ∧
      DifferentiableAt ℝ (fun z ↦ (s z).u) x ∧
      DifferentiableAt ℝ (fun z ↦ (s z).v) x ∧
      DifferentiableAt ℝ (fun z ↦ (s z).p) x := by
  let e := eulerPrimStateLinearIsometryEquiv.toContinuousLinearEquiv
  rw [← e.comp_differentiableAt_iff, differentiableAt_pi]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Ideal-gas thermal equation of state $p = \rho R_{\mathrm{gas}} T$ relating pressure $p$,
density $\rho$, specific gas constant $R_{\mathrm{gas}}$, and absolute temperature $T$. -/
def IsIdealGasState (R_gas T : ℝ) (s : EulerPrimState) : Prop :=
  s.p = s.rho * R_gas * T

theorem isIdealGasState_def (R_gas T : ℝ) (s : EulerPrimState) :
    IsIdealGasState R_gas T s = (s.p = s.rho * R_gas * T) := by rfl

@[simp, grind =]
theorem isIdealGasState_iff {R_gas T : ℝ} {s : EulerPrimState} :
    IsIdealGasState R_gas T s ↔ s.p = s.rho * R_gas * T := by rfl

/-- Under the ideal-gas state relation with $\rho \ne 0$, the pressure-to-density ratio equals
$R_{\mathrm{gas}} T$. -/
theorem div_rho_of_isIdealGasState {R_gas T : ℝ} {s : EulerPrimState}
    (h : IsIdealGasState R_gas T s) (hρ : s.rho ≠ 0) :
    s.p / s.rho = R_gas * T := by
  rw [h]; field_simp [hρ]

/-- Specific total energy $E = \frac{1}{2}(u^2 + v^2) + \frac{p}{\rho(\gamma - 1)}$ of a
calorically perfect ideal gas in two spatial dimensions. -/
def eulerTotalEnergy (γ : ℝ) (s : EulerPrimState) : ℝ :=
  (1 / 2 : ℝ) * (s.u ^ 2 + s.v ^ 2) + s.p / (s.rho * (γ - 1))

theorem eulerTotalEnergy_def (γ : ℝ) (s : EulerPrimState) :
    eulerTotalEnergy γ s = (1 / 2 : ℝ) * (s.u ^ 2 + s.v ^ 2) + s.p / (s.rho * (γ - 1)) := by rfl

/-- Specific total enthalpy $H = E + \frac{p}{\rho}$ of a two-dimensional compressible flow. -/
def eulerTotalEnthalpy (γ : ℝ) (s : EulerPrimState) : ℝ :=
  eulerTotalEnergy γ s + s.p / s.rho

theorem eulerTotalEnthalpy_def (γ : ℝ) (s : EulerPrimState) :
    eulerTotalEnthalpy γ s = eulerTotalEnergy γ s + s.p / s.rho := by rfl

/-- Volumetric total energy identity $\rho E = \frac{1}{2}\rho(u^2 + v^2) + \frac{p}{\gamma - 1}$
for $\rho \ne 0$ and $\gamma \ne 1$. -/
theorem mul_eulerTotalEnergy {γ : ℝ} {s : EulerPrimState} (hρ : s.rho ≠ 0) (hγ : γ ≠ 1) :
    s.rho * eulerTotalEnergy γ s =
      (1 / 2 : ℝ) * s.rho * (s.u ^ 2 + s.v ^ 2) + s.p / (γ - 1) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [eulerTotalEnergy_def]; field_simp [hρ, hγ1]

/-- Volumetric total enthalpy identity
$\rho H = \frac{1}{2}\rho(u^2 + v^2) + \frac{\gamma}{\gamma - 1} p$ for $\rho \ne 0$ and
$\gamma \ne 1$. -/
theorem mul_eulerTotalEnthalpy {γ : ℝ} {s : EulerPrimState} (hρ : s.rho ≠ 0) (hγ : γ ≠ 1) :
    s.rho * eulerTotalEnthalpy γ s =
      (1 / 2 : ℝ) * s.rho * (s.u ^ 2 + s.v ^ 2) + γ / (γ - 1) * s.p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [eulerTotalEnthalpy_def, eulerTotalEnergy_def]; field_simp [hρ, hγ1]; ring

/-- Horizontal ($x$-direction) inviscid Euler conservation flux vector
$\mathbf{F} = [\rho u,\; \rho u^2 + p,\; \rho u v,\; \rho u H]^\top$. -/
def eulerFluxX (γ : ℝ) (s : EulerPrimState) : Fin 4 → ℝ :=
  ![s.rho * s.u, s.rho * s.u ^ 2 + s.p, s.rho * s.u * s.v, s.rho * s.u * eulerTotalEnthalpy γ s]

theorem eulerFluxX_def (γ : ℝ) (s : EulerPrimState) :
    eulerFluxX γ s = ![s.rho * s.u, s.rho * s.u ^ 2 + s.p, s.rho * s.u * s.v,
      s.rho * s.u * eulerTotalEnthalpy γ s] := by rfl

@[simp, grind =] theorem eulerFluxX_zero (γ : ℝ) (s : EulerPrimState) :
    eulerFluxX γ s 0 = s.rho * s.u := by rfl

@[simp, grind =] theorem eulerFluxX_one (γ : ℝ) (s : EulerPrimState) :
    eulerFluxX γ s 1 = s.rho * s.u ^ 2 + s.p := by rfl

@[simp, grind =] theorem eulerFluxX_two (γ : ℝ) (s : EulerPrimState) :
    eulerFluxX γ s 2 = s.rho * s.u * s.v := by rfl

@[simp, grind =] theorem eulerFluxX_three (γ : ℝ) (s : EulerPrimState) :
    eulerFluxX γ s 3 = s.rho * s.u * eulerTotalEnthalpy γ s := by rfl

/-- Vertical ($y$-direction) inviscid Euler conservation flux vector
$\mathbf{G} = [\rho v,\; \rho u v,\; \rho v^2 + p,\; \rho v H]^\top$. -/
def eulerFluxY (γ : ℝ) (s : EulerPrimState) : Fin 4 → ℝ :=
  ![s.rho * s.v, s.rho * s.u * s.v, s.rho * s.v ^ 2 + s.p, s.rho * s.v * eulerTotalEnthalpy γ s]

theorem eulerFluxY_def (γ : ℝ) (s : EulerPrimState) :
    eulerFluxY γ s = ![s.rho * s.v, s.rho * s.u * s.v, s.rho * s.v ^ 2 + s.p,
      s.rho * s.v * eulerTotalEnthalpy γ s] := by rfl

@[simp, grind =] theorem eulerFluxY_zero (γ : ℝ) (s : EulerPrimState) :
    eulerFluxY γ s 0 = s.rho * s.v := by rfl

@[simp, grind =] theorem eulerFluxY_one (γ : ℝ) (s : EulerPrimState) :
    eulerFluxY γ s 1 = s.rho * s.u * s.v := by rfl

@[simp, grind =] theorem eulerFluxY_two (γ : ℝ) (s : EulerPrimState) :
    eulerFluxY γ s 2 = s.rho * s.v ^ 2 + s.p := by rfl

@[simp, grind =] theorem eulerFluxY_three (γ : ℝ) (s : EulerPrimState) :
    eulerFluxY γ s 3 = s.rho * s.v * eulerTotalEnthalpy γ s := by rfl

/-- Mapping from a primitive state `EulerPrimState` to the canonical two-dimensional conservative
state $(\rho, \mathbf{m}, \rho E) \in \mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}$ used in
`CompressibleEuler`. -/
def eulerPrimToCons (γ : ℝ) (s : EulerPrimState) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (s.rho, WithLp.toLp 2 ![s.rho * s.u, s.rho * s.v], s.rho * eulerTotalEnergy γ s)

theorem eulerPrimToCons_def (γ : ℝ) (s : EulerPrimState) :
    eulerPrimToCons γ s =
      (s.rho, WithLp.toLp 2 ![s.rho * s.u, s.rho * s.v], s.rho * eulerTotalEnergy γ s) := by rfl

@[simp, grind =] theorem eulerPrimToCons_fst (γ : ℝ) (s : EulerPrimState) :
    (eulerPrimToCons γ s).1 = s.rho := by rfl

@[simp, grind =] theorem eulerPrimToCons_momentum_zero (γ : ℝ) (s : EulerPrimState) :
    (eulerPrimToCons γ s).2.1 0 = s.rho * s.u := by rfl

@[simp, grind =] theorem eulerPrimToCons_momentum_one (γ : ℝ) (s : EulerPrimState) :
    (eulerPrimToCons γ s).2.1 1 = s.rho * s.v := by rfl

@[simp, grind =] theorem eulerPrimToCons_energy (γ : ℝ) (s : EulerPrimState) :
    (eulerPrimToCons γ s).2.2 = s.rho * eulerTotalEnergy γ s := by rfl

private lemma norm_sq_eulerPrimToCons_momentum (γ : ℝ) (s : EulerPrimState) :
    ‖(eulerPrimToCons γ s).2.1‖ ^ 2 = (s.rho * s.u) ^ 2 + (s.rho * s.v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Conservative polytropic pressure of `eulerPrimToCons γ s` recovers `s.p` whenever
$\rho \ne 0$ and $\gamma \ne 1$. -/
theorem eulerPressureOfCons_eulerPrimToCons {γ : ℝ} {s : EulerPrimState}
    (hρ : s.rho ≠ 0) (hγ : γ ≠ 1) :
    CompressibleEuler.eulerPressureOfCons γ (eulerPrimToCons γ s) = s.p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [CompressibleEuler.eulerPressureOfCons_def, eulerPrimToCons_fst, eulerPrimToCons_energy,
    norm_sq_eulerPrimToCons_momentum, mul_eulerTotalEnergy hρ hγ]
  field_simp [hρ, hγ1]; ring

/-- A primitive state with $\rho > 0$, $p > 0$, and $\gamma > 1$ maps into
`CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem eulerPrimToCons_mem_admissibleSet {γ : ℝ} {s : EulerPrimState}
    (hρ : 0 < s.rho) (hp : 0 < s.p) (hγ : 1 < γ) :
    eulerPrimToCons γ s ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, eulerPrimToCons_fst, eulerPrimToCons_energy,
    norm_sq_eulerPrimToCons_momentum, mul_eulerTotalEnergy hρ.ne' hγ.ne']
  refine ⟨hρ, ?_⟩
  have hsub : (1 / 2 : ℝ) * s.rho * (s.u ^ 2 + s.v ^ 2) + s.p / (γ - 1) -
      ((s.rho * s.u) ^ 2 + (s.rho * s.v) ^ 2) / (2 * s.rho) = s.p / (γ - 1) := by
    field_simp [hρ.ne']; ring
  rw [hsub]; exact div_pos hp hγ1

/-- Exact bridge from `eulerFluxX` to `CompressibleEuler.eulerFlux` in spatial direction `0`
($d = 2$) for $\rho > 0$ and $\gamma > 1$. -/
theorem eulerFluxX_eq_consToFin_eulerFlux {γ : ℝ} {s : EulerPrimState}
    (hρ : 0 < s.rho) (hγ : 1 < γ) :
    eulerFluxX γ s =
      CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0 (eulerPrimToCons γ s)) := by
  have hρ0 : s.rho ≠ 0 := hρ.ne'
  have hp := eulerPressureOfCons_eulerPrimToCons hρ0 hγ.ne'
  ext i; fin_cases i
  · simp
  · change eulerFluxX γ s 1 =
      CompressibleEuler.consToFin
        (CompressibleEuler.eulerFlux γ 0 (eulerPrimToCons γ s)) (0 : Fin 2).castSucc.succ
    rw [CompressibleEuler.consToFin_momentum_idx, eulerFluxX_one,
      CompressibleEuler.eulerFlux_momentum, hp]
    simp; field_simp [hρ0]
  · change eulerFluxX γ s 2 =
      CompressibleEuler.consToFin
        (CompressibleEuler.eulerFlux γ 0 (eulerPrimToCons γ s)) (1 : Fin 2).castSucc.succ
    rw [CompressibleEuler.consToFin_momentum_idx, eulerFluxX_two,
      CompressibleEuler.eulerFlux_momentum, hp]
    simp; field_simp [hρ0]
  · change eulerFluxX γ s 3 =
      CompressibleEuler.consToFin
        (CompressibleEuler.eulerFlux γ 0 (eulerPrimToCons γ s)) (Fin.last 3)
    rw [CompressibleEuler.consToFin_last_idx, eulerFluxX_three,
      CompressibleEuler.eulerFlux_energy, hp, eulerPrimToCons_fst, eulerPrimToCons_momentum_zero,
      eulerPrimToCons_energy, eulerTotalEnthalpy_def]
    field_simp [hρ0]

/-- Exact bridge from `eulerFluxY` to `CompressibleEuler.eulerFlux` in spatial direction `1`
($d = 2$) for $\rho > 0$ and $\gamma > 1$. -/
theorem eulerFluxY_eq_consToFin_eulerFlux {γ : ℝ} {s : EulerPrimState}
    (hρ : 0 < s.rho) (hγ : 1 < γ) :
    eulerFluxY γ s =
      CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 1 (eulerPrimToCons γ s)) := by
  have hρ0 : s.rho ≠ 0 := hρ.ne'
  have hp := eulerPressureOfCons_eulerPrimToCons hρ0 hγ.ne'
  ext i; fin_cases i
  · simp
  · change eulerFluxY γ s 1 =
      CompressibleEuler.consToFin
        (CompressibleEuler.eulerFlux γ 1 (eulerPrimToCons γ s)) (0 : Fin 2).castSucc.succ
    rw [CompressibleEuler.consToFin_momentum_idx, eulerFluxY_one,
      CompressibleEuler.eulerFlux_momentum, hp]
    simp; field_simp [hρ0]
  · change eulerFluxY γ s 2 =
      CompressibleEuler.consToFin
        (CompressibleEuler.eulerFlux γ 1 (eulerPrimToCons γ s)) (1 : Fin 2).castSucc.succ
    rw [CompressibleEuler.consToFin_momentum_idx, eulerFluxY_two,
      CompressibleEuler.eulerFlux_momentum, hp]
    simp; field_simp [hρ0]
  · change eulerFluxY γ s 3 =
      CompressibleEuler.consToFin
        (CompressibleEuler.eulerFlux γ 1 (eulerPrimToCons γ s)) (Fin.last 3)
    rw [CompressibleEuler.consToFin_last_idx, eulerFluxY_three,
      CompressibleEuler.eulerFlux_energy, hp, eulerPrimToCons_fst, eulerPrimToCons_momentum_one,
      eulerPrimToCons_energy, eulerTotalEnthalpy_def]
    field_simp [hρ0]

/-! ### 2. Eight-Observable Koopman Lifting and Continuous 2D PDE Equivalence -/

/-- Eight-component Koopman observable lifting
$\mathbf{y} = [\rho u,\; \rho v,\; \rho u v,\; p,\; \rho u^2,\; \rho v^2,\; \rho u H,\;
\rho v H]^\top$ for the two-dimensional compressible Euler equations. -/
def eulerObservables (γ : ℝ) (s : EulerPrimState) : Fin 8 → ℝ :=
  ![s.rho * s.u, s.rho * s.v, s.rho * s.u * s.v, s.p,
    s.rho * s.u ^ 2, s.rho * s.v ^ 2,
    s.rho * s.u * eulerTotalEnthalpy γ s, s.rho * s.v * eulerTotalEnthalpy γ s]

theorem eulerObservables_def (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s =
      ![s.rho * s.u, s.rho * s.v, s.rho * s.u * s.v, s.p,
        s.rho * s.u ^ 2, s.rho * s.v ^ 2,
        s.rho * s.u * eulerTotalEnthalpy γ s, s.rho * s.v * eulerTotalEnthalpy γ s] := by rfl

@[simp, grind =] theorem eulerObservables_zero (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s 0 = s.rho * s.u := by rfl

@[simp, grind =] theorem eulerObservables_one (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s 1 = s.rho * s.v := by rfl

@[simp, grind =] theorem eulerObservables_two (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s 2 = s.rho * s.u * s.v := by rfl

@[simp, grind =] theorem eulerObservables_three (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s 3 = s.p := by rfl

@[simp, grind =] theorem eulerObservables_four (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s 4 = s.rho * s.u ^ 2 := by rfl

@[simp, grind =] theorem eulerObservables_five (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s 5 = s.rho * s.v ^ 2 := by rfl

@[simp, grind =] theorem eulerObservables_six (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s 6 = s.rho * s.u * eulerTotalEnthalpy γ s := by rfl

@[simp, grind =] theorem eulerObservables_seven (γ : ℝ) (s : EulerPrimState) :
    eulerObservables γ s 7 = s.rho * s.v * eulerTotalEnthalpy γ s := by rfl

/-- Linear reconstruction of the horizontal Euler flux $\mathbf{F}$ from `eulerObservables`. -/
theorem eulerFluxX_eq_of_observables (γ : ℝ) (s : EulerPrimState) :
    eulerFluxX γ s =
      ![eulerObservables γ s 0, eulerObservables γ s 4 + eulerObservables γ s 3,
        eulerObservables γ s 2, eulerObservables γ s 6] := by
  ext i; fin_cases i <;> rfl

/-- Linear reconstruction of the vertical Euler flux $\mathbf{G}$ from `eulerObservables`. -/
theorem eulerFluxY_eq_of_observables (γ : ℝ) (s : EulerPrimState) :
    eulerFluxY γ s =
      ![eulerObservables γ s 1, eulerObservables γ s 2,
        eulerObservables γ s 5 + eulerObservables γ s 3, eulerObservables γ s 7] := by
  ext i; fin_cases i <;> rfl

/-- Continuous two-dimensional steady Euler conservation residual
$\partial_x(\mathbf{F} \circ \mathrm{field})(x) + \partial_y(\mathbf{G} \circ \mathrm{field})(x)$
on `EuclideanSpace ℝ (Fin 2)`. -/
def eulerPdeResidual (γ : ℝ) (field : EuclideanSpace ℝ (Fin 2) → EulerPrimState)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  fderiv ℝ (fun z ↦ eulerFluxX γ (field z)) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun z ↦ eulerFluxY γ (field z)) x (EuclideanSpace.single 1 1)

theorem eulerPdeResidual_def (γ : ℝ) (field : EuclideanSpace ℝ (Fin 2) → EulerPrimState)
    (x : EuclideanSpace ℝ (Fin 2)) :
    eulerPdeResidual γ field x =
      fderiv ℝ (fun z ↦ eulerFluxX γ (field z)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun z ↦ eulerFluxY γ (field z)) x (EuclideanSpace.single 1 1) := by rfl

/-- Continuous $4 \times 8$ lifted constant-coefficient linear differential operator acting on an
eight-component observable field `yField` on `EuclideanSpace ℝ (Fin 2)`. -/
def eulerLiftedPdeOp (yField : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  let dx := fun k : Fin 8 ↦ fderiv ℝ (fun z ↦ yField z k) x (EuclideanSpace.single 0 1)
  let dy := fun k : Fin 8 ↦ fderiv ℝ (fun z ↦ yField z k) x (EuclideanSpace.single 1 1)
  ![dx 0 + dy 1, dy 2 + dx 3 + dx 4, dx 2 + dy 3 + dy 5, dx 6 + dy 7]

theorem eulerLiftedPdeOp_def (yField : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    eulerLiftedPdeOp yField x =
      ![fderiv ℝ (fun z ↦ yField z 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun z ↦ yField z 1) x (EuclideanSpace.single 1 1),
        fderiv ℝ (fun z ↦ yField z 2) x (EuclideanSpace.single 1 1) +
          fderiv ℝ (fun z ↦ yField z 3) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun z ↦ yField z 4) x (EuclideanSpace.single 0 1),
        fderiv ℝ (fun z ↦ yField z 2) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun z ↦ yField z 3) x (EuclideanSpace.single 1 1) +
          fderiv ℝ (fun z ↦ yField z 5) x (EuclideanSpace.single 1 1),
        fderiv ℝ (fun z ↦ yField z 6) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun z ↦ yField z 7) x (EuclideanSpace.single 1 1)] := by rfl

/-- Fréchet differentiability of the lifted observable field `z ↦ eulerObservables γ (s z)` at `x`
whenever `s` is Fréchet differentiable at `x` and `(s x).rho ≠ 0`. -/
theorem differentiableAt_eulerObservables (γ : ℝ)
    {s : EuclideanSpace ℝ (Fin 2) → EulerPrimState} {x : EuclideanSpace ℝ (Fin 2)}
    (hs : DifferentiableAt ℝ s x) (hρ : (s x).rho ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ eulerObservables γ (s z)) x := by
  rcases differentiableAt_eulerPrimState_iff.mp hs with ⟨hrho, hu, hv, hp⟩
  have hu2 : DifferentiableAt ℝ (fun z ↦ (s z).u ^ 2) x := by simp_rw [sq]; exact hu.mul hu
  have hv2 : DifferentiableAt ℝ (fun z ↦ (s z).v ^ 2) x := by simp_rw [sq]; exact hv.mul hv
  have hH : DifferentiableAt ℝ (fun z ↦ eulerTotalEnthalpy γ (s z)) x := by
    have hke : DifferentiableAt ℝ (fun z ↦ (1 / 2 : ℝ) * ((s z).u ^ 2 + (s z).v ^ 2)) x :=
      (differentiableAt_const _).mul (hu2.add hv2)
    have hpr : DifferentiableAt ℝ (fun z ↦ (s z).p / (s z).rho) x := by
      simp_rw [div_eq_mul_inv]
      exact hp.mul (hrho.inv hρ)
    have hint : DifferentiableAt ℝ (fun z ↦ (s z).p / ((s z).rho * (γ - 1))) x := by
      by_cases hγ1 : γ - 1 = 0
      · have hzero : (fun z ↦ (s z).p / ((s z).rho * (γ - 1))) = fun _ ↦ 0 := by
          ext z; simp [hγ1]
        rw [hzero]; exact differentiableAt_const 0
      · simp_rw [div_eq_mul_inv]
        exact hp.mul ((hrho.mul (differentiableAt_const _)).inv (mul_ne_zero hρ hγ1))
    exact (hke.add hint).add hpr
  rw [differentiableAt_pi]
  intro k; fin_cases k
  · exact hrho.mul hu
  · exact hrho.mul hv
  · exact (hrho.mul hu).mul hv
  · exact hp
  · exact hrho.mul hu2
  · exact hrho.mul hv2
  · exact (hrho.mul hu).mul hH
  · exact (hrho.mul hv).mul hH

/-- Exact equivalence between the lifted constant-coefficient differential operator and the
nonlinear Euler conservation residual whenever `z ↦ eulerObservables γ (s z)` is differentiable at
`x`. -/
theorem eulerLiftedPdeOp_comp_observables_of_differentiableAt_obs (γ : ℝ)
    {s : EuclideanSpace ℝ (Fin 2) → EulerPrimState} {x : EuclideanSpace ℝ (Fin 2)}
    (hy : DifferentiableAt ℝ (fun z ↦ eulerObservables γ (s z)) x) :
    eulerLiftedPdeOp (fun z ↦ eulerObservables γ (s z)) x = eulerPdeResidual γ s x := by
  have hyk : ∀ k : Fin 8, DifferentiableAt ℝ (fun z ↦ eulerObservables γ (s z) k) x :=
    differentiableAt_pi.mp hy
  have hFX_diff : ∀ i : Fin 4, DifferentiableAt ℝ (fun z ↦ eulerFluxX γ (s z) i) x := by
    intro i; fin_cases i
    · exact hyk 0
    · exact (hyk 4).add (hyk 3)
    · exact hyk 2
    · exact hyk 6
  have hFY_diff : ∀ i : Fin 4, DifferentiableAt ℝ (fun z ↦ eulerFluxY γ (s z) i) x := by
    intro i; fin_cases i
    · exact hyk 1
    · exact hyk 2
    · exact (hyk 5).add (hyk 3)
    · exact hyk 7
  ext i; fin_cases i
  · change eulerLiftedPdeOp (fun z ↦ eulerObservables γ (s z)) x 0 = eulerPdeResidual γ s x 0
    rw [eulerPdeResidual_def, eulerLiftedPdeOp_def, fderiv_pi hFX_diff, fderiv_pi hFY_diff]
    simp only [Matrix.cons_val_zero, Pi.add_apply, ContinuousLinearMap.pi_apply]
    rfl
  · change eulerLiftedPdeOp (fun z ↦ eulerObservables γ (s z)) x 1 = eulerPdeResidual γ s x 1
    rw [eulerPdeResidual_def, eulerLiftedPdeOp_def, fderiv_pi hFX_diff, fderiv_pi hFY_diff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
      ContinuousLinearMap.pi_apply]
    have h1 : (fun z ↦ eulerFluxX γ (s z) 1) =
        (fun z ↦ eulerObservables γ (s z) 4) + (fun z ↦ eulerObservables γ (s z) 3) := rfl
    have h2 : (fun z ↦ eulerFluxY γ (s z) 1) = (fun z ↦ eulerObservables γ (s z) 2) := rfl
    rw [h1, h2, fderiv_add (hyk 4) (hyk 3), add_apply]
    ring
  · change eulerLiftedPdeOp (fun z ↦ eulerObservables γ (s z)) x 2 = eulerPdeResidual γ s x 2
    rw [eulerPdeResidual_def, eulerLiftedPdeOp_def, fderiv_pi hFX_diff, fderiv_pi hFY_diff]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply,
      ContinuousLinearMap.pi_apply]
    have h1 : (fun z ↦ eulerFluxX γ (s z) 2) = (fun z ↦ eulerObservables γ (s z) 2) := rfl
    have h2 : (fun z ↦ eulerFluxY γ (s z) 2) =
        (fun z ↦ eulerObservables γ (s z) 5) + (fun z ↦ eulerObservables γ (s z) 3) := rfl
    rw [h1, h2, fderiv_add (hyk 5) (hyk 3), add_apply]
    ring
  · change eulerLiftedPdeOp (fun z ↦ eulerObservables γ (s z)) x 3 = eulerPdeResidual γ s x 3
    rw [eulerPdeResidual_def, eulerLiftedPdeOp_def, fderiv_pi hFX_diff, fderiv_pi hFY_diff]
    simp only [Matrix.cons_val_three, Pi.add_apply, ContinuousLinearMap.pi_apply]
    rfl

/-- For any primitive flow field `s` differentiable at `x` with `(s x).rho ≠ 0`, applying the
lifted linear PDE operator to `z ↦ eulerObservables γ (s z)` equals `eulerPdeResidual γ s x`. -/
theorem eulerLiftedPdeOp_comp_observables (γ : ℝ)
    {s : EuclideanSpace ℝ (Fin 2) → EulerPrimState} {x : EuclideanSpace ℝ (Fin 2)}
    (hs : DifferentiableAt ℝ s x) (hρ : (s x).rho ≠ 0) :
    eulerLiftedPdeOp (fun z ↦ eulerObservables γ (s z)) x = eulerPdeResidual γ s x :=
  eulerLiftedPdeOp_comp_observables_of_differentiableAt_obs γ
    (differentiableAt_eulerObservables γ hs hρ)

/-- Steady two-dimensional Euler conservation holds at `x` if and only if the lifted linear PDE
operator vanishes on `z ↦ eulerObservables γ (s z)` at `x`. -/
theorem eulerPdeResidual_eq_zero_iff (γ : ℝ)
    {s : EuclideanSpace ℝ (Fin 2) → EulerPrimState} {x : EuclideanSpace ℝ (Fin 2)}
    (hs : DifferentiableAt ℝ s x) (hρ : (s x).rho ≠ 0) :
    eulerPdeResidual γ s x = 0 ↔ eulerLiftedPdeOp (fun z ↦ eulerObservables γ (s z)) x = 0 := by
  rw [eulerLiftedPdeOp_comp_observables γ hs hρ]

/-! ### 3. Discrete Finite-Volume $4 \times 8$ Block Differential Operator -/

/-- Discrete $4 \times 8$ block differential matrix built from finite-volume discrete gradient
matrices `Gx` and `Gy` on an `nGrid`-cell mesh. -/
def eulerBlockMatrix {nGrid : ℕ} (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    Matrix (Fin 4 × Fin nGrid) (Fin 8 × Fin nGrid) ℝ :=
  Matrix.of fun (r, i) (c, j) ↦
    match r.val, c.val with
    | 0, 0 => Gx i j
    | 0, 1 => Gy i j
    | 1, 2 => Gy i j
    | 1, 3 => Gx i j
    | 1, 4 => Gx i j
    | 2, 2 => Gx i j
    | 2, 3 => Gy i j
    | 2, 5 => Gy i j
    | 3, 6 => Gx i j
    | 3, 7 => Gy i j
    | _, _ => 0

theorem eulerBlockMatrix_def {nGrid : ℕ} (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ)
    (r : Fin 4) (i : Fin nGrid) (c : Fin 8) (j : Fin nGrid) :
    eulerBlockMatrix Gx Gy (r, i) (c, j) =
      match r.val, c.val with
      | 0, 0 => Gx i j
      | 0, 1 => Gy i j
      | 1, 2 => Gy i j
      | 1, 3 => Gx i j
      | 1, 4 => Gx i j
      | 2, 2 => Gx i j
      | 2, 3 => Gy i j
      | 2, 5 => Gy i j
      | 3, 6 => Gx i j
      | 3, 7 => Gy i j
      | _, _ => 0 := by rfl

/-- Flattened $(4 N) \times (8 N)$ discrete Koopman system matrix $\mathbf{A}$ obtained from
`eulerBlockMatrix` via `finProdFinEquiv`. -/
def eulerDiscreteMatrix {nGrid : ℕ} (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    Matrix (Fin (4 * nGrid)) (Fin (8 * nGrid)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (eulerBlockMatrix Gx Gy)

theorem eulerDiscreteMatrix_def {nGrid : ℕ} (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    eulerDiscreteMatrix Gx Gy =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (eulerBlockMatrix Gx Gy) := by rfl

/-- Stacked $8 N$-dimensional discrete observable vector $[\mathbf{y}_1^\top, \dots,
\mathbf{y}_8^\top]^\top$ assembled from a cellwise primitive state field `s : Fin nGrid →
EulerPrimState`. -/
def eulerDiscreteObs {nGrid : ℕ} (γ : ℝ) (s : Fin nGrid → EulerPrimState) :
    Fin (8 * nGrid) → ℝ :=
  fun k ↦ eulerObservables γ (s (finProdFinEquiv.symm k).2) (finProdFinEquiv.symm k).1

theorem eulerDiscreteObs_def {nGrid : ℕ} (γ : ℝ) (s : Fin nGrid → EulerPrimState) :
    eulerDiscreteObs γ s =
      fun k ↦ eulerObservables γ (s (finProdFinEquiv.symm k).2) (finProdFinEquiv.symm k).1 := by
  rfl

@[simp, grind =]
theorem eulerDiscreteObs_finProdFinEquiv {nGrid : ℕ} (γ : ℝ) (s : Fin nGrid → EulerPrimState)
    (c : Fin 8) (j : Fin nGrid) :
    eulerDiscreteObs γ s (finProdFinEquiv (c, j)) = eulerObservables γ (s j) c := by
  simp [eulerDiscreteObs_def]

/-- Action of `eulerBlockMatrix Gx Gy` on any indexed $8$-observable array `(c, j) ↦ y (c, j)`. -/
theorem eulerBlockMatrix_mulVec {nGrid : ℕ} (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ)
    (y : Fin 8 × Fin nGrid → ℝ) (r : Fin 4) (i : Fin nGrid) :
    (eulerBlockMatrix Gx Gy *ᵥ y) (r, i) =
      match r.val with
      | 0 => (Gx *ᵥ fun j ↦ y (0, j)) i + (Gy *ᵥ fun j ↦ y (1, j)) i
      | 1 => (Gy *ᵥ fun j ↦ y (2, j)) i + (Gx *ᵥ fun j ↦ y (3, j)) i +
          (Gx *ᵥ fun j ↦ y (4, j)) i
      | 2 => (Gx *ᵥ fun j ↦ y (2, j)) i + (Gy *ᵥ fun j ↦ y (3, j)) i +
          (Gy *ᵥ fun j ↦ y (5, j)) i
      | _ => (Gx *ᵥ fun j ↦ y (6, j)) i + (Gy *ᵥ fun j ↦ y (7, j)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases r <;>
  · rw [Fin.sum_univ_eight]
    simp only [eulerBlockMatrix_def, Matrix.mulVec, dotProduct]
    dsimp
    simp only [zero_mul, zero_add, add_zero, Finset.sum_const_zero, add_assoc]

/-- Applying `eulerBlockMatrix Gx Gy` to cellwise `eulerObservables` reproduces the discrete
conservation flux divergence $\mathbf{G}_x \mathbf{F}_r + \mathbf{G}_y \mathbf{G}_r$. -/
theorem eulerBlockMatrix_mulVec_observables {nGrid : ℕ} (γ : ℝ)
    (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) (s : Fin nGrid → EulerPrimState)
    (r : Fin 4) (i : Fin nGrid) :
    (eulerBlockMatrix Gx Gy *ᵥ fun (c, j) ↦ eulerObservables γ (s j) c) (r, i) =
      (Gx *ᵥ (fun j ↦ eulerFluxX γ (s j) r) + Gy *ᵥ (fun j ↦ eulerFluxY γ (s j) r)) i := by
  rw [eulerBlockMatrix_mulVec, Pi.add_apply]
  fin_cases r
  · rfl
  · change (Gy *ᵥ fun j ↦ (s j).rho * (s j).u * (s j).v) i +
        (Gx *ᵥ fun j ↦ (s j).p) i + (Gx *ᵥ fun j ↦ (s j).rho * (s j).u ^ 2) i =
      (Gx *ᵥ fun j ↦ (s j).rho * (s j).u ^ 2 + (s j).p) i +
        (Gy *ᵥ fun j ↦ (s j).rho * (s j).u * (s j).v) i
    have hsplit : (fun j ↦ (s j).rho * (s j).u ^ 2 + (s j).p) =
        (fun j ↦ (s j).rho * (s j).u ^ 2) + (fun j ↦ (s j).p) := rfl
    rw [hsplit, Matrix.mulVec_add, Pi.add_apply]; ring
  · change (Gx *ᵥ fun j ↦ (s j).rho * (s j).u * (s j).v) i +
        (Gy *ᵥ fun j ↦ (s j).p) i + (Gy *ᵥ fun j ↦ (s j).rho * (s j).v ^ 2) i =
      (Gx *ᵥ fun j ↦ (s j).rho * (s j).u * (s j).v) i +
        (Gy *ᵥ fun j ↦ (s j).rho * (s j).v ^ 2 + (s j).p) i
    have hsplit : (fun j ↦ (s j).rho * (s j).v ^ 2 + (s j).p) =
        (fun j ↦ (s j).rho * (s j).v ^ 2) + (fun j ↦ (s j).p) := rfl
    rw [hsplit, Matrix.mulVec_add, Pi.add_apply]; ring
  · rfl

/-- Applying the flattened $(4 N) \times (8 N)$ discrete operator `eulerDiscreteMatrix Gx Gy` to the
stacked discrete observable field `eulerDiscreteObs γ s` equals the flattened discrete conservation
flux divergence $(\mathbf{G}_x \mathbf{F}_r + \mathbf{G}_y \mathbf{G}_r)$. -/
theorem eulerDiscreteMatrix_mulVec_observables {nGrid : ℕ} (γ : ℝ)
    (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) (s : Fin nGrid → EulerPrimState)
    (r : Fin 4) (i : Fin nGrid) :
    (eulerDiscreteMatrix Gx Gy *ᵥ eulerDiscreteObs γ s) (finProdFinEquiv (r, i)) =
      (Gx *ᵥ (fun j ↦ eulerFluxX γ (s j) r) + Gy *ᵥ (fun j ↦ eulerFluxY γ (s j) r)) i := by
  rw [eulerDiscreteMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, finProdFinEquiv.symm_apply_apply]
  have hobs : (eulerDiscreteObs γ s ∘ ⇑finProdFinEquiv) =
      fun (c, j) ↦ eulerObservables γ (s j) c := by
    ext ⟨c, j⟩; simp
  rw [hobs]
  exact eulerBlockMatrix_mulVec_observables γ Gx Gy s r i

/-- Upper bound on the rank of `eulerDiscreteMatrix Gx Gy`: its rank never exceeds $4 N$. -/
theorem rank_eulerDiscreteMatrix_le {nGrid : ℕ} (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    (eulerDiscreteMatrix Gx Gy).rank ≤ 4 * nGrid := by
  rw [Matrix.rank]
  calc
    Module.finrank ℝ (LinearMap.range (eulerDiscreteMatrix Gx Gy).mulVecLin)
        ≤ Module.finrank ℝ (Fin (4 * nGrid) → ℝ) := Submodule.finrank_le _
    _ = 4 * nGrid := by simp

/-- Underdeterminedness of the lifted linear FOM operator: the kernel of
`(eulerDiscreteMatrix Gx Gy).mulVecLin` has dimension at least $4 N$. -/
theorem four_mul_le_finrank_ker_eulerDiscreteMatrix {nGrid : ℕ}
    (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    4 * nGrid ≤ Module.finrank ℝ (LinearMap.ker (eulerDiscreteMatrix Gx Gy).mulVecLin) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (eulerDiscreteMatrix Gx Gy).mulVecLin
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  have hle : Module.finrank ℝ (LinearMap.range (eulerDiscreteMatrix Gx Gy).mulVecLin) ≤
      4 * nGrid := rank_eulerDiscreteMatrix_le Gx Gy
  omega

/-- On any nonempty mesh ($0 < N$), the lifted discrete linear operator has a nonzero nullspace
vector, demonstrating that algebraic closure constraints are required for uniqueness. -/
theorem exists_ne_zero_ker_eulerDiscreteMatrix {nGrid : ℕ} (hn : 0 < nGrid)
    (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    ∃ y : Fin (8 * nGrid) → ℝ, y ≠ 0 ∧ eulerDiscreteMatrix Gx Gy *ᵥ y = 0 := by
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (eulerDiscreteMatrix Gx Gy).mulVecLin) := by
    have hle := four_mul_le_finrank_ker_eulerDiscreteMatrix Gx Gy
    omega
  obtain ⟨⟨y, hy⟩, hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hpos
  exact ⟨y, fun hy0 ↦ hne (Subtype.ext hy0), LinearMap.mem_ker.mp hy⟩

/-- Surjectivity of `(eulerDiscreteMatrix Gx Gy).mulVecLin` whenever `Gx` is invertible. -/
theorem surjective_eulerDiscreteMatrix_of_isUnit_left {nGrid : ℕ}
    {Gx : Matrix (Fin nGrid) (Fin nGrid) ℝ} (hGx : IsUnit Gx)
    (Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    Function.Surjective (eulerDiscreteMatrix Gx Gy).mulVecLin := by
  rcases hGx with ⟨u, rfl⟩
  let GxInv : Matrix (Fin nGrid) (Fin nGrid) ℝ := ↑u⁻¹
  have hmul : ∀ v : Fin nGrid → ℝ, (↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ (GxInv *ᵥ v) = v :=
    fun v ↦ by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  intro b
  let bBlk : Fin 4 → Fin nGrid → ℝ := fun r i ↦ b (finProdFinEquiv (r, i))
  let y2 : Fin nGrid → ℝ := GxInv *ᵥ bBlk 2
  let yBlk : Fin 8 × Fin nGrid → ℝ := fun (c, j) ↦
    match c.val with
    | 0 => (GxInv *ᵥ bBlk 0) j
    | 2 => y2 j
    | 4 => (GxInv *ᵥ (bBlk 1 - Gy *ᵥ y2)) j
    | 6 => (GxInv *ᵥ bBlk 3) j
    | _ => 0
  refine ⟨yBlk ∘ finProdFinEquiv.symm, ?_⟩
  ext k
  obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  change (eulerDiscreteMatrix (↑u) Gy *ᵥ (yBlk ∘ finProdFinEquiv.symm))
      (finProdFinEquiv (r, i)) = bBlk r i
  rw [eulerDiscreteMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, finProdFinEquiv.symm_apply_apply]
  have hcomp : ((yBlk ∘ ⇑finProdFinEquiv.symm) ∘ ⇑finProdFinEquiv) = yBlk := by
    ext x; simp
  rw [hcomp, eulerBlockMatrix_mulVec]
  fin_cases r
  · change ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ (GxInv *ᵥ bBlk 0)) i +
        (Gy *ᵥ 0) i = bBlk 0 i
    rw [hmul, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
  · change (Gy *ᵥ y2) i + ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ 0) i +
        ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ (GxInv *ᵥ (bBlk 1 - Gy *ᵥ y2))) i = bBlk 1 i
    rw [Matrix.mulVec_zero, hmul, Pi.zero_apply, Pi.sub_apply]; ring
  · change ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ y2) i + (Gy *ᵥ 0) i + (Gy *ᵥ 0) i =
        bBlk 2 i
    rw [hmul, Matrix.mulVec_zero, Pi.zero_apply, add_zero, add_zero]
  · change ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ (GxInv *ᵥ bBlk 3)) i +
        (Gy *ᵥ 0) i = bBlk 3 i
    rw [hmul, Matrix.mulVec_zero, Pi.zero_apply, add_zero]

/-- Surjectivity of `(eulerDiscreteMatrix Gx Gy).mulVecLin` whenever `Gy` is invertible. -/
theorem surjective_eulerDiscreteMatrix_of_isUnit_right {nGrid : ℕ}
    (Gx : Matrix (Fin nGrid) (Fin nGrid) ℝ)
    {Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ} (hGy : IsUnit Gy) :
    Function.Surjective (eulerDiscreteMatrix Gx Gy).mulVecLin := by
  rcases hGy with ⟨u, rfl⟩
  let GyInv : Matrix (Fin nGrid) (Fin nGrid) ℝ := ↑u⁻¹
  have hmul : ∀ v : Fin nGrid → ℝ, (↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ (GyInv *ᵥ v) = v :=
    fun v ↦ by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  intro b
  let bBlk : Fin 4 → Fin nGrid → ℝ := fun r i ↦ b (finProdFinEquiv (r, i))
  let y2 : Fin nGrid → ℝ := GyInv *ᵥ bBlk 1
  let yBlk : Fin 8 × Fin nGrid → ℝ := fun (c, j) ↦
    match c.val with
    | 1 => (GyInv *ᵥ bBlk 0) j
    | 2 => y2 j
    | 5 => (GyInv *ᵥ (bBlk 2 - Gx *ᵥ y2)) j
    | 7 => (GyInv *ᵥ bBlk 3) j
    | _ => 0
  refine ⟨yBlk ∘ finProdFinEquiv.symm, ?_⟩
  ext k
  obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  change (eulerDiscreteMatrix Gx (↑u) *ᵥ (yBlk ∘ finProdFinEquiv.symm))
      (finProdFinEquiv (r, i)) = bBlk r i
  rw [eulerDiscreteMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, finProdFinEquiv.symm_apply_apply]
  have hcomp : ((yBlk ∘ ⇑finProdFinEquiv.symm) ∘ ⇑finProdFinEquiv) = yBlk := by
    ext x; simp
  rw [hcomp, eulerBlockMatrix_mulVec]
  fin_cases r
  · change (Gx *ᵥ 0) i +
        ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ (GyInv *ᵥ bBlk 0)) i = bBlk 0 i
    rw [hmul, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
  · change ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ y2) i + (Gx *ᵥ 0) i + (Gx *ᵥ 0) i =
        bBlk 1 i
    rw [hmul, Matrix.mulVec_zero, Pi.zero_apply, add_zero, add_zero]
  · change (Gx *ᵥ y2) i + ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ 0) i +
        ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ (GyInv *ᵥ (bBlk 2 - Gx *ᵥ y2))) i = bBlk 2 i
    rw [Matrix.mulVec_zero, hmul, Pi.zero_apply, Pi.sub_apply]; ring
  · change (Gx *ᵥ 0) i +
        ((↑u : Matrix (Fin nGrid) (Fin nGrid) ℝ) *ᵥ (GyInv *ᵥ bBlk 3)) i = bBlk 3 i
    rw [hmul, Matrix.mulVec_zero, Pi.zero_apply, zero_add]

/-- Full row rank $\mathrm{rank}(\mathbf{A}) = 4 N$ of `eulerDiscreteMatrix Gx Gy` whenever `Gx` is
invertible. -/
theorem rank_eulerDiscreteMatrix_of_isUnit_left {nGrid : ℕ}
    {Gx : Matrix (Fin nGrid) (Fin nGrid) ℝ} (hGx : IsUnit Gx)
    (Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    (eulerDiscreteMatrix Gx Gy).rank = 4 * nGrid := by
  rw [Matrix.rank,
    LinearMap.range_eq_top.mpr (surjective_eulerDiscreteMatrix_of_isUnit_left hGx Gy),
    finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Full row rank $\mathrm{rank}(\mathbf{A}) = 4 N$ of `eulerDiscreteMatrix Gx Gy` whenever `Gy` is
invertible. -/
theorem rank_eulerDiscreteMatrix_of_isUnit_right {nGrid : ℕ}
    (Gx : Matrix (Fin nGrid) (Fin nGrid) ℝ)
    {Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ} (hGy : IsUnit Gy) :
    (eulerDiscreteMatrix Gx Gy).rank = 4 * nGrid := by
  rw [Matrix.rank,
    LinearMap.range_eq_top.mpr (surjective_eulerDiscreteMatrix_of_isUnit_right Gx hGy),
    finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Exact kernel dimension $\dim \ker \mathbf{A} = 4 N$ whenever `Gx` is invertible, matching the
$O - S = 4$ cellwise algebraic closure equations. -/
theorem finrank_ker_eulerDiscreteMatrix_of_isUnit_left {nGrid : ℕ}
    {Gx : Matrix (Fin nGrid) (Fin nGrid) ℝ} (hGx : IsUnit Gx)
    (Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) :
    Module.finrank ℝ (LinearMap.ker (eulerDiscreteMatrix Gx Gy).mulVecLin) = 4 * nGrid := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (eulerDiscreteMatrix Gx Gy).mulVecLin
  have hrk : Module.finrank ℝ (LinearMap.range (eulerDiscreteMatrix Gx Gy).mulVecLin) =
      4 * nGrid := rank_eulerDiscreteMatrix_of_isUnit_left hGx Gy
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  omega

/-! ### 4. Nonlinear Algebraic Closure Consistency and Bijective State Recovery -/

/-- Specific total energy expressed purely in terms of the primary four observables
$(y_0, y_1, y_2, y_3) = (\rho u, \rho v, \rho u v, p)$:
$E(\mathbf{y}) = \frac{1}{2}\bigl((y_2 / y_1)^2 + (y_2 / y_0)^2\bigr) +
\frac{1}{\gamma - 1}\frac{y_3 y_2}{y_0 y_1}$. -/
def eulerEnergyFromObs (γ : ℝ) (y : Fin 8 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((y 2 / y 1) ^ 2 + (y 2 / y 0) ^ 2) +
    1 / (γ - 1) * ((y 3 * y 2) / (y 0 * y 1))

theorem eulerEnergyFromObs_def (γ : ℝ) (y : Fin 8 → ℝ) :
    eulerEnergyFromObs γ y =
      (1 / 2 : ℝ) * ((y 2 / y 1) ^ 2 + (y 2 / y 0) ^ 2) +
        1 / (γ - 1) * ((y 3 * y 2) / (y 0 * y 1)) := by rfl

/-- Four-component nonlinear algebraic closure residual $\mathbf{h}(\mathbf{y}) \in \mathbb{R}^4$
relating the secondary observables $(y_4, y_5, y_6, y_7)$ to the primary observables
$(y_0, y_1, y_2, y_3)$. -/
def eulerClosureResidual (γ : ℝ) (y : Fin 8 → ℝ) : Fin 4 → ℝ :=
  ![y 4 - (y 0 * y 2) / y 1,
    y 5 - (y 1 * y 2) / y 0,
    y 6 - y 0 * (eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1)),
    y 7 - y 1 * (eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1))]

theorem eulerClosureResidual_def (γ : ℝ) (y : Fin 8 → ℝ) :
    eulerClosureResidual γ y =
      ![y 4 - (y 0 * y 2) / y 1,
        y 5 - (y 1 * y 2) / y 0,
        y 6 - y 0 * (eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1)),
        y 7 - y 1 * (eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1))] := by rfl

@[simp, grind =] theorem eulerClosureResidual_zero (γ : ℝ) (y : Fin 8 → ℝ) :
    eulerClosureResidual γ y 0 = y 4 - (y 0 * y 2) / y 1 := by rfl

@[simp, grind =] theorem eulerClosureResidual_one (γ : ℝ) (y : Fin 8 → ℝ) :
    eulerClosureResidual γ y 1 = y 5 - (y 1 * y 2) / y 0 := by rfl

@[simp, grind =] theorem eulerClosureResidual_two (γ : ℝ) (y : Fin 8 → ℝ) :
    eulerClosureResidual γ y 2 =
      y 6 - y 0 * (eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1)) := by rfl

@[simp, grind =] theorem eulerClosureResidual_three (γ : ℝ) (y : Fin 8 → ℝ) :
    eulerClosureResidual γ y 3 =
      y 7 - y 1 * (eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1)) := by rfl

/-- Non-vanishing of primary momentum observables $y_0, y_1, y_2$ when $\rho, u, v \ne 0$. -/
theorem eulerObservables_primary_ne_zero (γ : ℝ) {s : EulerPrimState}
    (hρ : s.rho ≠ 0) (hu : s.u ≠ 0) (hv : s.v ≠ 0) :
    eulerObservables γ s 0 ≠ 0 ∧ eulerObservables γ s 1 ≠ 0 ∧ eulerObservables γ s 2 ≠ 0 :=
  ⟨mul_ne_zero hρ hu, mul_ne_zero hρ hv, mul_ne_zero (mul_ne_zero hρ hu) hv⟩

/-- Ratio identity $\frac{y_3 y_2}{y_0 y_1} = \frac{p}{\rho}$ for `y = eulerObservables γ s`. -/
theorem pressure_div_rho_of_observables (γ : ℝ) {s : EulerPrimState}
    (hρ : s.rho ≠ 0) (hu : s.u ≠ 0) (hv : s.v ≠ 0) :
    (eulerObservables γ s 3 * eulerObservables γ s 2) /
        (eulerObservables γ s 0 * eulerObservables γ s 1) = s.p / s.rho := by
  simp only [eulerObservables_zero, eulerObservables_one, eulerObservables_two,
    eulerObservables_three]
  field_simp [hρ, hu, hv]

/-- Specific total energy recovery: `eulerEnergyFromObs γ (eulerObservables γ s) =
eulerTotalEnergy γ s` for $\rho, u, v \ne 0$ and $\gamma \ne 1$. -/
theorem eulerEnergyFromObs_observables {γ : ℝ} {s : EulerPrimState}
    (hρ : s.rho ≠ 0) (hu : s.u ≠ 0) (hv : s.v ≠ 0) (hγ : γ ≠ 1) :
    eulerEnergyFromObs γ (eulerObservables γ s) = eulerTotalEnergy γ s := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [eulerEnergyFromObs_def, pressure_div_rho_of_observables γ hρ hu hv, eulerTotalEnergy_def]
  simp only [eulerObservables_zero, eulerObservables_one, eulerObservables_two]
  field_simp [hρ, hu, hv, hγ1]

/-- Closure soundness: any primitive state with $\rho, u, v \ne 0$ and $\gamma \ne 1$ satisfies
`eulerClosureResidual γ (eulerObservables γ s) = 0`. -/
theorem eulerClosureResidual_observables {γ : ℝ} {s : EulerPrimState}
    (hρ : s.rho ≠ 0) (hu : s.u ≠ 0) (hv : s.v ≠ 0) (hγ : γ ≠ 1) :
    eulerClosureResidual γ (eulerObservables γ s) = 0 := by
  ext i; fin_cases i
  · change eulerClosureResidual γ (eulerObservables γ s) 0 = 0
    simp only [eulerClosureResidual_zero, eulerObservables_zero, eulerObservables_one,
      eulerObservables_two, eulerObservables_four]
    field_simp [hρ, hv]; ring
  · change eulerClosureResidual γ (eulerObservables γ s) 1 = 0
    simp only [eulerClosureResidual_one, eulerObservables_zero, eulerObservables_one,
      eulerObservables_two, eulerObservables_five]
    field_simp [hρ, hu]; ring
  · change eulerClosureResidual γ (eulerObservables γ s) 2 = 0
    rw [eulerClosureResidual_two, eulerEnergyFromObs_observables hρ hu hv hγ,
      pressure_div_rho_of_observables γ hρ hu hv, ← eulerTotalEnthalpy_def, eulerObservables_zero,
      eulerObservables_six, sub_self]
  · change eulerClosureResidual γ (eulerObservables γ s) 3 = 0
    rw [eulerClosureResidual_three, eulerEnergyFromObs_observables hρ hu hv hγ,
      pressure_div_rho_of_observables γ hρ hu hv, ← eulerTotalEnthalpy_def, eulerObservables_one,
      eulerObservables_seven, sub_self]

/-- Algebraic inverse map recovering `EulerPrimState` from the primary observables
$(y_0, y_1, y_2, y_3)$ via $\rho = \frac{y_0 y_1}{y_2}$, $u = \frac{y_2}{y_1}$,
$v = \frac{y_2}{y_0}$, $p = y_3$. -/
def recoverEulerState (y : Fin 8 → ℝ) : EulerPrimState :=
  ⟨(y 0 * y 1) / y 2, y 2 / y 1, y 2 / y 0, y 3⟩

theorem recoverEulerState_def (y : Fin 8 → ℝ) :
    recoverEulerState y = ⟨(y 0 * y 1) / y 2, y 2 / y 1, y 2 / y 0, y 3⟩ := by rfl

@[simp, grind =] theorem recoverEulerState_rho (y : Fin 8 → ℝ) :
    (recoverEulerState y).rho = (y 0 * y 1) / y 2 := by rfl

@[simp, grind =] theorem recoverEulerState_u (y : Fin 8 → ℝ) :
    (recoverEulerState y).u = y 2 / y 1 := by rfl

@[simp, grind =] theorem recoverEulerState_v (y : Fin 8 → ℝ) :
    (recoverEulerState y).v = y 2 / y 0 := by rfl

@[simp, grind =] theorem recoverEulerState_p (y : Fin 8 → ℝ) :
    (recoverEulerState y).p = y 3 := by rfl

/-- Domain of primitive Euler states with positive density and non-vanishing velocity components on
which the rational observable closure is nonsingular. -/
def IsAdmissibleEulerState (s : EulerPrimState) : Prop :=
  0 < s.rho ∧ s.u ≠ 0 ∧ s.v ≠ 0

theorem isAdmissibleEulerState_def (s : EulerPrimState) :
    IsAdmissibleEulerState s = (0 < s.rho ∧ s.u ≠ 0 ∧ s.v ≠ 0) := by rfl

@[simp, grind =] theorem isAdmissibleEulerState_iff {s : EulerPrimState} :
    IsAdmissibleEulerState s ↔ 0 < s.rho ∧ s.u ≠ 0 ∧ s.v ≠ 0 := by rfl

/-- Closed eight-observable locus characterized by non-vanishing momentum components $y_0, y_1$,
strictly positive recovered density $\frac{y_0 y_1}{y_2} > 0$, and `eulerClosureResidual γ y = 0`.
-/
def IsClosedEulerObs (γ : ℝ) (y : Fin 8 → ℝ) : Prop :=
  y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ 0 < (y 0 * y 1) / y 2 ∧ eulerClosureResidual γ y = 0

theorem isClosedEulerObs_def (γ : ℝ) (y : Fin 8 → ℝ) :
    IsClosedEulerObs γ y =
      (y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ 0 < (y 0 * y 1) / y 2 ∧ eulerClosureResidual γ y = 0) := by rfl

@[simp, grind =] theorem isClosedEulerObs_iff {γ : ℝ} {y : Fin 8 → ℝ} :
    IsClosedEulerObs γ y ↔
      y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ 0 < (y 0 * y 1) / y 2 ∧ eulerClosureResidual γ y = 0 := by rfl

/-- Every closed observable vector satisfies $y_2 \ne 0$. -/
theorem IsClosedEulerObs.two_ne_zero {γ : ℝ} {y : Fin 8 → ℝ} (hy : IsClosedEulerObs γ y) :
    y 2 ≠ 0 := by
  intro h2
  have hpos := hy.2.2.1
  rw [h2, div_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Left-inverse property: `recoverEulerState` recovers `s` from `eulerObservables γ s` on
`IsAdmissibleEulerState`. -/
theorem recoverEulerState_observables (γ : ℝ) {s : EulerPrimState}
    (hs : IsAdmissibleEulerState s) :
    recoverEulerState (eulerObservables γ s) = s := by
  rcases hs with ⟨hρ, hu, hv⟩
  have hρ0 : s.rho ≠ 0 := hρ.ne'
  ext
  · simp only [recoverEulerState_rho, eulerObservables_zero, eulerObservables_one,
      eulerObservables_two]
    field_simp [hρ0, hu, hv]
  · simp only [recoverEulerState_u, eulerObservables_one, eulerObservables_two]
    field_simp [hρ0, hv]
  · simp only [recoverEulerState_v, eulerObservables_zero, eulerObservables_two]
    field_simp [hρ0, hu]
  · rfl

/-- Forward preservation: `eulerObservables γ` maps `IsAdmissibleEulerState` into
`IsClosedEulerObs γ` whenever $\gamma \ne 1$. -/
theorem isClosedEulerObs_observables {γ : ℝ} (hγ : γ ≠ 1) {s : EulerPrimState}
    (hs : IsAdmissibleEulerState s) :
    IsClosedEulerObs γ (eulerObservables γ s) := by
  rcases hs with ⟨hρ, hu, hv⟩
  have hρ0 : s.rho ≠ 0 := hρ.ne'
  refine ⟨mul_ne_zero hρ0 hu, mul_ne_zero hρ0 hv, ?_,
    eulerClosureResidual_observables hρ0 hu hv hγ⟩
  have hrho_eq : (eulerObservables γ s 0 * eulerObservables γ s 1) / eulerObservables γ s 2 =
      s.rho := by
    simp only [eulerObservables_zero, eulerObservables_one, eulerObservables_two]
    field_simp [hρ0, hu, hv]
  rw [hrho_eq]; exact hρ

/-- Backward preservation: `recoverEulerState` maps `IsClosedEulerObs γ` into
`IsAdmissibleEulerState`. -/
theorem isAdmissibleEulerState_recoverEulerState {γ : ℝ} {y : Fin 8 → ℝ}
    (hy : IsClosedEulerObs γ y) :
    IsAdmissibleEulerState (recoverEulerState y) :=
  ⟨hy.2.2.1, div_ne_zero hy.two_ne_zero hy.2.1, div_ne_zero hy.two_ne_zero hy.1⟩

/-- Right-inverse completeness: if `IsClosedEulerObs γ y` and $\gamma \ne 1$, then lifting
`recoverEulerState y` reproduces `y` across all eight observables. -/
theorem eulerObservables_recoverEulerState {γ : ℝ} (hγ : γ ≠ 1) {y : Fin 8 → ℝ}
    (hy : IsClosedEulerObs γ y) :
    eulerObservables γ (recoverEulerState y) = y := by
  have hy2 : y 2 ≠ 0 := hy.two_ne_zero
  rcases hy with ⟨hy0, hy1, hpos, hres⟩
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hρ0 : (y 0 * y 1) / y 2 ≠ 0 := hpos.ne'
  have hH : eulerTotalEnthalpy γ (recoverEulerState y) =
      eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1) := by
    rw [eulerTotalEnthalpy_def, eulerTotalEnergy_def, eulerEnergyFromObs_def,
      recoverEulerState_rho, recoverEulerState_u, recoverEulerState_v, recoverEulerState_p]
    field_simp [hy0, hy1, hy2, hγ1, hρ0]
  ext k; fin_cases k
  · change eulerObservables γ (recoverEulerState y) 0 = y 0
    simp only [eulerObservables_zero, recoverEulerState_rho, recoverEulerState_u]
    field_simp [hy1, hy2]
  · change eulerObservables γ (recoverEulerState y) 1 = y 1
    simp only [eulerObservables_one, recoverEulerState_rho, recoverEulerState_v]
    field_simp [hy0, hy2]
  · change eulerObservables γ (recoverEulerState y) 2 = y 2
    simp only [eulerObservables_two, recoverEulerState_rho, recoverEulerState_u,
      recoverEulerState_v]
    field_simp [hy0, hy1, hy2]
  · rfl
  · change eulerObservables γ (recoverEulerState y) 4 = y 4
    have h0 : y 4 = (y 0 * y 2) / y 1 := sub_eq_zero.mp (by simpa using congr_fun hres 0)
    simp only [eulerObservables_four, recoverEulerState_rho, recoverEulerState_u, h0]
    field_simp [hy1, hy2]
  · change eulerObservables γ (recoverEulerState y) 5 = y 5
    have h1 : y 5 = (y 1 * y 2) / y 0 := sub_eq_zero.mp (by simpa using congr_fun hres 1)
    simp only [eulerObservables_five, recoverEulerState_rho, recoverEulerState_v, h1]
    field_simp [hy0, hy2]
  · change eulerObservables γ (recoverEulerState y) 6 = y 6
    have h2 : y 6 = y 0 * (eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1)) :=
      sub_eq_zero.mp (by simpa using congr_fun hres 2)
    simp only [eulerObservables_six, recoverEulerState_rho, recoverEulerState_u, hH, h2]
    field_simp [hy1, hy2]
  · change eulerObservables γ (recoverEulerState y) 7 = y 7
    have h3 : y 7 = y 1 * (eulerEnergyFromObs γ y + (y 3 * y 2) / (y 0 * y 1)) :=
      sub_eq_zero.mp (by simpa using congr_fun hres 3)
    simp only [eulerObservables_seven, recoverEulerState_rho, recoverEulerState_v, hH, h3]
    field_simp [hy0, hy2]

/-- Exact bijection between admissible primitive Euler states and algebraically closed
eight-observable vectors for $\gamma \ne 1$. -/
def eulerStateObsEquiv {γ : ℝ} (hγ : γ ≠ 1) :
    {s : EulerPrimState // IsAdmissibleEulerState s} ≃
      {y : Fin 8 → ℝ // IsClosedEulerObs γ y} where
  toFun s := ⟨eulerObservables γ s.1, isClosedEulerObs_observables hγ s.2⟩
  invFun y := ⟨recoverEulerState y.1, isAdmissibleEulerState_recoverEulerState y.2⟩
  left_inv s := Subtype.ext (recoverEulerState_observables γ s.2)
  right_inv y := Subtype.ext (eulerObservables_recoverEulerState hγ y.2)

@[simp, grind =] theorem eulerStateObsEquiv_apply {γ : ℝ} (hγ : γ ≠ 1)
    (s : {s : EulerPrimState // IsAdmissibleEulerState s}) :
    (eulerStateObsEquiv hγ s).1 = eulerObservables γ s.1 := by rfl

@[simp, grind =] theorem eulerStateObsEquiv_symm_apply {γ : ℝ} (hγ : γ ≠ 1)
    (y : {y : Fin 8 → ℝ // IsClosedEulerObs γ y}) :
    ((eulerStateObsEquiv hγ).symm y).1 = recoverEulerState y.1 := by rfl

/-- Cellwise discrete bijection on an `nGrid`-cell mesh between admissible primitive Euler flow
fields and cellwise closed observable flow fields for $\gamma \ne 1$. -/
def eulerGridStateObsEquiv {nGrid : ℕ} {γ : ℝ} (hγ : γ ≠ 1) :
    {s : Fin nGrid → EulerPrimState // ∀ i, IsAdmissibleEulerState (s i)} ≃
      {y : Fin nGrid → Fin 8 → ℝ // ∀ i, IsClosedEulerObs γ (y i)} where
  toFun s := ⟨fun i ↦ eulerObservables γ (s.1 i), fun i ↦ isClosedEulerObs_observables hγ (s.2 i)⟩
  invFun y := ⟨fun i ↦ recoverEulerState (y.1 i),
    fun i ↦ isAdmissibleEulerState_recoverEulerState (y.2 i)⟩
  left_inv s := Subtype.ext (funext fun i ↦ recoverEulerState_observables γ (s.2 i))
  right_inv y := Subtype.ext (funext fun i ↦ eulerObservables_recoverEulerState hγ (y.2 i))

@[simp, grind =] theorem eulerGridStateObsEquiv_apply {nGrid : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    (s : {s : Fin nGrid → EulerPrimState // ∀ i, IsAdmissibleEulerState (s i)}) (i : Fin nGrid) :
    (eulerGridStateObsEquiv hγ s).1 i = eulerObservables γ (s.1 i) := by rfl

@[simp, grind =] theorem eulerGridStateObsEquiv_symm_apply {nGrid : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    (y : {y : Fin nGrid → Fin 8 → ℝ // ∀ i, IsClosedEulerObs γ (y i)}) (i : Fin nGrid) :
    ((eulerGridStateObsEquiv hγ).symm y).1 i = recoverEulerState (y.1 i) := by rfl

/-! ### 5. Aerodynamic Relative Error Metrics and Airfoil Freestream Benchmarks -/

/-- Relative $L^\infty$ percentage error
$\frac{\|C_P^{\mathrm{FOM}} - C_P^{\mathrm{ROM}}\|_\infty}{\|C_P^{\mathrm{FOM}}\|_\infty} \times
100$ for discrete surface pressure-coefficient distributions on `Fin nGrid`. -/
def cpRelErrorPct {nGrid : ℕ} (cpFom cpRom : Fin nGrid → ℝ) : ℝ :=
  (‖cpFom - cpRom‖ / ‖cpFom‖) * 100

theorem cpRelErrorPct_def {nGrid : ℕ} (cpFom cpRom : Fin nGrid → ℝ) :
    cpRelErrorPct cpFom cpRom = (‖cpFom - cpRom‖ / ‖cpFom‖) * 100 := by rfl

/-- Equivalence of `cpRelErrorPct` with the explicit `WithLp ⊤` ($L^\infty$) norm formulation. -/
theorem cpRelErrorPct_eq_toLp_top {nGrid : ℕ} (cpFom cpRom : Fin nGrid → ℝ) :
    cpRelErrorPct cpFom cpRom =
      (‖WithLp.toLp ⊤ (cpFom - cpRom)‖ / ‖WithLp.toLp ⊤ cpFom‖) * 100 := by
  rw [cpRelErrorPct_def, PiLp.norm_toLp, PiLp.norm_toLp]

private lemma pi_norm_eq_sup'_abs {nGrid : ℕ} [Nonempty (Fin nGrid)] (f : Fin nGrid → ℝ) :
    ‖f‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f i|) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro i; rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm f i

/-- Explicit pointwise maximum formula for `cpRelErrorPct` on any nonempty surface grid. -/
theorem cpRelErrorPct_eq_sup' {nGrid : ℕ} [Nonempty (Fin nGrid)] (cpFom cpRom : Fin nGrid → ℝ) :
    cpRelErrorPct cpFom cpRom =
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |cpFom i - cpRom i|) /
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |cpFom i|)) * 100 := by
  rw [cpRelErrorPct_def, pi_norm_eq_sup'_abs, pi_norm_eq_sup'_abs]; rfl

/-- Nonnegativity of `cpRelErrorPct`. -/
theorem cpRelErrorPct_nonneg {nGrid : ℕ} (cpFom cpRom : Fin nGrid → ℝ) :
    0 ≤ cpRelErrorPct cpFom cpRom := by
  rw [cpRelErrorPct_def]; positivity

@[simp, grind =] theorem cpRelErrorPct_self {nGrid : ℕ} (cpFom : Fin nGrid → ℝ) :
    cpRelErrorPct cpFom cpFom = 0 := by simp [cpRelErrorPct_def]

/-- For a nonzero reference distribution `cpFom ≠ 0`, `cpRelErrorPct cpFom cpRom = 0` holds if and
only if `cpRom = cpFom`. -/
theorem cpRelErrorPct_eq_zero_iff {nGrid : ℕ} {cpFom cpRom : Fin nGrid → ℝ}
    (hFom : cpFom ≠ 0) :
    cpRelErrorPct cpFom cpRom = 0 ↔ cpRom = cpFom := by
  have hnorm : 0 < ‖cpFom‖ := norm_pos_iff.mpr hFom
  rw [cpRelErrorPct_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left hnorm.ne', norm_eq_zero, sub_eq_zero, eq_comm]

/-- Scalar aerodynamic relative percentage error $\frac{|q_{\mathrm{FOM}} -
q_{\mathrm{ROM}}|}{q_{\mathrm{FOM}}} \times 100$ used for drag ($C_d$) and lift ($C_l$)
coefficients. -/
def scalarRelErrorPct (qFom qRom : ℝ) : ℝ :=
  (|qFom - qRom| / qFom) * 100

theorem scalarRelErrorPct_def (qFom qRom : ℝ) :
    scalarRelErrorPct qFom qRom = (|qFom - qRom| / qFom) * 100 := by rfl

@[simp, grind =] theorem scalarRelErrorPct_self (qFom : ℝ) :
    scalarRelErrorPct qFom qFom = 0 := by simp [scalarRelErrorPct_def]

/-- Nonnegativity of `scalarRelErrorPct` when $q_{\mathrm{FOM}} > 0$. -/
theorem scalarRelErrorPct_nonneg {qFom : ℝ} (hq : 0 < qFom) (qRom : ℝ) :
    0 ≤ scalarRelErrorPct qFom qRom := by
  rw [scalarRelErrorPct_def]; positivity

/-- Vanishing characterization of `scalarRelErrorPct` when $q_{\mathrm{FOM}} > 0$. -/
theorem scalarRelErrorPct_eq_zero_iff {qFom qRom : ℝ} (hq : 0 < qFom) :
    scalarRelErrorPct qFom qRom = 0 ↔ qRom = qFom := by
  rw [scalarRelErrorPct_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left hq.ne', abs_eq_zero, sub_eq_zero, eq_comm]

/-- Specific-heat ratio $\gamma = 7 / 5$ for diatomic air. -/
def gammaAir : ℝ := 7 / 5

theorem gammaAir_gt_one : 1 < gammaAir := by rw [gammaAir]; norm_num

/-- Primitive freestream Euler state induced by freestream density $\rho_\infty$, static pressure
$p_\infty$, sound speed $a_\infty$, Mach number $M_\infty$, and angle of attack $\alpha$ (in
degrees). -/
def freestreamPrimState (rhoInf pInf aInf mach alphaDeg : ℝ) : EulerPrimState where
  rho := rhoInf
  u := mach * aInf * Real.cos (alphaDeg * Real.pi / 180)
  v := mach * aInf * Real.sin (alphaDeg * Real.pi / 180)
  p := pInf

/-- Subsonic NACA0012 baseline freestream primitive state ($p_\infty = 101325\;\mathrm{Pa}$,
$\rho_\infty = 1.225\;\mathrm{kg/m^3}$, $a_\infty = 340.296\;\mathrm{m/s}$, $M_\infty = 0.60$,
$\alpha = 2.0^\circ$). -/
def naca0012Freestream : EulerPrimState :=
  freestreamPrimState (1225 / 1000) 101325 (340296 / 1000) (60 / 100) 2

/-- Transonic RAE2822 baseline freestream primitive state ($p_\infty = 28745\;\mathrm{Pa}$,
$\rho_\infty = 0.44\;\mathrm{kg/m^3}$, $a_\infty = 301.86\;\mathrm{m/s}$, $M_\infty = 0.734$,
$\alpha = 2.79^\circ$). -/
def rae2822Freestream : EulerPrimState :=
  freestreamPrimState (44 / 100) 28745 (30186 / 100) (734 / 1000) (279 / 100)

private lemma freestream_vel_pos {rhoInf pInf aInf mach alphaDeg : ℝ}
    (ha : 0 < aInf) (hm : 0 < mach) (hα0 : 0 < alphaDeg) (hα90 : alphaDeg < 90) :
    0 < (freestreamPrimState rhoInf pInf aInf mach alphaDeg).u ∧
      0 < (freestreamPrimState rhoInf pInf aInf mach alphaDeg).v := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad_pos : 0 < alphaDeg * Real.pi / 180 := by positivity
  have hrad_lt_half : alphaDeg * Real.pi / 180 < Real.pi / 2 := by
    have h1 : alphaDeg * Real.pi < 90 * Real.pi := mul_lt_mul_of_pos_right hα90 hpi
    linarith
  have hcos : 0 < Real.cos (alphaDeg * Real.pi / 180) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hrad_lt_half⟩
  have hsin : 0 < Real.sin (alphaDeg * Real.pi / 180) :=
    Real.sin_pos_of_pos_of_lt_pi hrad_pos (by linarith)
  exact ⟨mul_pos (mul_pos hm ha) hcos, mul_pos (mul_pos hm ha) hsin⟩

/-- Positive horizontal and vertical velocity components for `naca0012Freestream`. -/
theorem naca0012Freestream_vel_pos :
    0 < naca0012Freestream.u ∧ 0 < naca0012Freestream.v :=
  freestream_vel_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Positive horizontal and vertical velocity components for `rae2822Freestream`. -/
theorem rae2822Freestream_vel_pos :
    0 < rae2822Freestream.u ∧ 0 < rae2822Freestream.v :=
  freestream_vel_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The NACA0012 freestream benchmark satisfies `IsAdmissibleEulerState`. -/
theorem isAdmissibleEulerState_naca0012Freestream :
    IsAdmissibleEulerState naca0012Freestream :=
  ⟨by simp [naca0012Freestream, freestreamPrimState],
    naca0012Freestream_vel_pos.1.ne', naca0012Freestream_vel_pos.2.ne'⟩

/-- The RAE2822 freestream benchmark satisfies `IsAdmissibleEulerState`. -/
theorem isAdmissibleEulerState_rae2822Freestream :
    IsAdmissibleEulerState rae2822Freestream :=
  ⟨by simp [rae2822Freestream, freestreamPrimState],
    rae2822Freestream_vel_pos.1.ne', rae2822Freestream_vel_pos.2.ne'⟩

/-- The lifted NACA0012 freestream observables satisfy `IsClosedEulerObs gammaAir`. -/
theorem isClosedEulerObs_naca0012Freestream :
    IsClosedEulerObs gammaAir (eulerObservables gammaAir naca0012Freestream) :=
  isClosedEulerObs_observables gammaAir_gt_one.ne' isAdmissibleEulerState_naca0012Freestream

/-- The lifted RAE2822 freestream observables satisfy `IsClosedEulerObs gammaAir`. -/
theorem isClosedEulerObs_rae2822Freestream :
    IsClosedEulerObs gammaAir (eulerObservables gammaAir rae2822Freestream) :=
  isClosedEulerObs_observables gammaAir_gt_one.ne' isAdmissibleEulerState_rae2822Freestream

/-- Both NACA0012 and RAE2822 freestream states map into `CompressibleEuler.eulerAdmissibleSet 2`.
-/
theorem freestream_mem_admissibleSet :
    eulerPrimToCons gammaAir naca0012Freestream ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      eulerPrimToCons gammaAir rae2822Freestream ∈ CompressibleEuler.eulerAdmissibleSet 2 :=
  ⟨eulerPrimToCons_mem_admissibleSet
      (by simp [naca0012Freestream, freestreamPrimState])
      (by simp [naca0012Freestream, freestreamPrimState]) gammaAir_gt_one,
    eulerPrimToCons_mem_admissibleSet
      (by simp [rae2822Freestream, freestreamPrimState])
      (by simp [rae2822Freestream, freestreamPrimState]) gammaAir_gt_one⟩

/-- Ideal-gas consistency of `naca0012Freestream` at the inverse-design freestream temperature
$T_\infty = 288\;\mathrm{K}$ with $R_{\mathrm{gas}} = p_\infty / (\rho_\infty T_\infty)$. -/
theorem isIdealGasState_naca0012Freestream :
    IsIdealGasState (101325 / ((1225 / 1000) * 288)) 288 naca0012Freestream := by
  simp [IsIdealGasState, naca0012Freestream, freestreamPrimState]
  norm_num

end Papers.arxiv_1811_05765
