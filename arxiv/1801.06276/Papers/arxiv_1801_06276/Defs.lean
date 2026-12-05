module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Vallières, Malik Amir, "Trajectories
   of two identical particles on a plane in a constant magnetic field subject to non-Coulomb
   potentials", arXiv:1801.06276 (v1), https://arxiv.org/abs/1801.06276. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Radial
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.RadialAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

/-!
# Definitions for Planar Two-Particle Motion in a Magnetic Field

Core definitions for the classical planar system of two identical charges in a uniform
perpendicular magnetic field subject to Kreshchuk's three non-Coulomb central potentials
`V₁`, `V₂`, and `V₃`.

## Main declarations

* `Plane`, `rot90`, `symmVectorPotential`, `planarCross`: canonical Euclidean plane,
  quarter-turn rotation, symmetric-gauge magnetic vector potential, and 2D cross product.
* `twoBodyMagneticLagrangian`, `identicalMagneticLagrangian`, `cmRelEquiv`: two-particle
  magnetic Lagrangian and center-of-mass / relative change of coordinates.
* `cmMagneticLagrangian`, `relMagneticLagrangian`, `cmPolarLagrangian`, `relPolarLagrangian`,
  `cmPolarHamiltonian`, `relPolarHamiltonian`: separated Cartesian and polar Lagrangians and
  Hamiltonians.
* `magneticLength`, `cyclotronFreq`, `dimlessCmLagrangian`, `dimlessCmHamiltonian`,
  `pThetaCm`, `pThetaRel`, `relKinetic`, `relEffectivePotential`: dimensionless rescaling,
  conserved angular momenta, and effective potential.
* `pot1`, `dimlessPot1`, `effPot1`, `polyG1`, `pot2`, `dimlessPot2`, `effPot2`, `polyG2`,
  `polyG2X`, `pot3`, `dimlessPot3`, `effPot3`, `polyG3`: the three non-Coulomb potentials,
  their dimensionless effective potentials, and turning-point polynomials.

## Source correspondence

* `AmirVallieres.tex` (`arXiv:1801.06276v1`), Section II (Eqs. (1)–(6)), Section III
  (Eqs. (9)–(11)), and Section IV (Eqs. (15), (25)–(28), (42), (47), (55), (62), (67)).
-/

public section

namespace Papers.arxiv_1801_06276

open Polynomial
open scoped InnerProductSpace Polynomial

/-- The Euclidean plane `ℝ²` used for planar particle trajectories. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Quarter-turn counterclockwise rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `Plane`. -/
noncomputable def rot90 : Plane →L[ℝ] Plane :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
    ((LinearMap.toContinuousLinearMap
      ({ toFun := fun v ↦ ![-v 1, v 0]
         map_add' := fun u v ↦ by
           ext i
           fin_cases i
           · simp; ring
           · simp
         map_smul' := fun c v ↦ by
           ext i
           fin_cases i <;> simp } : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)

lemma rot90_apply (x : Plane) (i : Fin 2) :
    rot90 x i = if i = 0 then -x 1 else x 0 := by
  fin_cases i <;> simp [rot90]

@[simp]
lemma rot90_zero_coord (x : Plane) : rot90 x 0 = -x 1 := by simp [rot90_apply]

@[simp]
lemma rot90_one_coord (x : Plane) : rot90 x 1 = x 0 := by simp [rot90_apply]

@[simp]
lemma rot90_rot90 (x : Plane) : rot90 (rot90 x) = -x := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma inner_rot90_self (x : Plane) : ⟪rot90 x, x⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, rot90_zero_coord, rot90_one_coord,
    RCLike.inner_apply, conj_trivial]
  ring

@[simp]
lemma norm_rot90 (x : Plane) : ‖rot90 x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rot90_zero_coord, rot90_one_coord]
  ring

/-- The symmetric-gauge vector potential `A(r) = (B / 2) (-r₁, r₀)` for a uniform perpendicular
magnetic field `B ẑ`. -/
noncomputable def symmVectorPotential (B : ℝ) : Plane →L[ℝ] Plane :=
  (B / 2) • rot90

lemma symmVectorPotential_apply (B : ℝ) (r : Plane) :
    symmVectorPotential B r = (B / 2) • rot90 r := (rfl)

@[simp]
lemma symmVectorPotential_coord_zero (B : ℝ) (r : Plane) :
    symmVectorPotential B r 0 = -(B / 2) * r 1 := by
  simp [symmVectorPotential_apply]

@[simp]
lemma symmVectorPotential_coord_one (B : ℝ) (r : Plane) :
    symmVectorPotential B r 1 = (B / 2) * r 0 := by
  simp [symmVectorPotential_apply]

/-- The 2D scalar cross product `u₀ v₁ - u₁ v₀ = ⟪rot90 u, v⟫`. -/
noncomputable def planarCross (u v : Plane) : ℝ :=
  ⟪rot90 u, v⟫_ℝ

lemma planarCross_apply (u v : Plane) :
    planarCross u v = u 0 * v 1 - u 1 * v 0 := by
  simp only [planarCross, PiLp.inner_apply, Fin.sum_univ_two, rot90_zero_coord,
    rot90_one_coord, RCLike.inner_apply, conj_trivial]
  ring

lemma planarCross_eq_tauCeti_angularMomentum (u v : Plane) :
    planarCross u v =
      TauCeti.angularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) (u, v) := by
  simp [planarCross_apply, TauCeti.angularMomentum_apply, EuclideanSpace.inner_single_right]

/-- Polar point `r (cos θ, sin θ)` in `Plane`. -/
noncomputable def polarPoint (r θ : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ]

@[simp]
lemma polarPoint_zero (r θ : ℝ) : polarPoint r θ 0 = r * Real.cos θ := (rfl)

@[simp]
lemma polarPoint_one (r θ : ℝ) : polarPoint r θ 1 = r * Real.sin θ := (rfl)

@[simp]
lemma norm_sq_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [polarPoint_zero, polarPoint_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-! ### Section II: Two-particle magnetic Lagrangian and CM/relative separation -/

/-- The general two-particle planar magnetic Lagrangian (Eq. (1)). -/
noncomputable def twoBodyMagneticLagrangian (m₁ m₂ q₁ q₂ c B : ℝ) (V : ℝ → ℝ)
    (x : (Plane × Plane) × (Plane × Plane)) : ℝ :=
  (m₁ / 2) * ‖x.2.1‖ ^ 2 + (m₂ / 2) * ‖x.2.2‖ ^ 2 +
    (q₁ / c) * ⟪symmVectorPotential B x.1.1, x.2.1⟫_ℝ +
    (q₂ / c) * ⟪symmVectorPotential B x.1.2, x.2.2⟫_ℝ -
    V ‖x.1.2 - x.1.1‖

lemma twoBodyMagneticLagrangian_apply (m₁ m₂ q₁ q₂ c B : ℝ) (V : ℝ → ℝ)
    (ρ₁ ρ₂ v₁ v₂ : Plane) :
    twoBodyMagneticLagrangian m₁ m₂ q₁ q₂ c B V ((ρ₁, ρ₂), (v₁, v₂)) =
      (m₁ / 2) * ‖v₁‖ ^ 2 + (m₂ / 2) * ‖v₂‖ ^ 2 +
        (q₁ / c) * ⟪symmVectorPotential B ρ₁, v₁⟫_ℝ +
        (q₂ / c) * ⟪symmVectorPotential B ρ₂, v₂⟫_ℝ -
        V ‖ρ₂ - ρ₁‖ := (rfl)

/-- Identical-particle planar magnetic Lagrangian in Gaussian units with `c = 1` (Eq. (2)). -/
noncomputable def identicalMagneticLagrangian (m q B : ℝ) (V : ℝ → ℝ)
    (x : (Plane × Plane) × (Plane × Plane)) : ℝ :=
  twoBodyMagneticLagrangian m m q q 1 B V x

lemma identicalMagneticLagrangian_apply (m q B : ℝ) (V : ℝ → ℝ) (ρ₁ ρ₂ v₁ v₂ : Plane) :
    identicalMagneticLagrangian m q B V ((ρ₁, ρ₂), (v₁, v₂)) =
      (m / 2) * ‖v₁‖ ^ 2 + (m / 2) * ‖v₂‖ ^ 2 +
        q * ⟪symmVectorPotential B ρ₁, v₁⟫_ℝ +
        q * ⟪symmVectorPotential B ρ₂, v₂⟫_ℝ -
        V ‖ρ₂ - ρ₁‖ := by
  simp [identicalMagneticLagrangian, twoBodyMagneticLagrangian_apply]

/-- Linear equivalence sending `(ρ₁, ρ₂)` to `(R, ρ) = ((ρ₁ + ρ₂)/2, ρ₂ - ρ₁)`. -/
noncomputable def cmRelEquiv : (Plane × Plane) ≃ₗ[ℝ] (Plane × Plane) where
  toFun x := (((1 / 2 : ℝ) • (x.1 + x.2)), x.2 - x.1)
  invFun y := (y.1 - (1 / 2 : ℝ) • y.2, y.1 + (1 / 2 : ℝ) • y.2)
  left_inv x := Prod.ext (PiLp.ext fun i ↦ by simp; ring) (PiLp.ext fun i ↦ by simp; ring)
  right_inv y := Prod.ext (PiLp.ext fun i ↦ by simp; ring) (PiLp.ext fun i ↦ by simp; ring)
  map_add' x y := Prod.ext (PiLp.ext fun i ↦ by simp; ring) (PiLp.ext fun i ↦ by simp; ring)
  map_smul' c x := Prod.ext (PiLp.ext fun i ↦ by simp; ring) (PiLp.ext fun i ↦ by simp; ring)

@[simp]
lemma cmRelEquiv_apply (ρ₁ ρ₂ : Plane) :
    cmRelEquiv (ρ₁, ρ₂) = ((1 / 2 : ℝ) • (ρ₁ + ρ₂), ρ₂ - ρ₁) := (rfl)

@[simp]
lemma cmRelEquiv_symm_apply (R ρ : Plane) :
    cmRelEquiv.symm (R, ρ) = (R - (1 / 2 : ℝ) • ρ, R + (1 / 2 : ℝ) • ρ) := (rfl)

/-- Cartesian center-of-mass magnetic Lagrangian `m ‖V_cm‖² + q B (R × V_cm)`. -/
noncomputable def cmMagneticLagrangian (m q B : ℝ) (x : Plane × Plane) : ℝ :=
  m * ‖x.2‖ ^ 2 + q * B * planarCross x.1 x.2

lemma cmMagneticLagrangian_apply (m q B : ℝ) (R Vcm : Plane) :
    cmMagneticLagrangian m q B (R, Vcm) = m * ‖Vcm‖ ^ 2 + q * B * planarCross R Vcm := (rfl)

/-- Cartesian relative-motion magnetic Lagrangian `(m/4) ‖v‖² + (qB/4) (ρ × v) - V(‖ρ‖)`. -/
noncomputable def relMagneticLagrangian (m q B : ℝ) (V : ℝ → ℝ) (x : Plane × Plane) : ℝ :=
  (m / 4) * ‖x.2‖ ^ 2 + (q * B / 4) * planarCross x.1 x.2 - V ‖x.1‖

lemma relMagneticLagrangian_apply (m q B : ℝ) (V : ℝ → ℝ) (ρ v : Plane) :
    relMagneticLagrangian m q B V (ρ, v) =
      (m / 4) * ‖v‖ ^ 2 + (q * B / 4) * planarCross ρ v - V ‖ρ‖ := (rfl)

/-- Polar center-of-mass Lagrangian (Eq. (3)). -/
noncomputable def cmPolarLagrangian (m q B R R' θ' : ℝ) : ℝ :=
  m * (R' ^ 2 + R ^ 2 * θ' ^ 2) + q * B * R ^ 2 * θ'

lemma cmPolarLagrangian_def (m q B R R' θ' : ℝ) :
    cmPolarLagrangian m q B R R' θ' =
      m * (R' ^ 2 + R ^ 2 * θ' ^ 2) + q * B * R ^ 2 * θ' := (rfl)

/-- Polar relative-motion Lagrangian (Eq. (4)). -/
noncomputable def relPolarLagrangian (m q B : ℝ) (V : ℝ → ℝ) (ρ ρ' θ' : ℝ) : ℝ :=
  (m / 4) * (ρ' ^ 2 + ρ ^ 2 * θ' ^ 2) + (q * B / 4) * ρ ^ 2 * θ' - V ρ

lemma relPolarLagrangian_def (m q B : ℝ) (V : ℝ → ℝ) (ρ ρ' θ' : ℝ) :
    relPolarLagrangian m q B V ρ ρ' θ' =
      (m / 4) * (ρ' ^ 2 + ρ ^ 2 * θ' ^ 2) + (q * B / 4) * ρ ^ 2 * θ' - V ρ := (rfl)

/-- Polar center-of-mass Hamiltonian (Eq. (5)) in terms of `(R, p_R, p_θ^cm)`. -/
noncomputable def cmPolarHamiltonian (m q B R pR pθ : ℝ) : ℝ :=
  pθ ^ 2 / (4 * m * R ^ 2) + pR ^ 2 / (4 * m) -
    q * B * pθ / (2 * m) + q ^ 2 * B ^ 2 * R ^ 2 / (4 * m)

lemma cmPolarHamiltonian_def (m q B R pR pθ : ℝ) :
    cmPolarHamiltonian m q B R pR pθ =
      pθ ^ 2 / (4 * m * R ^ 2) + pR ^ 2 / (4 * m) -
        q * B * pθ / (2 * m) + q ^ 2 * B ^ 2 * R ^ 2 / (4 * m) := (rfl)

/-- Polar relative-motion Hamiltonian (Eq. (6)) in terms of `(ρ, p_ρ, p_θ^rel)`. -/
noncomputable def relPolarHamiltonian (m q B : ℝ) (V : ℝ → ℝ) (ρ pρ pθ : ℝ) : ℝ :=
  pθ ^ 2 / (m * ρ ^ 2) + pρ ^ 2 / m -
    q * B * pθ / (2 * m) + q ^ 2 * B ^ 2 * ρ ^ 2 / (16 * m) + V ρ

lemma relPolarHamiltonian_def (m q B : ℝ) (V : ℝ → ℝ) (ρ pρ pθ : ℝ) :
    relPolarHamiltonian m q B V ρ pρ pθ =
      pθ ^ 2 / (m * ρ ^ 2) + pρ ^ 2 / m -
        q * B * pθ / (2 * m) + q ^ 2 * B ^ 2 * ρ ^ 2 / (16 * m) + V ρ := (rfl)

/-! ### Section III & IV: Dimensionless rescaling and general effective potential -/

/-- Magnetic length scale `ℓ_B = (m / B²)^(1/3)`. -/
noncomputable def magneticLength (m B : ℝ) : ℝ :=
  (m / B ^ 2) ^ ((1 : ℝ) / 3)

lemma magneticLength_def (m B : ℝ) :
    magneticLength m B = (m / B ^ 2) ^ ((1 : ℝ) / 3) := (rfl)

/-- Cyclotron frequency `ω_c = q B / m`. -/
noncomputable def cyclotronFreq (q m B : ℝ) : ℝ :=
  q * B / m

lemma cyclotronFreq_def (q m B : ℝ) :
    cyclotronFreq q m B = q * B / m := (rfl)

/-- Dimensionless center-of-mass Lagrangian (Eq. (9)), where `dθ = θ̇ / ω_c`. -/
noncomputable def dimlessCmLagrangian (ξ ξ' dθ : ℝ) : ℝ :=
  ξ ^ 2 * (dθ ^ 2 + dθ) + ξ' ^ 2

lemma dimlessCmLagrangian_def (ξ ξ' dθ : ℝ) :
    dimlessCmLagrangian ξ ξ' dθ = ξ ^ 2 * (dθ ^ 2 + dθ) + ξ' ^ 2 := (rfl)

/-- Dimensionless center-of-mass canonical angular momentum (Eq. (11)). -/
noncomputable def pThetaCm (ξ dθ : ℝ) : ℝ :=
  2 * ξ ^ 2 * (dθ + 1 / 2)

lemma pThetaCm_def (ξ dθ : ℝ) :
    pThetaCm ξ dθ = 2 * ξ ^ 2 * (dθ + 1 / 2) := (rfl)

/-- Dimensionless center-of-mass Hamiltonian (Eq. (10)). -/
noncomputable def dimlessCmHamiltonian (ξ ξ' pθ : ℝ) : ℝ :=
  (pθ / ξ - ξ) ^ 2 / 4 + ξ' ^ 2

lemma dimlessCmHamiltonian_def (ξ ξ' pθ : ℝ) :
    dimlessCmHamiltonian ξ ξ' pθ = (pθ / ξ - ξ) ^ 2 / 4 + ξ' ^ 2 := (rfl)

/-- Dimensionless relative canonical angular momentum (Eq. (22)). -/
noncomputable def pThetaRel (γ dθ : ℝ) : ℝ :=
  (γ ^ 2 / 2) * (dθ + 1 / 2)

lemma pThetaRel_def (γ dθ : ℝ) :
    pThetaRel γ dθ = (γ ^ 2 / 2) * (dθ + 1 / 2) := (rfl)

/-- Dimensionless relative Lagrangian for a dimensionless potential `V`. -/
noncomputable def dimlessRelLagrangian (V : ℝ → ℝ) (γ γ' dθ : ℝ) : ℝ :=
  (γ' ^ 2 + γ ^ 2 * (dθ ^ 2 + dθ)) / 4 - V γ

lemma dimlessRelLagrangian_def (V : ℝ → ℝ) (γ γ' dθ : ℝ) :
    dimlessRelLagrangian V γ γ' dθ = (γ' ^ 2 + γ ^ 2 * (dθ ^ 2 + dθ)) / 4 - V γ := (rfl)

/-- Dimensionless relative Hamiltonian in terms of `(γ, γ̇, θ̇/ω_c)`. -/
noncomputable def dimlessRelHamiltonian (V : ℝ → ℝ) (γ γ' dθ : ℝ) : ℝ :=
  (γ' ^ 2 + γ ^ 2 * dθ ^ 2) / 4 + V γ

lemma dimlessRelHamiltonian_def (V : ℝ → ℝ) (γ γ' dθ : ℝ) :
    dimlessRelHamiltonian V γ γ' dθ = (γ' ^ 2 + γ ^ 2 * dθ ^ 2) / 4 + V γ := (rfl)

/-- Total dimensionless relative kinetic energy `T_tot(γ̇, γ) = γ̇²/4 + (p_θ^rel/γ - γ/4)²`
(Eq. (26)). -/
noncomputable def relKinetic (pθ γ γ' : ℝ) : ℝ :=
  γ' ^ 2 / 4 + (pθ / γ - γ / 4) ^ 2

lemma relKinetic_def (pθ γ γ' : ℝ) :
    relKinetic pθ γ γ' = γ' ^ 2 / 4 + (pθ / γ - γ / 4) ^ 2 := (rfl)

/-- Dimensionless effective potential `V_eff(γ) = (p_θ^rel/γ - γ/4)² + V(γ)` (Eq. (28)). -/
noncomputable def relEffectivePotential (V : ℝ → ℝ) (pθ γ : ℝ) : ℝ :=
  (pθ / γ - γ / 4) ^ 2 + V γ

lemma relEffectivePotential_def (V : ℝ → ℝ) (pθ γ : ℝ) :
    relEffectivePotential V pθ γ = (pθ / γ - γ / 4) ^ 2 + V γ := (rfl)

/-- Bridge to `TauCeti.effectivePotential` for effective mass `1 / 2` and centrifugal plus
magnetic confinement potential `r ↦ r² / 16 - p_θ / 2 + V r`. -/
lemma relEffectivePotential_eq_tauCeti_effectivePotential (V : ℝ → ℝ) {pθ γ : ℝ} (hγ : γ ≠ 0) :
    relEffectivePotential V pθ γ =
      TauCeti.effectivePotential (1 / 2) pθ (fun r ↦ r ^ 2 / 16 - pθ / 2 + V r) γ := by
  rw [relEffectivePotential_def, TauCeti.effectivePotential_apply]
  field_simp
  ring

/-! ### Section IV: The Three Potentials `V₁`, `V₂`, `V₃` -/

/-- First potential `V₁(ρ) = a/ρ + b/ρ² + c ρ + d ρ²` (Eq. (15)). -/
noncomputable def pot1 (a b c d ρ : ℝ) : ℝ :=
  a / ρ + b / ρ ^ 2 + c * ρ + d * ρ ^ 2

lemma pot1_def (a b c d ρ : ℝ) :
    pot1 a b c d ρ = a / ρ + b / ρ ^ 2 + c * ρ + d * ρ ^ 2 := (rfl)

/-- Dimensionless first potential `V₁(γ) = 1/γ + B/γ² + Γ γ + Δ γ²` (Eq. (17)). -/
noncomputable def dimlessPot1 (B Γ Δ γ : ℝ) : ℝ :=
  1 / γ + B / γ ^ 2 + Γ * γ + Δ * γ ^ 2

lemma dimlessPot1_def (B Γ Δ γ : ℝ) :
    dimlessPot1 B Γ Δ γ = 1 / γ + B / γ ^ 2 + Γ * γ + Δ * γ ^ 2 := (rfl)

/-- Effective potential for `V₁` (Eqs. (23), (28)). -/
noncomputable def effPot1 (B Γ Δ pθ γ : ℝ) : ℝ :=
  relEffectivePotential (dimlessPot1 B Γ Δ) pθ γ

lemma effPot1_def (B Γ Δ pθ γ : ℝ) :
    effPot1 B Γ Δ pθ γ = (pθ / γ - γ / 4) ^ 2 + (1 / γ + B / γ ^ 2 + Γ * γ + Δ * γ ^ 2) :=
  (rfl)

/-- Turning-point quartic polynomial `G₁(γ)` (Eq. (25)). -/
noncomputable def polyG1 (B Γ Δ pθ H : ℝ) : ℝ[X] :=
  C (-1 - 16 * Δ) * X ^ 4 + C (-16 * Γ) * X ^ 3 +
    C (16 * H + 8 * pθ) * X ^ 2 + C (-16) * X + C (-16 * B - 16 * pθ ^ 2)

lemma polyG1_def (B Γ Δ pθ H : ℝ) :
    polyG1 B Γ Δ pθ H =
      C (-1 - 16 * Δ) * X ^ 4 + C (-16 * Γ) * X ^ 3 +
        C (16 * H + 8 * pθ) * X ^ 2 + C (-16) * X + C (-16 * B - 16 * pθ ^ 2) := (rfl)

@[simp]
lemma polyG1_eval (B Γ Δ pθ H γ : ℝ) :
    (polyG1 B Γ Δ pθ H).eval γ =
      (-1 - 16 * Δ) * γ ^ 4 + (-16 * Γ) * γ ^ 3 +
        (16 * H + 8 * pθ) * γ ^ 2 + (-16) * γ + (-16 * B - 16 * pθ ^ 2) := by
  simp [polyG1_def]

/-- Second potential `V₂(ρ) = a/ρ² + b ρ² + c ρ⁴ + d ρ⁶` (Eq. (42)). -/
noncomputable def pot2 (a b c d ρ : ℝ) : ℝ :=
  a / ρ ^ 2 + b * ρ ^ 2 + c * ρ ^ 4 + d * ρ ^ 6

lemma pot2_def (a b c d ρ : ℝ) :
    pot2 a b c d ρ = a / ρ ^ 2 + b * ρ ^ 2 + c * ρ ^ 4 + d * ρ ^ 6 := (rfl)

/-- Dimensionless second potential `V₂(γ) = A/γ² + B γ² + Γ γ⁴ + Δ γ⁶`
(Eq. (44)). -/
noncomputable def dimlessPot2 (A B Γ Δ γ : ℝ) : ℝ :=
  A / γ ^ 2 + B * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6

lemma dimlessPot2_def (A B Γ Δ γ : ℝ) :
    dimlessPot2 A B Γ Δ γ = A / γ ^ 2 + B * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6 := (rfl)

/-- Effective potential for `V₂`. -/
noncomputable def effPot2 (A B Γ Δ pθ γ : ℝ) : ℝ :=
  relEffectivePotential (dimlessPot2 A B Γ Δ) pθ γ

lemma effPot2_def (A B Γ Δ pθ γ : ℝ) :
    effPot2 A B Γ Δ pθ γ =
      (pθ / γ - γ / 4) ^ 2 + (A / γ ^ 2 + B * γ ^ 2 + Γ * γ ^ 4 + Δ * γ ^ 6) := (rfl)

/-- Reduced quartic turning-point polynomial `G₂(X)` in `X = γ²` (Eq. (55)). -/
noncomputable def polyG2X (A B Γ Δ pθ H : ℝ) : ℝ[X] :=
  C (-16 * Δ) * X ^ 4 + C (-16 * Γ) * X ^ 3 +
    C (-1 - 16 * B) * X ^ 2 + C (16 * H + 8 * pθ) * X + C (-16 * A - 16 * pθ ^ 2)

lemma polyG2X_def (A B Γ Δ pθ H : ℝ) :
    polyG2X A B Γ Δ pθ H =
      C (-16 * Δ) * X ^ 4 + C (-16 * Γ) * X ^ 3 +
        C (-1 - 16 * B) * X ^ 2 + C (16 * H + 8 * pθ) * X + C (-16 * A - 16 * pθ ^ 2) := (rfl)

@[simp]
lemma polyG2X_eval (A B Γ Δ pθ H u : ℝ) :
    (polyG2X A B Γ Δ pθ H).eval u =
      (-16 * Δ) * u ^ 4 + (-16 * Γ) * u ^ 3 +
        (-1 - 16 * B) * u ^ 2 + (16 * H + 8 * pθ) * u + (-16 * A - 16 * pθ ^ 2) := by
  simp [polyG2X_def]

/-- Degree-8 turning-point polynomial `G₂(γ)` (Eq. (47)). -/
noncomputable def polyG2 (A B Γ Δ pθ H : ℝ) : ℝ[X] :=
  C (-16 * Δ) * X ^ 8 + C (-16 * Γ) * X ^ 6 +
    C (-1 - 16 * B) * X ^ 4 + C (16 * H + 8 * pθ) * X ^ 2 + C (-16 * A - 16 * pθ ^ 2)

lemma polyG2_def (A B Γ Δ pθ H : ℝ) :
    polyG2 A B Γ Δ pθ H =
      C (-16 * Δ) * X ^ 8 + C (-16 * Γ) * X ^ 6 +
        C (-1 - 16 * B) * X ^ 4 + C (16 * H + 8 * pθ) * X ^ 2 + C (-16 * A - 16 * pθ ^ 2) :=
  (rfl)

@[simp]
lemma polyG2_eval (A B Γ Δ pθ H γ : ℝ) :
    (polyG2 A B Γ Δ pθ H).eval γ =
      (-16 * Δ) * γ ^ 8 + (-16 * Γ) * γ ^ 6 +
        (-1 - 16 * B) * γ ^ 4 + (16 * H + 8 * pθ) * γ ^ 2 + (-16 * A - 16 * pθ ^ 2) := by
  simp [polyG2_def]

lemma polyG2_eval_eq_polyG2X_eval_sq (A B Γ Δ pθ H γ : ℝ) :
    (polyG2 A B Γ Δ pθ H).eval γ = (polyG2X A B Γ Δ pθ H).eval (γ ^ 2) := by
  simp only [polyG2_eval, polyG2X_eval]
  ring

/-- Third potential `V₃(ρ) = a/ρ⁴ + b/ρ³ + c/ρ² + d/ρ - e ρ²` (Eq. (62)). -/
noncomputable def pot3 (a b c d e ρ : ℝ) : ℝ :=
  a / ρ ^ 4 + b / ρ ^ 3 + c / ρ ^ 2 + d / ρ - e * ρ ^ 2

lemma pot3_def (a b c d e ρ : ℝ) :
    pot3 a b c d e ρ = a / ρ ^ 4 + b / ρ ^ 3 + c / ρ ^ 2 + d / ρ - e * ρ ^ 2 := (rfl)

/-- Dimensionless third potential `V₃(γ) = A/γ⁴ + B/γ³ + Γ/γ² + Δ/γ - E γ²`
(Eq. (64)). -/
noncomputable def dimlessPot3 (A B Γ Δ E γ : ℝ) : ℝ :=
  A / γ ^ 4 + B / γ ^ 3 + Γ / γ ^ 2 + Δ / γ - E * γ ^ 2

lemma dimlessPot3_def (A B Γ Δ E γ : ℝ) :
    dimlessPot3 A B Γ Δ E γ = A / γ ^ 4 + B / γ ^ 3 + Γ / γ ^ 2 + Δ / γ - E * γ ^ 2 := (rfl)

/-- Effective potential for `V₃` (Eq. (68)). -/
noncomputable def effPot3 (A B Γ Δ E pθ γ : ℝ) : ℝ :=
  relEffectivePotential (dimlessPot3 A B Γ Δ E) pθ γ

lemma effPot3_def (A B Γ Δ E pθ γ : ℝ) :
    effPot3 A B Γ Δ E pθ γ =
      (pθ / γ - γ / 4) ^ 2 + (A / γ ^ 4 + B / γ ^ 3 + Γ / γ ^ 2 + Δ / γ - E * γ ^ 2) := (rfl)

/-- Turning-point sextic polynomial `G₃(γ)` (Eq. (67)). -/
noncomputable def polyG3 (A B Γ Δ E pθ H : ℝ) : ℝ[X] :=
  C (16 * E - 1) * X ^ 6 + C (8 * pθ + 16 * H) * X ^ 4 +
    C (-16 * Δ) * X ^ 3 + C (-16 * Γ - 16 * pθ ^ 2) * X ^ 2 + C (-16 * B) * X + C (-16 * A)

lemma polyG3_def (A B Γ Δ E pθ H : ℝ) :
    polyG3 A B Γ Δ E pθ H =
      C (16 * E - 1) * X ^ 6 + C (8 * pθ + 16 * H) * X ^ 4 +
        C (-16 * Δ) * X ^ 3 + C (-16 * Γ - 16 * pθ ^ 2) * X ^ 2 + C (-16 * B) * X + C (-16 * A) :=
  (rfl)

@[simp]
lemma polyG3_eval (A B Γ Δ E pθ H γ : ℝ) :
    (polyG3 A B Γ Δ E pθ H).eval γ =
      (16 * E - 1) * γ ^ 6 + (8 * pθ + 16 * H) * γ ^ 4 +
        (-16 * Δ) * γ ^ 3 + (-16 * Γ - 16 * pθ ^ 2) * γ ^ 2 + (-16 * B) * γ + (-16 * A) := by
  simp [polyG3_def]

end Papers.arxiv_1801_06276
