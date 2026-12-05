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

public import Papers.arxiv_1801_06276.Defs
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Separation of Variables, Central Motion, and Radial Quadrature

Formalizes Sections II and III of Vallières–Amir (`arXiv:1801.06276v1`), together with the
shared radial quadrature, periodicity, boundedness, and Descartes sign-variation machinery used
for the three non-Coulomb potentials in Section IV.

## Main declarations

* `identicalMagneticLagrangian_eq_cm_add_rel`, `cmMagneticLagrangian_polar`,
  `relMagneticLagrangian_polar`: exact center-of-mass / relative separation in Cartesian and
  polar coordinates (Eqs. (1)–(4)).
* `cmMagneticLagrangian_legendreMap`, `cmMagneticLagrangian_legendreHamiltonian`,
  `cmPolarHamiltonian_eq_kinetic`, `relMagneticLagrangian_legendreMap`,
  `relMagneticLagrangian_legendreHamiltonian`, `relPolarHamiltonian_eq_energy`: Legendre
  transformations via `TauCeti.linearLegendreMap` and `TauCeti.legendreHamiltonian`
  (Eqs. (5)–(6)).
* `cm_lorentz_of_eulerLagrange`, `cm_polar_newton_eqs`, `cm_dimless_polar_newton_eqs`,
  `dimless_scale_identity`, `cmPolarLagrangian_dimless_scaling`, `pThetaCm_hasDerivAt_zero`,
  `dimlessCmHamiltonian_add_pThetaCm_nonneg`, `dimlessCmHamiltonian_eq_kinetic`,
  `cm_circular_trajectory`: center-of-mass Newton equations, dimensionless rescaling, angular
  momentum conservation, and exact cyclotron circular orbit (Eqs. (7)–(14)).
* `pThetaRel_hasDerivAt_zero`, `dimlessRelHamiltonian_eq_effPot`, `rel_apsidal_integral_eq`,
  `planar_periodic_orbit_iff_rational`, `bounded_orbit_of_effectivePotential_tendsto`: conserved
  relative angular momentum, effective-potential decomposition, radial quadrature formula,
  periodic-orbit commensurability criterion, and turning-point energy confinement.
* `signVariations_five_neg_neg_le_two`, `signVariations_five_repaired_le_two`,
  `signVariations_seven_neg_ends_le_four`: coefficient sign-variation bounds for `G₁`, `G₂(X)`,
  and `G₃`.

## Source correspondence

* `AmirVallieres.tex` (`arXiv:1801.06276v1`), Section II (Eqs. (1)–(6)), Section III
  (Eqs. (7)–(14)), and Section IV quadrature/boundedness.
-/

public section

namespace Papers.arxiv_1801_06276

open Filter MeasureTheory Polynomial Set
open scoped InnerProductSpace Real Topology

private lemma planarCross_eq_inner (u v : Plane) : planarCross u v = ⟪rot90 u, v⟫_ℝ := by
  rw [planarCross_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [rot90_zero_coord, rot90_one_coord, RCLike.inner_apply, conj_trivial]
  ring

/-! ### Section II: Coordinate separation and polar expressions -/

/-- Exact separation of the identical-particle magnetic Lagrangian under `cmRelEquiv` into
center-of-mass and relative parts (Eqs. (2)–(4)). -/
theorem identicalMagneticLagrangian_eq_cm_add_rel (m q B : ℝ) (V : ℝ → ℝ)
    (R ρ Vcm v : Plane) :
    identicalMagneticLagrangian m q B V (cmRelEquiv.symm (R, ρ), cmRelEquiv.symm (Vcm, v)) =
      cmMagneticLagrangian m q B (R, Vcm) + relMagneticLagrangian m q B V (ρ, v) := by
  rw [identicalMagneticLagrangian_apply, cmRelEquiv_symm_apply, cmRelEquiv_symm_apply,
    cmMagneticLagrangian_apply, relMagneticLagrangian_apply, planarCross_apply, planarCross_apply]
  have hrel : (R + (1 / 2 : ℝ) • ρ) - (R - (1 / 2 : ℝ) • ρ) = ρ := by module
  rw [hrel, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, Fin.sum_univ_two, symmVectorPotential_coord_zero,
    symmVectorPotential_coord_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Planar velocity vector `r' e_r(θ) + (r θ') e_θ(θ)` associated with polar curves `(r, θ)`. -/
noncomputable def polarVelocity (r r' θ θ' : ℝ) : Plane :=
  r' • polarPoint 1 θ + (r * θ') • rot90 (polarPoint 1 θ)

lemma polarVelocity_zero (r r' θ θ' : ℝ) :
    polarVelocity r r' θ θ' 0 = r' * Real.cos θ - r * θ' * Real.sin θ := by
  simp only [polarVelocity, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarPoint_zero,
    rot90_zero_coord, polarPoint_one, one_mul]
  ring

lemma polarVelocity_one (r r' θ θ' : ℝ) :
    polarVelocity r r' θ θ' 1 = r' * Real.sin θ + r * θ' * Real.cos θ := by
  simp only [polarVelocity, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarPoint_one,
    rot90_one_coord, polarPoint_zero, one_mul]

/-- Time derivative of a planar curve in polar coordinates `(r(t), θ(t))`. -/
theorem hasDerivAt_polarPoint {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ polarPoint (r s) (θ s)) (polarVelocity (r t) r' (θ t) θ') t := by
  have h0 : HasDerivAt (fun s ↦ polarPoint (r s) (θ s) 0)
      (r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t)) t := by
    have hd := hr.mul ((Real.hasDerivAt_cos (θ t)).comp t hθ)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, polarPoint_zero])).congr_deriv ?_
    dsimp [Function.comp_apply]
    ring
  have h1 : HasDerivAt (fun s ↦ polarPoint (r s) (θ s) 1)
      (r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t)) t := by
    have hd := hr.mul ((Real.hasDerivAt_sin (θ t)).comp t hθ)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, polarPoint_one])).congr_deriv ?_
    dsimp [Function.comp_apply]
    ring
  let e : Plane ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have he : HasDerivAt (fun s ↦ e (polarPoint (r s) (θ s)))
      (e (polarVelocity (r t) r' (θ t) θ')) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [e, polarVelocity_zero] using h0
    · simpa [e, polarVelocity_one] using h1
  have hcomp := e.symm.hasFDerivAt.comp_hasDerivAt t he
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp
  · simp

/-- Squared Euclidean speed in polar coordinates: `‖v‖² = r'² + r² θ'²`. -/
theorem norm_sq_polarVelocity (r r' θ θ' : ℝ) :
    ‖polarVelocity r r' θ θ'‖ ^ 2 = r' ^ 2 + r ^ 2 * θ' ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, polarVelocity_zero, polarVelocity_one]
  linear_combination (r' ^ 2 + r ^ 2 * θ' ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Planar cross product `r × v` in polar coordinates equals `r² θ'`. -/
theorem planarCross_polarPoint_polarVelocity (r r' θ θ' : ℝ) :
    planarCross (polarPoint r θ) (polarVelocity r r' θ θ') = r ^ 2 * θ' := by
  rw [planarCross_apply, polarPoint_zero, polarPoint_one, polarVelocity_zero, polarVelocity_one]
  linear_combination r ^ 2 * θ' * Real.cos_sq_add_sin_sq θ

/-- Center-of-mass magnetic Lagrangian in polar coordinates (Eq. (3)). -/
theorem cmMagneticLagrangian_polar (m q B R R' θ θ' : ℝ) :
    cmMagneticLagrangian m q B (polarPoint R θ, polarVelocity R R' θ θ') =
      cmPolarLagrangian m q B R R' θ' := by
  rw [cmMagneticLagrangian_apply, norm_sq_polarVelocity, planarCross_polarPoint_polarVelocity,
    cmPolarLagrangian_def]
  ring

/-- Relative magnetic Lagrangian in polar coordinates for `0 ≤ ρ` (Eq. (4)). -/
theorem relMagneticLagrangian_polar (m q B : ℝ) (V : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ρ' θ θ' : ℝ) :
    relMagneticLagrangian m q B V (polarPoint ρ θ, polarVelocity ρ ρ' θ θ') =
      relPolarLagrangian m q B V ρ ρ' θ' := by
  have hnorm : ‖polarPoint ρ θ‖ = ρ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ, norm_sq_polarPoint]
  rw [relMagneticLagrangian_apply, norm_sq_polarVelocity, planarCross_polarPoint_polarVelocity,
    hnorm, relPolarLagrangian_def]
  ring

/-! ### Legendre transform and Hamiltonians (`TauCeti.EulerLagrange`) -/

/-- The `TauCeti.linearLegendreMap` of the center-of-mass magnetic Lagrangian. -/
theorem cmMagneticLagrangian_legendreMap (m q B : ℝ) (R Vcm : Plane) :
    TauCeti.linearLegendreMap (cmMagneticLagrangian m q B) (R, Vcm) =
      (R, (2 * m) • innerSL ℝ Vcm + (q * B) • innerSL ℝ (rot90 R)) := by
  apply Prod.ext
  · exact TauCeti.linearLegendreMap_fst _ _
  · rw [TauCeti.linearLegendreMap_snd]
    have hkin : HasFDerivAt (fun v : Plane ↦ m * ‖v‖ ^ 2) ((2 * m) • innerSL ℝ Vcm) Vcm := by
      have h := (hasStrictFDerivAt_norm_sq Vcm).hasFDerivAt.const_mul m
      refine h.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    have hmag : HasFDerivAt (fun v : Plane ↦ q * B * planarCross R v)
        ((q * B) • innerSL ℝ (rot90 R)) Vcm := by
      let L : Plane →L[ℝ] ℝ := (q * B) • innerSL ℝ (rot90 R)
      refine L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
      simp [L, planarCross_eq_inner]
    exact ((hkin.add hmag).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ by simp [cmMagneticLagrangian_apply])).fderiv

/-- Inverse Legendre map recovering velocity from `(R, p)` for `m ≠ 0`. -/
theorem cmMagneticLagrangian_legendreMap_inverse {m : ℝ} (hm : m ≠ 0) (q B : ℝ)
    (R : Plane) (p : StrongDual ℝ Plane) :
    TauCeti.linearLegendreMap (cmMagneticLagrangian m q B)
        (R, (1 / (2 * m)) • ((InnerProductSpace.toDual ℝ Plane).symm p - (q * B) • rot90 R)) =
      (R, p) := by
  rw [cmMagneticLagrangian_legendreMap]
  congr 1
  ext δ
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, innerSL_apply_apply, inner_smul_left, inner_sub_left,
    InnerProductSpace.toDual_symm_apply, RCLike.conj_to_real]
  field_simp [hm]
  ring

/-- `TauCeti.legendreHamiltonian` for `cmMagneticLagrangian` equals `‖p♯ - q B J(R)‖² / (4 m)` on
phase space (Eq. (5)). -/
theorem cmMagneticLagrangian_legendreHamiltonian {m : ℝ} (hm : m ≠ 0) (q B : ℝ)
    (z : Plane × StrongDual ℝ Plane) :
    TauCeti.legendreHamiltonian (cmMagneticLagrangian m q B)
        (fun y ↦
          (1 / (2 * m)) • ((InnerProductSpace.toDual ℝ Plane).symm y.2 - (q * B) • rot90 y.1))
        z =
      ‖(InnerProductSpace.toDual ℝ Plane).symm z.2 - (q * B) • rot90 z.1‖ ^ 2 / (4 * m) := by
  rw [TauCeti.legendreHamiltonian_apply, cmMagneticLagrangian_apply]
  set u := (InnerProductSpace.toDual ℝ Plane).symm z.2 - (q * B) • rot90 z.1
  have hz : z.2 u = ⟪u, u⟫_ℝ + q * B * planarCross z.1 u := by
    have h1 : z.2 u = ⟪(InnerProductSpace.toDual ℝ Plane).symm z.2, u⟫_ℝ := by
      rw [← InnerProductSpace.toDual_symm_apply]
    rw [h1, show (InnerProductSpace.toDual ℝ Plane).symm z.2 = u + (q * B) • rot90 z.1 by
      simp [u], inner_add_left, inner_smul_left, RCLike.conj_to_real, planarCross_eq_inner]
  have hsmul : ‖(1 / (2 * m)) • u‖ ^ 2 = ⟪u, u⟫_ℝ / (4 * m ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hcross : planarCross z.1 ((1 / (2 * m)) • u) = planarCross z.1 u / (2 * m) := by
    simp only [planarCross_eq_inner, inner_smul_right]
    ring
  rw [ContinuousLinearMap.map_smul, hz, hsmul, hcross, real_inner_self_eq_norm_sq u]
  simp only [smul_eq_mul]
  field_simp [hm]
  ring

/-- Along a polar motion `(R, R', θ, θ')` with `pR = 2 m R'` and `pθ = 2 m R² θ' + q B R²`,
`cmPolarHamiltonian` equals `m (R'² + R² θ'²)` (Eq. (5)). -/
theorem cmPolarHamiltonian_eq_kinetic {m : ℝ} (hm : m ≠ 0) {R : ℝ} (hR : R ≠ 0)
    (q B R' θ' : ℝ) :
    cmPolarHamiltonian m q B R (2 * m * R') (2 * m * R ^ 2 * θ' + q * B * R ^ 2) =
      m * (R' ^ 2 + R ^ 2 * θ' ^ 2) := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  rw [cmPolarHamiltonian_def]
  field_simp [hm, hR2]
  ring

/-- The `TauCeti.linearLegendreMap` of the relative magnetic Lagrangian. -/
theorem relMagneticLagrangian_legendreMap (m q B : ℝ) (V : ℝ → ℝ) (ρ v : Plane) :
    TauCeti.linearLegendreMap (relMagneticLagrangian m q B V) (ρ, v) =
      (ρ, (m / 2) • innerSL ℝ v + (q * B / 4) • innerSL ℝ (rot90 ρ)) := by
  apply Prod.ext
  · exact TauCeti.linearLegendreMap_fst _ _
  · rw [TauCeti.linearLegendreMap_snd]
    have hkin : HasFDerivAt (fun u : Plane ↦ (m / 4) * ‖u‖ ^ 2) ((m / 2) • innerSL ℝ v) v := by
      have h := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (m / 4)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    have hmag : HasFDerivAt (fun u : Plane ↦ (q * B / 4) * planarCross ρ u - V ‖ρ‖)
        ((q * B / 4) • innerSL ℝ (rot90 ρ)) v := by
      let L : Plane →L[ℝ] ℝ := (q * B / 4) • innerSL ℝ (rot90 ρ)
      refine (L.hasFDerivAt.sub (hasFDerivAt_const (V ‖ρ‖) v)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by simp [L, planarCross_eq_inner])
        |>.congr_fderiv (by simp [L])
    exact ((hkin.add hmag).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [relMagneticLagrangian_apply]; ring)).fderiv

/-- Inverse Legendre map recovering relative velocity from `(ρ, p)` for `m ≠ 0`. -/
theorem relMagneticLagrangian_legendreMap_inverse {m : ℝ} (hm : m ≠ 0) (q B : ℝ) (V : ℝ → ℝ)
    (ρ : Plane) (p : StrongDual ℝ Plane) :
    TauCeti.linearLegendreMap (relMagneticLagrangian m q B V)
        (ρ, (2 / m) • ((InnerProductSpace.toDual ℝ Plane).symm p - (q * B / 4) • rot90 ρ)) =
      (ρ, p) := by
  rw [relMagneticLagrangian_legendreMap]
  congr 1
  ext δ
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, innerSL_apply_apply, inner_smul_left, inner_sub_left,
    InnerProductSpace.toDual_symm_apply, RCLike.conj_to_real]
  field_simp [hm]
  ring

/-- `TauCeti.legendreHamiltonian` for `relMagneticLagrangian` equals
`‖p♯ - (qB/4) J(ρ)‖² / m + V(‖ρ‖)` on phase space (Eq. (6)). -/
theorem relMagneticLagrangian_legendreHamiltonian {m : ℝ} (hm : m ≠ 0) (q B : ℝ) (V : ℝ → ℝ)
    (z : Plane × StrongDual ℝ Plane) :
    TauCeti.legendreHamiltonian (relMagneticLagrangian m q B V)
        (fun y ↦
          (2 / m) • ((InnerProductSpace.toDual ℝ Plane).symm y.2 - (q * B / 4) • rot90 y.1))
        z =
      ‖(InnerProductSpace.toDual ℝ Plane).symm z.2 - (q * B / 4) • rot90 z.1‖ ^ 2 / m +
        V ‖z.1‖ := by
  rw [TauCeti.legendreHamiltonian_apply, relMagneticLagrangian_apply]
  set u := (InnerProductSpace.toDual ℝ Plane).symm z.2 - (q * B / 4) • rot90 z.1
  have hz : z.2 u = ⟪u, u⟫_ℝ + (q * B / 4) * planarCross z.1 u := by
    have h1 : z.2 u = ⟪(InnerProductSpace.toDual ℝ Plane).symm z.2, u⟫_ℝ := by
      rw [← InnerProductSpace.toDual_symm_apply]
    rw [h1, show (InnerProductSpace.toDual ℝ Plane).symm z.2 = u + (q * B / 4) • rot90 z.1 by
      simp [u], inner_add_left, inner_smul_left, RCLike.conj_to_real, planarCross_eq_inner]
  have hsmul : ‖(2 / m) • u‖ ^ 2 = 4 * ⟪u, u⟫_ℝ / m ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hcross : planarCross z.1 ((2 / m) • u) = 2 * planarCross z.1 u / m := by
    simp only [planarCross_eq_inner, inner_smul_right]
    ring
  rw [ContinuousLinearMap.map_smul, hz, hsmul, hcross, real_inner_self_eq_norm_sq u]
  simp only [smul_eq_mul]
  field_simp [hm]
  ring

/-- Along a polar relative motion `(ρ, ρ', θ, θ')` with `pρ = m ρ' / 2` and
`pθ = (2 m ρ² θ' + q B ρ²) / 4`, `relPolarHamiltonian` equals
`(m / 4) (ρ'² + ρ² θ'²) + V ρ` (Eq. (6)). -/
theorem relPolarHamiltonian_eq_energy {m : ℝ} (hm : m ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0)
    (q B : ℝ) (V : ℝ → ℝ) (ρ' θ' : ℝ) :
    relPolarHamiltonian m q B V ρ (m * ρ' / 2) ((2 * m * ρ ^ 2 * θ' + q * B * ρ ^ 2) / 4) =
      (m / 4) * (ρ' ^ 2 + ρ ^ 2 * θ' ^ 2) + V ρ := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [relPolarHamiltonian_def]
  field_simp [hm, hρ2]
  ring

/-! ### Section III: Center-of-mass Newton equations and circular orbit -/

/-- Cartesian Euler–Lagrange equation for `cmMagneticLagrangian` implies the Lorentz force
equation `R'' = -ω_c rot90(R')`. -/
theorem cm_lorentz_of_eulerLagrange {m : ℝ} (hm : m ≠ 0) (q B : ℝ) {R V A : ℝ → Plane}
    (hR : ∀ t, HasDerivAt R (V t) t) (hV : ∀ t, HasDerivAt V (A t) t)
    (hEL : ∀ t,
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ cmMagneticLagrangian m q B (R s, u)) (V s))
        (fderiv ℝ (fun y ↦ cmMagneticLagrangian m q B (y, V t)) (R t)) t)
    (t : ℝ) :
    A t = (-cyclotronFreq q m B) • rot90 (V t) := by
  have hmomentum (s : ℝ) :
      fderiv ℝ (fun u ↦ cmMagneticLagrangian m q B (R s, u)) (V s) =
        (2 * m) • innerSL ℝ (V s) + (q * B) • innerSL ℝ (rot90 (R s)) := by
    have h := congrArg Prod.snd (cmMagneticLagrangian_legendreMap m q B (R s) (V s))
    simpa [TauCeti.linearLegendreMap_snd] using h
  have hpos :
      fderiv ℝ (fun y ↦ cmMagneticLagrangian m q B (y, V t)) (R t) =
        (-(q * B)) • innerSL ℝ (rot90 (V t)) := by
    let L : Plane →L[ℝ] ℝ := (-(q * B)) • innerSL ℝ (rot90 (V t))
    refine ((L.hasFDerivAt.const_add (m * ‖V t‖ ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)).fderiv
    simp only [L, cmMagneticLagrangian_apply, planarCross_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, rot90_zero_coord, rot90_one_coord,
      RCLike.inner_apply, conj_trivial]
    ring
  have hd_lhs : HasDerivAt
      (fun s ↦ (2 * m) • innerSL ℝ (V s) + (q * B) • innerSL ℝ (rot90 (R s)))
      ((2 * m) • innerSL ℝ (A t) + (q * B) • innerSL ℝ (rot90 (V t))) t := by
    have h1 := ((innerSL ℝ (E := Plane)).hasFDerivAt.comp_hasDerivAt t (hV t)).const_smul (2 * m)
    have h2 := ((innerSL ℝ (E := Plane)).hasFDerivAt.comp_hasDerivAt t
      (rot90.hasFDerivAt.comp_hasDerivAt t (hR t))).const_smul (q * B)
    exact h1.add h2
  have heq_f := (hEL t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hmomentum s).symm)
  have huniq := heq_f.unique hd_lhs
  rw [hpos] at huniq
  have hinner : innerSL ℝ (A t) = innerSL ℝ ((-cyclotronFreq q m B) • rot90 (V t)) := by
    ext δ
    have huniqδ := congrArg (fun L : StrongDual ℝ Plane ↦ L δ) huniq
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      cyclotronFreq_def] at huniqδ ⊢
    field_simp [hm]
    linarith
  exact innerSL_inj.mp hinner

/-- Polar Newton equations Eqs. (7) and (8) from the Cartesian
center-of-mass Lorentz equation. -/
theorem cm_polar_newton_eqs {m : ℝ} (hm : m ≠ 0) (q B : ℝ) {R R' R'' θ θ' θ'' : ℝ → ℝ}
    (hR : ∀ t, HasDerivAt R (R' t) t) (hR' : ∀ t, HasDerivAt R' (R'' t) t)
    (hθ : ∀ t, HasDerivAt θ (θ' t) t) (hθ' : ∀ t, HasDerivAt θ' (θ'' t) t)
    (hLorentz : ∀ t,
      HasDerivAt (fun s ↦ polarVelocity (R s) (R' s) (θ s) (θ' s))
        ((-cyclotronFreq q m B) • rot90 (polarVelocity (R t) (R' t) (θ t) (θ' t))) t)
    (t : ℝ) :
    m * R'' t = m * R t * θ' t ^ 2 + q * B * R t * θ' t ∧
      4 * m * R t * R' t * θ' t + 2 * m * R t ^ 2 * θ'' t + 2 * q * B * R t * R' t = 0 := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * θ' t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t (hθ t)
  have hsin : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * θ' t) t :=
    (Real.hasDerivAt_sin (θ t)).comp t (hθ t)
  let e : Plane ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have he := (hasDerivAt_pi.mp (e.hasFDerivAt.comp_hasDerivAt t (hLorentz t)))
  have ht0 := he 0
  have ht1 := he 1
  have hd0 : HasDerivAt (fun s ↦ R' s * Real.cos (θ s) - R s * θ' s * Real.sin (θ s))
      ((R'' t - R t * θ' t ^ 2) * Real.cos (θ t) -
        (2 * R' t * θ' t + R t * θ'' t) * Real.sin (θ t)) t := by
    have hA := (hR' t).mul hcos
    have hB := ((hR t).mul (hθ' t)).mul hsin
    refine (hA.sub hB).congr_deriv ?_
    dsimp [Pi.mul_apply]
    ring
  have hd1 : HasDerivAt (fun s ↦ R' s * Real.sin (θ s) + R s * θ' s * Real.cos (θ s))
      ((R'' t - R t * θ' t ^ 2) * Real.sin (θ t) +
        (2 * R' t * θ' t + R t * θ'' t) * Real.cos (θ t)) t := by
    have hA := (hR' t).mul hsin
    have hB := ((hR t).mul (hθ' t)).mul hcos
    refine (hA.add hB).congr_deriv ?_
    dsimp [Pi.mul_apply]
    ring
  have e0' : (R'' t - R t * θ' t ^ 2) * Real.cos (θ t) -
      (2 * R' t * θ' t + R t * θ'' t) * Real.sin (θ t) =
      q * B / m * (R' t * Real.sin (θ t) + R t * θ' t * Real.cos (θ t)) := by
    have h0 := (hd0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [e, Function.comp_apply, polarVelocity_zero])).unique ht0
    rw [h0]
    simp [e, cyclotronFreq_def, polarVelocity_one]
    ring
  have e1' : (R'' t - R t * θ' t ^ 2) * Real.sin (θ t) +
      (2 * R' t * θ' t + R t * θ'' t) * Real.cos (θ t) =
      -(q * B / m * (R' t * Real.cos (θ t) - R t * θ' t * Real.sin (θ t))) := by
    have h1 := (hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [e, Function.comp_apply, polarVelocity_one])).unique ht1
    rw [h1]
    simp [e, cyclotronFreq_def, polarVelocity_zero]
  have hrad : R'' t - R t * θ' t ^ 2 = (q * B / m) * (R t * θ' t) := by
    linear_combination Real.cos (θ t) * e0' + Real.sin (θ t) * e1' -
      (R'' t - R t * θ' t ^ 2 - (q * B / m) * (R t * θ' t)) * Real.cos_sq_add_sin_sq (θ t)
  have hang : 2 * R' t * θ' t + R t * θ'' t = -(q * B / m) * R' t := by
    linear_combination -Real.sin (θ t) * e0' + Real.cos (θ t) * e1' -
      (2 * R' t * θ' t + R t * θ'' t + (q * B / m) * R' t) * Real.cos_sq_add_sin_sq (θ t)
  constructor
  · have h := congrArg (m * ·) hrad
    field_simp [hm] at h
    linarith
  · have h := congrArg (2 * m * R t * ·) hang
    field_simp [hm] at h
    linarith

/-- Energy identity `m ω_c² ℓ_B² = q² / ℓ_B` defining the dimensionless unit system
(`AmirVallieres.tex:188`). -/
theorem dimless_scale_identity {m q B : ℝ} (hm : 0 < m) (hB : B ≠ 0) :
    m * cyclotronFreq q m B ^ 2 * magneticLength m B ^ 2 = q ^ 2 / magneticLength m B := by
  rw [cyclotronFreq_def, magneticLength_def]
  have hpos : 0 < m / B ^ 2 := div_pos hm (sq_pos_of_ne_zero hB)
  have hlpos : 0 < (m / B ^ 2) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hpos _
  have hcube : ((m / B ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = m / B ^ 2 := by
    rw [← Real.rpow_natCast ((m / B ^ 2) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hpos.le]
    norm_num
  rw [eq_div_iff hlpos.ne']
  calc
    m * (q * B / m) ^ 2 * ((m / B ^ 2) ^ ((1 : ℝ) / 3)) ^ 2 * (m / B ^ 2) ^ ((1 : ℝ) / 3)
      = m * (q * B / m) ^ 2 * (((m / B ^ 2) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
    _ = m * (q * B / m) ^ 2 * (m / B ^ 2) := by rw [hcube]
    _ = q ^ 2 := by field_simp [hm.ne', hB]

/-- Dimensionless scaling of `cmPolarLagrangian` (Eq. (9)). -/
theorem cmPolarLagrangian_dimless_scaling {m q B : ℝ} (hm : 0 < m) (hB : B ≠ 0)
    (ξ ξ' dθ : ℝ) :
    let lB := magneticLength m B
    let wc := cyclotronFreq q m B
    cmPolarLagrangian m q B (lB * ξ) (lB * wc * ξ') (wc * dθ) =
      (q ^ 2 / lB) * dimlessCmLagrangian ξ ξ' dθ := by
  intro lB wc
  have hscale := dimless_scale_identity (q := q) hm hB
  rw [cmPolarLagrangian_def, dimlessCmLagrangian_def, ← hscale]
  have hwc : q * B = m * wc := by
    dsimp [wc]
    rw [cyclotronFreq_def]
    field_simp [hm.ne']
  rw [hwc]
  ring

/-- Dimensionless center-of-mass canonical angular momentum `pThetaCm` has zero derivative along
solutions of Eq. (13). -/
theorem pThetaCm_hasDerivAt_zero {ξ ξ' dθ dθ' : ℝ → ℝ}
    (hξ : ∀ τ, HasDerivAt ξ (ξ' τ) τ) (hdθ : ∀ τ, HasDerivAt dθ (dθ' τ) τ)
    (hnewton : ∀ τ, 2 * ξ τ * ξ' τ * dθ τ + ξ τ ^ 2 * dθ' τ + ξ τ * ξ' τ = 0) (τ : ℝ) :
    HasDerivAt (fun s ↦ pThetaCm (ξ s) (dθ s)) 0 τ := by
  have hf : (fun s ↦ pThetaCm (ξ s) (dθ s)) = fun s ↦ 2 * ξ s ^ 2 * (dθ s + 1 / 2) :=
    funext fun s ↦ pThetaCm_def (ξ s) (dθ s)
  rw [hf]
  have hsq : HasDerivAt (fun s ↦ ξ s ^ 2) (2 * ξ τ * ξ' τ) τ := by
    simpa [two_mul] using ((hξ τ).fun_pow 2).congr_deriv (by ring)
  refine ((hsq.const_mul 2).mul ((hdθ τ).add_const (1 / 2))).congr_deriv ?_
  have hn := hnewton τ
  linarith

/-- Nonnegativity of `H_cm + p_θ^cm` ensuring the square root in Eq. (14) is real. -/
theorem dimlessCmHamiltonian_add_pThetaCm_nonneg {ξ : ℝ} (hξ : ξ ≠ 0) (ξ' pθ : ℝ) :
    0 ≤ dimlessCmHamiltonian ξ ξ' pθ + pθ := by
  have hid : dimlessCmHamiltonian ξ ξ' pθ + pθ = (pθ / ξ + ξ) ^ 2 / 4 + ξ' ^ 2 := by
    rw [dimlessCmHamiltonian_def]
    field_simp [hξ]
    ring
  rw [hid]
  positivity

/-- Exact cyclotron circular trajectory solving the dimensionless center-of-mass Lorentz equation
`V' = -rot90 V` (Eq. (14)): `X(τ)` moves on a circle of radius `√H_cm` centered at
`X_c = X(0) - rot90(V(0))` of norm `√(H_cm + p_θ^cm)` with angular frequency `-1` in
dimensionless time `τ` (i.e. `-ω_c` in physical time), satisfying Eq. (14). -/
theorem cm_circular_trajectory {X V : ℝ → Plane}
    (hX : ∀ τ, HasDerivAt X (V τ) τ) (hV : ∀ τ, HasDerivAt V (-rot90 (V τ)) τ) :
    let Xc := X 0 - rot90 (V 0)
    let Hcm := ‖V 0‖ ^ 2
    let pθ := ‖X 0‖ ^ 2 + 2 * planarCross (X 0) (V 0)
    (∀ τ, X τ - Xc = Real.cos τ • rot90 (V 0) + Real.sin τ • V 0) ∧
    (∀ τ, ‖X τ - Xc‖ ^ 2 = Hcm) ∧
    (‖Xc‖ ^ 2 = Hcm + pθ) ∧
    (∀ (τ ξ θ θ₀ : ℝ), X τ = polarPoint ξ θ → Xc = polarPoint (√(Hcm + pθ)) θ₀ →
      ξ ^ 2 - 2 * ξ * √(Hcm + pθ) * Real.cos (θ - θ₀) + pθ = 0) := by
  intro Xc Hcm pθ
  let W : ℝ → Plane := fun τ ↦ Real.cos τ • V 0 - Real.sin τ • rot90 (V 0)
  have hW_deriv : ∀ τ, HasDerivAt W (-rot90 (W τ)) τ := by
    intro τ
    have h1 := ((Real.hasDerivAt_cos τ).smul_const (V 0)).sub
      ((Real.hasDerivAt_sin τ).smul_const (rot90 (V 0)))
    refine h1.congr_deriv ?_
    ext i
    fin_cases i
    · simp [W]
    · simp [W]
      ring
  have hVW_const : ∀ τ, V τ = W τ := by
    intro τ
    have hdiff : ∀ s, HasDerivAt (fun t ↦ ‖V t - W t‖ ^ 2) 0 s := by
      intro s
      have hd := (hV s).sub (hW_deriv s)
      have hsq := hd.norm_sq
      refine hsq.congr_deriv ?_
      have heq : (-rot90 (V s) - -rot90 (W s) : Plane) = -(rot90 (V s) - rot90 (W s)) := by
        abel
      change 2 * ⟪V s - W s, -rot90 (V s) - -rot90 (W s)⟫_ℝ = 0
      rw [heq, ← map_sub, real_inner_comm, inner_neg_left, inner_rot90_self, neg_zero, mul_zero]
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
      (fun s ↦ (hdiff s).deriv) τ 0
    have h0 : ‖V 0 - W 0‖ ^ 2 = 0 := by simp [W]
    rw [h0, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hconst
    exact hconst
  have hguiding : ∀ τ, X τ - rot90 (V τ) = Xc := by
    intro τ
    have hdiff : ∀ s, HasDerivAt (fun t ↦ X t - rot90 (V t)) 0 s := by
      intro s
      have hd := (hX s).sub (rot90.hasFDerivAt.comp_hasDerivAt s (hV s))
      refine hd.congr_deriv ?_
      simp [map_neg, rot90_rot90]
    exact is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
      (fun s ↦ (hdiff s).deriv) τ 0
  have htraj : ∀ τ, X τ - Xc = Real.cos τ • rot90 (V 0) + Real.sin τ • V 0 := by
    intro τ
    have h1 : X τ - Xc = rot90 (V τ) := by
      rw [← hguiding τ]
      abel
    rw [h1, hVW_const τ]
    simp [W, map_smul, rot90_rot90, sub_eq_add_neg, add_comm]
  have hrad : ∀ τ, ‖X τ - Xc‖ ^ 2 = Hcm := by
    intro τ
    have h1 : X τ - Xc = rot90 (V τ) := by rw [← hguiding τ]; abel
    dsimp only [Hcm]
    rw [h1, norm_rot90, hVW_const τ, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [W, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot90_zero_coord, rot90_one_coord]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linear_combination (V 0 0 ^ 2 + V 0 1 ^ 2) * Real.cos_sq_add_sin_sq τ
  have hXc_norm : ‖Xc‖ ^ 2 = Hcm + pθ := by
    dsimp only [Xc, Hcm, pθ]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rot90_zero_coord, rot90_one_coord, planarCross_apply]
    ring
  refine ⟨htraj, hrad, hXc_norm, ?_⟩
  intro τ ξ θ θ₀ hXeq hXceq
  have hnonneg : 0 ≤ Hcm + pθ := by
    rw [← hXc_norm]
    exact sq_nonneg _
  have hdist : ‖X τ - Xc‖ ^ 2 =
      ξ ^ 2 - 2 * ξ * √(Hcm + pθ) * Real.cos (θ - θ₀) + (√(Hcm + pθ)) ^ 2 := by
    rw [hXeq, hXceq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, polarPoint_zero, polarPoint_one]
    rw [Real.cos_sub]
    linear_combination ξ ^ 2 * Real.cos_sq_add_sin_sq θ +
      (√(Hcm + pθ)) ^ 2 * Real.cos_sq_add_sin_sq θ₀
  rw [hrad τ, Real.sq_sqrt hnonneg] at hdist
  linarith

/-! ### Shared radial quadrature, periodicity, boundedness, and Descartes helpers -/

/-- Dimensionless center-of-mass Newton equations Eqs. (12) and (13)
derived by rescaling `m R'' = m R θ'² + q B R θ'` and
`4 m R R' θ' + 2 m R² θ'' + 2 q B R R' = 0`. -/
theorem cm_dimless_polar_newton_eqs {m q B : ℝ} (hm : 0 < m) (hB : B ≠ 0) (hq : q ≠ 0)
    (ξ ξ' ξ'' dθ dθ' : ℝ)
    (h1 : m * (magneticLength m B * cyclotronFreq q m B ^ 2 * ξ'') =
      m * (magneticLength m B * ξ) * (cyclotronFreq q m B * dθ) ^ 2 +
        q * B * (magneticLength m B * ξ) * (cyclotronFreq q m B * dθ))
    (h2 : 4 * m * (magneticLength m B * ξ) *
          (magneticLength m B * cyclotronFreq q m B * ξ') *
          (cyclotronFreq q m B * dθ) +
        2 * m * (magneticLength m B * ξ) ^ 2 * (cyclotronFreq q m B ^ 2 * dθ') +
        2 * q * B * (magneticLength m B * ξ) *
          (magneticLength m B * cyclotronFreq q m B * ξ') = 0) :
    ξ'' = ξ * (dθ ^ 2 + dθ) ∧ 2 * ξ * ξ' * dθ + ξ ^ 2 * dθ' + ξ * ξ' = 0 := by
  have hlB : magneticLength m B ≠ 0 := by
    rw [magneticLength_def]
    exact (Real.rpow_pos_of_pos (div_pos hm (sq_pos_of_ne_zero hB)) _).ne'
  have hwc : cyclotronFreq q m B ≠ 0 := by
    rw [cyclotronFreq_def]
    exact div_ne_zero (mul_ne_zero hq hB) hm.ne'
  have hqB : q * B = m * cyclotronFreq q m B := by
    rw [cyclotronFreq_def]
    field_simp [hm.ne']
  constructor
  · rw [hqB] at h1
    have hdiff : m * magneticLength m B * cyclotronFreq q m B ^ 2 *
        (ξ'' - ξ * (dθ ^ 2 + dθ)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hm0 | hrest
    · exact False.elim ((mul_ne_zero (mul_ne_zero hm.ne' hlB) (pow_ne_zero 2 hwc)) hm0)
    · linarith
  · rw [show 2 * q * B = 2 * (q * B) by ring, hqB] at h2
    have hdiff : 2 * m * magneticLength m B ^ 2 * cyclotronFreq q m B ^ 2 *
        (2 * ξ * ξ' * dθ + ξ ^ 2 * dθ' + ξ * ξ') = 0 := by linarith
    have hcoef : 2 * m * magneticLength m B ^ 2 * cyclotronFreq q m B ^ 2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm.ne') (pow_ne_zero 2 hlB))
        (pow_ne_zero 2 hwc)
    exact (mul_eq_zero.mp hdiff).resolve_left hcoef

/-- Equivalence of `dimlessCmHamiltonian` with `ξ'² + ξ² dθ²` when `pθ = pThetaCm ξ dθ`
(Eq. (10)). -/
theorem dimlessCmHamiltonian_eq_kinetic (ξ ξ' dθ : ℝ) :
    dimlessCmHamiltonian ξ ξ' (pThetaCm ξ dθ) = ξ ^ 2 * dθ ^ 2 + ξ' ^ 2 := by
  rw [dimlessCmHamiltonian_def, pThetaCm_def]
  field_simp
  ring

/-- Dimensionless relative canonical angular momentum `pThetaRel` is conserved along solutions
of `2 γ γ' dθ + γ² dθ' + γ γ' = 0` (Eq. (22), valid for all three potentials). -/
theorem pThetaRel_hasDerivAt_zero {γ γ' dθ dθ' : ℝ → ℝ}
    (hγ : ∀ τ, HasDerivAt γ (γ' τ) τ) (hdθ : ∀ τ, HasDerivAt dθ (dθ' τ) τ)
    (hnewton : ∀ τ, 2 * γ τ * γ' τ * dθ τ + γ τ ^ 2 * dθ' τ + γ τ * γ' τ = 0) (τ : ℝ) :
    HasDerivAt (fun s ↦ pThetaRel (γ s) (dθ s)) 0 τ := by
  have hf : (fun s ↦ pThetaRel (γ s) (dθ s)) = fun s ↦ (γ s ^ 2 / 2) * (dθ s + 1 / 2) :=
    funext fun s ↦ pThetaRel_def (γ s) (dθ s)
  rw [hf]
  have hsq : HasDerivAt (fun s ↦ γ s ^ 2) (2 * γ τ * γ' τ) τ := by
    simpa [two_mul] using ((hγ τ).fun_pow 2).congr_deriv (by ring)
  refine ((hsq.div_const 2).mul ((hdθ τ).add_const (1 / 2))).congr_deriv ?_
  have hn := hnewton τ
  linarith

/-- Decomposition `H_rel = T(γ') + V_eff(γ) = T_tot(γ', γ) + V(γ)` (Eqs. (26)–(28)). -/
theorem dimlessRelHamiltonian_eq_effPot (V : ℝ → ℝ) (γ γ' dθ : ℝ) :
    dimlessRelHamiltonian V γ γ' dθ =
      γ' ^ 2 / 4 + relEffectivePotential V (pThetaRel γ dθ) γ ∧
    relKinetic (pThetaRel γ dθ) γ γ' + V γ =
      γ' ^ 2 / 4 + relEffectivePotential V (pThetaRel γ dθ) γ := by
  rw [dimlessRelHamiltonian_def, relEffectivePotential_def, relKinetic_def, pThetaRel_def]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- General radial apsidal quadrature formula (Eqs. (24), (46), (66)):
when `γ` is strictly increasing on `(t₁, t₂)` with `θ'(t) = 2 p_θ / γ(t)² - 1/2` and
`4 γ(t)^(2m) γ'(t)² = G(γ(t))`, the angle increment equals
`4 ∫_{γ(t₁)}^{γ(t₂)} r^(m - 1) (p_θ / r - r / 4) / √(G r) dr`. -/
theorem rel_apsidal_integral_eq {G : ℝ → ℝ} {γ θ γ' θ' : ℝ → ℝ}
    {mPow : ℕ} (hmPow : 0 < mPow) {pθ t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hγ_cont : ContinuousOn γ (Icc t₁ t₂)) (hθ_cont : ContinuousOn θ (Icc t₁ t₂))
    (hγ_pos : ∀ t ∈ Icc t₁ t₂, 0 < γ t)
    (hγ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt γ (γ' t) t)
    (hθ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt θ (θ' t) t)
    (hγ'_pos : ∀ t ∈ Ioo t₁ t₂, 0 < γ' t)
    (hθ'_eq : ∀ t ∈ Icc t₁ t₂, θ' t = 2 * pθ / (γ t) ^ 2 - 1 / 2)
    (hG_eq : ∀ t ∈ Ioo t₁ t₂, 4 * (γ t) ^ (2 * mPow) * (γ' t) ^ 2 = G (γ t)) :
    θ t₂ - θ t₁ =
      4 * ∫ r in γ t₁..γ t₂, r ^ (mPow - 1) * (pθ / r - r / 4) / √(G r) := by
  have hθ'_cont : ContinuousOn θ' (Icc t₁ t₂) := by
    have hcont : ContinuousOn (fun t ↦ 2 * pθ / (γ t) ^ 2 - 1 / 2) (Icc t₁ t₂) :=
      (continuousOn_const.div (hγ_cont.pow 2) fun t ht ↦ pow_ne_zero 2 (hγ_pos t ht).ne').sub
        continuousOn_const
    exact hcont.congr fun t ht ↦ hθ'_eq t ht
  have hint_θ' : IntervalIntegrable θ' volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact hθ'_cont.integrableOn_Icc
  have hFTC : ∫ t in t₁..t₂, θ' t = θ t₂ - θ t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hθ_cont hθ_deriv hint_θ'
  let g : ℝ → ℝ := fun r ↦ 4 * (r ^ (mPow - 1) * (pθ / r - r / 4) / √(G r))
  have hae : ∀ t ∈ Ioo t₁ t₂, g (γ t) * γ' t = θ' t := by
    intro t ht_mem
    have hγt : 0 < γ t := hγ_pos t (Ioo_subset_Icc_self ht_mem)
    have hγ't : 0 < γ' t := hγ'_pos t ht_mem
    have hG_pos : 4 * (γ t) ^ (2 * mPow) * (γ' t) ^ 2 = (2 * (γ t) ^ mPow * γ' t) ^ 2 := by
      ring
    have hsqrt : √(G (γ t)) = 2 * (γ t) ^ mPow * γ' t := by
      rw [← hG_eq t ht_mem, hG_pos, Real.sqrt_sq (by positivity)]
    have hm1 : (γ t) ^ (mPow - 1) * γ t = (γ t) ^ mPow := by
      rw [← pow_succ, Nat.sub_add_cancel hmPow]
    simp only [g]
    rw [hsqrt, hθ'_eq t (Ioo_subset_Icc_self ht_mem)]
    have hpow : (γ t) ^ mPow ≠ 0 := pow_ne_zero _ hγt.ne'
    have hγm1 : (γ t) ^ (mPow - 1) = (γ t) ^ mPow / γ t := by
      rw [eq_div_iff hγt.ne', hm1]
    rw [hγm1]
    field_simp [hγt.ne', hγ't.ne', hpow]
    ring
  have hcongr : ∫ t in t₁..t₂, g (γ t) * γ' t = ∫ t in t₁..t₂, θ' t := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hnull : volume {a : ℝ | ¬a ≠ t₂} = 0 := by simp
    filter_upwards [ae_iff.2 hnull] with t ht hmem
    exact hae t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  have hsub : ∫ t in t₁..t₂, g (γ t) * γ' t = ∫ r in γ t₁..γ t₂, g r := by
    have hmin : min t₁ t₂ = t₁ := min_eq_left ht
    have hmax : max t₁ t₂ = t₂ := max_eq_right ht
    have hγ_uIcc : ContinuousOn γ (uIcc t₁ t₂) := by simpa [uIcc_of_le ht] using hγ_cont
    simpa [Function.comp_apply] using
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hγ_uIcc
        (fun t ht_mem ↦ by
          rw [hmin, hmax] at ht_mem
          exact hγ_deriv t ht_mem)
        (fun t ht_mem ↦ by
          rw [hmin, hmax] at ht_mem
          exact (hγ'_pos t ht_mem).le)
  have hmul : ∫ r in γ t₁..γ t₂, g r =
      4 * ∫ r in γ t₁..γ t₂, r ^ (mPow - 1) * (pθ / r - r / 4) / √(G r) := by
    simp [g, intervalIntegral.integral_const_mul]
  rw [← hmul, ← hsub, hcongr, hFTC]

/-- Necessary and sufficient condition for periodic planar orbits (Eqs. (39)–(41), (61), (78)):
when `γ` has radial period `T > 0` (nonzero at
some point) and `θ` advances by `2 Δθ` per radial period, the planar curve
`t ↦ polarPoint (γ t) (θ t)` closes after `m ≥ 1` radial periods iff `Δθ / π - 1 ∈ ℚ`. -/
theorem planar_periodic_orbit_iff_rational {γ θ : ℝ → ℝ} {T Δθ : ℝ}
    (hγ_pos : ∃ t₀, 0 < γ t₀) (hγ_per : ∀ t, γ (t + T) = γ t)
    (hθ_adv : ∀ t, θ (t + T) = θ t + 2 * Δθ) :
    (∃ m : ℕ, 0 < m ∧ ∀ t, polarPoint (γ (t + (m : ℝ) * T)) (θ (t + (m : ℝ) * T)) =
      polarPoint (γ t) (θ t)) ↔
      ∃ α : ℚ, Δθ / Real.pi - 1 = (α : ℝ) := by
  have hγ_step : ∀ (m : ℕ) (t : ℝ), γ (t + (m : ℝ) * T) = γ t := by
    intro m
    induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hγ_per, ih]
  have hθ_step : ∀ (m : ℕ) (t : ℝ), θ (t + (m : ℝ) * T) = θ t + (m : ℝ) * (2 * Δθ) := by
    intro m
    induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hθ_adv, ih]
      ring
  constructor
  · rintro ⟨m, hm, hper⟩
    obtain ⟨t₀, ht₀⟩ := hγ_pos
    have hpt := hper t₀
    have h0 := congrArg (fun p : Plane ↦ p 0) hpt
    have h1 := congrArg (fun p : Plane ↦ p 1) hpt
    simp only [polarPoint_zero, polarPoint_one, hγ_step m t₀, mul_eq_mul_left_iff, ht₀.ne',
      or_false] at h0 h1
    have hdiff : Real.cos (θ (t₀ + (m : ℝ) * T) - θ t₀) = 1 := by
      rw [Real.cos_sub, h0, h1, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    rw [Real.cos_eq_one_iff] at hdiff
    obtain ⟨k, hk⟩ := hdiff
    rw [hθ_step m t₀, add_sub_cancel_left] at hk
    refine ⟨((k : ℚ) / (m : ℚ)) - 1, ?_⟩
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    have hkm : (m : ℝ) * (2 * Δθ) = (k : ℝ) * (2 * Real.pi) := hk.symm
    have hdiv : Δθ / Real.pi = (k : ℝ) / (m : ℝ) := by
      rw [div_eq_div_iff hpi hmR]
      linarith
    linarith
  · rintro ⟨α, hα⟩
    refine ⟨α.den, α.pos, fun t ↦ ?_⟩
    have hΔθ : (α.den : ℝ) * (2 * Δθ) = ((α.num + (α.den : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      have hrat : (α : ℝ) = (α.num : ℝ) / (α.den : ℝ) := by exact Rat.cast_def α
      have hden : (α.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 α.pos.ne'
      have heq : Δθ / Real.pi - 1 = (α.num : ℝ) / (α.den : ℝ) := hα.trans hrat
      have heq2 : (α.den : ℝ) * (Δθ / Real.pi - 1) = (α.num : ℝ) := by
        rw [heq]
        field_simp
      have heq3 : (α.den : ℝ) * Δθ = ((α.num : ℝ) + (α.den : ℝ)) * Real.pi := by
        have := congrArg (· * Real.pi) heq2
        field_simp [Real.pi_ne_zero] at this
        linarith
      push_cast
      linarith
    have hcos : Real.cos (θ (t + (α.den : ℝ) * T)) = Real.cos (θ t) := by
      rw [hθ_step α.den t, hΔθ, Real.cos_add_int_mul_two_pi]
    have hsin : Real.sin (θ (t + (α.den : ℝ) * T)) = Real.sin (θ t) := by
      rw [hθ_step α.den t, hΔθ, Real.sin_add_int_mul_two_pi]
    ext i
    fin_cases i
    · simp [polarPoint_zero, hγ_step α.den t, hcos]
    · simp [polarPoint_one, hγ_step α.den t, hsin]

/-- Confined radial motion (Eq. (30), `AmirVallieres.tex:349-353`): if `Veff` blows up to
`+∞` as `γ → 0⁺` and `γ → +∞`, then for any energy `H` there exist `0 < γ_min ≤ γ_max` trapping
every radius with `Veff γ ≤ H` in `[γ_min, γ_max]`. -/
theorem bounded_orbit_of_effectivePotential_tendsto {Veff : ℝ → ℝ}
    (h0 : Tendsto Veff (𝓝[>] 0) atTop) (hinf : Tendsto Veff atTop atTop) (H : ℝ) :
    ∃ γmin γmax : ℝ, 0 < γmin ∧ γmin ≤ γmax ∧
      ∀ γ : ℝ, 0 < γ → Veff γ ≤ H → γmin ≤ γ ∧ γ ≤ γmax := by
  have h0_ev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), H < Veff γ := h0.eventually_gt_atTop H
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h0_ev
  obtain ⟨δ, hδ, hδ_prop⟩ := h0_ev
  have hinf_ev : ∀ᶠ γ in atTop, H < Veff γ := hinf.eventually_gt_atTop H
  rw [eventually_atTop] at hinf_ev
  obtain ⟨M, hM_prop⟩ := hinf_ev
  refine ⟨min (δ / 2) 1, max M (min (δ / 2) 1), by positivity, le_max_right _ _, ?_⟩
  intro γ hγpos hVle
  constructor
  · by_contra hlt
    push Not at hlt
    have hltδ : γ < δ := hlt.trans_le ((min_le_left _ _).trans (by linarith))
    have hmem : γ ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hγpos] using hltδ
    exact absurd (hδ_prop hmem hγpos) (not_lt.2 hVle)
  · by_contra hgt
    push Not at hgt
    have hgeM : M ≤ γ := (le_max_left M _).trans hgt.le
    exact absurd (hM_prop γ hgeM) (not_lt.2 hVle)

/-! ### Coefficient sign-variation bounds for Descartes' rule of signs -/

/-- A degree-4 real polynomial with `a₄ < 0`, `a₁ < 0`, `a₀ < 0` has at most 2 sign variations
(`G₁`). -/
theorem signVariations_five_neg_neg_le_two {a₄ a₃ a₂ a₁ a₀ : ℝ}
    (ha4 : a₄ < 0) (ha1 : a₁ < 0) (ha0 : a₀ < 0) :
    List.signVariations [a₄, a₃, a₂, a₁, a₀] ≤ 2 := by
  rw [← List.signVariations_map_sign]
  simp only [List.map_cons, List.map_nil, sign_neg ha4, sign_neg ha1, sign_neg ha0]
  cases SignType.sign a₃ <;> cases SignType.sign a₂ <;> decide

/-- Under the sharp repair for `G₂(X)` (`a₄ < 0, a₀ < 0`, and NOT `(a₃ > 0 ∧ a₂ < 0 ∧ a₁ > 0)`),
there are at most 2 sign variations. -/
theorem signVariations_five_repaired_le_two {a₄ a₃ a₂ a₁ a₀ : ℝ}
    (ha4 : a₄ < 0) (ha0 : a₀ < 0) (hrep : a₃ ≤ 0 ∨ 0 ≤ a₂ ∨ a₁ ≤ 0) :
    List.signVariations [a₄, a₃, a₂, a₁, a₀] ≤ 2 := by
  rw [← List.signVariations_map_sign]
  simp only [List.map_cons, List.map_nil, sign_neg ha4, sign_neg ha0]
  rcases hrep with ha3 | ha2 | ha1
  · have hs3 : SignType.sign a₃ = -1 ∨ SignType.sign a₃ = 0 := by
      rcases ha3.lt_or_eq with h | rfl
      · exact Or.inl (sign_neg h)
      · exact Or.inr sign_zero
    rcases hs3 with h | h <;> rw [h] <;>
      cases SignType.sign a₂ <;> cases SignType.sign a₁ <;> decide
  · have hs2 : SignType.sign a₂ = 0 ∨ SignType.sign a₂ = 1 := by
      rcases ha2.eq_or_lt with h | h
      · exact Or.inl (by simp [← h])
      · exact Or.inr (sign_pos h)
    rcases hs2 with h | h <;> rw [h] <;>
      cases SignType.sign a₃ <;> cases SignType.sign a₁ <;> decide
  · have hs1 : SignType.sign a₁ = -1 ∨ SignType.sign a₁ = 0 := by
      rcases ha1.lt_or_eq with h | rfl
      · exact Or.inl (sign_neg h)
      · exact Or.inr sign_zero
    rcases hs1 with h | h <;> rw [h] <;>
      cases SignType.sign a₃ <;> cases SignType.sign a₂ <;> decide

/-- A degree-6 polynomial with `a₆ < 0`, `a₅ = 0`, `a₀ < 0` has at most 4 sign variations (`G₃`). -/
theorem signVariations_seven_neg_ends_le_four {a₆ a₄ a₃ a₂ a₁ a₀ : ℝ}
    (ha6 : a₆ < 0) (ha0 : a₀ < 0) :
    List.signVariations [a₆, 0, a₄, a₃, a₂, a₁, a₀] ≤ 4 := by
  rw [← List.signVariations_map_sign]
  simp only [List.map_cons, List.map_nil, sign_neg ha6, sign_zero, sign_neg ha0]
  cases SignType.sign a₄ <;> cases SignType.sign a₃ <;>
    cases SignType.sign a₂ <;> cases SignType.sign a₁ <;> decide

end Papers.arxiv_1801_06276
