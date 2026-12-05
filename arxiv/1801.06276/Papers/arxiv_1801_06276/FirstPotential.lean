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

public import Papers.arxiv_1801_06276.GeneralAndCentral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# First Potential `V₁`: Dynamics, Asymptotics, Turning Points, and Quadrature

Formalizes Section IV.i (`First potential`) of Vallières–Amir (`arXiv:1801.06276v1`),
covering the dimensionless rescaling, conserved angular momentum and Newton equations,
turning-point quartic `G₁`, effective-force asymptotics, boundedness of orbits, Descartes'
rule of signs bound on non-negative roots, apsidal quadrature, and the periodicity criterion.

## Main declarations

* `relPolarLagrangian_pot1_scaling`, `relPolarLagrangian_pot1_dimless`,
  `relPolarHamiltonian_pot1_scaling`, `dimlessRelHamiltonian_pot1_eq`: dimensionless rescaling
  and effective-potential decomposition (Eqs. (16)–(18),
  (23), (26)–(28)).
* `pot1_lambda`, `pot1_lambda_eq_gamma`, `pot1_radial_eulerLagrange_deriv`,
  `pot1_newton_rel_1_iff`, `pot1_newton_rel_2_iff`, `pot1_pThetaRel_hasDerivAt_zero`: Newton
  equations (Eqs. (19)–(21)) and angular momentum
  conservation (Eq. (22)).
* `effPot1_energy_sub_eq`, `effPot1_turning_point_iff`, `relKinetic_eq_eval_polyG1`:
  turning-point quartic `polyG1` (Eqs. (25), (29)).
* `effForce1`, `rhsForce1`, `hasDerivAt_effPot1`, `neg_deriv_effPot1_eq`,
  `effPot1_neg_deriv_tendsto_zero`, `effPot1_neg_deriv_tendsto_atTop`, `rhsForce1_tendsto_zero`,
  `rhsForce1_tendsto_atTop`, `effForce1_repulsive_near_zero`, `effForce1_attractive_atTop`,
  `effPot1_tendsto_atTop_nhdsWithin_zero`, `effPot1_tendsto_atTop_atTop`,
  `effPot1_bounded_orbit`: force asymptotics and orbit confinement
  (Eqs. (30)–(37)).
* `polyG1_ne_zero_of_bounds`, `polyG1_signVariations_le_two`, `polyG1_pos_roots_le_two`:
  Descartes' rule of signs turning-point bound.
* `pot1_apsidal_integral_eq`, `pot1_periodic_orbit_iff`: elliptic apsidal quadrature and
  periodicity criterion (Eqs. (24), (39)–(41)).

## Source correspondence

* `AmirVallieres.tex` (`arXiv:1801.06276v1`), Section IV.i (Eqs. (15)–(41)).
-/

public section

namespace Papers.arxiv_1801_06276

open Filter MeasureTheory Polynomial Set
open scoped Real Topology

private lemma magneticLength_ne_zero {m B : ℝ} (hm : 0 < m) (hB : B ≠ 0) :
    magneticLength m B ≠ 0 := by
  rw [magneticLength_def]
  exact (Real.rpow_pos_of_pos (div_pos hm (sq_pos_of_ne_zero hB)) _).ne'

/-! ### Dimensionless rescaling and Hamiltonian decomposition -/

/-- General dimensionless rescaling of `relPolarLagrangian` for `pot1` (Eq. (16)). -/
theorem relPolarLagrangian_pot1_scaling {m q B : ℝ} (hm : 0 < m) (hB : B ≠ 0) (hq : q ≠ 0)
    (a b c d γ γ' dθ : ℝ) :
    let lB := magneticLength m B
    let wc := cyclotronFreq q m B
    relPolarLagrangian m q B (pot1 a b c d) (lB * γ) (lB * wc * γ') (wc * dθ) =
      (q ^ 2 / lB) *
        dimlessRelLagrangian
          (fun r ↦ a / (q ^ 2 * r) + b / (q ^ 2 * lB * r ^ 2) +
            c * lB ^ 2 * r / q ^ 2 + d * lB ^ 3 * r ^ 2 / q ^ 2)
          γ γ' dθ := by
  intro lB wc
  have hscale := dimless_scale_identity (q := q) hm hB
  have hlB : lB ≠ 0 := magneticLength_ne_zero hm hB
  have hwc : q * B = m * wc := by
    dsimp only [wc]; rw [cyclotronFreq_def]; field_simp [hm.ne']
  rw [relPolarLagrangian_def, dimlessRelLagrangian_def, pot1_def]
  have hkin :
      (m / 4) * ((lB * wc * γ') ^ 2 + (lB * γ) ^ 2 * (wc * dθ) ^ 2) +
        (q * B / 4) * (lB * γ) ^ 2 * (wc * dθ) =
      (q ^ 2 / lB) * ((γ' ^ 2 + γ ^ 2 * (dθ ^ 2 + dθ)) / 4) := by
    rw [← hscale, hwc]; ring
  have hpot :
      a / (lB * γ) + b / (lB * γ) ^ 2 + c * (lB * γ) + d * (lB * γ) ^ 2 =
      (q ^ 2 / lB) *
        (a / (q ^ 2 * γ) + b / (q ^ 2 * lB * γ ^ 2) +
          c * lB ^ 2 * γ / q ^ 2 + d * lB ^ 3 * γ ^ 2 / q ^ 2) := by
    by_cases hγ : γ = 0
    · subst hγ
      simp only [mul_zero, div_zero, zero_pow two_ne_zero, zero_div, add_zero]
    · field_simp [hlB, hq, hγ]
  linarith

/-- Specialization of `relPolarLagrangian_pot1_scaling` to `a = q²`, yielding the dimensionless
potential `dimlessPot1` (Eq. (17)). -/
theorem relPolarLagrangian_pot1_dimless {m q B : ℝ} (hm : 0 < m) (hB : B ≠ 0) (hq : q ≠ 0)
    (b c d γ γ' dθ : ℝ) :
    let lB := magneticLength m B
    let wc := cyclotronFreq q m B
    relPolarLagrangian m q B (pot1 (q ^ 2) b c d) (lB * γ) (lB * wc * γ') (wc * dθ) =
      (q ^ 2 / lB) *
        dimlessRelLagrangian
          (dimlessPot1 (b / (q ^ 2 * lB)) (c * lB ^ 2 / q ^ 2) (d * lB ^ 3 / q ^ 2))
          γ γ' dθ := by
  intro lB wc
  have h := relPolarLagrangian_pot1_scaling hm hB hq (q ^ 2) b c d γ γ' dθ
  dsimp only [lB, wc] at h ⊢
  rw [h]
  congr 1
  rw [dimlessRelLagrangian_def, dimlessRelLagrangian_def, dimlessPot1_def]
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  by_cases hγ : γ = 0
  · subst hγ
    simp only [mul_zero, div_zero, zero_pow two_ne_zero, zero_div, add_zero]
  · field_simp [hq2, hγ]

/-- Dimensionless scaling of `relPolarHamiltonian` along a polar trajectory with `a = q²`
(Eq. (18)). -/
theorem relPolarHamiltonian_pot1_scaling {m q B : ℝ} (hm : 0 < m) (hB : B ≠ 0) (hq : q ≠ 0)
    {γ : ℝ} (hγ : γ ≠ 0) (b c d γ' dθ : ℝ) :
    let lB := magneticLength m B
    let wc := cyclotronFreq q m B
    let ρ := lB * γ
    let ρ' := lB * wc * γ'
    let θ' := wc * dθ
    relPolarHamiltonian m q B (pot1 (q ^ 2) b c d) ρ (m * ρ' / 2)
        ((2 * m * ρ ^ 2 * θ' + q * B * ρ ^ 2) / 4) =
      (q ^ 2 / lB) *
        dimlessRelHamiltonian
          (dimlessPot1 (b / (q ^ 2 * lB)) (c * lB ^ 2 / q ^ 2) (d * lB ^ 3 / q ^ 2))
          γ γ' dθ := by
  intro lB wc ρ ρ' θ'
  have hlB : lB ≠ 0 := magneticLength_ne_zero hm hB
  rw [relPolarHamiltonian_eq_energy hm.ne' (mul_ne_zero hlB hγ)]
  have hscale := dimless_scale_identity (q := q) hm hB
  rw [dimlessRelHamiltonian_def, pot1_def, dimlessPot1_def]
  have hkin :
      (m / 4) * (ρ' ^ 2 + ρ ^ 2 * θ' ^ 2) =
        (q ^ 2 / lB) * ((γ' ^ 2 + γ ^ 2 * dθ ^ 2) / 4) := by
    dsimp only [ρ, ρ', θ']; rw [← hscale]; ring
  have hpot :
      q ^ 2 / ρ + b / ρ ^ 2 + c * ρ + d * ρ ^ 2 =
        (q ^ 2 / lB) *
          (1 / γ + b / (q ^ 2 * lB) / γ ^ 2 +
            c * lB ^ 2 / q ^ 2 * γ + d * lB ^ 3 / q ^ 2 * γ ^ 2) := by
    dsimp only [ρ]; field_simp [hlB, hq, hγ]
  linarith

/-- Effective-potential decomposition of the dimensionless relative Hamiltonian for `V₁`
(Eqs. (23), (26)–(28)). -/
theorem dimlessRelHamiltonian_pot1_eq (B Γ Δ γ γ' dθ : ℝ) :
    dimlessRelHamiltonian (dimlessPot1 B Γ Δ) γ γ' dθ =
      γ' ^ 2 / 4 + effPot1 B Γ Δ (pThetaRel γ dθ) γ ∧
    relKinetic (pThetaRel γ dθ) γ γ' + dimlessPot1 B Γ Δ γ =
      γ' ^ 2 / 4 + effPot1 B Γ Δ (pThetaRel γ dθ) γ := by
  have heff : effPot1 B Γ Δ (pThetaRel γ dθ) γ =
      relEffectivePotential (dimlessPot1 B Γ Δ) (pThetaRel γ dθ) γ := by
    rw [effPot1_def, relEffectivePotential_def, dimlessPot1_def]
  rw [heff]
  exact dimlessRelHamiltonian_eq_effPot (dimlessPot1 B Γ Δ) γ γ' dθ

/-! ### Conserved angular momentum and Newton equations -/

/-- Auxiliary polynomial factor `Λ` appearing in the angular Newton equation
Eq. (20) (Eq. (21)). -/
noncomputable def pot1_lambda (B Γ Δ pθ H γ γ' : ℝ) : ℝ :=
  γ ^ 4 * (-Δ - 1 / 16) + γ ^ 3 * (-Γ) + γ ^ 2 * (H - γ' ^ 2 / 4 + pθ / 2) - pθ ^ 2 - B

lemma pot1_lambda_def (B Γ Δ pθ H γ γ' : ℝ) :
    pot1_lambda B Γ Δ pθ H γ γ' =
      γ ^ 4 * (-Δ - 1 / 16) + γ ^ 3 * (-Γ) + γ ^ 2 * (H - γ' ^ 2 / 4 + pθ / 2) - pθ ^ 2 - B :=
  (rfl)

/-- Along an energy surface `H = γ'²/4 + effPot1 B Γ Δ pθ γ` with `γ ≠ 0`, the factor
`pot1_lambda` simplifies identically to `γ` (Eq. (21)). -/
theorem pot1_lambda_eq_gamma {B Γ Δ pθ H γ γ' : ℝ} (hγ : γ ≠ 0)
    (hH : H = γ' ^ 2 / 4 + effPot1 B Γ Δ pθ γ) :
    pot1_lambda B Γ Δ pθ H γ γ' = γ := by
  rw [pot1_lambda_def, hH, effPot1_def]
  field_simp [hγ]
  ring

private lemma hasDerivAt_const_div_sq (c : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ c / r ^ 2) (-(2 * c / γ ^ 3)) γ := by
  have hd := (hasDerivAt_const γ c).div (hasDerivAt_pow 2 γ) (pow_ne_zero 2 hγ)
  refine hd.congr_deriv ?_
  field_simp [hγ]
  ring

private lemma hasDerivAt_one_div {γ : ℝ} (hγ : γ ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ 1 / r) (-(1 / γ ^ 2)) γ := by
  have hd := (hasDerivAt_const γ (1 : ℝ)).div (hasDerivAt_id' γ) hγ
  refine hd.congr_deriv ?_
  ring

/-- Radial partial derivative of `dimlessRelLagrangian (dimlessPot1 B Γ Δ)` at `γ ≠ 0`,
matching the right-hand side of the radial Euler–Lagrange equation. -/
theorem pot1_radial_eulerLagrange_deriv (B Γ Δ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (γ' dθ : ℝ) :
    HasDerivAt (fun r ↦ dimlessRelLagrangian (dimlessPot1 B Γ Δ) r γ' dθ)
      ((1 / 2) * γ * (dθ ^ 2 + dθ) + 1 / γ ^ 2 + 2 * B / γ ^ 3 - Γ - 2 * Δ * γ) γ := by
  have hf :
      (fun r ↦ dimlessRelLagrangian (dimlessPot1 B Γ Δ) r γ' dθ) =
        fun r ↦ (γ' ^ 2 + r ^ 2 * (dθ ^ 2 + dθ)) / 4 -
          (1 / r + B / r ^ 2 + Γ * r + Δ * r ^ 2) :=
    funext fun r ↦ by rw [dimlessRelLagrangian_def, dimlessPot1_def]
  rw [hf]
  have h1 := (((hasDerivAt_pow 2 γ).mul_const (dθ ^ 2 + dθ)).const_add (γ' ^ 2)).div_const 4
  have hlin := (hasDerivAt_id γ).const_mul Γ
  have hquad := (hasDerivAt_pow 2 γ).const_mul Δ
  refine (h1.sub ((((hasDerivAt_one_div hγ).add
      (hasDerivAt_const_div_sq B hγ)).add hlin).add hquad)).congr_deriv ?_
  ring

/-- Equivalence of Eq. (19) with the radial Euler–Lagrange equation given
`H = γ'²/4 + effPot1 B Γ Δ pθ γ` and `γ ≠ 0`. -/
theorem pot1_newton_rel_1_iff_of_effPot {B Γ Δ pθ H γ γ' γ'' dθ : ℝ} (hγ : γ ≠ 0)
    (hH : H = γ' ^ 2 / 4 + effPot1 B Γ Δ pθ γ) :
    γ ^ 4 * (dθ + dθ ^ 2 - 8 * Δ - 1 / 4) + γ ^ 3 * (-γ'' - 6 * Γ) +
        γ ^ 2 * (4 * H - γ' ^ 2 + 2 * pθ) + γ * (-2) - 4 * pθ ^ 2 = 0 ↔
      (1 / 2) * γ'' =
        (1 / 2) * γ * (dθ ^ 2 + dθ) + 1 / γ ^ 2 + 2 * B / γ ^ 3 - Γ - 2 * Δ * γ := by
  have hid :
      γ ^ 4 * (dθ + dθ ^ 2 - 8 * Δ - 1 / 4) + γ ^ 3 * (-γ'' - 6 * Γ) +
          γ ^ 2 * (4 * H - γ' ^ 2 + 2 * pθ) + γ * (-2) - 4 * pθ ^ 2 =
        2 * γ ^ 3 *
          ((1 / 2) * γ * (dθ ^ 2 + dθ) + 1 / γ ^ 2 + 2 * B / γ ^ 3 - Γ - 2 * Δ * γ -
            (1 / 2) * γ'') := by
    rw [hH, effPot1_def]
    field_simp [hγ]
    ring
  rw [hid]
  have hcoef : 2 * γ ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hγ)
  constructor
  · intro h
    linarith [(mul_eq_zero.mp h).resolve_left hcoef]
  · intro h
    rw [show (1 / 2) * γ * (dθ ^ 2 + dθ) + 1 / γ ^ 2 + 2 * B / γ ^ 3 - Γ - 2 * Δ * γ -
        (1 / 2) * γ'' = 0 by linarith, mul_zero]

/-- Equivalence of Eq. (19) with the radial Euler–Lagrange equation when
`pθ = pThetaRel γ dθ` and `H = dimlessRelHamiltonian (dimlessPot1 B Γ Δ) γ γ' dθ`. -/
theorem pot1_newton_rel_1_iff {B Γ Δ pθ H γ γ' γ'' dθ : ℝ} (hγ : γ ≠ 0)
    (hpθ : pθ = pThetaRel γ dθ)
    (hH : H = dimlessRelHamiltonian (dimlessPot1 B Γ Δ) γ γ' dθ) :
    γ ^ 4 * (dθ + dθ ^ 2 - 8 * Δ - 1 / 4) + γ ^ 3 * (-γ'' - 6 * Γ) +
        γ ^ 2 * (4 * H - γ' ^ 2 + 2 * pθ) + γ * (-2) - 4 * pθ ^ 2 = 0 ↔
      (1 / 2) * γ'' =
        (1 / 2) * γ * (dθ ^ 2 + dθ) + 1 / γ ^ 2 + 2 * B / γ ^ 3 - Γ - 2 * Δ * γ := by
  have hHeff : H = γ' ^ 2 / 4 + effPot1 B Γ Δ pθ γ := by
    rw [hH, hpθ]
    exact (dimlessRelHamiltonian_pot1_eq B Γ Δ γ γ' dθ).1
  exact pot1_newton_rel_1_iff_of_effPot hγ hHeff

/-- Direct deduction of Eq. (19) from the radial Euler–Lagrange equation. -/
theorem pot1_newton_rel_1_of_radialEL {B Γ Δ pθ H γ γ' γ'' dθ : ℝ} (hγ : γ ≠ 0)
    (hpθ : pθ = pThetaRel γ dθ)
    (hH : H = dimlessRelHamiltonian (dimlessPot1 B Γ Δ) γ γ' dθ)
    (hEL : (1 / 2) * γ'' =
      (1 / 2) * γ * (dθ ^ 2 + dθ) + 1 / γ ^ 2 + 2 * B / γ ^ 3 - Γ - 2 * Δ * γ) :
    γ ^ 4 * (dθ + dθ ^ 2 - 8 * Δ - 1 / 4) + γ ^ 3 * (-γ'' - 6 * Γ) +
        γ ^ 2 * (4 * H - γ' ^ 2 + 2 * pθ) + γ * (-2) - 4 * pθ ^ 2 = 0 :=
  (pot1_newton_rel_1_iff hγ hpθ hH).2 hEL

/-- Repaired angular Newton equation Eq. (20) (with `dθ' = θ'' / ω_c²`, fixing
the source typo `ω²` for `ω_c²`): on the energy surface `H = γ'²/4 + effPot1 B Γ Δ pθ γ` with
`γ ≠ 0`, `2 Λ γ' dθ + Λ² dθ' + Λ γ' = 0` is equivalent to `2 γ γ' dθ + γ² dθ' + γ γ' = 0`. -/
theorem pot1_newton_rel_2_iff {B Γ Δ pθ H γ γ' dθ dθ' : ℝ} (hγ : γ ≠ 0)
    (hH : H = γ' ^ 2 / 4 + effPot1 B Γ Δ pθ γ) :
    let Λ := pot1_lambda B Γ Δ pθ H γ γ'
    2 * Λ * γ' * dθ + Λ ^ 2 * dθ' + Λ * γ' = 0 ↔
      2 * γ * γ' * dθ + γ ^ 2 * dθ' + γ * γ' = 0 := by
  intro Λ
  rw [show Λ = γ from pot1_lambda_eq_gamma hγ hH]

/-- Deduction of the repaired Eq. (20) from the dimensionless angular equation. -/
theorem pot1_newton_rel_2_of_angular {B Γ Δ pθ H γ γ' dθ dθ' : ℝ} (hγ : γ ≠ 0)
    (hH : H = γ' ^ 2 / 4 + effPot1 B Γ Δ pθ γ)
    (hang : 2 * γ * γ' * dθ + γ ^ 2 * dθ' + γ * γ' = 0) :
    let Λ := pot1_lambda B Γ Δ pθ H γ γ'
    2 * Λ * γ' * dθ + Λ ^ 2 * dθ' + Λ * γ' = 0 :=
  (pot1_newton_rel_2_iff hγ hH).2 hang

/-- Conservation of `pThetaRel` along trajectories satisfying the repaired Eq. (20)
and the `V₁` energy identity (Eq. (22)). -/
theorem pot1_pThetaRel_hasDerivAt_zero {B Γ Δ pθ H : ℝ} {γ γ' dθ dθ' : ℝ → ℝ}
    (hγ : ∀ τ, HasDerivAt γ (γ' τ) τ) (hdθ : ∀ τ, HasDerivAt dθ (dθ' τ) τ)
    (hγ_ne : ∀ τ, γ τ ≠ 0)
    (hH : ∀ τ, H = γ' τ ^ 2 / 4 + effPot1 B Γ Δ pθ (γ τ))
    (hnewton2 : ∀ τ,
      let Λ := pot1_lambda B Γ Δ pθ H (γ τ) (γ' τ)
      2 * Λ * γ' τ * dθ τ + Λ ^ 2 * dθ' τ + Λ * γ' τ = 0)
    (τ : ℝ) :
    HasDerivAt (fun s ↦ pThetaRel (γ s) (dθ s)) 0 τ :=
  pThetaRel_hasDerivAt_zero hγ hdθ
    (fun s ↦ (pot1_newton_rel_2_iff (hγ_ne s) (hH s)).1 (hnewton2 s)) τ

/-! ### Turning-point polynomial `G₁` -/

/-- Exact turning-point identity `H - V_eff(γ) = G₁(γ) / (16 γ²)` for `γ ≠ 0`
(Eqs. (25), (29)). -/
theorem effPot1_energy_sub_eq (B Γ Δ pθ H : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    H - effPot1 B Γ Δ pθ γ = (polyG1 B Γ Δ pθ H).eval γ / (16 * γ ^ 2) := by
  rw [effPot1_def, polyG1_eval]
  field_simp [hγ]
  ring

/-- Turning points `H - effPot1 = 0` at `γ ≠ 0` coincide with roots of `polyG1`
(Eq. (29)). -/
theorem effPot1_turning_point_iff (B Γ Δ pθ H : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    H - effPot1 B Γ Δ pθ γ = 0 ↔ (polyG1 B Γ Δ pθ H).eval γ = 0 := by
  rw [effPot1_energy_sub_eq B Γ Δ pθ H hγ, div_eq_zero_iff]
  have hden : 16 * γ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hγ)
  simp [hden]

/-- Radial kinetic energy identity `4 γ² γ'² = G₁(γ)` on an energy surface
`H = γ'²/4 + effPot1 B Γ Δ pθ γ` with `γ ≠ 0`. -/
theorem relKinetic_eq_eval_polyG1 {B Γ Δ pθ H γ γ' : ℝ} (hγ : γ ≠ 0)
    (hH : H = γ' ^ 2 / 4 + effPot1 B Γ Δ pθ γ) :
    4 * γ ^ 2 * γ' ^ 2 = (polyG1 B Γ Δ pθ H).eval γ := by
  have hsub := effPot1_energy_sub_eq B Γ Δ pθ H hγ
  have hden : 16 * γ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hγ)
  have hmul : (polyG1 B Γ Δ pθ H).eval γ = (H - effPot1 B Γ Δ pθ γ) * (16 * γ ^ 2) := by
    rw [hsub, div_mul_cancel₀ _ hden]
  rw [hmul, hH]
  ring

/-! ### Effective force derivative, asymptotics, and boundedness -/

/-- Exact negative radial derivative `-∂V_eff/∂γ` of `effPot1` (note the factor of `2` on the
`1/γ³` and `γ` terms relative to the right-hand side of Eq. (31)). -/
noncomputable def effForce1 (B Γ Δ pθ γ : ℝ) : ℝ :=
  2 * (pθ ^ 2 + B) / γ ^ 3 + 1 / γ ^ 2 - Γ - 2 * (1 / 16 + Δ) * γ

lemma effForce1_def (B Γ Δ pθ γ : ℝ) :
    effForce1 B Γ Δ pθ γ =
      2 * (pθ ^ 2 + B) / γ ^ 3 + 1 / γ ^ 2 - Γ - 2 * (1 / 16 + Δ) * γ := (rfl)

/-- Right-hand side of Eq. (31) in the paper, without the differentiation factors of `2`
on `(pθ² + B)/γ³` and `γ (1/16 + Δ)`. -/
noncomputable def rhsForce1 (B Γ Δ pθ γ : ℝ) : ℝ :=
  (pθ ^ 2 + B) / γ ^ 3 + 1 / γ ^ 2 - Γ - γ * (1 / 16 + Δ)

lemma rhsForce1_def (B Γ Δ pθ γ : ℝ) :
    rhsForce1 B Γ Δ pθ γ =
      (pθ ^ 2 + B) / γ ^ 3 + 1 / γ ^ 2 - Γ - γ * (1 / 16 + Δ) := (rfl)

/-- Exact radial derivative of `effPot1` at `γ ≠ 0` (Eq. (31)). -/
theorem hasDerivAt_effPot1 (B Γ Δ pθ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    HasDerivAt (effPot1 B Γ Δ pθ)
      (-(2 * (pθ ^ 2 + B) / γ ^ 3 + 1 / γ ^ 2 - Γ - 2 * (1 / 16 + Δ) * γ)) γ := by
  have heq : ∀ᶠ r in 𝓝 γ,
      effPot1 B Γ Δ pθ r =
        (pθ ^ 2 + B) / r ^ 2 + 1 / r + Γ * r + (1 / 16 + Δ) * r ^ 2 - pθ / 2 := by
    filter_upwards [eventually_ne_nhds hγ] with r hr
    rw [effPot1_def]
    field_simp [hr]
    ring
  have htot :=
    (((((hasDerivAt_const_div_sq (pθ ^ 2 + B) hγ).add (hasDerivAt_one_div hγ)).add
      ((hasDerivAt_id γ).const_mul Γ)).add
      ((hasDerivAt_pow 2 γ).const_mul (1 / 16 + Δ))).sub_const (pθ / 2))
  refine (htot.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- Exact radial force `-∂V_eff1/∂γ = effForce1` for `γ ≠ 0` (Eq. (31)). -/
theorem neg_deriv_effPot1_eq (B Γ Δ pθ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    -deriv (effPot1 B Γ Δ pθ) γ = effForce1 B Γ Δ pθ γ := by
  rw [(hasDerivAt_effPot1 B Γ Δ pθ hγ).deriv, effForce1_def]
  ring

private lemma tendsto_quartic_zero (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    Tendsto (fun γ : ℝ ↦ c₀ + c₁ * γ + c₂ * γ ^ 2 + c₃ * γ ^ 3 + c₄ * γ ^ 4)
      (𝓝[>] 0) (𝓝 c₀) := by
  have hid : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hlim :=
    ((((tendsto_const_nhds (x := c₀)).add (hid.const_mul c₁)).add
      ((hid.pow 2).const_mul c₂)).add ((hid.pow 3).const_mul c₃)).add
      ((hid.pow 4).const_mul c₄)
  simpa using hlim

private lemma tendsto_quartic_inv_atTop (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    Tendsto (fun γ : ℝ ↦ c₀ + c₁ * γ⁻¹ + c₂ * γ⁻¹ ^ 2 + c₃ * γ⁻¹ ^ 3 + c₄ * γ⁻¹ ^ 4)
      atTop (𝓝 c₀) := by
  have hinv : Tendsto (fun γ : ℝ ↦ γ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim :=
    ((((tendsto_const_nhds (x := c₀)).add (hinv.const_mul c₁)).add
      ((hinv.pow 2).const_mul c₂)).add ((hinv.pow 3).const_mul c₃)).add
      ((hinv.pow 4).const_mul c₄)
  simpa using hlim

/-- Asymptotic ratio of the exact effective force `-∂V_eff/∂γ` to `(pθ² + B)/γ³` as `γ → 0⁺`:
the limit is `2` for `pθ² + B ≠ 0` (reflecting the derivative factor from `(pθ² + B)/γ²`). -/
theorem effPot1_neg_deriv_tendsto_zero {B Γ Δ pθ : ℝ} (hB : pθ ^ 2 + B ≠ 0) :
    Tendsto (fun γ ↦ effForce1 B Γ Δ pθ γ / ((pθ ^ 2 + B) / γ ^ 3)) (𝓝[>] 0) (𝓝 2) := by
  have hev : (fun γ ↦ effForce1 B Γ Δ pθ γ / ((pθ ^ 2 + B) / γ ^ 3)) =ᶠ[𝓝[>] 0]
      fun γ ↦ 2 + (1 / (pθ ^ 2 + B)) * γ + 0 * γ ^ 2 +
        (-Γ / (pθ ^ 2 + B)) * γ ^ 3 + (-(2 * (1 / 16 + Δ)) / (pθ ^ 2 + B)) * γ ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [effForce1_def]
    field_simp [hB, hγ.ne']
    ring
  exact (tendsto_congr' hev).2 (tendsto_quartic_zero _ _ _ _ _)

/-- Asymptotic ratio of the exact effective force `-∂V_eff/∂γ` to `-γ (1/16 + Δ)` as `γ → +∞`:
the limit is `2` for `1/16 + Δ ≠ 0`. -/
theorem effPot1_neg_deriv_tendsto_atTop {B Γ Δ pθ : ℝ} (hΔ : 1 / 16 + Δ ≠ 0) :
    Tendsto (fun γ ↦ effForce1 B Γ Δ pθ γ / (-γ * (1 / 16 + Δ))) atTop (𝓝 2) := by
  have h16 : 1 + 16 * Δ ≠ 0 := by intro h; apply hΔ; linarith
  have hev : (fun γ ↦ effForce1 B Γ Δ pθ γ / (-γ * (1 / 16 + Δ))) =ᶠ[atTop]
      fun γ ↦ 2 + (Γ / (1 / 16 + Δ)) * γ⁻¹ + 0 * γ⁻¹ ^ 2 +
        (-(1 / (1 / 16 + Δ))) * γ⁻¹ ^ 3 +
        (-(2 * (pθ ^ 2 + B)) / (1 / 16 + Δ)) * γ⁻¹ ^ 4 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    rw [effForce1_def]
    field_simp [h16, hγ.ne']
    ring
  exact (tendsto_congr' hev).2 (tendsto_quartic_inv_atTop _ _ _ _ _)

/-- Asymptotic ratio matching Eq. (32) for the printed force expression `rhsForce1`. -/
theorem rhsForce1_tendsto_zero {B Γ Δ pθ : ℝ} (hB : pθ ^ 2 + B ≠ 0) :
    Tendsto (fun γ ↦ rhsForce1 B Γ Δ pθ γ / ((pθ ^ 2 + B) / γ ^ 3)) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun γ ↦ rhsForce1 B Γ Δ pθ γ / ((pθ ^ 2 + B) / γ ^ 3)) =ᶠ[𝓝[>] 0]
      fun γ ↦ 1 + (1 / (pθ ^ 2 + B)) * γ + 0 * γ ^ 2 +
        (-Γ / (pθ ^ 2 + B)) * γ ^ 3 + (-(1 / 16 + Δ) / (pθ ^ 2 + B)) * γ ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [rhsForce1_def]
    field_simp [hB, hγ.ne']
    ring
  exact (tendsto_congr' hev).2 (tendsto_quartic_zero _ _ _ _ _)

/-- Asymptotic ratio matching Eq. (35) for the printed force expression `rhsForce1`. -/
theorem rhsForce1_tendsto_atTop {B Γ Δ pθ : ℝ} (hΔ : 1 / 16 + Δ ≠ 0) :
    Tendsto (fun γ ↦ rhsForce1 B Γ Δ pθ γ / (-γ * (1 / 16 + Δ))) atTop (𝓝 1) := by
  have h16 : 1 + 16 * Δ ≠ 0 := by intro h; apply hΔ; linarith
  have hev : (fun γ ↦ rhsForce1 B Γ Δ pθ γ / (-γ * (1 / 16 + Δ))) =ᶠ[atTop]
      fun γ ↦ 1 + (Γ / (1 / 16 + Δ)) * γ⁻¹ + 0 * γ⁻¹ ^ 2 +
        (-(1 / (1 / 16 + Δ))) * γ⁻¹ ^ 3 +
        (-(pθ ^ 2 + B) / (1 / 16 + Δ)) * γ⁻¹ ^ 4 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    rw [rhsForce1_def]
    field_simp [h16, hγ.ne']
    ring
  exact (tendsto_congr' hev).2 (tendsto_quartic_inv_atTop _ _ _ _ _)

/-- Repulsive effective force near `γ → 0⁺` when `B > -pθ²` (Eq. (34)):
`effForce1 → +∞`, and in particular `effForce1 > 0` near `0⁺`. -/
theorem effForce1_repulsive_near_zero {B Γ Δ pθ : ℝ} (hB : -pθ ^ 2 < B) :
    Tendsto (effForce1 B Γ Δ pθ) (𝓝[>] 0) atTop ∧
      ∀ᶠ γ in 𝓝[>] 0, 0 < effForce1 B Γ Δ pθ γ := by
  have hpos : 0 < pθ ^ 2 + B := by linarith
  have hcub : Tendsto (fun γ : ℝ ↦ γ ^ 3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      exact pow_pos hγ 3
  have hinv3 : Tendsto (fun γ : ℝ ↦ (pθ ^ 2 + B) / γ ^ 3) (𝓝[>] 0) atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp hcub).atTop_mul_const hpos).congr fun γ ↦ ?_
    simp only [div_eq_mul_inv, mul_comm, Function.comp_apply]
  have hmul := hinv3.atTop_mul_pos two_pos
    (effPot1_neg_deriv_tendsto_zero (Γ := Γ) (Δ := Δ) hpos.ne')
  have hev : (fun γ ↦ ((pθ ^ 2 + B) / γ ^ 3) * (effForce1 B Γ Δ pθ γ / ((pθ ^ 2 + B) / γ ^ 3)))
      =ᶠ[𝓝[>] 0] effForce1 B Γ Δ pθ := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact mul_div_cancel₀ _ (div_ne_zero hpos.ne' (pow_ne_zero 3 hγ.ne'))
  have htend : Tendsto (effForce1 B Γ Δ pθ) (𝓝[>] 0) atTop := (tendsto_congr' hev).1 hmul
  exact ⟨htend, htend.eventually_gt_atTop 0⟩

/-- Attractive effective force as `γ → +∞` when `Δ > -1/16` (Eq. (37)):
`effForce1 → -∞`, and in particular `effForce1 < 0` for all sufficiently large `γ`. -/
theorem effForce1_attractive_atTop {B Γ Δ pθ : ℝ} (hΔ : -(1 / 16 : ℝ) < Δ) :
    Tendsto (effForce1 B Γ Δ pθ) atTop atBot ∧
      ∀ᶠ γ in atTop, effForce1 B Γ Δ pθ γ < 0 := by
  have hpos : 0 < 1 / 16 + Δ := by linarith
  have h16 : 1 + 16 * Δ ≠ 0 := by linarith
  have hmul := (tendsto_id.atTop_mul_const hpos).atTop_mul_neg (by norm_num)
    (effPot1_neg_deriv_tendsto_atTop (B := B) (Γ := Γ) (pθ := pθ) hpos.ne').neg
  have hev :
      (fun γ ↦ (γ * (1 / 16 + Δ)) * -(effForce1 B Γ Δ pθ γ / (-γ * (1 / 16 + Δ))))
        =ᶠ[atTop] effForce1 B Γ Δ pθ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    field_simp [h16, hγ.ne']
  have htend : Tendsto (effForce1 B Γ Δ pθ) atTop atBot := (tendsto_congr' hev).1 hmul
  exact ⟨htend, htend.eventually_lt_atBot 0⟩

/-- Blow-up of `effPot1` to `+∞` as `γ → 0⁺` under `B > -pθ²` (`AmirVallieres.tex:349`). -/
theorem effPot1_tendsto_atTop_nhdsWithin_zero {B Γ Δ pθ : ℝ} (hB : -pθ ^ 2 < B) :
    Tendsto (effPot1 B Γ Δ pθ) (𝓝[>] 0) atTop := by
  have hpos : 0 < pθ ^ 2 + B := by linarith
  have hsq : Tendsto (fun γ : ℝ ↦ γ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      exact sq_pos_of_pos hγ
  have hprod := (tendsto_inv_nhdsGT_zero.comp hsq).atTop_mul_pos hpos
    (tendsto_quartic_zero (pθ ^ 2 + B) 1 (-(pθ / 2)) Γ (1 / 16 + Δ))
  have hev :
      (fun γ : ℝ ↦ (γ ^ 2)⁻¹ *
          ((pθ ^ 2 + B) + 1 * γ + -(pθ / 2) * γ ^ 2 + Γ * γ ^ 3 + (1 / 16 + Δ) * γ ^ 4))
        =ᶠ[𝓝[>] 0] effPot1 B Γ Δ pθ := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [effPot1_def]
    field_simp [hγ.ne']
    ring
  exact (tendsto_congr' hev).1 hprod

/-- Blow-up of `effPot1` to `+∞` as `γ → +∞` under `Δ > -1/16` (`AmirVallieres.tex:349`). -/
theorem effPot1_tendsto_atTop_atTop {B Γ Δ pθ : ℝ} (hΔ : -(1 / 16 : ℝ) < Δ) :
    Tendsto (effPot1 B Γ Δ pθ) atTop atTop := by
  have hpos : 0 < 1 / 16 + Δ := by linarith
  have hprod := (tendsto_pow_atTop two_ne_zero).atTop_mul_pos hpos
    (tendsto_quartic_inv_atTop (1 / 16 + Δ) Γ (-(pθ / 2)) 1 (pθ ^ 2 + B))
  have hev :
      (fun γ : ℝ ↦ γ ^ 2 *
          ((1 / 16 + Δ) + Γ * γ⁻¹ + -(pθ / 2) * γ⁻¹ ^ 2 + 1 * γ⁻¹ ^ 3 +
            (pθ ^ 2 + B) * γ⁻¹ ^ 4))
        =ᶠ[atTop] effPot1 B Γ Δ pθ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    rw [effPot1_def]
    field_simp [hγ.ne']
    ring
  exact (tendsto_congr' hev).1 hprod

/-- Boundedness of orbits for `V₁` (Eqs. (30), (34), (37)):
when `B > -pθ²` and `Δ > -1/16`, for every energy `H` there exist `0 < γmin ≤ γmax` confining
all accessible radii with `effPot1 B Γ Δ pθ γ ≤ H` to `[γmin, γmax]`. -/
theorem effPot1_bounded_orbit {B Γ Δ pθ : ℝ} (hB : -pθ ^ 2 < B) (hΔ : -(1 / 16 : ℝ) < Δ)
    (H : ℝ) :
    ∃ γmin γmax : ℝ, 0 < γmin ∧ γmin ≤ γmax ∧
      ∀ γ : ℝ, 0 < γ → effPot1 B Γ Δ pθ γ ≤ H → γmin ≤ γ ∧ γ ≤ γmax :=
  bounded_orbit_of_effectivePotential_tendsto
    (effPot1_tendsto_atTop_nhdsWithin_zero hB) (effPot1_tendsto_atTop_atTop hΔ) H

/-! ### Descartes' rule of signs turning-point bound -/

private lemma polyG1_coeff (B Γ Δ pθ H : ℝ) (n : ℕ) :
    (polyG1 B Γ Δ pθ H).coeff n =
      (if n = 4 then -1 - 16 * Δ else 0) + (if n = 3 then -16 * Γ else 0) +
        (if n = 2 then 16 * H + 8 * pθ else 0) + (if n = 1 then -16 else 0) +
        (if n = 0 then -16 * B - 16 * pθ ^ 2 else 0) := by
  rw [polyG1_def]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one, mul_zero,
    eq_comm (a := 1)]

/-- Under `B > -pθ²` and `Δ > -1/16`, `polyG1` is nonzero of degree `4` with strictly negative
value at `0`. -/
theorem polyG1_ne_zero_of_bounds {B Γ Δ pθ H : ℝ}
    (hB : -pθ ^ 2 < B) (hΔ : -(1 / 16 : ℝ) < Δ) :
    polyG1 B Γ Δ pθ H ≠ 0 ∧ (polyG1 B Γ Δ pθ H).natDegree = 4 ∧
      (polyG1 B Γ Δ pθ H).eval 0 < 0 := by
  have hdeg : (polyG1 B Γ Δ pθ H).natDegree = 4 := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [polyG1_coeff]
      simp [show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega,
        show n ≠ 1 by omega, show n ≠ 0 by omega]
    · apply le_natDegree_of_ne_zero
      rw [polyG1_coeff]; norm_num; linarith
  have hne : polyG1 B Γ Δ pθ H ≠ 0 := by
    intro hzero; rw [hzero, natDegree_zero] at hdeg; norm_num at hdeg
  have hev0 : (polyG1 B Γ Δ pθ H).eval 0 < 0 := by rw [polyG1_eval]; linarith
  exact ⟨hne, hdeg, hev0⟩

/-- Sign-variation bound for `polyG1`: under `B > -pθ²` and `Δ > -1/16`, `a₄ < 0`, `a₁ < 0`,
and `a₀ < 0`, so `polyG1` has at most `2` sign variations (`AmirVallieres.tex:414–426`). -/
theorem polyG1_signVariations_le_two {B Γ Δ pθ H : ℝ}
    (hB : -pθ ^ 2 < B) (hΔ : -(1 / 16 : ℝ) < Δ) :
    (polyG1 B Γ Δ pθ H).signVariations ≤ 2 := by
  obtain ⟨hne, hdeg, _⟩ := polyG1_ne_zero_of_bounds (Γ := Γ) (H := H) hB hΔ
  have hlist : (polyG1 B Γ Δ pθ H).coeffList =
      [-1 - 16 * Δ, -16 * Γ, 16 * H + 8 * pθ, -16, -16 * B - 16 * pθ ^ 2] := by
    rw [Polynomial.coeffList_of_ne_zero hne, hdeg]
    simp [List.range_succ, polyG1_coeff]
  rw [Polynomial.signVariations, hlist]
  exact signVariations_five_neg_neg_le_two (by linarith) (by norm_num) (by linarith)

/-- Descartes' rule of signs turning-point bound for `V₁` (`AmirVallieres.tex:414–426`):
under `B > -pθ²` and `Δ > -1/16`, `polyG1` has at most two positive roots and at most two
non-negative roots. -/
theorem polyG1_pos_roots_le_two {B Γ Δ pθ H : ℝ}
    (hB : -pθ ^ 2 < B) (hΔ : -(1 / 16 : ℝ) < Δ) :
    (polyG1 B Γ Δ pθ H).roots.countP (0 < ·) ≤ 2 ∧
      (polyG1 B Γ Δ pθ H).roots.countP (0 ≤ ·) ≤ 2 := by
  have hpos : (polyG1 B Γ Δ pθ H).roots.countP (0 < ·) ≤ 2 :=
    (Polynomial.roots_countP_pos_le_signVariations _).trans
      (polyG1_signVariations_le_two hB hΔ)
  refine ⟨hpos, ?_⟩
  obtain ⟨hne, _, hev0⟩ := polyG1_ne_zero_of_bounds (Γ := Γ) (H := H) hB hΔ
  have h0_not_mem : (0 : ℝ) ∉ (polyG1 B Γ Δ pθ H).roots := fun hmem ↦
    hev0.ne ((mem_roots hne).1 hmem)
  have hcount_eq :
      (polyG1 B Γ Δ pθ H).roots.countP (0 ≤ ·) = (polyG1 B Γ Δ pθ H).roots.countP (0 < ·) := by
    apply Multiset.countP_congr rfl
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ h0_not_mem (h ▸ hx)
    simp [lt_iff_le_and_ne, hx0.symm]
  rw [hcount_eq]
  exact hpos

/-! ### Apsidal quadrature and periodicity criterion -/

/-- Elliptic apsidal quadrature formula for `V₁` (Eq. (24)): specializing
`rel_apsidal_integral_eq` with `mPow = 1` and `G = (polyG1 B Γ Δ pθ H).eval`. -/
theorem pot1_apsidal_integral_eq {B Γ Δ pθ H t₁ t₂ : ℝ} {γ θ γ' θ' : ℝ → ℝ}
    (ht : t₁ ≤ t₂)
    (hγ_cont : ContinuousOn γ (Icc t₁ t₂)) (hθ_cont : ContinuousOn θ (Icc t₁ t₂))
    (hγ_pos : ∀ t ∈ Icc t₁ t₂, 0 < γ t)
    (hγ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt γ (γ' t) t)
    (hθ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt θ (θ' t) t)
    (hγ'_pos : ∀ t ∈ Ioo t₁ t₂, 0 < γ' t)
    (hθ'_eq : ∀ t ∈ Icc t₁ t₂, θ' t = 2 * pθ / (γ t) ^ 2 - 1 / 2)
    (hH_eq : ∀ t ∈ Ioo t₁ t₂, H = (γ' t) ^ 2 / 4 + effPot1 B Γ Δ pθ (γ t)) :
    θ t₂ - θ t₁ =
      4 * ∫ r in γ t₁..γ t₂, (pθ / r - r / 4) / √((polyG1 B Γ Δ pθ H).eval r) := by
  have hG : ∀ t ∈ Ioo t₁ t₂,
      4 * (γ t) ^ (2 * 1) * (γ' t) ^ 2 = (polyG1 B Γ Δ pθ H).eval (γ t) := by
    intro t ht_mem
    simpa using relKinetic_eq_eval_polyG1 (hγ_pos t (Ioo_subset_Icc_self ht_mem)).ne'
      (hH_eq t ht_mem)
  simpa using rel_apsidal_integral_eq (G := fun r ↦ (polyG1 B Γ Δ pθ H).eval r)
    (mPow := 1) one_pos ht hγ_cont hθ_cont hγ_pos hγ_deriv hθ_deriv hγ'_pos hθ'_eq hG

/-- Periodicity criterion for relative orbits in `V₁` (Eqs. (39)–(41)):
when `γ` is `T`-periodic and `θ` advances by twice the `G₁`-apsidal integral per radial
period, the planar orbit closes after `m ≥ 1` radial periods iff
`(4 / π) ∫_{γmin}^{γmax} (pθ / r - r / 4) / √(G₁(r)) dr - 1 ∈ ℚ`. -/
theorem pot1_periodic_orbit_iff {B Γ Δ pθ H T γmin γmax : ℝ} {γ θ : ℝ → ℝ}
    (hγ_pos : ∃ t₀, 0 < γ t₀) (hγ_per : ∀ t, γ (t + T) = γ t)
    (hθ_adv : ∀ t, θ (t + T) =
      θ t + 2 * (4 * ∫ r in γmin..γmax, (pθ / r - r / 4) / √((polyG1 B Γ Δ pθ H).eval r))) :
    (∃ m : ℕ, 0 < m ∧ ∀ t, polarPoint (γ (t + (m : ℝ) * T)) (θ (t + (m : ℝ) * T)) =
      polarPoint (γ t) (θ t)) ↔
      ∃ α : ℚ,
        (4 / Real.pi) *
            (∫ r in γmin..γmax, (pθ / r - r / 4) / √((polyG1 B Γ Δ pθ H).eval r)) - 1 =
          (α : ℝ) := by
  set I := ∫ r in γmin..γmax, (pθ / r - r / 4) / √((polyG1 B Γ Δ pθ H).eval r)
  have h := planar_periodic_orbit_iff_rational hγ_pos hγ_per hθ_adv
  have heq : 4 * I / Real.pi - 1 = (4 / Real.pi) * I - 1 := by ring
  simpa only [heq] using h

end Papers.arxiv_1801_06276
