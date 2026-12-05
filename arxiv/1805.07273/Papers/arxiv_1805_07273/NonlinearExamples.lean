module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Rowan D. Brackston, Andrew Wynn, Michael P. H. Stumpf, "Construction of
quasi-potentials for stochastic dynamical systems: an optimization approach",
arXiv:1805.07273v1, https://arxiv.org/abs/1805.07273v1, Phys. Rev. E 98, 022136 (2018),
DOI: 10.1103/PhysRevE.98.022136. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1805_07273.Decomposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinear Benchmark Systems: Quartic Multistable System and Maier–Stein Model

This module formalizes Sections V.A and V.B (Eqs. (31)–(34), Footnote 4, Table I) of R. D.
Brackston, A. Wynn, and M. P. H. Stumpf, *Construction of quasi-potentials for stochastic
dynamical systems: an optimization approach* (`arXiv:1805.07273v1`, Phys. Rev. E 98, 022136,
2018), on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_1805_07273.quarticDrift`, `Papers.arxiv_1805_07273.quarticPotential`: the
  two-dimensional multistable quartic vector field from Section V.A (Eqs. (31)–(32)) and its
  analytical potential.
* `Papers.arxiv_1805_07273.gradient_quarticPotential_apply`,
  `Papers.arxiv_1805_07273.curlComponent_quarticDrift_apply`,
  `Papers.arxiv_1805_07273.isOrthogonal_quarticDrift`,
  `Papers.arxiv_1805_07273.quarticDrift_eq_zero_iff_gradient_eq_zero`: exact gradient, curl
  component, global orthogonality `⟪∇ U x, f_U x⟫ = 0`, and fixed-point equivalence for the
  quartic multistable system.
* `Papers.arxiv_1805_07273.maierSteinDrift`,
  `Papers.arxiv_1805_07273.maierSteinPotential`,
  `Papers.arxiv_1805_07273.maierSteinAnsatz`: the two-parameter Maier–Stein vector field, its
  exact potential in the gradient regime `γ = μ`, and the four-term polynomial ansatz from Table I.
* `Papers.arxiv_1805_07273.maierSteinDrift_eq_neg_gradient_iff`,
  `Papers.arxiv_1805_07273.isOrthogonal_maierStein_of_eq`,
  `Papers.arxiv_1805_07273.not_exists_potential_maierStein_of_ne`: exact characterization `γ = μ`
  of when the Maier–Stein vector field is a pure gradient flow, including the Schwarz mixed-partial
  symmetry criterion and obstruction for `γ ≠ μ`.

## Source correspondence

* Section V.A (Eqs. (31)–(32)): `Papers.arxiv_1805_07273.quarticDrift`,
  `Papers.arxiv_1805_07273.quarticPotential`,
  `Papers.arxiv_1805_07273.curlComponent_quarticDrift_apply`,
  `Papers.arxiv_1805_07273.isOrthogonal_quarticDrift`,
  `Papers.arxiv_1805_07273.quarticDrift_eq_zero_iff_gradient_eq_zero`,
  `Papers.arxiv_1805_07273.quarticDrift_lyapunov_and_quasiPotential_bound`.
* Section V.B (Eqs. (33)–(34), Footnote 4, Table I):
  `Papers.arxiv_1805_07273.maierSteinDrift`,
  `Papers.arxiv_1805_07273.maierSteinDrift_fixedPoints`,
  `Papers.arxiv_1805_07273.maierSteinPotential`,
  `Papers.arxiv_1805_07273.maierSteinAnsatz`,
  `Papers.arxiv_1805_07273.maierSteinDrift_eq_neg_gradient_iff`,
  `Papers.arxiv_1805_07273.isOrthogonal_maierStein_of_eq`,
  `Papers.arxiv_1805_07273.maierStein_mixed_partials_eq_iff`,
  `Papers.arxiv_1805_07273.not_exists_potential_maierStein_of_ne`.
-/

public section

open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_1805_07273

section Helpers

private lemma hasFDerivAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_coord_pow (i : Fin 2) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i ^ n)
      (((n : ℝ) * x i ^ (n - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x i ^ (n - 1)) (x i) :=
    hasDerivAt_pow n (x i)
  refine (hp.comp_hasFDerivAt x (hasFDerivAt_coord i x)).congr_fderiv ?_
  ext v
  simp [smul_eq_mul]

private lemma hasGradientAt_of_fderiv {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {g₀ g₁ : ℝ}
    (hf : HasFDerivAt U
      (g₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        g₁ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x) :
    HasGradientAt U ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![g₀, g₁]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change g₀ * v 0 + g₁ * v 1 = v 0 * ![g₀, g₁] 0 + v 1 * ![g₀, g₁] 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end Helpers

/-! ### 1. Multistable Quartic System -/

section MultistableQuartic

/-- Two-dimensional multistable quartic vector field:
`f(x) = (-1 + 9 x₁ - 2 x₁³ + 9 x₂ - 2 x₂³, 1 - 11 x₁ + 2 x₁³ + 11 x₂ - 2 x₂³)`. -/
def quarticDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![-1 + 9 * x 0 - 2 * x 0 ^ 3 + 9 * x 1 - 2 * x 1 ^ 3,
      1 - 11 * x 0 + 2 * x 0 ^ 3 + 11 * x 1 - 2 * x 1 ^ 3]

/-- Definitional unfolding of `quarticDrift`. -/
theorem quarticDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    quarticDrift x = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![-1 + 9 * x 0 - 2 * x 0 ^ 3 + 9 * x 1 - 2 * x 1 ^ 3,
        1 - 11 * x 0 + 2 * x 0 ^ 3 + 11 * x 1 - 2 * x 1 ^ 3] := by rfl

/-- Coordinatewise evaluation of `quarticDrift`. -/
@[simp, grind =]
theorem quarticDrift_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    quarticDrift x i =
      ![-1 + 9 * x 0 - 2 * x 0 ^ 3 + 9 * x 1 - 2 * x 1 ^ 3,
        1 - 11 * x 0 + 2 * x 0 ^ 3 + 11 * x 1 - 2 * x 1 ^ 3] i := by
  rw [quarticDrift_def]
  rfl

/-- Continuity of `quarticDrift`. -/
theorem continuous_quarticDrift : Continuous quarticDrift := by
  rw [show quarticDrift = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-1 + 9 * x 0 - 2 * x 0 ^ 3 + 9 * x 1 - 2 * x 1 ^ 3,
          1 - 11 * x 0 + 2 * x 0 ^ 3 + 11 * x 1 - 2 * x 1 ^ 3] from funext quarticDrift_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp <;> fun_prop

/-- Exact analytical potential for `quarticDrift`:
`U(x) = (1 / 2)(x₁⁴ + x₂⁴) - 5(x₁² + x₂²) + x₁ x₂ + x₁`. -/
def quarticPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 0 ^ 4 + x 1 ^ 4) - 5 * (x 0 ^ 2 + x 1 ^ 2) + x 0 * x 1 + x 0

/-- Definitional unfolding of `quarticPotential`. -/
theorem quarticPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    quarticPotential x =
      (1 / 2 : ℝ) * (x 0 ^ 4 + x 1 ^ 4) - 5 * (x 0 ^ 2 + x 1 ^ 2) + x 0 * x 1 + x 0 := by rfl

/-- Pointwise evaluation of `quarticPotential`. -/
@[simp, grind =]
theorem quarticPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quarticPotential x =
      (1 / 2 : ℝ) * (x 0 ^ 4 + x 1 ^ 4) - 5 * (x 0 ^ 2 + x 1 ^ 2) + x 0 * x 1 + x 0 := by rfl

/-- Exact gradient of `quarticPotential`:
`∇ U(x) = (2 x₁³ - 10 x₁ + x₂ + 1, 2 x₂³ - 10 x₂ + x₁)`. -/
theorem hasGradientAt_quarticPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quarticPotential
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1, 2 * x 1 ^ 3 - 10 * x 1 + x 0]) x := by
  have hx0 := hasFDerivAt_coord 0 x
  have hx1 := hasFDerivAt_coord 1 x
  have hx0_4 := hasFDerivAt_coord_pow 0 4 x
  have hx1_4 := hasFDerivAt_coord_pow 1 4 x
  have hx0_2 := hasFDerivAt_coord_pow 0 2 x
  have hx1_2 := hasFDerivAt_coord_pow 1 2 x
  have hmul := hx0.mul hx1
  have hf :=
    (((hx0_4.add hx1_4).const_mul (1 / 2 : ℝ)).sub
      ((hx0_2.add hx1_2).const_mul (5 : ℝ))).add hmul |>.add hx0
  refine hasGradientAt_of_fderiv (hf.congr_fderiv ?_)
  ext v
  change (((1 / 2 : ℝ) * ((4 : ℝ) * x 0 ^ (4 - 1) * v 0 + (4 : ℝ) * x 1 ^ (4 - 1) * v 1) -
      (5 : ℝ) * ((2 : ℝ) * x 0 ^ (2 - 1) * v 0 + (2 : ℝ) * x 1 ^ (2 - 1) * v 1)) +
      (x 0 * v 1 + x 1 * v 0)) + v 0 =
    (2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1) * v 0 + (2 * x 1 ^ 3 - 10 * x 1 + x 0) * v 1
  ring

/-- `quarticPotential` is differentiable everywhere. -/
theorem differentiable_quarticPotential : Differentiable ℝ quarticPotential :=
  fun x ↦ (hasGradientAt_quarticPotential x).differentiableAt

/-- Explicit formula for `gradient quarticPotential x`. -/
theorem gradient_quarticPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gradient quarticPotential x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1, 2 * x 1 ^ 3 - 10 * x 1 + x 0] :=
  (hasGradientAt_quarticPotential x).gradient

/-- Continuity of `gradient quarticPotential`. -/
theorem continuous_gradient_quarticPotential : Continuous (gradient quarticPotential) := by
  rw [show gradient quarticPotential = fun x ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1, 2 * x 1 ^ 3 - 10 * x 1 + x 0]
    from funext gradient_quarticPotential_apply]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp <;> fun_prop

/-- Explicit formula for the curl component `f_U = quarticDrift + ∇ quarticPotential`, which is
a Hamiltonian rotation `(-∂U/∂x₂, ∂U/∂x₁)` of `∇ U`. -/
theorem curlComponent_quarticDrift_apply (x : EuclideanSpace ℝ (Fin 2)) :
    curlComponent quarticDrift quarticPotential x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-(2 * x 1 ^ 3 - 10 * x 1 + x 0), 2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1] := by
  rw [curlComponent_apply, gradient_quarticPotential_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The decomposition of the multistable quartic drift `quarticDrift` with potential
`quarticPotential` is globally orthogonal (`⟪∇ U(x), f_U(x)⟫ = 0` for all `x`). -/
theorem isOrthogonal_quarticDrift : IsOrthogonal quarticDrift quarticPotential := by
  rw [isOrthogonal_iff]
  intro x
  rw [gradient_quarticPotential_apply, curlComponent_quarticDrift_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change ![-(2 * x 1 ^ 3 - 10 * x 1 + x 0), 2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1] 0 *
      ![2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1, 2 * x 1 ^ 3 - 10 * x 1 + x 0] 0 +
    ![-(2 * x 1 ^ 3 - 10 * x 1 + x 0), 2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1] 1 *
      ![2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1, 2 * x 1 ^ 3 - 10 * x 1 + x 0] 1 = 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Fixed points of `quarticDrift` coincide with critical points of `quarticPotential`. -/
theorem quarticDrift_eq_zero_iff_gradient_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    quarticDrift x = 0 ↔ gradient quarticPotential x = 0 := by
  rw [gradient_quarticPotential_apply]
  constructor
  · intro hx
    have h0 : quarticDrift x 0 = 0 := by rw [hx]; rfl
    have h1 : quarticDrift x 1 = 0 := by rw [hx]; rfl
    rw [quarticDrift_apply] at h0 h1
    change -1 + 9 * x 0 - 2 * x 0 ^ 3 + 9 * x 1 - 2 * x 1 ^ 3 = 0 at h0
    change 1 - 11 * x 0 + 2 * x 0 ^ 3 + 11 * x 1 - 2 * x 1 ^ 3 = 0 at h1
    ext i
    fin_cases i <;> simp <;> linarith
  · intro hg
    have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1, 2 * x 1 ^ 3 - 10 * x 1 + x 0]) 0 = 0 := by
      rw [hg]; rfl
    have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1, 2 * x 1 ^ 3 - 10 * x 1 + x 0]) 1 = 0 := by
      rw [hg]; rfl
    change 2 * x 0 ^ 3 - 10 * x 0 + x 1 + 1 = 0 at h0
    change 2 * x 1 ^ 3 - 10 * x 1 + x 0 = 0 at h1
    ext i
    fin_cases i <;> simp <;> linarith

/-- Global Lyapunov descent `⟪∇ U(x), quarticDrift x⟫ ≤ 0` and quasi-potential lower bound
`(4 / σ²) * (quarticPotential x - quarticPotential a) ≤ Q_a(x)` for the multistable quartic
system. -/
theorem quarticDrift_lyapunov_and_quasiPotential_bound {σ : ℝ} (hσ : σ ≠ 0)
    (a x : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient quarticPotential x, quarticDrift x⟫_ℝ ≤ 0 ∧
      4 / σ ^ 2 * (quarticPotential x - quarticPotential a) ≤
        quasiPotential quarticDrift σ a x :=
  ⟨isOrthogonal_quarticDrift.isSubOrthogonal.inner_gradient_drift_nonpos x,
    le_quasiPotential_of_isSubOrthogonal continuous_quarticDrift
      differentiable_quarticPotential continuous_gradient_quarticPotential
      isOrthogonal_quarticDrift.isSubOrthogonal hσ a x⟩

end MultistableQuartic

/-! ### 2. The Maier–Stein Model -/

section MaierStein

/-- Two-parameter Maier–Stein deterministic drift vector field:
`f(x) = (x₁ - x₁³ - γ x₁ x₂², -μ (1 + x₁²) x₂)`. -/
def maierSteinDrift (μ γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![x 0 - x 0 ^ 3 - γ * x 0 * x 1 ^ 2, -μ * (1 + x 0 ^ 2) * x 1]

/-- Definitional unfolding of `maierSteinDrift`. -/
theorem maierSteinDrift_def (μ γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    maierSteinDrift μ γ x = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![x 0 - x 0 ^ 3 - γ * x 0 * x 1 ^ 2, -μ * (1 + x 0 ^ 2) * x 1] := by rfl

/-- Coordinatewise evaluation of `maierSteinDrift`. -/
@[simp, grind =]
theorem maierSteinDrift_apply (μ γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    maierSteinDrift μ γ x i =
      ![x 0 - x 0 ^ 3 - γ * x 0 * x 1 ^ 2, -μ * (1 + x 0 ^ 2) * x 1] i := by
  rw [maierSteinDrift_def]
  rfl

/-- Continuity of `maierSteinDrift μ γ`. -/
theorem continuous_maierSteinDrift (μ γ : ℝ) : Continuous (maierSteinDrift μ γ) := by
  rw [show maierSteinDrift μ γ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![x 0 - x 0 ^ 3 - γ * x 0 * x 1 ^ 2, -μ * (1 + x 0 ^ 2) * x 1]
    from funext (maierSteinDrift_def μ γ)]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp <;> fun_prop

/-- The fixed points `(0, 0)` and `(±1, 0)` of the Maier–Stein model. -/
theorem maierSteinDrift_fixedPoints (μ γ : ℝ) :
    maierSteinDrift μ γ 0 = 0 ∧
      maierSteinDrift μ γ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]) = 0 ∧
      maierSteinDrift μ γ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp; ring

/-- Exact potential for the Maier–Stein model in the gradient regime `γ = μ`:
`U(x) = (1 / 4) x₁⁴ + (1 / 2) μ x₁² x₂² - (1 / 2) x₁² + (1 / 2) μ x₂²`. -/
def maierSteinPotential (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * x 0 ^ 4 + (1 / 2 : ℝ) * μ * x 0 ^ 2 * x 1 ^ 2 -
    (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * μ * x 1 ^ 2

/-- Definitional unfolding of `maierSteinPotential`. -/
theorem maierSteinPotential_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    maierSteinPotential μ x =
      (1 / 4 : ℝ) * x 0 ^ 4 + (1 / 2 : ℝ) * μ * x 0 ^ 2 * x 1 ^ 2 -
        (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * μ * x 1 ^ 2 := by rfl

/-- Pointwise evaluation of `maierSteinPotential`. -/
@[simp, grind =]
theorem maierSteinPotential_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    maierSteinPotential μ x =
      (1 / 4 : ℝ) * x 0 ^ 4 + (1 / 2 : ℝ) * μ * x 0 ^ 2 * x 1 ^ 2 -
        (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * μ * x 1 ^ 2 := by rfl

/-- Four-term quartic polynomial ansatz `U_c(x) = c₁ x₁⁴ + c₂ x₁² x₂² + c₃ x₁² + c₄ x₂²` on
`EuclideanSpace ℝ (Fin 2)`. -/
def maierSteinAnsatz (c₁ c₂ c₃ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c₁ * x 0 ^ 4 + c₂ * x 0 ^ 2 * x 1 ^ 2 + c₃ * x 0 ^ 2 + c₄ * x 1 ^ 2

/-- Definitional unfolding of `maierSteinAnsatz`. -/
theorem maierSteinAnsatz_def (c₁ c₂ c₃ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    maierSteinAnsatz c₁ c₂ c₃ c₄ x =
      c₁ * x 0 ^ 4 + c₂ * x 0 ^ 2 * x 1 ^ 2 + c₃ * x 0 ^ 2 + c₄ * x 1 ^ 2 := by rfl

/-- Pointwise evaluation of `maierSteinAnsatz`. -/
@[simp, grind =]
theorem maierSteinAnsatz_apply (c₁ c₂ c₃ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    maierSteinAnsatz c₁ c₂ c₃ c₄ x =
      c₁ * x 0 ^ 4 + c₂ * x 0 ^ 2 * x 1 ^ 2 + c₃ * x 0 ^ 2 + c₄ * x 1 ^ 2 := by rfl

/-- Exact gradient of `maierSteinAnsatz`:
`∇ U_c(x) = (4 c₁ x₁³ + 2 c₂ x₁ x₂² + 2 c₃ x₁, 2 c₂ x₁² x₂ + 2 c₄ x₂)`. -/
theorem hasGradientAt_maierSteinAnsatz (c₁ c₂ c₃ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (maierSteinAnsatz c₁ c₂ c₃ c₄)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![4 * c₁ * x 0 ^ 3 + 2 * c₂ * x 0 * x 1 ^ 2 + 2 * c₃ * x 0,
          2 * c₂ * x 0 ^ 2 * x 1 + 2 * c₄ * x 1]) x := by
  have hx0_4 := hasFDerivAt_coord_pow 0 4 x
  have hx0_2 := hasFDerivAt_coord_pow 0 2 x
  have hx1_2 := hasFDerivAt_coord_pow 1 2 x
  have hprod := (hx0_2.const_mul c₂).mul hx1_2
  have hf := (((hx0_4.const_mul c₁).add hprod).add (hx0_2.const_mul c₃)).add (hx1_2.const_mul c₄)
  refine hasGradientAt_of_fderiv (hf.congr_fderiv ?_)
  ext v
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.proj_apply, Nat.add_one_sub_one]
  ring

/-- Explicit formula for `gradient (maierSteinAnsatz c₁ c₂ c₃ c₄) x`. -/
theorem gradient_maierSteinAnsatz_apply (c₁ c₂ c₃ c₄ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (maierSteinAnsatz c₁ c₂ c₃ c₄) x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![4 * c₁ * x 0 ^ 3 + 2 * c₂ * x 0 * x 1 ^ 2 + 2 * c₃ * x 0,
          2 * c₂ * x 0 ^ 2 * x 1 + 2 * c₄ * x 1] :=
  (hasGradientAt_maierSteinAnsatz c₁ c₂ c₃ c₄ x).gradient

/-- `maierSteinPotential μ` is the specialization of `maierSteinAnsatz` with
`c₁ = 1 / 4`, `c₂ = μ / 2`, `c₃ = -1 / 2`, `c₄ = μ / 2`. -/
theorem maierSteinPotential_eq_ansatz (μ : ℝ) :
    maierSteinPotential μ =
      maierSteinAnsatz (1 / 4 : ℝ) ((1 / 2 : ℝ) * μ) (-1 / 2 : ℝ) ((1 / 2 : ℝ) * μ) := by
  ext x
  simp [maierSteinPotential_apply, maierSteinAnsatz_apply]
  ring

/-- Exact gradient of `maierSteinPotential μ`:
`∇ U(x) = (x₁³ + μ x₁ x₂² - x₁, μ (1 + x₁²) x₂)`. -/
theorem hasGradientAt_maierSteinPotential (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (maierSteinPotential μ)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![x 0 ^ 3 + μ * x 0 * x 1 ^ 2 - x 0, μ * (1 + x 0 ^ 2) * x 1]) x := by
  rw [maierSteinPotential_eq_ansatz]
  have hg := hasGradientAt_maierSteinAnsatz (1 / 4 : ℝ) ((1 / 2 : ℝ) * μ) (-1 / 2 : ℝ)
    ((1 / 2 : ℝ) * μ) x
  convert hg using 1
  ext i
  fin_cases i <;> simp <;> ring

/-- `maierSteinPotential μ` is differentiable everywhere. -/
theorem differentiable_maierSteinPotential (μ : ℝ) : Differentiable ℝ (maierSteinPotential μ) :=
  fun x ↦ (hasGradientAt_maierSteinPotential μ x).differentiableAt

/-- Explicit formula for `gradient (maierSteinPotential μ) x`. -/
theorem gradient_maierSteinPotential_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (maierSteinPotential μ) x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![x 0 ^ 3 + μ * x 0 * x 1 ^ 2 - x 0, μ * (1 + x 0 ^ 2) * x 1] :=
  (hasGradientAt_maierSteinPotential μ x).gradient

/-- Continuity of `gradient (maierSteinPotential μ)`. -/
theorem continuous_gradient_maierSteinPotential (μ : ℝ) :
    Continuous (gradient (maierSteinPotential μ)) := by
  rw [show gradient (maierSteinPotential μ) = fun x ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![x 0 ^ 3 + μ * x 0 * x 1 ^ 2 - x 0, μ * (1 + x 0 ^ 2) * x 1]
    from funext (gradient_maierSteinPotential_apply μ)]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> dsimp <;> fun_prop

/-- The Maier–Stein drift satisfies `f = -∇ maierSteinPotential μ` everywhere if and only if
`γ = μ`. -/
theorem maierSteinDrift_eq_neg_gradient_iff (μ γ : ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
        maierSteinDrift μ γ x = -gradient (maierSteinPotential μ) x) ↔
      γ = μ := by
  constructor
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (h ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]))
    rw [maierSteinDrift_apply, PiLp.neg_apply, gradient_maierSteinPotential_apply] at h1
    change ![(1 : ℝ) - 1 ^ 3 - γ * 1 * 1 ^ 2, -μ * (1 + 1 ^ 2) * 1] 0 =
      -(![(1 : ℝ) ^ 3 + μ * 1 * 1 ^ 2 - 1, μ * (1 + 1 ^ 2) * 1] 0) at h1
    simp only [Matrix.cons_val_zero] at h1
    linarith
  · rintro rfl x
    rw [gradient_maierSteinPotential_apply]
    ext i
    fin_cases i <;> simp; ring

/-- When `γ = μ`, the curl component vanishes and `(maierSteinDrift μ γ, maierSteinPotential μ)`
is an orthogonal decomposition (`IsOrthogonal`). -/
theorem isOrthogonal_maierStein_of_eq {μ γ : ℝ} (h : γ = μ) :
    IsOrthogonal (maierSteinDrift μ γ) (maierSteinPotential μ) := by
  rw [isOrthogonal_iff]
  intro x
  have hgrad := (maierSteinDrift_eq_neg_gradient_iff μ γ).mpr h x
  rw [curlComponent_apply, hgrad, neg_add_cancel, inner_zero_right]

/-- Mixed partial derivative criterion for the Maier–Stein vector field:
`∂f₁/∂x₂(x₀, x₁) = ∂f₂/∂x₁(x₀, x₁)` holds identically in `(x₀, x₁)` if and only if `γ = μ`. -/
theorem maierStein_mixed_partials_eq_iff (μ γ : ℝ) :
    (∀ x₀ x₁ : ℝ,
      deriv (fun y ↦
        maierSteinDrift μ γ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₀, y]) 0) x₁ =
      deriv (fun x ↦
        maierSteinDrift μ γ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, x₁]) 1) x₀) ↔
      γ = μ := by
  have hd1 : ∀ x₀ x₁ : ℝ,
      deriv (fun y ↦
        maierSteinDrift μ γ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₀, y]) 0) x₁ =
        -2 * γ * x₀ * x₁ := by
    intro x₀ x₁
    have hfun :
        (fun y : ℝ ↦
          maierSteinDrift μ γ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₀, y]) 0) =
        fun y : ℝ ↦ x₀ - x₀ ^ 3 - γ * x₀ * y ^ 2 := by
      ext y
      simp
    rw [hfun]
    have hd : HasDerivAt (fun y : ℝ ↦ x₀ - x₀ ^ 3 - γ * x₀ * y ^ 2) (-2 * γ * x₀ * x₁) x₁ := by
      have hp := ((hasDerivAt_pow 2 x₁).const_mul (γ * x₀)).const_sub (x₀ - x₀ ^ 3)
      refine hp.congr_deriv ?_
      ring
    exact hd.deriv
  have hd2 : ∀ x₀ x₁ : ℝ,
      deriv (fun x ↦
        maierSteinDrift μ γ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, x₁]) 1) x₀ =
        -2 * μ * x₀ * x₁ := by
    intro x₀ x₁
    have hfun :
        (fun x : ℝ ↦
          maierSteinDrift μ γ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, x₁]) 1) =
        fun x : ℝ ↦ -μ * (1 + x ^ 2) * x₁ := by
      ext x
      simp
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ ↦ -μ * (1 + x ^ 2) * x₁) (-2 * μ * x₀ * x₁) x₀ := by
      have hp := (((hasDerivAt_pow 2 x₀).const_add (1 : ℝ)).const_mul (-μ)).mul_const x₁
      refine hp.congr_deriv ?_
      ring
    exact hd.deriv
  simp_rw [hd1, hd2]
  constructor
  · intro h
    have h1 := h 1 1
    linarith
  · rintro rfl x₀ x₁
    ring

/-- **Non-gradient obstruction for `γ ≠ μ`**: whenever `γ ≠ μ`, the Maier–Stein drift is not
`-∇ U` for any differentiable scalar potential `U : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
theorem not_exists_potential_maierStein_of_ne {μ γ : ℝ} (h : γ ≠ μ) :
    ¬ ∃ U : EuclideanSpace ℝ (Fin 2) → ℝ,
      Differentiable ℝ U ∧ ∀ x, maierSteinDrift μ γ x = -gradient U x := by
  rintro ⟨U, hU, hgrad⟩
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let dualCLM :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
  have hneg_f : ∀ x, fderiv ℝ U x = dualCLM (-maierSteinDrift μ γ x) := by
    intro x
    have hfx : gradient U x = -maierSteinDrift μ γ x := by
      rw [hgrad x, neg_neg]
    have hg : dualCLM (gradient U x) = fderiv ℝ U x := by
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (gradient U x) = fderiv ℝ U x
      rw [gradient, LinearIsometryEquiv.apply_symm_apply]
    rw [← hg, hfx]
  have hdrift_smooth :
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ -maierSteinDrift μ γ x) := by
    have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -maierSteinDrift μ γ x) =
        fun x ↦ -e ![x 0 - x 0 ^ 3 - γ * x 0 * x 1 ^ 2, -μ * (1 + x 0 ^ 2) * x 1] := rfl
    rw [hcomp]
    refine ContDiff.neg (e.contDiff.comp ?_)
    refine contDiff_pi.mpr fun i ↦ ?_
    have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    fin_cases i
    · exact ((h0.sub (h0.pow 3)).sub ((contDiff_const.mul h0).mul (h1.pow 2)))
    · exact (contDiff_const.mul (contDiff_const.add (h0.pow 2))).mul h1
  have hU_c2 : ContDiff ℝ (2 : ℕ∞) U := by
    have hfd : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ U) := by
      rw [show fderiv ℝ U = fun x ↦ dualCLM (-maierSteinDrift μ γ x) from funext hneg_f]
      exact dualCLM.contDiff.comp (hdrift_smooth.of_le (by simp))
    refine contDiff_succ_iff_fderiv.mpr ⟨hU, fun h1 ↦ absurd h1 (by simp), hfd⟩
  let x : EuclideanSpace ℝ (Fin 2) := e ![1, 1]
  have hsymm := (hU_c2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  let v₀ : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := e ![0, 1]
  have hsymm_eq : fderiv ℝ (fderiv ℝ U) x v₀ v₁ = fderiv ℝ (fderiv ℝ U) x v₁ v₀ :=
    hsymm.eq v₀ v₁
  have hfd_eq : fderiv ℝ (fderiv ℝ U) x =
      fderiv ℝ (fun y ↦ dualCLM (-maierSteinDrift μ γ y)) x := by
    congr 1
    exact funext hneg_f
  have hdrift_c1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -maierSteinDrift μ γ y)
      (fderiv ℝ (fun y ↦ -maierSteinDrift μ γ y) x) x :=
    (hdrift_smooth.differentiable (by simp) x).hasFDerivAt
  have hdual_deriv : HasFDerivAt (fun y ↦ dualCLM (-maierSteinDrift μ γ y))
      (dualCLM.comp (fderiv ℝ (fun y ↦ -maierSteinDrift μ γ y) x)) x :=
    dualCLM.hasFDerivAt.comp x hdrift_c1
  rw [hfd_eq, hdual_deriv.fderiv] at hsymm_eq
  simp only [ContinuousLinearMap.comp_apply] at hsymm_eq
  have hdual_eq : ∀ w z : EuclideanSpace ℝ (Fin 2), dualCLM w z = ⟪w, z⟫_ℝ :=
    fun w z ↦ rfl
  rw [hdual_eq, hdual_eq] at hsymm_eq
  have hcurve0 : HasDerivAt (fun t : ℝ ↦ -maierSteinDrift μ γ (x + t • v₀))
      (fderiv ℝ (fun y ↦ -maierSteinDrift μ γ y) x v₀) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x
    have h0' : HasFDerivAt (fun y ↦ -maierSteinDrift μ γ y)
        (fderiv ℝ (fun y ↦ -maierSteinDrift μ γ y) x) (x + (0 : ℝ) • v₀) := by
      simpa only [zero_smul, add_zero] using hdrift_c1
    have hc := h0'.comp_hasDerivAt 0 hline
    exact hc
  have hcurve1 : HasDerivAt (fun t : ℝ ↦ -maierSteinDrift μ γ (x + t • v₁))
      (fderiv ℝ (fun y ↦ -maierSteinDrift μ γ y) x v₁) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v₁) v₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₁).const_add x
    have h1' : HasFDerivAt (fun y ↦ -maierSteinDrift μ γ y)
        (fderiv ℝ (fun y ↦ -maierSteinDrift μ γ y) x) (x + (0 : ℝ) • v₁) := by
      simpa only [zero_smul, add_zero] using hdrift_c1
    have hc := h1'.comp_hasDerivAt 0 hline
    exact hc
  have hd0_eval : fderiv ℝ (fun y ↦ -maierSteinDrift μ γ y) x v₀ = e ![2 + γ, 2 * μ] := by
    have hcoord0 : HasDerivAt (fun t : ℝ ↦ -(maierSteinDrift μ γ (x + t • v₀)) 0) (2 + γ) 0 := by
      have hexp0 : (fun t : ℝ ↦ -(maierSteinDrift μ γ (x + t • v₀)) 0) =
          fun t : ℝ ↦ -((1 + t) - (1 + t) ^ 3 - γ * (1 + t) * 1 ^ 2) := by
        ext t
        simp [x, v₀, e]
      rw [hexp0]
      have ht : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h1 := ((ht.sub (ht.pow 3)).sub ((ht.const_mul γ).mul_const (1 ^ 2 : ℝ))).neg
      refine h1.congr_deriv ?_
      ring
    have hcoord1 : HasDerivAt (fun t : ℝ ↦ -(maierSteinDrift μ γ (x + t • v₀)) 1) (2 * μ) 0 := by
      have hexp1 : (fun t : ℝ ↦ -(maierSteinDrift μ γ (x + t • v₀)) 1) =
          fun t : ℝ ↦ -(-μ * (1 + (1 + t) ^ 2) * 1) := by
        ext t
        simp [x, v₀, e]
      rw [hexp1]
      have ht : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h1 := (((((ht.pow 2).const_add 1).const_mul (-μ)).mul_const (1 : ℝ)).neg)
      refine h1.congr_deriv ?_
      ring
    have hp0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      hcurve0).unique hcoord0
    have hp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      hcurve0).unique hcoord1
    ext i
    fin_cases i
    · simpa [e] using hp0
    · simpa [e] using hp1
  have hd1_eval : fderiv ℝ (fun y ↦ -maierSteinDrift μ γ y) x v₁ = e ![2 * γ, 2 * μ] := by
    have hcoord0 : HasDerivAt (fun t : ℝ ↦ -(maierSteinDrift μ γ (x + t • v₁)) 0) (2 * γ) 0 := by
      have hexp0 : (fun t : ℝ ↦ -(maierSteinDrift μ γ (x + t • v₁)) 0) =
          fun t : ℝ ↦ -(1 - 1 ^ 3 - γ * 1 * (1 + t) ^ 2) := by
        ext t
        simp [x, v₁, e]
      rw [hexp0]
      have ht : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h1 := (((ht.pow 2).const_mul (γ * 1)).const_sub (1 - 1 ^ 3 : ℝ)).neg
      refine h1.congr_deriv ?_
      ring
    have hcoord1 : HasDerivAt (fun t : ℝ ↦ -(maierSteinDrift μ γ (x + t • v₁)) 1) (2 * μ) 0 := by
      have hexp1 : (fun t : ℝ ↦ -(maierSteinDrift μ γ (x + t • v₁)) 1) =
          fun t : ℝ ↦ -(-μ * (1 + 1 ^ 2) * (1 + t)) := by
        ext t
        simp [x, v₁, e]
      rw [hexp1]
      have ht : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h1 := (ht.const_mul (-μ * (1 + 1 ^ 2 : ℝ))).neg
      refine h1.congr_deriv ?_
      ring
    have hp0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      hcurve1).unique hcoord0
    have hp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      hcurve1).unique hcoord1
    ext i
    fin_cases i
    · simpa [e] using hp0
    · simpa [e] using hp1
  rw [hd0_eval, hd1_eval] at hsymm_eq
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    at hsymm_eq
  change ![0, 1] 0 * ![2 + γ, 2 * μ] 0 + ![0, 1] 1 * ![2 + γ, 2 * μ] 1 =
    ![1, 0] 0 * ![2 * γ, 2 * μ] 0 + ![1, 0] 1 * ![2 * γ, 2 * μ] 1 at hsymm_eq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsymm_eq
  exact h (by linarith)

end MaierStein

end Papers.arxiv_1805_07273
