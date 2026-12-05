module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yerlan Amanbek, Mary F. Wheeler, "A priori
   error analysis for transient problems using Enhanced Velocity approach in the discrete-time
   setting", arXiv:1812.04809v1 (2018-12-12), https://arxiv.org/abs/1812.04809, DOI:
   https://doi.org/10.1016/j.cam.2019.05.009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_1812_04809.FourBlockGridProps
public import Papers.arxiv_1812_04809.VariationalFormulation

/-!
# Manufactured Analytical Solutions for Numerical Examples 1 and 2

This module constructs and verifies the two manufactured analytical solutions from Section 4 of
Amanbek and Wheeler (`arXiv:1812.04809v1`) on the four-subdomain non-matching grid
`fourBlockNonMatchingMesh m hm` of `unitSquare = (0, 1)^2` with identity permeability
`K = I`:

1. **Numerical Example 1 (`Section 4.1`, lines 694–738)**:
   `p(x, y, t) = t x (1 - x) y (1 - y)` on `(0, 1)^2 × [0, 0.1]` (`T = 1 / 10`), with Darcy
   velocity `u = -∇p`, forcing `f(x, y, t) = x(1 - x)y(1 - y) + 2 t (y(1 - y) + x(1 - x))`,
   homogeneous Dirichlet data `g = 0` on `∂((0, 1)^2)`, and initial pressure `p₀ = 0`.
2. **Numerical Example 2 (`Section 4.2`, lines 740–776)**:
   `p(x, y, t) = e^t sin(2π x) sin(2π y)` on `(0, 1)^2 × [0, 2]` (`T = 2`), with Darcy velocity
   `u = -∇p`, forcing `f(x, y, t) = (1 + 8π^2) e^t sin(2π x) sin(2π y)`, homogeneous Dirichlet
   data `g = 0` on `∂((0, 1)^2)`, and initial pressure `p₀(x, y) = sin(2π x) sin(2π y)`.

## Source correspondence

- Amanbek and Wheeler (`arXiv:1812.04809v1`, Section 4, lines 688–776).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_1812_04809

open FiniteElement PaperLib.FiniteElement

/-! ### 1. Calculus Helpers on `EuclideanSpace ℝ (Fin 2)` -/

private def lineVec (x : Vec 1) (i : Fin 2) (s : ℝ) : Vec 1 :=
  x + s • EuclideanSpace.single i (1 : ℝ)

private lemma hasDerivAt_coord2 (x : Vec 1) (i : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ lineVec x i s i) 1 0 := by
  have h : (fun s : ℝ ↦ lineVec x i s i) = fun s ↦ x i + s := by
    ext s
    simp [lineVec]
  rw [h]
  simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)

private lemma hasDerivAt_coord2_other (x : Vec 1) {i j : Fin 2} (hji : j ≠ i) :
    HasDerivAt (fun s : ℝ ↦ lineVec x i s j) 0 0 := by
  have h : (fun s : ℝ ↦ lineVec x i s j) = fun _ ↦ x j := by
    ext s
    simp [lineVec, EuclideanSpace.single, hji]
  rw [h]
  exact hasDerivAt_const (0 : ℝ) (x j)

private lemma fderiv_single_eq_deriv_line {f : Vec 1 → ℝ} (hf : Differentiable ℝ f)
    (x : Vec 1) (i : Fin 2) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (lineVec x i s)) d 0) :
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = d := by
  have h1 : HasDerivAt (lineVec x i) (EuclideanSpace.single i (1 : ℝ)) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add x using 1
    · rfl
    · simp
  have hfx : DifferentiableAt ℝ f (lineVec x i 0) := by
    simpa [lineVec] using hf x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (lineVec x i s))
      (fderiv ℝ f (lineVec x i 0) (EuclideanSpace.single i (1 : ℝ))) 0 :=
    hfx.hasFDerivAt.comp_hasDerivAt 0 h1
  have hx0 : lineVec x i 0 = x := by simp [lineVec]
  rw [hx0] at hcomp
  exact hcomp.unique hd

private lemma gradient_apply_fin2 (f : Vec 1 → ℝ) (x : Vec 1) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
  have h1 : gradient f x i = ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp [dotProduct, EuclideanSpace.single]
  rw [h1, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

private lemma gradient_eq_of_partials {f : Vec 1 → ℝ} (hf : Differentiable ℝ f)
    (x : Vec 1) {g₀ g₁ : ℝ}
    (h₀ : HasDerivAt (fun s : ℝ ↦ f (lineVec x 0 s)) g₀ 0)
    (h₁ : HasDerivAt (fun s : ℝ ↦ f (lineVec x 1 s)) g₁ 0) :
    gradient f x = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then g₀ else g₁) := by
  ext i
  rw [gradient_apply_fin2]
  fin_cases i
  · simp [fderiv_single_eq_deriv_line hf x 0 h₀]
  · simp [fderiv_single_eq_deriv_line hf x 1 h₁]

private lemma strongDiv_eq_of_partials {q : Vec 1 → Vec 1}
    (hq₀ : Differentiable ℝ (fun x ↦ q x 0)) (hq₁ : Differentiable ℝ (fun x ↦ q x 1))
    (x : Vec 1) {d₀ d₁ : ℝ}
    (hd₀ : HasDerivAt (fun s : ℝ ↦ q (lineVec x 0 s) 0) d₀ 0)
    (hd₁ : HasDerivAt (fun s : ℝ ↦ q (lineVec x 1 s) 1) d₁ 0) :
    strongDiv q x = d₀ + d₁ := by
  rw [strongDiv_def, Fin.sum_univ_two,
    fderiv_single_eq_deriv_line hq₀ x 0 hd₀,
    fderiv_single_eq_deriv_line hq₁ x 1 hd₁]

/-! ### 2. Numerical Example 1: `p(x, y, t) = t x (1 - x) y (1 - y)` (`Section 4.1`) -/

/-- Exact pressure `p(x, y, t) = t x (1 - x) y (1 - y)` for Numerical Example 1
(`arXiv:1812.04809v1`, Section 4.1, line 697). -/
@[expose]
def example1Pressure (t : ℝ) (x : Vec 1) : ℝ :=
  t * x 0 * (1 - x 0) * x 1 * (1 - x 1)

theorem example1Pressure_def (t : ℝ) (x : Vec 1) :
    example1Pressure t x = t * x 0 * (1 - x 0) * x 1 * (1 - x 1) := rfl

/-- Exact Darcy velocity `u = -∇p` for Numerical Example 1. -/
@[expose]
def example1Velocity (t : ℝ) (x : Vec 1) : Vec 1 :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then -t * (1 - 2 * x 0) * x 1 * (1 - x 1)
    else -t * x 0 * (1 - x 0) * (1 - 2 * x 1)

/-- Exact distributed forcing `f = ∂_t p + ∇ · u` for Numerical Example 1. -/
@[expose]
def example1Forcing (t : ℝ) (x : Vec 1) : ℝ :=
  x 0 * (1 - x 0) * x 1 * (1 - x 1) + 2 * t * (x 1 * (1 - x 1) + x 0 * (1 - x 0))

private lemma contDiff_coord2 (i : Fin 2) : ContDiff ℝ ⊤ (fun x : Vec 1 ↦ x i) :=
  ((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff

lemma example1Pressure_contDiff (t : ℝ) : ContDiff ℝ ⊤ (example1Pressure t) := by
  unfold example1Pressure
  have h0 := contDiff_coord2 0
  have h1 := contDiff_coord2 1
  fun_prop

lemma example1Velocity_contDiff (t : ℝ) : ContDiff ℝ ⊤ (example1Velocity t) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  have h0 := contDiff_coord2 0
  have h1 := contDiff_coord2 1
  fin_cases i <;> dsimp [example1Velocity] <;> fun_prop

lemma example1Pressure_vanishes_on_boundary (t : ℝ) {x : Vec 1}
    (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) :
    example1Pressure t x = 0 := by
  unfold example1Pressure
  rcases hx with h | h | h | h <;> rw [h] <;> ring

/-- Manufactured solution of Numerical Example 1 (`arXiv:1812.04809v1`, Section 4.1) satisfies every
strong PDE, boundary, initial, and piecewise-`C^1` condition on `fourBlockNonMatchingMesh m hm`
with `K = I` and `T = 0.1`. -/
@[expose]
def example1StrongProblem (m : ℕ) (hm : 1 ≤ m) :
    StrongTransientProblem (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm))
      (PermeabilityTensor.identity 1 unitSquare) (1 / 10 : ℝ) where
  p := example1Pressure
  u := example1Velocity
  f := example1Forcing
  g := fun _ _ ↦ 0
  p₀ := fun _ ↦ 0
  p_piecewiseC1 := fun t _ ↦
    isPiecewiseC1OnMesh_of_contDiff _ ((example1Pressure_contDiff t).of_le (by norm_num))
  pt_piecewiseC1 := fun t _ ↦ by
    have hpt : (fun x : Vec 1 ↦ deriv (fun s ↦ example1Pressure s x) t) =
        fun x ↦ x 0 * (1 - x 0) * x 1 * (1 - x 1) := by
      ext x
      have hd : HasDerivAt (fun s ↦ example1Pressure s x)
          (x 0 * (1 - x 0) * x 1 * (1 - x 1)) t := by
        have hlin : (fun s ↦ example1Pressure s x) =
            fun s ↦ s * (x 0 * (1 - x 0) * x 1 * (1 - x 1)) := by
          ext s; unfold example1Pressure; ring
        rw [hlin]
        simpa using (hasDerivAt_id t).mul_const (x 0 * (1 - x 0) * x 1 * (1 - x 1))
      exact hd.deriv
    rw [hpt]
    have h0 : ContDiff ℝ 1 (fun x : Vec 1 ↦ x 0) := (contDiff_coord2 0).of_le (by norm_num)
    have h1 : ContDiff ℝ 1 (fun x : Vec 1 ↦ x 1) := (contDiff_coord2 1).of_le (by norm_num)
    exact isPiecewiseC1OnMesh_of_contDiff _
      (((h0.mul (contDiff_const.sub h0)).mul h1).mul (contDiff_const.sub h1))
  u_piecewiseC1 := fun t _ ↦
    isVectorPiecewiseC1OnMesh_of_contDiff _ ((example1Velocity_contDiff t).of_le (by norm_num))
  darcy := fun t _ x _ ↦ by
    have hf : Differentiable ℝ (example1Pressure t) :=
      (example1Pressure_contDiff t).differentiable (by norm_num)
    have h₀ : HasDerivAt (fun s : ℝ ↦ example1Pressure t (lineVec x 0 s))
        (t * (1 - 2 * x 0) * x 1 * (1 - x 1)) 0 := by
      have c0 := hasDerivAt_coord2 x 0
      have c1 := hasDerivAt_coord2_other x (by decide : (1 : Fin 2) ≠ 0)
      have hx0 : lineVec x 0 0 = x := by simp [lineVec]
      unfold example1Pressure
      convert ((((hasDerivAt_const 0 t).mul c0).mul ((hasDerivAt_const 0 1).sub c0)).mul c1).mul
        ((hasDerivAt_const 0 1).sub c1) using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; rw [hx0]; ring
    have h₁ : HasDerivAt (fun s : ℝ ↦ example1Pressure t (lineVec x 1 s))
        (t * x 0 * (1 - x 0) * (1 - 2 * x 1)) 0 := by
      have c0 := hasDerivAt_coord2_other x (by decide : (0 : Fin 2) ≠ 1)
      have c1 := hasDerivAt_coord2 x 1
      have hx0 : lineVec x 1 0 = x := by simp [lineVec]
      unfold example1Pressure
      convert ((((hasDerivAt_const 0 t).mul c0).mul ((hasDerivAt_const 0 1).sub c0)).mul c1).mul
        ((hasDerivAt_const 0 1).sub c1) using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; rw [hx0]; ring
    rw [gradient_eq_of_partials hf x h₀ h₁, PermeabilityTensor.identity_K, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [example1Velocity]
  mass_conservation := fun t _ x _ ↦ by
    have hpt : deriv (fun s ↦ example1Pressure s x) t =
        x 0 * (1 - x 0) * x 1 * (1 - x 1) := by
      have hlin : (fun s ↦ example1Pressure s x) =
          fun s ↦ s * (x 0 * (1 - x 0) * x 1 * (1 - x 1)) := by
        ext s; unfold example1Pressure; ring
      rw [hlin]
      simp
    have hu₀ : Differentiable ℝ (fun z : Vec 1 ↦ example1Velocity t z 0) :=
      ((contDiff_coord2 0).comp (example1Velocity_contDiff t)).differentiable (by norm_num)
    have hu₁ : Differentiable ℝ (fun z : Vec 1 ↦ example1Velocity t z 1) :=
      ((contDiff_coord2 1).comp (example1Velocity_contDiff t)).differentiable (by norm_num)
    have hd₀ : HasDerivAt (fun s : ℝ ↦ example1Velocity t (lineVec x 0 s) 0)
        (2 * t * (x 1 * (1 - x 1))) 0 := by
      have c0 := hasDerivAt_coord2 x 0
      have c1 := hasDerivAt_coord2_other x (by decide : (1 : Fin 2) ≠ 0)
      have hx0 : lineVec x 0 0 = x := by simp [lineVec]
      have hfun : (fun s : ℝ ↦ example1Velocity t (lineVec x 0 s) 0) =
          fun s : ℝ ↦ -t * (1 - 2 * lineVec x 0 s 0) * lineVec x 0 s 1 *
            (1 - lineVec x 0 s 1) := by
        ext s; simp [example1Velocity]
      rw [hfun]
      convert (((hasDerivAt_const 0 (-t)).mul
        ((hasDerivAt_const 0 1).sub ((hasDerivAt_const 0 2).mul c0))).mul c1).mul
        ((hasDerivAt_const 0 1).sub c1) using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; rw [hx0]; ring
    have hd₁ : HasDerivAt (fun s : ℝ ↦ example1Velocity t (lineVec x 1 s) 1)
        (2 * t * (x 0 * (1 - x 0))) 0 := by
      have c0 := hasDerivAt_coord2_other x (by decide : (0 : Fin 2) ≠ 1)
      have c1 := hasDerivAt_coord2 x 1
      have hx0 : lineVec x 1 0 = x := by simp [lineVec]
      have hfun : (fun s : ℝ ↦ example1Velocity t (lineVec x 1 s) 1) =
          fun s : ℝ ↦ -t * lineVec x 1 s 0 * (1 - lineVec x 1 s 0) *
            (1 - 2 * lineVec x 1 s 1) := by
        ext s; simp [example1Velocity]
      rw [hfun]
      convert ((((hasDerivAt_const 0 (-t)).mul c0).mul ((hasDerivAt_const 0 1).sub c0)).mul
        ((hasDerivAt_const 0 1).sub ((hasDerivAt_const 0 2).mul c1))) using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; rw [hx0]; ring
    rw [hpt, strongDiv_eq_of_partials hu₀ hu₁ x hd₀ hd₁, example1Forcing]
    ring
  boundary_cond := fun t _ T_el i s k hbd y _ ↦ by
    have hnot : ¬ ∃ (T' : (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).Elem)
        (k' : (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).FaceIdx T' i (!s)),
        T' ≠ T_el ∧
        (if !s then ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).cell T').hi i
         else ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).cell T').lo i) =
          (if s then ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).cell T_el).hi i
           else ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).cell T_el).lo i) ∧
        ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).facePart T' i (!s)).sub k' =
          ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).facePart T_el i s).sub k := by
      intro hex
      rw [isBoundarySubface_iff] at hbd
      apply hbd
      cases s
      · rw [isInteriorSubface_false_iff]
        rcases hex with ⟨T', k', _, hhi, hsub⟩
        exact ⟨T', k', hhi, hsub⟩
      · rw [isInteriorSubface_true_iff]
        rcases hex with ⟨T', k', _, hhi, hsub⟩
        exact ⟨T', k', hhi.symm, hsub.symm⟩
    exact example1Pressure_vanishes_on_boundary t
      (fourBlockNonMatchingMesh_boundary_point (Nat.zero_lt_of_lt hm) T_el i s k hnot y)
  initial_cond := fun x _ ↦ by simp [example1Pressure]

/-! ### 3. Numerical Example 2: `p(x, y, t) = e^t sin(2π x) sin(2π y)` (`Section 4.2`) -/

/-- Exact pressure `p(x, y, t) = e^t sin(2π x) sin(2π y)` for Numerical Example 2
(`arXiv:1812.04809v1`, Section 4.2, line 743). -/
@[expose]
def example2Pressure (t : ℝ) (x : Vec 1) : ℝ :=
  Real.exp t * Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)

theorem example2Pressure_def (t : ℝ) (x : Vec 1) :
    example2Pressure t x =
      Real.exp t * Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) := rfl

/-- Exact Darcy velocity `u = -∇p` for Numerical Example 2. -/
@[expose]
def example2Velocity (t : ℝ) (x : Vec 1) : Vec 1 :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then -(2 * Real.pi * Real.exp t * Real.cos (2 * Real.pi * x 0) *
      Real.sin (2 * Real.pi * x 1))
    else -(2 * Real.pi * Real.exp t * Real.sin (2 * Real.pi * x 0) *
      Real.cos (2 * Real.pi * x 1))

/-- Exact distributed forcing `f = ∂_t p + ∇ · u` for Numerical Example 2. -/
@[expose]
def example2Forcing (t : ℝ) (x : Vec 1) : ℝ :=
  (1 + 8 * Real.pi ^ 2) * Real.exp t * Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)

/-- Initial pressure `p₀(x, y) = sin(2π x) sin(2π y)` for Numerical Example 2. -/
@[expose]
def example2Initial (x : Vec 1) : ℝ :=
  Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)

lemma example2Pressure_contDiff (t : ℝ) : ContDiff ℝ ⊤ (example2Pressure t) := by
  unfold example2Pressure
  have h0 := contDiff_coord2 0
  have h1 := contDiff_coord2 1
  fun_prop

lemma example2Velocity_contDiff (t : ℝ) : ContDiff ℝ ⊤ (example2Velocity t) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  have h0 := contDiff_coord2 0
  have h1 := contDiff_coord2 1
  fin_cases i <;> dsimp [example2Velocity] <;> fun_prop

lemma example2Pressure_vanishes_on_boundary (t : ℝ) {x : Vec 1}
    (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) :
    example2Pressure t x = 0 := by
  unfold example2Pressure
  rcases hx with h | h | h | h <;> rw [h] <;> simp [Real.sin_two_pi]

/-- Manufactured solution of Numerical Example 2 (`arXiv:1812.04809v1`, Section 4.2) satisfies every
strong PDE, boundary, initial, and piecewise-`C^1` condition on `fourBlockNonMatchingMesh m hm`
with `K = I` and `T = 2`. -/
@[expose]
def example2StrongProblem (m : ℕ) (hm : 1 ≤ m) :
    StrongTransientProblem (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm))
      (PermeabilityTensor.identity 1 unitSquare) 2 where
  p := example2Pressure
  u := example2Velocity
  f := example2Forcing
  g := fun _ _ ↦ 0
  p₀ := example2Initial
  p_piecewiseC1 := fun t _ ↦
    isPiecewiseC1OnMesh_of_contDiff _ ((example2Pressure_contDiff t).of_le (by norm_num))
  pt_piecewiseC1 := fun t _ ↦ by
    have hpt : (fun x : Vec 1 ↦ deriv (fun s ↦ example2Pressure s x) t) =
        example2Pressure t := by
      ext x
      have hd : HasDerivAt (fun s ↦ example2Pressure s x) (example2Pressure t x) t := by
        unfold example2Pressure
        convert (((Real.hasDerivAt_exp t).mul_const (Real.sin (2 * Real.pi * x 0))).mul_const
          (Real.sin (2 * Real.pi * x 1))) using 1
      exact hd.deriv
    rw [hpt]
    exact isPiecewiseC1OnMesh_of_contDiff _ ((example2Pressure_contDiff t).of_le (by norm_num))
  u_piecewiseC1 := fun t _ ↦
    isVectorPiecewiseC1OnMesh_of_contDiff _ ((example2Velocity_contDiff t).of_le (by norm_num))
  darcy := fun t _ x _ ↦ by
    have hf : Differentiable ℝ (example2Pressure t) :=
      (example2Pressure_contDiff t).differentiable (by norm_num)
    have h₀ : HasDerivAt (fun s : ℝ ↦ example2Pressure t (lineVec x 0 s))
        (2 * Real.pi * Real.exp t * Real.cos (2 * Real.pi * x 0) *
          Real.sin (2 * Real.pi * x 1)) 0 := by
      have c0 := hasDerivAt_coord2 x 0
      have c1 := hasDerivAt_coord2_other x (by decide : (1 : Fin 2) ≠ 0)
      have hx0 : lineVec x 0 0 = x := by simp [lineVec]
      unfold example2Pressure
      convert ((hasDerivAt_const 0 (Real.exp t)).mul
        (((hasDerivAt_const 0 (2 * Real.pi)).mul c0).sin)).mul (c1.const_mul (2 * Real.pi)).sin
        using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; rw [hx0]; ring
    have h₁ : HasDerivAt (fun s : ℝ ↦ example2Pressure t (lineVec x 1 s))
        (2 * Real.pi * Real.exp t * Real.sin (2 * Real.pi * x 0) *
          Real.cos (2 * Real.pi * x 1)) 0 := by
      have c0 := hasDerivAt_coord2_other x (by decide : (0 : Fin 2) ≠ 1)
      have c1 := hasDerivAt_coord2 x 1
      have hx0 : lineVec x 1 0 = x := by simp [lineVec]
      unfold example2Pressure
      convert ((hasDerivAt_const 0 (Real.exp t)).mul
        ((c0.const_mul (2 * Real.pi)).sin)).mul (((hasDerivAt_const 0 (2 * Real.pi)).mul c1).sin)
        using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; rw [hx0]; ring
    rw [gradient_eq_of_partials hf x h₀ h₁, PermeabilityTensor.identity_K, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [example2Velocity]
  mass_conservation := fun t _ x _ ↦ by
    have hpt : deriv (fun s ↦ example2Pressure s x) t = example2Pressure t x := by
      have hd : HasDerivAt (fun s ↦ example2Pressure s x) (example2Pressure t x) t := by
        unfold example2Pressure
        convert (((Real.hasDerivAt_exp t).mul_const (Real.sin (2 * Real.pi * x 0))).mul_const
          (Real.sin (2 * Real.pi * x 1))) using 1
      exact hd.deriv
    have hu₀ : Differentiable ℝ (fun z : Vec 1 ↦ example2Velocity t z 0) :=
      ((contDiff_coord2 0).comp (example2Velocity_contDiff t)).differentiable (by norm_num)
    have hu₁ : Differentiable ℝ (fun z : Vec 1 ↦ example2Velocity t z 1) :=
      ((contDiff_coord2 1).comp (example2Velocity_contDiff t)).differentiable (by norm_num)
    have hd₀ : HasDerivAt (fun s : ℝ ↦ example2Velocity t (lineVec x 0 s) 0)
        (4 * Real.pi ^ 2 * Real.exp t * Real.sin (2 * Real.pi * x 0) *
          Real.sin (2 * Real.pi * x 1)) 0 := by
      have c0 := hasDerivAt_coord2 x 0
      have c1 := hasDerivAt_coord2_other x (by decide : (1 : Fin 2) ≠ 0)
      have hx0 : lineVec x 0 0 = x := by simp [lineVec]
      have hfun : (fun s : ℝ ↦ example2Velocity t (lineVec x 0 s) 0) =
          fun s : ℝ ↦ -(2 * Real.pi * Real.exp t) *
            Real.cos (2 * Real.pi * lineVec x 0 s 0) *
            Real.sin (2 * Real.pi * lineVec x 0 s 1) := by
        ext s; simp [example2Velocity]
      rw [hfun]
      convert ((hasDerivAt_const 0 (-(2 * Real.pi * Real.exp t))).mul
        (((hasDerivAt_const 0 (2 * Real.pi)).mul c0).cos)).mul (c1.const_mul (2 * Real.pi)).sin
        using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; rw [hx0]; ring
    have hd₁ : HasDerivAt (fun s : ℝ ↦ example2Velocity t (lineVec x 1 s) 1)
        (4 * Real.pi ^ 2 * Real.exp t * Real.sin (2 * Real.pi * x 0) *
          Real.sin (2 * Real.pi * x 1)) 0 := by
      have c0 := hasDerivAt_coord2_other x (by decide : (0 : Fin 2) ≠ 1)
      have c1 := hasDerivAt_coord2 x 1
      have hx0 : lineVec x 1 0 = x := by simp [lineVec]
      have hfun : (fun s : ℝ ↦ example2Velocity t (lineVec x 1 s) 1) =
          fun s : ℝ ↦ -(2 * Real.pi * Real.exp t) *
            Real.sin (2 * Real.pi * lineVec x 1 s 0) *
            Real.cos (2 * Real.pi * lineVec x 1 s 1) := by
        ext s; simp [example2Velocity]
      rw [hfun]
      convert ((hasDerivAt_const 0 (-(2 * Real.pi * Real.exp t))).mul
        ((c0.const_mul (2 * Real.pi)).sin)).mul (((hasDerivAt_const 0 (2 * Real.pi)).mul c1).cos)
        using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; rw [hx0]; ring
    rw [hpt, strongDiv_eq_of_partials hu₀ hu₁ x hd₀ hd₁, example2Pressure, example2Forcing]
    ring
  boundary_cond := fun t _ T_el i s k hbd y _ ↦ by
    have hnot : ¬ ∃ (T' : (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).Elem)
        (k' : (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).FaceIdx T' i (!s)),
        T' ≠ T_el ∧
        (if !s then ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).cell T').hi i
         else ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).cell T').lo i) =
          (if s then ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).cell T_el).hi i
           else ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).cell T_el).lo i) ∧
        ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).facePart T' i (!s)).sub k' =
          ((fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).facePart T_el i s).sub k := by
      intro hex
      rw [isBoundarySubface_iff] at hbd
      apply hbd
      cases s
      · rw [isInteriorSubface_false_iff]
        rcases hex with ⟨T', k', _, hhi, hsub⟩
        exact ⟨T', k', hhi, hsub⟩
      · rw [isInteriorSubface_true_iff]
        rcases hex with ⟨T', k', _, hhi, hsub⟩
        exact ⟨T', k', hhi.symm, hsub.symm⟩
    exact example2Pressure_vanishes_on_boundary t
      (fourBlockNonMatchingMesh_boundary_point (Nat.zero_lt_of_lt hm) T_el i s k hnot y)
  initial_cond := fun x _ ↦ by simp [example2Pressure, example2Initial]

end Papers.arxiv_1812_04809
