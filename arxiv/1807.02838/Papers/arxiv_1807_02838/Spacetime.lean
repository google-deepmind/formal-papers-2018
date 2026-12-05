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

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Gödel-type and Som-Raychaudhuri Lorentzian Spacetimes

This module formalizes the spacetime geometry of Section 1 and Section 2 of
`arXiv:1807.02838v1` (compiled `Godell_AB_Coulomb.tex`, lines 42–68) using standard Lean axioms:

* Cylindrical coordinates `(t, r, φ, z)` on `EuclideanSpace ℝ (Fin 4)` (`0 ↦ t`, `1 ↦ r`,
  `2 ↦ φ`, `3 ↦ z`) via `mkCylPt`, and the open coordinate domain
  `somRaychaudhuriDomain = {x | 0 < x 1}`.
* The Gödel-type metric matrix `godelMetricMatrix` (Eq. `\ref{Gmetric}`), the Som-Raychaudhuri
  metric matrix `somRaychaudhuriMetricMatrix` (Eq. `\ref{metric}`), and the entrywise limit
  `l → 0` along `𝓝[≠] 0` (`tendsto_godelMetricMatrix_zero`).
* Symmetry, determinant `det(g_{μν}) = -r²` (`det_somRaychaudhuriMetricMatrix`, matching
  `√(-g) = r` in Eq. `\ref{kg}` while documenting that `det(g^{μν}) = -r⁻² ≠ -r²` for `r ≠ 1`),
  and the explicit inverse metric matrix `somRaychaudhuriInvMetricMatrix`.
* Smooth bilinear field `somRaychaudhuriBilin` and the `C^∞` nondegenerate Lorentzian metric
  `somRaychaudhuriMetric` on `somRaychaudhuriDomain` with signature `(3, 1)`
  (`isLorentzianMetric_somRaychaudhuriMetric`), together with causal classifications of the
  coordinate vector fields `∂_t`, `∂_r`, `∂_z`, and the closed-timelike-curve vector `∂_φ`
  for `1 < |Ω| * r`.
-/

public section

noncomputable section

namespace Papers.arxiv_1807_02838

open Bundle Filter Manifold Matrix Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Cylindrical Coordinate Space and Open Coordinate Domain -/

/-- Cylindrical spacetime point `(t, r, φ, z)` in `EuclideanSpace ℝ (Fin 4)` indexed by
`0 ↦ t`, `1 ↦ r`, `2 ↦ φ`, `3 ↦ z`. -/
def mkCylPt (t r φ z : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![t, r, φ, z]

/-- Unfolding lemma for `mkCylPt`. -/
theorem mkCylPt_def (t r φ z : ℝ) :
    mkCylPt t r φ z = WithLp.toLp 2 ![t, r, φ, z] := by rfl

/-- Coordinate evaluation of `mkCylPt`. -/
@[simp, grind =]
theorem mkCylPt_apply (t r φ z : ℝ) (i : Fin 4) :
    mkCylPt t r φ z i = ![t, r, φ, z] i := by rfl

/-- The open cylindrical coordinate chart domain `{x ∈ EuclideanSpace ℝ (Fin 4) | 0 < x 1}`
(`r > 0`) for the Som-Raychaudhuri spacetime. -/
def somRaychaudhuriDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 4) | 0 < x 1},
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)⟩

/-- Unfolding lemma for `somRaychaudhuriDomain`. -/
theorem somRaychaudhuriDomain_def :
    somRaychaudhuriDomain =
      ⟨{x : EuclideanSpace ℝ (Fin 4) | 0 < x 1},
        isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)⟩ := by rfl

/-- Set coercion of `somRaychaudhuriDomain`. -/
@[simp]
theorem coe_somRaychaudhuriDomain :
    (somRaychaudhuriDomain : Set (EuclideanSpace ℝ (Fin 4))) =
      {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1} := by rfl

/-- Membership characterization for `somRaychaudhuriDomain`. -/
@[simp, grind =]
theorem mem_somRaychaudhuriDomain {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ somRaychaudhuriDomain ↔ 0 < x 1 := Iff.rfl

/-- `somRaychaudhuriDomain` is nonempty (e.g. `(0, 1, 0, 0)` has `r = 1 > 0`). -/
theorem nonempty_somRaychaudhuriDomain :
    (somRaychaudhuriDomain : Set (EuclideanSpace ℝ (Fin 4))).Nonempty :=
  ⟨mkCylPt 0 1 0 0, by simp⟩

/-- `somRaychaudhuriDomain` is convex in `EuclideanSpace ℝ (Fin 4)`. -/
theorem convex_somRaychaudhuriDomain :
    Convex ℝ (somRaychaudhuriDomain : Set (EuclideanSpace ℝ (Fin 4))) := by
  intro x hx y hy a b ha hb hab
  simp only [SetLike.mem_coe, mem_somRaychaudhuriDomain] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1, one_mul, zero_mul, zero_add]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)

/-- `somRaychaudhuriDomain` is a smooth `C^∞` manifold modelled on
`𝓘(ℝ, EuclideanSpace ℝ (Fin 4))`. -/
theorem isManifold_somRaychaudhuriDomain :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ somRaychaudhuriDomain :=
  inferInstance

/-! ### 2. Gödel-type Metric, Som-Raychaudhuri Limit, Determinant, and Inverse Metric -/

/-- Metric tensor matrix `g_{μν}(x)` of the Gödel-type spacetime in cylindrical coordinates
`(t, r, φ, z)` with curvature parameter `l` and vorticity `Ω`:
`ds² = -(dt + Ω (sinh²(l r) / l²) dφ)² + (sinh²(2 l r) / (4 l²)) dφ² + dr² + dz²`. -/
def godelMetricMatrix (l Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let a := Ω * Real.sinh (l * r) ^ 2 / l ^ 2
  let c := Real.sinh (2 * l * r) ^ 2 / (4 * l ^ 2) - Ω ^ 2 * Real.sinh (l * r) ^ 4 / l ^ 4
  !![-1, 0, -a, 0;
      0, 1,  0, 0;
     -a, 0,  c, 0;
      0, 0,  0, 1]

/-- Unfolding lemma for `godelMetricMatrix`. -/
theorem godelMetricMatrix_def (l Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    godelMetricMatrix l Ω x =
      !![-1, 0, -(Ω * Real.sinh (l * x 1) ^ 2 / l ^ 2), 0;
          0, 1, 0, 0;
         -(Ω * Real.sinh (l * x 1) ^ 2 / l ^ 2), 0,
           Real.sinh (2 * l * x 1) ^ 2 / (4 * l ^ 2) -
             Ω ^ 2 * Real.sinh (l * x 1) ^ 4 / l ^ 4, 0;
          0, 0, 0, 1] := by rfl

/-- Entrywise evaluation of `godelMetricMatrix`. -/
@[simp, grind =]
theorem godelMetricMatrix_apply (l Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    godelMetricMatrix l Ω x i j =
      !![-1, 0, -(Ω * Real.sinh (l * x 1) ^ 2 / l ^ 2), 0;
          0, 1, 0, 0;
         -(Ω * Real.sinh (l * x 1) ^ 2 / l ^ 2), 0,
           Real.sinh (2 * l * x 1) ^ 2 / (4 * l ^ 2) -
             Ω ^ 2 * Real.sinh (l * x 1) ^ 4 / l ^ 4, 0;
          0, 0, 0, 1] i j := by rfl

/-- `godelMetricMatrix l Ω x` is symmetric. -/
theorem isSymm_godelMetricMatrix (l Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (godelMetricMatrix l Ω x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Metric tensor matrix `g_{μν}(x)` of the Som-Raychaudhuri spacetime in cylindrical
coordinates `(t, r, φ, z)` with vorticity `Ω`:
`ds² = -(dt + Ω r² dφ)² + r² dφ² + dr² + dz²`. -/
def somRaychaudhuriMetricMatrix (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  !![-1, 0, -(Ω * r ^ 2), 0;
      0, 1, 0, 0;
     -(Ω * r ^ 2), 0, r ^ 2 * (1 - Ω ^ 2 * r ^ 2), 0;
      0, 0, 0, 1]

/-- Unfolding lemma for `somRaychaudhuriMetricMatrix`. -/
theorem somRaychaudhuriMetricMatrix_def (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    somRaychaudhuriMetricMatrix Ω x =
      !![-1, 0, -(Ω * x 1 ^ 2), 0;
          0, 1, 0, 0;
         -(Ω * x 1 ^ 2), 0, x 1 ^ 2 * (1 - Ω ^ 2 * x 1 ^ 2), 0;
          0, 0, 0, 1] := by rfl

/-- Entrywise evaluation of `somRaychaudhuriMetricMatrix`. -/
@[simp, grind =]
theorem somRaychaudhuriMetricMatrix_apply (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    somRaychaudhuriMetricMatrix Ω x i j =
      !![-1, 0, -(Ω * x 1 ^ 2), 0;
          0, 1, 0, 0;
         -(Ω * x 1 ^ 2), 0, x 1 ^ 2 * (1 - Ω ^ 2 * x 1 ^ 2), 0;
          0, 0, 0, 1] i j := by rfl

/-- `somRaychaudhuriMetricMatrix Ω x` is symmetric. -/
theorem isSymm_somRaychaudhuriMetricMatrix (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (somRaychaudhuriMetricMatrix Ω x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem tendsto_sinh_div_zero :
    Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  simpa only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul,
    inv_mul_eq_div] using h

private theorem tendsto_sinh_mul_div_self {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun l : ℝ ↦ Real.sinh (c * l) / l) (𝓝[≠] 0) (𝓝 c) := by
  have hmul : Tendsto (fun l : ℝ ↦ c * l) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        |>.trans (by simp))
      (eventually_nhdsWithin_of_forall fun l hl ↦ mul_ne_zero hc hl)
  have hcomp := (tendsto_sinh_div_zero.comp hmul).const_mul c
  rw [mul_one] at hcomp
  refine hcomp.congr' (eventually_nhdsWithin_of_forall fun l hl ↦ ?_)
  dsimp only [Function.comp_apply]
  field_simp [hc, hl]

/-- As `l → 0` along `𝓝[≠] 0`, every entry of `godelMetricMatrix l Ω x` converges to the
corresponding entry of `somRaychaudhuriMetricMatrix Ω x`. -/
theorem tendsto_godelMetricMatrix_zero (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    Tendsto (fun l ↦ godelMetricMatrix l Ω x i j) (𝓝[≠] 0)
      (𝓝 (somRaychaudhuriMetricMatrix Ω x i j)) := by
  by_cases hr : x 1 = 0
  · fin_cases i <;> fin_cases j <;>
      simp [hr, godelMetricMatrix_apply, somRaychaudhuriMetricMatrix_apply]
  · have h1 := tendsto_sinh_mul_div_self hr
    have h2 := tendsto_sinh_mul_div_self (c := 2 * x 1) (mul_ne_zero two_ne_zero hr)
    have h_a : Tendsto (fun l : ℝ ↦ -(Ω * Real.sinh (l * x 1) ^ 2 / l ^ 2)) (𝓝[≠] 0)
        (𝓝 (-(Ω * x 1 ^ 2))) := by
      have hlim : Tendsto (fun l : ℝ ↦ -(Ω * (Real.sinh (x 1 * l) / l) ^ 2)) (𝓝[≠] 0)
          (𝓝 (-(Ω * x 1 ^ 2))) := ((h1.pow 2).const_mul Ω).neg
      refine hlim.congr' (eventually_nhdsWithin_of_forall fun l hl ↦ ?_)
      dsimp only
      rw [mul_comm (x 1) l]
      field_simp [hl]
    have h_c : Tendsto (fun l : ℝ ↦ Real.sinh (2 * l * x 1) ^ 2 / (4 * l ^ 2) -
          Ω ^ 2 * Real.sinh (l * x 1) ^ 4 / l ^ 4) (𝓝[≠] 0)
        (𝓝 (x 1 ^ 2 * (1 - Ω ^ 2 * x 1 ^ 2))) := by
      have hlim : Tendsto (fun l : ℝ ↦
            (Real.sinh (2 * x 1 * l) / l) ^ 2 / 4 - Ω ^ 2 * (Real.sinh (x 1 * l) / l) ^ 4)
          (𝓝[≠] 0) (𝓝 ((2 * x 1) ^ 2 / 4 - Ω ^ 2 * x 1 ^ 4)) :=
        ((h2.pow 2).div_const 4).sub ((h1.pow 4).const_mul (Ω ^ 2))
      rw [show (2 * x 1) ^ 2 / 4 - Ω ^ 2 * x 1 ^ 4 = x 1 ^ 2 * (1 - Ω ^ 2 * x 1 ^ 2) by ring]
        at hlim
      refine hlim.congr' (eventually_nhdsWithin_of_forall fun l hl ↦ ?_)
      dsimp only
      rw [show 2 * x 1 * l = 2 * l * x 1 by ring, mul_comm (x 1) l]
      field_simp [hl]
    fin_cases i <;> fin_cases j <;>
      simp only [godelMetricMatrix_apply, somRaychaudhuriMetricMatrix_apply, Matrix.of_apply]
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact h_a
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact h_a
    · exact tendsto_const_nhds
    · exact h_c
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds

/-- Determinant of the Som-Raychaudhuri metric matrix: `det(g_{μν}) = -r²`, matching
`√(-g) = r` in the covariant Klein-Gordon equation. -/
theorem det_somRaychaudhuriMetricMatrix (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (somRaychaudhuriMetricMatrix Ω x).det = -(x 1 ^ 2) := by
  rw [somRaychaudhuriMetricMatrix_def]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one,
    Fin.val_two, Matrix.det_fin_three]
  norm_num
  ring

/-- Inverse Som-Raychaudhuri metric matrix `g^{μν}(x)` in coordinates `(t, r, φ, z)`:
`g^{00} = Ω² r² - 1`, `g^{02} = g^{20} = -Ω`, `g^{22} = 1 / r²`, `g^{11} = g^{33} = 1`. -/
def somRaychaudhuriInvMetricMatrix (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  !![Ω ^ 2 * r ^ 2 - 1, 0, -Ω, 0;
     0, 1, 0, 0;
     -Ω, 0, 1 / r ^ 2, 0;
     0, 0, 0, 1]

/-- Unfolding lemma for `somRaychaudhuriInvMetricMatrix`. -/
theorem somRaychaudhuriInvMetricMatrix_def (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    somRaychaudhuriInvMetricMatrix Ω x =
      !![Ω ^ 2 * x 1 ^ 2 - 1, 0, -Ω, 0;
         0, 1, 0, 0;
         -Ω, 0, 1 / x 1 ^ 2, 0;
         0, 0, 0, 1] := by rfl

/-- Entrywise evaluation of `somRaychaudhuriInvMetricMatrix`. -/
@[simp, grind =]
theorem somRaychaudhuriInvMetricMatrix_apply (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (i j : Fin 4) :
    somRaychaudhuriInvMetricMatrix Ω x i j =
      !![Ω ^ 2 * x 1 ^ 2 - 1, 0, -Ω, 0;
         0, 1, 0, 0;
         -Ω, 0, 1 / x 1 ^ 2, 0;
         0, 0, 0, 1] i j := by rfl

/-- `somRaychaudhuriInvMetricMatrix Ω x` is symmetric. -/
theorem isSymm_somRaychaudhuriInvMetricMatrix (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (somRaychaudhuriInvMetricMatrix Ω x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Determinant of the inverse metric matrix: `det(g^{μν}) = -(x 1)⁻¹ ^ 2` when `x 1 ≠ 0`. -/
theorem det_somRaychaudhuriInvMetricMatrix {Ω : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) :
    (somRaychaudhuriInvMetricMatrix Ω x).det = -((x 1)⁻¹ ^ 2) := by
  rw [somRaychaudhuriInvMetricMatrix_def]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one,
    Fin.val_two, Matrix.det_fin_three]
  norm_num
  field_simp [hx]
  ring

/-- When `0 < x 1` and `x 1 ≠ 1`, the inverse metric determinant `det(g^{μν}) = -r⁻²` differs from
`det(g_{μν}) = -r²` (clarifying the `g = det(g^{μν})` vs `det(g_{μν})` typo in the text). -/
theorem det_somRaychaudhuriInvMetricMatrix_ne_det_metric {Ω : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx_pos : 0 < x 1) (hx_ne : x 1 ≠ 1) :
    (somRaychaudhuriInvMetricMatrix Ω x).det ≠ (somRaychaudhuriMetricMatrix Ω x).det := by
  rw [det_somRaychaudhuriInvMetricMatrix hx_pos.ne', det_somRaychaudhuriMetricMatrix]
  intro heq
  have hsq : x 1 ^ 4 = 1 := by
    have h1 : (x 1)⁻¹ ^ 2 = x 1 ^ 2 := by linarith
    have h2 : (x 1 ^ 2) * (x 1)⁻¹ ^ 2 = x 1 ^ 2 * x 1 ^ 2 := congrArg (x 1 ^ 2 * ·) h1
    have h3 : (x 1 * (x 1)⁻¹) ^ 2 = x 1 ^ 4 := by
      calc (x 1 * (x 1)⁻¹) ^ 2 = x 1 ^ 2 * (x 1)⁻¹ ^ 2 := by ring
        _ = x 1 ^ 2 * x 1 ^ 2 := h2
        _ = x 1 ^ 4 := by ring
    rw [mul_inv_cancel₀ hx_pos.ne', one_pow] at h3
    exact h3.symm
  have hfact : (x 1 - 1) * (x 1 + 1) * (x 1 ^ 2 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h0 | hpos
  · rcases mul_eq_zero.mp h0 with hsub | hadd
    · exact hx_ne (sub_eq_zero.mp hsub)
    · linarith
  · linarith [sq_nonneg (x 1)]

/-- Right inverse identity `g_{μσ} g^{σν} = δ_μ^ν` for `x 1 ≠ 0`. -/
theorem somRaychaudhuriMetricMatrix_mul_inv (Ω : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) :
    somRaychaudhuriMetricMatrix Ω x * somRaychaudhuriInvMetricMatrix Ω x = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hx] <;> ring

/-- Left inverse identity `g^{μσ} g_{σν} = δ^μ_ν` for `x 1 ≠ 0`. -/
theorem inv_mul_somRaychaudhuriMetricMatrix (Ω : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) :
    somRaychaudhuriInvMetricMatrix Ω x * somRaychaudhuriMetricMatrix Ω x = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hx] <;> ring

/-! ### 3. Smooth Bilinear Form, Lorentzian Metric, and Signature `(3, 1)` -/

/-- The Som-Raychaudhuri metric as a continuous bilinear form on `EuclideanSpace ℝ (Fin 4)`. -/
def somRaychaudhuriBilin (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  let p := fun i : Fin 4 ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
  let r := x 1;
  -((p 0).smulRight (p 0)) +
    (-(Ω * r ^ 2)) • ((p 0).smulRight (p 2) + (p 2).smulRight (p 0)) +
    (p 1).smulRight (p 1) +
    (r ^ 2 * (1 - Ω ^ 2 * r ^ 2)) • ((p 2).smulRight (p 2)) +
    (p 3).smulRight (p 3)

/-- Unfolding lemma for `somRaychaudhuriBilin`. -/
theorem somRaychaudhuriBilin_def (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    somRaychaudhuriBilin Ω x =
      -((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.proj 0)) +
        (-(Ω * x 1 ^ 2)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.proj 2) +
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.proj 0)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.proj 1) +
        (x 1 ^ 2 * (1 - Ω ^ 2 * x 1 ^ 2)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.proj 2)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.proj 3) := by rfl

/-- Coordinate evaluation of `somRaychaudhuriBilin`. -/
@[simp, grind =]
theorem somRaychaudhuriBilin_apply (Ω : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    somRaychaudhuriBilin Ω x u v =
      -(u 0 * v 0) - Ω * x 1 ^ 2 * (u 0 * v 2 + u 2 * v 0) + u 1 * v 1 +
        x 1 ^ 2 * (1 - Ω ^ 2 * x 1 ^ 2) * (u 2 * v 2) + u 3 * v 3 := by
  rw [somRaychaudhuriBilin_def]
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_eq_mul]
  ring

/-- `somRaychaudhuriBilin Ω x` is represented by `somRaychaudhuriMetricMatrix Ω x` in the
canonical orthonormal basis `EuclideanSpace.basisFun (Fin 4) ℝ`. -/
theorem somRaychaudhuriBilin_eq_toBilin (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (somRaychaudhuriBilin Ω x).toBilinForm =
      Matrix.toBilin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (somRaychaudhuriMetricMatrix Ω x) := by
  ext u v
  simp only [ContinuousLinearMap.toBilinForm_apply, somRaychaudhuriBilin_apply,
    Matrix.toBilin_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Fin.sum_univ_four, Fin.isValue,
    somRaychaudhuriMetricMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Symmetry of `(somRaychaudhuriBilin Ω x).toBilinForm`. -/
theorem isSymm_somRaychaudhuriBilin (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (somRaychaudhuriBilin Ω x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, somRaychaudhuriBilin_apply]; ring⟩

/-- Nondegeneracy of `(somRaychaudhuriBilin Ω x).toBilinForm` whenever `x 1 ≠ 0`, proved via the
inverse metric matrix `somRaychaudhuriInvMetricMatrix`. -/
theorem nondegenerate_somRaychaudhuriBilin (Ω : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 1 ≠ 0) :
    (somRaychaudhuriBilin Ω x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∀ v, (somRaychaudhuriBilin Ω x).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    let g := somRaychaudhuriMetricMatrix Ω x
    let gInv := somRaychaudhuriInvMetricMatrix Ω x
    have hmul : g *ᵥ u = 0 := by
      ext j
      have hj := hu (EuclideanSpace.basisFun (Fin 4) ℝ j)
      simp only [ContinuousLinearMap.toBilinForm_apply, somRaychaudhuriBilin_apply] at hj
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      fin_cases j <;>
        simp [g, somRaychaudhuriMetricMatrix_apply, EuclideanSpace.basisFun_apply] at hj ⊢ <;>
        linarith
    have hu_vec : (u : Fin 4 → ℝ) = 0 := by
      calc (u : Fin 4 → ℝ) = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
        _ = (gInv * g) *ᵥ u := by rw [inv_mul_somRaychaudhuriMetricMatrix Ω hx]
        _ = gInv *ᵥ (g *ᵥ u) := (Matrix.mulVec_mulVec u gInv g).symm
        _ = gInv *ᵥ 0 := by rw [hmul]
        _ = 0 := Matrix.mulVec_zero gInv
    ext i
    exact congrFun hu_vec i
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [(isSymm_somRaychaudhuriBilin Ω x).eq]; exact hv u⟩

/-- `somRaychaudhuriBilin Ω` is globally `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_somRaychaudhuriBilin (Ω : ℝ) :
    ContDiff ℝ ∞ (somRaychaudhuriBilin Ω) := by
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let p := fun i : Fin 4 ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) := (p 1).contDiff
  have hcoeff1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ -(Ω * x 1 ^ 2)) :=
    ((contDiff_const.mul (h1.pow 2)).neg)
  have hcoeff2 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 ^ 2 * (1 - Ω ^ 2 * x 1 ^ 2)) :=
    (h1.pow 2).mul (contDiff_const.sub (contDiff_const.mul (h1.pow 2)))
  rw [show somRaychaudhuriBilin Ω = fun x : EuclideanSpace ℝ (Fin 4) ↦
      -((p 0).smulRight (p 0)) +
        (-(Ω * x 1 ^ 2)) • ((p 0).smulRight (p 2) + (p 2).smulRight (p 0)) +
        (p 1).smulRight (p 1) +
        (x 1 ^ 2 * (1 - Ω ^ 2 * x 1 ^ 2)) • ((p 2).smulRight (p 2)) +
        (p 3).smulRight (p 3)
    from funext fun x ↦ somRaychaudhuriBilin_def Ω x]
  exact (((contDiff_const.add (hcoeff1.smul contDiff_const)).add contDiff_const).add
    (hcoeff2.smul contDiff_const)).add contDiff_const

private def somRaychaudhuriAmbientBilin (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
  (somRaychaudhuriBilin Ω x).bilinearComp
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).toContinuousLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).toContinuousLinearMap

private theorem somRaychaudhuriAmbientBilin_apply (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    somRaychaudhuriAmbientBilin Ω x u v =
      somRaychaudhuriBilin Ω x
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x u)
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v) := by rfl

/-- The smooth (`C^∞`) Lorentzian metric `ds² = -(dt + Ω r² dφ)² + r² dφ² + dr² + dz²` of
Som-Raychaudhuri spacetime on the open coordinate domain `somRaychaudhuriDomain` (`r > 0`). -/
def somRaychaudhuriMetric (Ω : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := somRaychaudhuriDomain) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (somRaychaudhuriAmbientBilin Ω) somRaychaudhuriDomain, by
      intro x
      refine contMDiffAt_restrictOpenTangentSpaceBilinear (x := x) ?_
      rw [contMDiffAt_section_iff]
      refine (contDiff_somRaychaudhuriBilin Ω).contDiffAt.contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
      ext u v
      dsimp only
      rw [Bundle.trivializationAt_bilinearForm_apply
        (x₀ := (x : EuclideanSpace ℝ (Fin 4))) (x := y) (by simp)]
      have hcc (z : EuclideanSpace ℝ (Fin 4)) :
          tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (x : EuclideanSpace ℝ (Fin 4)) y y z = z :=
        tangentCoordChange_self (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (x := y) (by simp)
      rw [hcc u, hcc v]
      rfl⟩
  symm x := ⟨fun u v ↦ by
    change restrictOpenTangentSpaceBilinear (somRaychaudhuriAmbientBilin Ω)
        somRaychaudhuriDomain x u v =
      restrictOpenTangentSpaceBilinear (somRaychaudhuriAmbientBilin Ω)
        somRaychaudhuriDomain x v u
    rw [restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply,
      somRaychaudhuriAmbientBilin_apply, somRaychaudhuriAmbientBilin_apply]
    exact (isSymm_somRaychaudhuriBilin Ω x.1).eq _ _⟩
  nondegenerate x := by
    have hnd := nondegenerate_somRaychaudhuriBilin Ω x.2.ne'
    let e :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).toLinearEquiv.trans
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x.1).toLinearEquiv
    have hcongr :
        (restrictOpenTangentSpaceBilinear (somRaychaudhuriAmbientBilin Ω)
            somRaychaudhuriDomain x).toBilinForm =
          LinearMap.BilinForm.congr e.symm (somRaychaudhuriBilin Ω x.1).toBilinForm := by
      ext u v
      simp only [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
        somRaychaudhuriAmbientBilin_apply, LinearMap.BilinForm.congr_apply, e]
      rfl
    change (restrictOpenTangentSpaceBilinear (somRaychaudhuriAmbientBilin Ω)
      somRaychaudhuriDomain x).toBilinForm.Nondegenerate
    rw [hcongr]
    exact hnd.congr e.symm

/-- Unfolding lemma for `somRaychaudhuriMetric` at a point. -/
theorem somRaychaudhuriMetric_def (Ω : ℝ) (x : somRaychaudhuriDomain) :
    somRaychaudhuriMetric Ω x =
      restrictOpenTangentSpaceBilinear
        (fun y : EuclideanSpace ℝ (Fin 4) ↦
          (somRaychaudhuriBilin Ω y).bilinearComp
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y).toContinuousLinearMap
            (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y).toContinuousLinearMap)
        somRaychaudhuriDomain x := by
  rfl

/-- Pointwise evaluation of `somRaychaudhuriMetric` via `somRaychaudhuriBilin`. -/
@[simp, grind =]
theorem somRaychaudhuriMetric_apply (Ω : ℝ) (x : somRaychaudhuriDomain)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    somRaychaudhuriMetric Ω x u v =
      somRaychaudhuriBilin Ω x.1
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x u)
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v) := by
  simp only [somRaychaudhuriMetric_def, restrictOpenTangentSpaceBilinear_apply,
    tangentSpaceOpenEquiv_apply]
  rfl

/-- `somRaychaudhuriMetric Ω` is a Lorentzian metric of signature `(3, 1)` (`IsLorentzianMetric 3`)
on `somRaychaudhuriDomain`. -/
theorem isLorentzianMetric_somRaychaudhuriMetric (Ω : ℝ) :
    IsLorentzianMetric 3 (somRaychaudhuriMetric Ω) := by
  rw [isLorentzianMetric_iff]
  intro x
  set r : ℝ := x.1 1
  have hr : 0 < r := x.2
  have hr_ne : r ≠ 0 := hr.ne'
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ × ℝ) := (-Qsq).prod (Qsq.prod (Qsq.prod Qsq))
  let φ : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ :=
    { toFun := fun v ↦ (v 0 + Ω * r ^ 2 * v 2, v 1, r * v 2, v 3)
      invFun := fun p ↦ mkCylPt (p.1 - Ω * r * p.2.2.1) p.2.1 (r⁻¹ * p.2.2.1) p.2.2.2
      left_inv := fun v ↦ by
        ext i
        fin_cases i <;> simp [mkCylPt_apply] <;> field_simp [hr_ne]; ring
      right_inv := fun ⟨a, b, c, d⟩ ↦ by
        simp only [mkCylPt_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
        · field_simp [hr_ne]
          ring
        · field_simp [hr_ne]
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
        refine ⟨by ring, trivial, by ring, trivial⟩
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq]
        refine ⟨by ring, trivial, by ring, trivial⟩ }
  let e : ((somRaychaudhuriMetric Ω x).toBilinForm.toQuadraticMap).IsometryEquiv Q₀ :=
    { toLinearEquiv :=
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).toLinearEquiv.trans φ
      map_app' := fun v ↦ by
        let w : EuclideanSpace ℝ (Fin 4) :=
          tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v
        change -((w 0 + Ω * r ^ 2 * w 2) * (w 0 + Ω * r ^ 2 * w 2)) +
            (w 1 * w 1 + (r * w 2 * (r * w 2) + w 3 * w 3)) =
          somRaychaudhuriMetric Ω x v v
        rw [somRaychaudhuriMetric_apply, somRaychaudhuriBilin_apply]
        change _ = -(w 0 * w 0) - Ω * r ^ 2 * (w 0 * w 2 + w 2 * w 0) + w 1 * w 1 +
          r ^ 2 * (1 - Ω ^ 2 * r ^ 2) * (w 2 * w 2) + w 3 * w 3
        ring }
  have hpd1 : Qsq.PosDef := fun s hs ↦ by
    change (0 : ℝ) < s * s
    exact mul_self_pos.mpr hs
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd1 : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).2
    have hsum1 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd1
    rw [hneg1, Module.finrank_self] at hsum1
    omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

/-! ### 4. Causal Classification of Coordinate Basis Vectors -/

/-- The `i`-th coordinate basis tangent vector `∂_i` at `x : somRaychaudhuriDomain`
(`0 ↦ ∂_t`, `1 ↦ ∂_r`, `2 ↦ ∂_φ`, `3 ↦ ∂_z`). -/
def coordVector (x : somRaychaudhuriDomain) (i : Fin 4) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm
    (EuclideanSpace.basisFun (Fin 4) ℝ i)

/-- Unfolding lemma for `coordVector`. -/
theorem coordVector_def (x : somRaychaudhuriDomain) (i : Fin 4) :
    coordVector x i =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by rfl

/-- Model-space coordinates of `coordVector`. -/
@[simp, grind =]
theorem tangentSpaceCastModel_coordVector (x : somRaychaudhuriDomain) (i : Fin 4) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x (coordVector x i) =
      EuclideanSpace.basisFun (Fin 4) ℝ i := by
  rw [coordVector_def, ContinuousLinearEquiv.apply_symm_apply]

/-- The time coordinate vector `∂_t = coordVector x 0` is everywhere timelike
(`g(∂_t, ∂_t) = -1 < 0`). -/
theorem somRaychaudhuri_timelike_e0 (Ω : ℝ) (x : somRaychaudhuriDomain) :
    IsTimelikeVector (somRaychaudhuriMetric Ω) x (coordVector x 0) := by
  rw [isTimelikeVector_iff, somRaychaudhuriMetric_apply, tangentSpaceCastModel_coordVector,
    somRaychaudhuriBilin_apply]
  simp only [EuclideanSpace.basisFun_apply]
  norm_num

/-- The spatial coordinate vectors `∂_r = coordVector x 1` and `∂_z = coordVector x 3` are
everywhere spacelike (`g(∂_r, ∂_r) = g(∂_z, ∂_z) = 1 > 0`). -/
theorem somRaychaudhuri_spacelike_spatial (Ω : ℝ) (x : somRaychaudhuriDomain) :
    IsSpacelikeVector (somRaychaudhuriMetric Ω) x (coordVector x 1) ∧
      IsSpacelikeVector (somRaychaudhuriMetric Ω) x (coordVector x 3) := by
  refine ⟨?_, ?_⟩
  · rw [isSpacelikeVector_iff, somRaychaudhuriMetric_apply, tangentSpaceCastModel_coordVector,
      somRaychaudhuriBilin_apply]
    simp only [EuclideanSpace.basisFun_apply]
    norm_num
  · rw [isSpacelikeVector_iff, somRaychaudhuriMetric_apply, tangentSpaceCastModel_coordVector,
      somRaychaudhuriBilin_apply]
    simp only [EuclideanSpace.basisFun_apply]
    norm_num

/-- Evaluation of the metric on the azimuthal coordinate vector `∂_φ = coordVector x 2`:
`g(∂_φ, ∂_φ) = r² (1 - Ω² r²)`. -/
theorem somRaychaudhuriMetric_coordVector_two (Ω : ℝ) (x : somRaychaudhuriDomain) :
    somRaychaudhuriMetric Ω x (coordVector x 2) (coordVector x 2) =
      x.1 1 ^ 2 * (1 - Ω ^ 2 * x.1 1 ^ 2) := by
  rw [somRaychaudhuriMetric_apply, tangentSpaceCastModel_coordVector, somRaychaudhuriBilin_apply]
  simp only [EuclideanSpace.basisFun_apply]
  norm_num

/-- The closed azimuthal orbit tangent `∂_φ` is timelike iff `1 < |Ω| * r` (the Gödel-type
closed-timelike-curve region `|Ω| r > 1`). -/
theorem somRaychaudhuri_timelike_e2_iff (Ω : ℝ) (x : somRaychaudhuriDomain) :
    IsTimelikeVector (somRaychaudhuriMetric Ω) x (coordVector x 2) ↔ 1 < |Ω| * x.1 1 := by
  rw [isTimelikeVector_iff, somRaychaudhuriMetric_coordVector_two]
  have hr : 0 < x.1 1 := x.2
  have hsq : (|Ω| * x.1 1) ^ 2 = Ω ^ 2 * x.1 1 ^ 2 := by
    rw [mul_pow, sq_abs]
  have hprod : x.1 1 ^ 2 * (1 - Ω ^ 2 * x.1 1 ^ 2) < 0 ↔ 1 < Ω ^ 2 * x.1 1 ^ 2 := by
    rw [mul_neg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨hneg, _⟩)
      · linarith
      · linarith [sq_nonneg (x.1 1)]
    · intro hlt
      exact Or.inl ⟨sq_pos_of_pos hr, by linarith⟩
  rw [hprod, ← hsq]
  have hnonneg : 0 ≤ |Ω| * x.1 1 := mul_nonneg (abs_nonneg Ω) hr.le
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- In the Gödel closed-timelike-curve region `1 < |Ω| * x.1 1`, the azimuthal vector `∂_φ` is
timelike. -/
theorem somRaychaudhuri_timelike_e2 {Ω : ℝ} {x : somRaychaudhuriDomain}
    (hx : 1 < |Ω| * x.1 1) :
    IsTimelikeVector (somRaychaudhuriMetric Ω) x (coordVector x 2) :=
  (somRaychaudhuri_timelike_e2_iff Ω x).mpr hx

/-- Outside the closed-timelike-curve horizon (`|Ω| * x.1 1 < 1`), the azimuthal vector `∂_φ` is
spacelike. -/
theorem somRaychaudhuri_spacelike_e2_iff (Ω : ℝ) (x : somRaychaudhuriDomain) :
    IsSpacelikeVector (somRaychaudhuriMetric Ω) x (coordVector x 2) ↔ |Ω| * x.1 1 < 1 := by
  rw [isSpacelikeVector_iff, somRaychaudhuriMetric_coordVector_two]
  have hr : 0 < x.1 1 := x.2
  have hsq : (|Ω| * x.1 1) ^ 2 = Ω ^ 2 * x.1 1 ^ 2 := by
    rw [mul_pow, sq_abs]
  have hprod : 0 < x.1 1 ^ 2 * (1 - Ω ^ 2 * x.1 1 ^ 2) ↔ Ω ^ 2 * x.1 1 ^ 2 < 1 := by
    rw [mul_pos_iff_of_pos_left (sq_pos_of_pos hr)]
    exact sub_pos
  rw [hprod, ← hsq]
  have hnonneg : 0 ≤ |Ω| * x.1 1 := mul_nonneg (abs_nonneg Ω) hr.le
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- On the causal horizon `|Ω| * x.1 1 = 1`, the azimuthal vector `∂_φ` is lightlike (null). -/
theorem somRaychaudhuri_lightlike_e2_iff (Ω : ℝ) (x : somRaychaudhuriDomain) :
    IsLightlikeVector (somRaychaudhuriMetric Ω) x (coordVector x 2) ↔ |Ω| * x.1 1 = 1 := by
  have hne : coordVector x 2 ≠ 0 := by
    intro h0
    have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) h0
    rw [tangentSpaceCastModel_coordVector, map_zero] at h1
    have h2 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v : Fin 4 → ℝ)) h1) 2
    simp only [EuclideanSpace.basisFun_apply, PiLp.zero_apply, Fin.isValue] at h2
    norm_num at h2
  rw [isLightlikeVector_iff, somRaychaudhuriMetric_coordVector_two, and_iff_left hne]
  have hr : 0 < x.1 1 := x.2
  have hsq : (|Ω| * x.1 1) ^ 2 = Ω ^ 2 * x.1 1 ^ 2 := by
    rw [mul_pow, sq_abs]
  have hprod : x.1 1 ^ 2 * (1 - Ω ^ 2 * x.1 1 ^ 2) = 0 ↔ Ω ^ 2 * x.1 1 ^ 2 = 1 := by
    rw [mul_eq_zero, or_iff_right (pow_ne_zero 2 hr.ne'), sub_eq_zero, eq_comm]
  rw [hprod, ← hsq]
  have hnonneg : 0 ≤ |Ω| * x.1 1 := mul_nonneg (abs_nonneg Ω) hr.le
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h, one_pow]

end Papers.arxiv_1807_02838

end
