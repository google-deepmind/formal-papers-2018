module

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_1802_05560.Hypersurface

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Sphere.Connected

/-!
# Proper Extensions of the Unit Normal Vector Field and the Eikonal BVP

Formalization of unitary and proper extensions of the unit normal vector field (Definition 1,
eq. (1)), the eikonal boundary value problem (eq. (2)), and the explicit ellipse non-properness
witness (eq. (7)) from the Introduction and Section 2 of `arXiv:1802.05560v1`.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.IsUnitaryExtensionOn`,
  `Papers.arxiv_1802_05560.isUnitaryExtensionOn_def`: unit-length $C^1$ extension of a vector
  field $\nu$ from $S$ to an open neighborhood $W$.
- `Papers.arxiv_1802_05560.IsProperExtensionOn`,
  `Papers.arxiv_1802_05560.isProperExtensionOn_def`,
  `Papers.arxiv_1802_05560.isProperExtensionOn_iff_symmetric_fderiv`: proper extension with
  symmetric Jacobian ($\partial_j \mathcal{N}_k = \partial_k \mathcal{N}_j$).
- `Papers.arxiv_1802_05560.IsEikonalBVP`, `Papers.arxiv_1802_05560.isEikonalBVP_def`,
  `Papers.arxiv_1802_05560.gradient_isProperExtensionOn_of_isEikonalBVP`: eikonal boundary value
  problem and proof that its gradient solves the proper extension problem.
- `Papers.arxiv_1802_05560.ellipsePsi`, `Papers.arxiv_1802_05560.ellipseNormal`,
  `Papers.arxiv_1802_05560.ellipse_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.ellipseNormal_partial_derivatives`,
  `Papers.arxiv_1802_05560.ellipse_not_isProperExtensionOn`: explicit ellipse witness showing
  that the normalized implicit gradient is not a proper extension in general.

## Source correspondence

- Definition 1, eq. (1): `Papers.arxiv_1802_05560.IsUnitaryExtensionOn`,
  `Papers.arxiv_1802_05560.IsProperExtensionOn`,
  `Papers.arxiv_1802_05560.isProperExtensionOn_iff_symmetric_fderiv`.
- eq. (2): `Papers.arxiv_1802_05560.IsEikonalBVP`,
  `Papers.arxiv_1802_05560.gradient_isProperExtensionOn_of_isEikonalBVP`.
- eq. (7) (Section 2 ellipse witness): `Papers.arxiv_1802_05560.ellipsePsi`,
  `Papers.arxiv_1802_05560.ellipseNormal`,
  `Papers.arxiv_1802_05560.ellipse_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.ellipseNormal_partial_derivatives`,
  `Papers.arxiv_1802_05560.ellipse_not_isProperExtensionOn`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Private calculus helpers -/

section Helpers

private lemma fderiv_coord_eq_proj_comp {n : ℕ}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hN : DifferentiableAt ℝ N x) (m : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ N y m) x v = fderiv ℝ N x v m := by
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) m
  have hp : HasFDerivAt (fun y ↦ N y m) (p.comp (fderiv ℝ N x)) x :=
    p.hasFDerivAt.comp x hN.hasFDerivAt
  rw [hp.fderiv]
  rfl

private lemma inner_stdBasisVec_fderiv_coord_eq {n : ℕ}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hN : DifferentiableAt ℝ N x) (j k : Fin n) :
    fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) = ⟪stdBasisVec k, fderiv ℝ N x (stdBasisVec j)⟫ := by
  rw [fderiv_coord_eq_proj_comp hN k (stdBasisVec j), inner_stdBasisVec_left]

private lemma partial_inner_symm_iff_fderiv_symm {n : ℕ}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hN : DifferentiableAt ℝ N x) :
    (∀ j k : Fin n,
      fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) =
        fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k)) ↔
      (∀ u v : EuclideanSpace ℝ (Fin n), ⟪fderiv ℝ N x u, v⟫ = ⟪u, fderiv ℝ N x v⟫) := by
  constructor
  · intro hpart u v
    calc ⟪fderiv ℝ N x u, v⟫
        = ⟪fderiv ℝ N x (∑ j : Fin n, u j • stdBasisVec j),
            ∑ k : Fin n, v k • stdBasisVec k⟫ := by
          rw [sum_smul_stdBasisVec, sum_smul_stdBasisVec]
      _ = ∑ j : Fin n, ∑ k : Fin n,
            u j * v k * ⟪fderiv ℝ N x (stdBasisVec j), stdBasisVec k⟫ := by
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_smul_right]; ring
      _ = ∑ j : Fin n, ∑ k : Fin n,
            u j * v k * ⟪stdBasisVec j, fderiv ℝ N x (stdBasisVec k)⟫ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hj := inner_stdBasisVec_fderiv_coord_eq hN j k
          have hk := inner_stdBasisVec_fderiv_coord_eq hN k j
          have hjk : ⟪fderiv ℝ N x (stdBasisVec j), stdBasisVec k⟫ =
              ⟪stdBasisVec j, fderiv ℝ N x (stdBasisVec k)⟫ := by
            rw [real_inner_comm, ← hj, hpart j k, hk]
          rw [hjk]
      _ = ⟪u, fderiv ℝ N x v⟫ := by
          conv_rhs => rw [← sum_smul_stdBasisVec u, ← sum_smul_stdBasisVec v]
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, real_inner_smul_right]; ring
  · intro hsymm j k
    rw [inner_stdBasisVec_fderiv_coord_eq hN j k, inner_stdBasisVec_fderiv_coord_eq hN k j]
    calc ⟪stdBasisVec k, fderiv ℝ N x (stdBasisVec j)⟫
        = ⟪fderiv ℝ N x (stdBasisVec j), stdBasisVec k⟫ := real_inner_comm _ _
      _ = ⟪stdBasisVec j, fderiv ℝ N x (stdBasisVec k)⟫ :=
          hsymm (stdBasisVec j) (stdBasisVec k)

end Helpers

/-! ### Unitary and proper extensions, and the eikonal boundary value problem -/

section Extensions

/-- A vector field $\mathcal{N}$ on a neighborhood $W \subset \mathbb{R}^n$ of $S$ is a
unitary extension of $\nu \colon \mathbb{R}^n \to \mathbb{R}^n$ if $\mathcal{N}$ is $C^1$ on
$W$, satisfies $\|\mathcal{N}(x)\| = 1$ for all $x \in W$, and agrees with $\nu$ on $S$. -/
def IsUnitaryExtensionOn {n : ℕ} (S W : Set (EuclideanSpace ℝ (Fin n)))
    (ν N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen W ∧ S ⊆ W ∧ ContDiffOn ℝ 1 N W ∧ (∀ x ∈ W, ‖N x‖ = 1) ∧ Set.EqOn N ν S

/-- Unfolding lemma for `IsUnitaryExtensionOn`. -/
lemma isUnitaryExtensionOn_def {n : ℕ} (S W : Set (EuclideanSpace ℝ (Fin n)))
    (ν N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsUnitaryExtensionOn S W ν N =
      (IsOpen W ∧ S ⊆ W ∧ ContDiffOn ℝ 1 N W ∧ (∀ x ∈ W, ‖N x‖ = 1) ∧ Set.EqOn N ν S) :=
  rfl

/-- A vector field $\mathcal{N}$ on a neighborhood $W \subset \mathbb{R}^n$ of $S$ is a
proper extension of $\nu$ if it is a $C^1$ unitary extension satisfying the curl-free Jacobian
symmetry $\partial_j \mathcal{N}_k(x) = \partial_k \mathcal{N}_j(x)$ on $W$ for all
$j, k = 1, \dots, n$. -/
def IsProperExtensionOn {n : ℕ} (S W : Set (EuclideanSpace ℝ (Fin n)))
    (ν N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsUnitaryExtensionOn S W ν N ∧
    ∀ x ∈ W, ∀ j k : Fin n,
      fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) = fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k)

/-- Unfolding lemma for `IsProperExtensionOn`. -/
lemma isProperExtensionOn_def {n : ℕ} (S W : Set (EuclideanSpace ℝ (Fin n)))
    (ν N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsProperExtensionOn S W ν N =
      (IsUnitaryExtensionOn S W ν N ∧
        ∀ x ∈ W, ∀ j k : Fin n,
          fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) =
            fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k)) :=
  rfl

/-- A unitary extension $\mathcal{N}$ on $W$ is proper if and only if $D\mathcal{N}(x)$ is
symmetric with respect to the Euclidean inner product at every $x \in W$. -/
theorem isProperExtensionOn_iff_symmetric_fderiv {n : ℕ}
    {S W : Set (EuclideanSpace ℝ (Fin n))}
    {ν N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsProperExtensionOn S W ν N ↔
      IsUnitaryExtensionOn S W ν N ∧
        ∀ x ∈ W, ∀ u v : EuclideanSpace ℝ (Fin n),
          ⟪fderiv ℝ N x u, v⟫ = ⟪u, fderiv ℝ N x v⟫ := by
  rw [isProperExtensionOn_def]
  constructor
  · rintro ⟨hu, hpart⟩
    refine ⟨hu, fun x hx ↦ ?_⟩
    have hdiff := ((hu.2.2.1 x hx).contDiffAt (hu.1.mem_nhds hx)).differentiableAt one_ne_zero
    exact (partial_inner_symm_iff_fderiv_symm hdiff).mp (hpart x hx)
  · rintro ⟨hu, hsymm⟩
    refine ⟨hu, fun x hx ↦ ?_⟩
    have hdiff := ((hu.2.2.1 x hx).contDiffAt (hu.1.mem_nhds hx)).differentiableAt one_ne_zero
    exact (partial_inner_symm_iff_fderiv_symm hdiff).mpr (hsymm x hx)

/-- Boundary value problem for the eikonal equation on an open neighborhood $W \supseteq S$:
$\Phi \in C^2(W)$, $\|\nabla\Phi(x)\| = 1$ on $W$, $\Phi|_S = 0$, and $\nabla\Phi|_S = \nu|_S$. -/
def IsEikonalBVP {n : ℕ} (S W : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen W ∧ S ⊆ W ∧ ContDiffOn ℝ 2 Φ W ∧
    (∀ x ∈ W, ‖gradient Φ x‖ = 1) ∧ Set.EqOn Φ 0 S ∧ Set.EqOn (gradient Φ) ν S

/-- Unfolding lemma for `IsEikonalBVP`. -/
lemma isEikonalBVP_def {n : ℕ} (S W : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEikonalBVP S W ν Φ =
      (IsOpen W ∧ S ⊆ W ∧ ContDiffOn ℝ 2 Φ W ∧
        (∀ x ∈ W, ‖gradient Φ x‖ = 1) ∧ Set.EqOn Φ 0 S ∧ Set.EqOn (gradient Φ) ν S) :=
  rfl

/-- If $\Phi \in C^2(W)$ solves the eikonal boundary value problem on $W \supseteq S$, then its
gradient $\mathcal{N} = \nabla\Phi$ is a proper extension of $\nu$. -/
theorem gradient_isProperExtensionOn_of_isEikonalBVP {n : ℕ}
    {S W : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : IsEikonalBVP S W ν Φ) :
    IsProperExtensionOn S W ν (gradient Φ) := by
  obtain ⟨hW, hSW, hC2, heik, _, hgradS⟩ := hΦ
  rw [isProperExtensionOn_iff_symmetric_fderiv]
  refine ⟨⟨hW, hSW, ?_, heik, hgradS⟩, fun x hx u v ↦ ?_⟩
  · intro x hx
    have hΦx : ContDiffAt ℝ 2 Φ x := (hC2 x hx).contDiffAt (hW.mem_nhds hx)
    let L := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    have hcomp : gradient Φ = L ∘ fderiv ℝ Φ := by ext y i; rfl
    rw [hcomp]
    exact (L.contDiff.contDiffAt.comp x (hΦx.fderiv_right (by norm_num))).contDiffWithinAt
  · rw [inner_fderiv_gradient_symm ((hC2 x hx).contDiffAt (hW.mem_nhds hx)) u v,
      real_inner_comm]

end Extensions

/-! ### Non-properness of the normalized gradient for an ellipse -/

section EllipseWitness

/-- Defining polynomial $\Psi(x_1, x_2) = x_1^2 + 2x_2^2 - 1$ of an ellipse in $\mathbb{R}^2$. -/
def ellipsePsi (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + 2 * x 1 ^ 2 - 1

/-- Unfolding lemma for `ellipsePsi`. -/
lemma ellipsePsi_def (x : EuclideanSpace ℝ (Fin 2)) :
    ellipsePsi x = x 0 ^ 2 + 2 * x 1 ^ 2 - 1 := rfl

/-- Normalized implicit gradient field $\mathcal{N} = \nabla\Psi / \|\nabla\Psi\|$ for
`ellipsePsi`. -/
noncomputable def ellipseNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  implicitNormal ellipsePsi x

/-- Unfolding lemma for `ellipseNormal`. -/
lemma ellipseNormal_def (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseNormal x = implicitNormal ellipsePsi x := rfl

private lemma hasGradientAt_ellipsePsi (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ellipsePsi (WithLp.toLp 2 ![2 * x 0, 4 * x 1]) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • p₀) x := by
    refine ((p₀.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, p₀, PiLp.proj_apply]
    ring
  have hp₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 1 ^ 2)
      ((4 * x 1) • p₁) x := by
    refine (((p₁.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, p₁, PiLp.proj_apply]
    ring
  have hfd : HasFDerivAt ellipsePsi ((2 * x 0) • p₀ + (4 * x 1) • p₁) x :=
    (hp₀.add hp₁).sub_const 1
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hfd using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  change v 0 * (2 * x 0) + v 1 * (4 * x 1) = 2 * x 0 * v 0 + 4 * x 1 * v 1
  ring

private lemma gradient_ellipsePsi (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ellipsePsi x = WithLp.toLp 2 ![2 * x 0, 4 * x 1] :=
  (hasGradientAt_ellipsePsi x).gradient

private lemma norm_gradient_ellipsePsi_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient ellipsePsi x‖ ^ 2 = 4 * (x 0 ^ 2 + 4 * x 1 ^ 2) := by
  rw [gradient_ellipsePsi, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma gradient_ellipsePsi_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradient ellipsePsi x ≠ 0 := by
  intro h0
  have hsq : 4 * (x 0 ^ 2 + 4 * x 1 ^ 2) = 0 := by
    rw [← norm_gradient_ellipsePsi_sq, h0, norm_zero, zero_pow two_ne_zero]
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  apply hx
  ext i
  fin_cases i <;> assumption

private lemma ellipseNormal_coord_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ellipseNormal x 0 = x 0 / √(x 0 ^ 2 + 4 * x 1 ^ 2) := by
  have hpos : 0 < x 0 ^ 2 + 4 * x 1 ^ 2 := by
    have hsq := norm_gradient_ellipsePsi_sq x
    have hn : 0 < ‖gradient ellipsePsi x‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (gradient_ellipsePsi_ne_zero hx)) 2
    linarith
  have hnorm : ‖gradient ellipsePsi x‖ = 2 * √(x 0 ^ 2 + 4 * x 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_gradient_ellipsePsi_sq,
      show 4 * (x 0 ^ 2 + 4 * x 1 ^ 2) = 2 ^ 2 * (x 0 ^ 2 + 4 * x 1 ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [ellipseNormal_def, implicitNormal_apply, hnorm, gradient_ellipsePsi]
  change (2 * √(x 0 ^ 2 + 4 * x 1 ^ 2))⁻¹ * (2 * x 0) = _
  field_simp

private lemma ellipseNormal_coord_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ellipseNormal x 1 = 2 * x 1 / √(x 0 ^ 2 + 4 * x 1 ^ 2) := by
  have hpos : 0 < x 0 ^ 2 + 4 * x 1 ^ 2 := by
    have hsq := norm_gradient_ellipsePsi_sq x
    have hn : 0 < ‖gradient ellipsePsi x‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (gradient_ellipsePsi_ne_zero hx)) 2
    linarith
  have hnorm : ‖gradient ellipsePsi x‖ = 2 * √(x 0 ^ 2 + 4 * x 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_gradient_ellipsePsi_sq,
      show 4 * (x 0 ^ 2 + 4 * x 1 ^ 2) = 2 ^ 2 * (x 0 ^ 2 + 4 * x 1 ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [ellipseNormal_def, implicitNormal_apply, hnorm, gradient_ellipsePsi]
  change (2 * √(x 0 ^ 2 + 4 * x 1 ^ 2))⁻¹ * (4 * x 1) = _
  field_simp; ring

/-- On the annulus $\Omega = \{x \in \mathbb{R}^2 \mid 1/4 < \|x\| < 2\}$, the zero set
$\{x \in \Omega \mid x_1^2 + 2x_2^2 - 1 = 0\}$ is a compact $C^\omega$ implicit hypersurface. -/
theorem ellipse_isImplicitHypersurface :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ Ω | ellipsePsi x = 0}
    IsImplicitHypersurface 2 ⊤ S ∧ IsCompact S := by
  intro Ω S
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hΩ_pre : IsPreconnected Ω := by
    let y₀ : EuclideanSpace ℝ (Fin 2) := stdBasisVec 0
    have hy₀ : y₀ ∈ Ω := by simp [Ω, y₀]; norm_num
    refine isPreconnected_of_forall y₀ fun x hx ↦ ?_
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith [hx.1])
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let y : EuclideanSpace ℝ (Fin 2) := (‖x‖)⁻¹ • x
    have hy_sph : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    let seg : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ t • y) '' Ioo (1 / 4 : ℝ) 2
    have hseg_sub : seg ⊆ Ω := by
      rintro _ ⟨t, ht, rfl⟩
      have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy_sph
      rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hy_norm, mul_one]
      exact ht
    have hsph_conn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [isConnected_iff_connectedSpace]
      exact TauCeti.connectedSpace_euclideanSphere (by norm_num : 1 < 2)
    have hsph_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Ω := fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact ⟨by linarith, by linarith⟩
    refine ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪ seg, union_subset hsph_sub hseg_sub,
      Or.inl (by simp [y₀]), Or.inr ⟨‖x‖, hx, ?_⟩, ?_⟩
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    · refine hsph_conn.isPreconnected.union'
        ⟨y, hy_sph, 1, ⟨by norm_num, by norm_num⟩, one_smul ℝ y⟩
        (isPreconnected_Ioo.image _ (continuous_id.smul continuous_const).continuousOn)
  have hΩ_ne : Ω.Nonempty := ⟨stdBasisVec 0, by simp [Ω]; norm_num⟩
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun x hx ↦ by simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have hΨ_cd : ContDiff ℝ ⊤ ellipsePsi := by
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact ((p₀.contDiff.pow 2).add (contDiff_const.mul (p₁.contDiff.pow 2))).sub contDiff_const
  have hΨ_grad : ∀ t ∈ Ω, gradient ellipsePsi t ≠ 0 :=
    fun t ht ↦ gradient_ellipsePsi_ne_zero (norm_pos_iff.mp (by linarith [ht.1]))
  refine ⟨⟨Ω, ellipsePsi, hΩ_open, hΩ_pre, hΩ_ne, hΩ_bdd, hΨ_cd.contDiffOn, hΨ_grad, rfl⟩, ?_⟩
  let S' : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) | ellipsePsi x = 0}
  have hSS' : S = S' := by
    ext x
    simp only [S, S', Ω, mem_sep_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨_, hxψ⟩
      have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
      have h01 : x 0 ^ 2 + 2 * x 1 ^ 2 = 1 := by linarith [ellipsePsi_def x ▸ hxψ]
      have hhi : ‖x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
      exact ⟨by nlinarith [norm_nonneg x], hxψ⟩
    · rintro ⟨_, hxψ⟩
      have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
      have h01 : x 0 ^ 2 + 2 * x 1 ^ 2 = 1 := by linarith [ellipsePsi_def x ▸ hxψ]
      have hlo : 1 / 2 ≤ ‖x‖ ^ 2 := by nlinarith
      have hhi : ‖x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
      exact ⟨⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg x]⟩, hxψ⟩
  rw [hSS']
  exact (isCompact_closedBall 0 (3 / 2)).of_isClosed_subset
    (Metric.isClosed_closedBall.inter (isClosed_eq hΨ_cd.continuous continuous_const))
    (fun _ hx ↦ hx.1)

/-- At any $x \ne 0$, the mixed partial derivatives of `ellipseNormal` satisfy
$\partial_1 \mathcal{N}_2(x) = -2 x_1 x_2 / (x_1^2 + 4 x_2^2)^{3/2}$ and
$\partial_2 \mathcal{N}_1(x) = -4 x_1 x_2 / (x_1^2 + 4 x_2^2)^{3/2}$. In particular,
`ellipseNormal` is not a proper extension on any open set containing a point with $x_1 \ne 0$ and
$x_2 \ne 0$ (such as the ellipse point $(1/\sqrt{2}, 1/2)$). -/
theorem ellipseNormal_partial_derivatives {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    let d := x 0 ^ 2 + 4 * x 1 ^ 2
    fderiv ℝ (fun y ↦ ellipseNormal y 1) x (stdBasisVec 0) = -(2 * x 0 * x 1) / d ^ (3 / 2 : ℝ) ∧
      fderiv ℝ (fun y ↦ ellipseNormal y 0) x (stdBasisVec 1) =
        -(4 * x 0 * x 1) / d ^ (3 / 2 : ℝ) := by
  intro d
  have hd_pos : 0 < d := by
    have hsq := norm_gradient_ellipsePsi_sq x
    have hn : 0 < ‖gradient ellipsePsi x‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (gradient_ellipsePsi_ne_zero hx)) 2
    linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + 4 * y 1 ^ 2
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hq_fd : HasFDerivAt q ((2 * x 0) • p₀ + (8 * x 1) • p₁) x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • p₀) x := by
      refine ((p₀.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, p₀, PiLp.proj_apply]
      ring
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 4 * y 1 ^ 2) ((8 * x 1) • p₁) x := by
      refine (((p₁.hasFDerivAt (x := x)).pow 2).const_mul (4 : ℝ)).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, p₁, PiLp.proj_apply]
      ring
    exact h0.add h1
  have hpow_deriv : HasDerivAt (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * d ^ (-(3 / 2 : ℝ))) d := by
    have h1 := Real.hasDerivAt_rpow_const (Or.inl hd_ne) (p := -(1 / 2 : ℝ))
    have hneg : (-(1 / 2 : ℝ) - 1 : ℝ) = -(3 / 2 : ℝ) := by norm_num
    simpa only [hneg] using h1
  have hinv_sqrt_fd : HasFDerivAt (fun y ↦ (q y) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ) * d ^ (-(3 / 2 : ℝ))) • ((2 * x 0) • p₀ + (8 * x 1) • p₁)) x := by
    simpa only [Function.comp_def] using hpow_deriv.comp_hasFDerivAt x hq_fd
  have h_inv_eq (y : EuclideanSpace ℝ (Fin 2)) (hy : y ≠ 0) :
      (√(q y))⁻¹ = q y ^ (-(1 / 2 : ℝ)) := by
    have hqy : 0 < q y := by
      have hsq := norm_gradient_ellipsePsi_sq y
      have hn : 0 < ‖gradient ellipsePsi y‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (gradient_ellipsePsi_ne_zero hy)) 2
      linarith
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hqy.le]
  have hN1_ev : (fun y ↦ ellipseNormal y 1) =ᶠ[𝓝 x]
      ((fun y ↦ 2 * y 1) * (fun y ↦ q y ^ (-(1 / 2 : ℝ)))) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [ellipseNormal_coord_one hy, div_eq_mul_inv, h_inv_eq y hy]
    rfl
  have hN0_ev : (fun y ↦ ellipseNormal y 0) =ᶠ[𝓝 x]
      ((⇑p₀) * (fun y ↦ q y ^ (-(1 / 2 : ℝ)))) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [ellipseNormal_coord_zero hy, div_eq_mul_inv, h_inv_eq y hy]
    rfl
  have h2y1_fd : HasFDerivAt (fun y ↦ 2 * y 1) ((2 : ℝ) • p₁) x :=
    p₁.hasFDerivAt.const_mul (2 : ℝ)
  have hN1_fd := h2y1_fd.mul hinv_sqrt_fd
  have hN0_fd := p₀.hasFDerivAt.mul hinv_sqrt_fd
  have hrpow_neg : d ^ (-(3 / 2 : ℝ)) = (d ^ (3 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg hd_pos.le (3 / 2 : ℝ)
  have hqx_eq : q x = d := rfl
  constructor
  · rw [hN1_ev.fderiv_eq, hN1_fd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, p₀, p₁,
      PiLp.proj_apply, hqx_eq, stdBasisVec_apply]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero, mul_one]
    rw [hrpow_neg]
    ring
  · rw [hN0_ev.fderiv_eq, hN0_fd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, p₀, p₁,
      PiLp.proj_apply, hqx_eq, stdBasisVec_apply]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, add_zero, mul_one, zero_add]
    rw [hrpow_neg]
    ring

/-- The normalized gradient `ellipseNormal` is not a proper extension of the unit normal on
any neighborhood of the ellipse $\{x \in \Omega \mid x_1^2 + 2x_2^2 - 1 = 0\}$. -/
theorem ellipse_not_isProperExtensionOn :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | (1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ Ω | ellipsePsi x = 0}
    ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
      ¬ IsProperExtensionOn S W (implicitNormal ellipsePsi) ellipseNormal := by
  intro Ω S W hprop
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / 2]
  have hx₀_norm_sq : ‖x₀‖ ^ 2 = 3 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x₀, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hx₀_S : x₀ ∈ S := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith [norm_nonneg x₀]
    · nlinarith [norm_nonneg x₀]
    · simp only [ellipsePsi_def, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  have hx₀_ne : x₀ ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg x₀])
  have hx₀_W : x₀ ∈ W := hprop.1.2.1 hx₀_S
  obtain ⟨h1, h2⟩ := ellipseNormal_partial_derivatives hx₀_ne
  have heq := hprop.2 x₀ hx₀_W 0 1
  rw [h1, h2] at heq
  have hd_pos : 0 < (x₀ 0 ^ 2 + 4 * x₀ 1 ^ 2) ^ (3 / 2 : ℝ) := by
    apply Real.rpow_pos_of_pos
    have : x₀ 0 ^ 2 + 4 * x₀ 1 ^ 2 = 3 / 2 := by
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have heq_mul : (-(2 * x₀ 0 * x₀ 1) / (x₀ 0 ^ 2 + 4 * x₀ 1 ^ 2) ^ (3 / 2 : ℝ)) *
      (x₀ 0 ^ 2 + 4 * x₀ 1 ^ 2) ^ (3 / 2 : ℝ) =
      (-(4 * x₀ 0 * x₀ 1) / (x₀ 0 ^ 2 + 4 * x₀ 1 ^ 2) ^ (3 / 2 : ℝ)) *
      (x₀ 0 ^ 2 + 4 * x₀ 1 ^ 2) ^ (3 / 2 : ℝ) :=
    congrArg (· * (x₀ 0 ^ 2 + 4 * x₀ 1 ^ 2) ^ (3 / 2 : ℝ)) heq
  rw [div_mul_cancel₀ _ hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne'] at heq_mul
  have hx₀0 : x₀ 0 = 1 / √2 := rfl
  have hx₀1 : x₀ 1 = 1 / 2 := rfl
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hx₀0, hx₀1] at heq_mul
  have hcontra : (1 / √2 : ℝ) = 0 := by linarith
  exact one_div_ne_zero hsqrt_pos.ne' hcontra

end EllipseWitness

end Papers.arxiv_1802_05560
