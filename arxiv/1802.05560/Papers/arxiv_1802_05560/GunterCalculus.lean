module

public import PaperLib.Geometry.Euclidean.SignedDistance.Differential
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_1802_05560.Hypersurface
public import Papers.arxiv_1802_05560.ProperExtension

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Gunter's Derivatives and Symmetry Identities for Unit Normal Extensions

Formalization of Gunter's tangential derivative operator $\mathcal{D}_k = \partial_k -
\nu_k \partial_{\boldsymbol{\nu}}$ (eq. (8)), its symmetry on implicit hypersurfaces (Lemma 3),
tangential invariance along level sets, equivalence between directional vanishing
$\partial_{\mathcal{N}}\mathcal{N}|_S = 0$ and Jacobian symmetry on $S$ (Lemma 4, Corollary 1),
and global identities on neighborhoods for proper extensions (Lemma 5) from Section 2 of
`arXiv:1802.05560v1`.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.gunterDeriv`, `Papers.arxiv_1802_05560.gunterDeriv_def`,
  `Papers.arxiv_1802_05560.gunterDeriv_eq_tangentialGrad_coord`,
  `Papers.arxiv_1802_05560.gunterDeriv_eq_fderiv_tangentVec`,
  `Papers.arxiv_1802_05560.gunterDeriv_implicitNormal_symm`,
  `Papers.arxiv_1802_05560.gunterDeriv_eq_of_eqOn_implicitLevel`: Gunter's tangential
  derivatives, symmetry on an implicit hypersurface, and dependence only on values along the
  hypersurface.
- `Papers.arxiv_1802_05560.fderiv_self_eq_zero_iff_symmetric_on`,
  `Papers.arxiv_1802_05560.gunterDeriv_eq_fderiv_symm_on`,
  `Papers.arxiv_1802_05560.fderiv_self_eq_zero_of_isProperExtensionOn`,
  `Papers.arxiv_1802_05560.gunterDeriv_isProperExtensionOn`,
  `Papers.arxiv_1802_05560.gunterDeriv_implicitNormal_symm_of_proper`: directional-derivative
  symmetry equivalence on $S$ and along a neighborhood $W$, and symmetry of Gunter derivatives for
  proper extensions.

## Source correspondence

- Lemma 3, eqs. (8), (9): `Papers.arxiv_1802_05560.gunterDeriv`,
  `Papers.arxiv_1802_05560.gunterDeriv_eq_tangentialGrad_coord`,
  `Papers.arxiv_1802_05560.gunterDeriv_implicitNormal_symm`,
  `Papers.arxiv_1802_05560.gunterDeriv_eq_of_eqOn_implicitLevel`.
- Lemma 4, eq. (10): `Papers.arxiv_1802_05560.fderiv_self_eq_zero_iff_symmetric_on`.
- Corollary 1, eq. (11): `Papers.arxiv_1802_05560.gunterDeriv_eq_fderiv_symm_on`.
- Lemma 5, eqs. (12)–(15):
  `Papers.arxiv_1802_05560.fderiv_self_eq_zero_of_isProperExtensionOn`,
  `Papers.arxiv_1802_05560.gunterDeriv_isProperExtensionOn`,
  `Papers.arxiv_1802_05560.gunterDeriv_implicitNormal_symm_of_proper`.
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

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

private lemma directional_deriv_norm_sq_eq_zero {n : ℕ}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hunit : ∀ x ∈ W, ‖N x‖ = 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W)
    (hN : DifferentiableAt ℝ N x) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪N x, fderiv ℝ N x v⟫ = 0 := by
  have hev : (fun y ↦ ‖N y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    rw [hunit y hy, one_pow]
  have hfd : fderiv ℝ (fun y ↦ ‖N y‖ ^ 2) x = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  have h0 : (2 • (innerSL ℝ (N x)).comp (fderiv ℝ N x)) v = 0 := by
    rw [← hN.hasFDerivAt.norm_sq.fderiv, hfd]; rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat] at h0
  linarith

end Helpers

/-! ### Gunter's derivatives and symmetry identities -/

section GunterCalculus

/-- Gunter's tangential derivative operator $\mathcal{D}_j \varphi(x) =
\partial_j \varphi(x) - \nu_j(x)\,\langle \nu(x), \nabla\varphi(x) \rangle$ along direction
$e_j$ with respect to a vector field $\nu$. -/
noncomputable def gunterDeriv {n : ℕ} (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ φ x (stdBasisVec j) - ν x j * fderiv ℝ φ x (ν x)

/-- Unfolding lemma for `gunterDeriv`. -/
lemma gunterDeriv_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gunterDeriv ν j φ x =
      fderiv ℝ φ x (stdBasisVec j) - ν x j * fderiv ℝ φ x (ν x) :=
  rfl

/-- For the gradient normal $\nu = \nabla\psi$, `gunterDeriv (gradient ψ) j φ x` agrees with
the $j$-th coordinate of `tangentialGrad ψ φ x`. -/
theorem gunterDeriv_eq_tangentialGrad_coord {n : ℕ}
    (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gunterDeriv (gradient ψ) j φ x = tangentialGrad ψ φ x j := by
  rw [gunterDeriv_def, tangentialGrad_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hf1 : fderiv ℝ φ x (stdBasisVec j) = gradient φ x j := by
    rw [← toDual_gradient (f := φ) (x := x), InnerProductSpace.toDual_apply_apply,
      inner_stdBasisVec_right]
  have hf2 : fderiv ℝ φ x (gradient ψ x) = ⟪gradient ψ x, gradient φ x⟫ := by
    rw [← toDual_gradient (f := φ) (x := x), InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hf1, hf2, mul_comm]

/-- Gunter's derivative $\mathcal{D}_j \varphi(x)$ is the directional derivative of $\varphi$
along the tangentially projected basis vector $e_j - \nu_j(x) \nu(x)$. -/
theorem gunterDeriv_eq_fderiv_tangentVec {n : ℕ}
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gunterDeriv ν j φ x = fderiv ℝ φ x (stdBasisVec j - ν x j • ν x) := by
  rw [gunterDeriv_def, map_sub, map_smul, smul_eq_mul]

/-- **Lemma 3 (eq. (9))**: for a $C^2$ implicit function $\Psi$ on an open set $\Omega$
with nonvanishing gradient, Gunter's derivatives of $\nu = \nabla\Psi / \|\nabla\Psi\|$ satisfy
$\mathcal{D}_k \nu_j(x) = \mathcal{D}_j \nu_k(x)$ for all $x \in \Omega$ and all $j, k$. -/
theorem gunterDeriv_implicitNormal_symm {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (j k : Fin n) :
    gunterDeriv (implicitNormal Ψ) k (fun y ↦ implicitNormal Ψ y j) x =
      gunterDeriv (implicitNormal Ψ) j (fun y ↦ implicitNormal Ψ y k) x := by
  have hΨx : ContDiffAt ℝ 2 Ψ x := (hΨ x hx).contDiffAt (hΩ.mem_nhds hx)
  have hnorm_pos : 0 < ‖gradient Ψ x‖ := norm_pos_iff.mpr (hgrad x hx)
  have hν_cd : ContDiffOn ℝ 1 (implicitNormal Ψ) Ω :=
    contDiffOn_one_implicitNormal hΩ hΨ le_rfl hgrad
  have hν_diff : DifferentiableAt ℝ (implicitNormal Ψ) x :=
    ((hν_cd x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hg_cd : ContDiffAt ℝ 1 (gradient Ψ) x := by
    let L := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    have hcomp : gradient Ψ = L ∘ fderiv ℝ Ψ := by ext y i; rfl
    rw [hcomp]
    exact L.contDiff.contDiffAt.comp x (hΨx.fderiv_right (by norm_num))
  have hg_diff : DifferentiableAt ℝ (gradient Ψ) x := hg_cd.differentiableAt one_ne_zero
  have hnorm_fd : HasFDerivAt (fun y ↦ ‖gradient Ψ y‖)
      ((innerSL ℝ (implicitNormal Ψ x)).comp (fderiv ℝ (gradient Ψ) x)) x := by
    have hns : HasFDerivAt (fun y ↦ √(‖gradient Ψ y‖ ^ 2))
        ((1 / (2 * √(‖gradient Ψ x‖ ^ 2))) •
          (2 • (innerSL ℝ (gradient Ψ x)).comp (fderiv ℝ (gradient Ψ) x))) x :=
      (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')).comp_hasFDerivAt x
        hg_diff.hasFDerivAt.norm_sq
    rw [show (fun y ↦ √(‖gradient Ψ y‖ ^ 2)) = fun y ↦ ‖gradient Ψ y‖ from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg _)] at hns
    refine hns.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq hnorm_pos.le, implicitNormal_def,
      real_inner_smul_left]
    field_simp [hnorm_pos.ne']
  have hinv_fd : HasFDerivAt (fun y ↦ (‖gradient Ψ y‖)⁻¹)
      ((-(‖gradient Ψ x‖ ^ 2)⁻¹) •
        (innerSL ℝ (implicitNormal Ψ x)).comp (fderiv ℝ (gradient Ψ) x)) x := by
    have h1 := (hasDerivAt_inv hnorm_pos.ne').comp_hasFDerivAt x hnorm_fd
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  have hν_fd : fderiv ℝ (implicitNormal Ψ) x =
      (‖gradient Ψ x‖)⁻¹ • fderiv ℝ (gradient Ψ) x +
      (fderiv ℝ (fun y ↦ (‖gradient Ψ y‖)⁻¹) x).smulRight (gradient Ψ x) := by
    have hsm : HasFDerivAt (fun y ↦ (‖gradient Ψ y‖)⁻¹ • gradient Ψ y)
        ((‖gradient Ψ x‖)⁻¹ • fderiv ℝ (gradient Ψ) x +
          (fderiv ℝ (fun y ↦ (‖gradient Ψ y‖)⁻¹) x).smulRight (gradient Ψ x)) x :=
      (hinv_fd.smul hg_diff.hasFDerivAt).congr_fderiv (by rw [hinv_fd.fderiv])
    exact hsm.fderiv
  have hinner_formula (u v : EuclideanSpace ℝ (Fin n)) :
      ⟪u, fderiv ℝ (implicitNormal Ψ) x v⟫ =
        (‖gradient Ψ x‖)⁻¹ * ⟪u, fderiv ℝ (gradient Ψ) x v⟫ -
          (‖gradient Ψ x‖)⁻¹ * ⟪u, implicitNormal Ψ x⟫ *
            ⟪implicitNormal Ψ x, fderiv ℝ (gradient Ψ) x v⟫ := by
    rw [hν_fd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hinv_fd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    have hgrad_eq : gradient Ψ x = ‖gradient Ψ x‖ • implicitNormal Ψ x := by
      rw [implicitNormal_def, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    conv_lhs => rhs; rhs; rw [hgrad_eq]
    rw [real_inner_smul_right]
    have hn_ne : ‖gradient Ψ x‖ ≠ 0 := hnorm_pos.ne'
    field_simp [hn_ne]; ring
  have hproj_symm (m r : Fin n) :
      let w := stdBasisVec m - implicitNormal Ψ x m • implicitNormal Ψ x
      let z := stdBasisVec r - implicitNormal Ψ x r • implicitNormal Ψ x
      ⟪w, fderiv ℝ (implicitNormal Ψ) x z⟫ = ⟪fderiv ℝ (implicitNormal Ψ) x z, stdBasisVec m⟫ := by
    intro w z
    have hunit_ev : ∀ y ∈ Ω, ‖implicitNormal Ψ y‖ = 1 :=
      fun y hy ↦ norm_implicitNormal_eq_one (hgrad y hy)
    have horth := directional_deriv_norm_sq_eq_zero hΩ hunit_ev hx hν_diff z
    dsimp [w]
    rw [inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero, real_inner_comm]
  have hgunter_proj (m r : Fin n) :
      gunterDeriv (implicitNormal Ψ) r (fun y ↦ implicitNormal Ψ y m) x =
        ⟪stdBasisVec m - implicitNormal Ψ x m • implicitNormal Ψ x,
          fderiv ℝ (implicitNormal Ψ) x
            (stdBasisVec r - implicitNormal Ψ x r • implicitNormal Ψ x)⟫ := by
    rw [hproj_symm m r, real_inner_comm, inner_stdBasisVec_left,
      ← fderiv_coord_eq_proj_comp hν_diff m _, ← gunterDeriv_eq_fderiv_tangentVec]
  have hsymm_pair (m r : Fin n) :
      let w := stdBasisVec m - implicitNormal Ψ x m • implicitNormal Ψ x
      let z := stdBasisVec r - implicitNormal Ψ x r • implicitNormal Ψ x
      ⟪w, fderiv ℝ (implicitNormal Ψ) x z⟫ =
        (‖gradient Ψ x‖)⁻¹ * ⟪w, fderiv ℝ (gradient Ψ) x z⟫ := by
    intro w z
    rw [hinner_formula w z]
    have hw_orth : ⟪w, implicitNormal Ψ x⟫ = 0 := by
      have h1 : ⟪implicitNormal Ψ x, implicitNormal Ψ x⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_implicitNormal_eq_one (hgrad x hx), one_pow]
      dsimp [w]
      rw [inner_sub_left, real_inner_smul_left, inner_stdBasisVec_left, h1, mul_one,
        implicitNormal_apply, sub_self]
    rw [hw_orth, mul_zero, zero_mul, sub_zero]
  rw [hgunter_proj j k, hgunter_proj k j, hsymm_pair j k, hsymm_pair k j]
  congr 1
  calc ⟪stdBasisVec j - implicitNormal Ψ x j • implicitNormal Ψ x,
        fderiv ℝ (gradient Ψ) x (stdBasisVec k - implicitNormal Ψ x k • implicitNormal Ψ x)⟫
      = ⟪fderiv ℝ (gradient Ψ) x (stdBasisVec k - implicitNormal Ψ x k • implicitNormal Ψ x),
          stdBasisVec j - implicitNormal Ψ x j • implicitNormal Ψ x⟫ := real_inner_comm _ _
    _ = ⟪fderiv ℝ (gradient Ψ) x (stdBasisVec j - implicitNormal Ψ x j • implicitNormal Ψ x),
          stdBasisVec k - implicitNormal Ψ x k • implicitNormal Ψ x⟫ :=
        inner_fderiv_gradient_symm hΨx _ _
    _ = ⟪stdBasisVec k - implicitNormal Ψ x k • implicitNormal Ψ x,
          fderiv ℝ (gradient Ψ) x (stdBasisVec j - implicitNormal Ψ x j • implicitNormal Ψ x)⟫ :=
        real_inner_comm _ _

/-- If two $C^1$ functions $\varphi_1, \varphi_2$ agree on a $C^1$ implicit hypersurface
$S = \{t \in \Omega \mid \Psi(t) = 0\}$, then their Gunter derivatives with respect to
`implicitNormal Ψ` agree at every $x \in S$. -/
theorem gunterDeriv_eq_of_eqOn_implicitLevel {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {t ∈ Ω | Ψ t = 0})
    (hφ₁ : DifferentiableAt ℝ φ₁ x) (hφ₂ : DifferentiableAt ℝ φ₂ x)
    (heq : Set.EqOn φ₁ φ₂ {t ∈ Ω | Ψ t = 0}) (j : Fin n) :
    gunterDeriv (implicitNormal Ψ) j φ₁ x = gunterDeriv (implicitNormal Ψ) j φ₂ x := by
  let v := stdBasisVec j - implicitNormal Ψ x j • implicitNormal Ψ x
  have hv_orth : ⟪implicitNormal Ψ x, v⟫ = 0 := by
    have h1 : ⟪implicitNormal Ψ x, implicitNormal Ψ x⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_implicitNormal_eq_one (hgrad x hx.1), one_pow]
    dsimp [v]
    rw [inner_sub_right, real_inner_smul_right, inner_stdBasisVec_right, h1, mul_one,
      implicitNormal_apply, sub_self]
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  have hf : ∀ y : U, Ψ y = 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 (fun y : U ↦ Ψ y) y :=
    fun y _ ↦ ((hΨ y.1 y.2).contDiffAt (hΩ.mem_nhds y.2)).contMDiffAt.comp y
      contMDiff_subtype_val.contMDiffAt
  have hreg := isRegularValue_of_gradient_ne_zero (Ω := U) hgrad
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self, ← Nat.sub_add_cancel hn]
  let := TauCeti.regularLevelChartedSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (f := fun y : U ↦ Ψ y) (c := 0) hf hreg hdim
  let xL : {y : U // Ψ y = 0} := ⟨⟨x, hx.1⟩, hx.2⟩
  have hv_range : v ∈ (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun y : {y : U // Ψ y = 0} ↦ (y.1 : EuclideanSpace ℝ (Fin n))) xL).range := by
    rw [implicitNormal_orthogonal_range_mfderiv hn hΨ hgrad xL]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hv_orth
  obtain ⟨u, hu⟩ := hv_range
  let ι : {y : U // Ψ y = 0} → EuclideanSpace ℝ (Fin n) := fun y ↦ (y.1 : EuclideanSpace ℝ (Fin n))
  have hι_diff : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι xL := by
    have hL : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (Subtype.val : {y : U // Ψ y = 0} → U) xL :=
      ((TauCeti.isSmoothEmbedding_coe_regularLevel le_rfl hf hreg hdim).contMDiff.mdifferentiable
        one_ne_zero) xL
    exact (contMDiff_subtype_val.mdifferentiable one_ne_zero xL.1).comp xL hL
  have hφ₁_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) φ₁ (ι xL) :=
    hφ₁.mdifferentiableAt
  have hφ₂_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) φ₂ (ι xL) :=
    hφ₂.mdifferentiableAt
  have hcomp_eq : (φ₁ ∘ ι) = (φ₂ ∘ ι) := by
    ext y
    exact heq ⟨y.1.2, y.2⟩
  have hchain1 := congrArg (fun f ↦ f u) (mfderiv_comp xL hφ₁_md hι_diff)
  have hchain2 := congrArg (fun f ↦ f u) (mfderiv_comp xL hφ₂_md hι_diff)
  have hchain_eq : mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ) (φ₁ ∘ ι) xL u =
      mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ) (φ₂ ∘ ι) xL u :=
    congrArg (fun g ↦ mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ) g xL u) hcomp_eq
  have hval : fderiv ℝ φ₁ x (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ι xL u) =
      fderiv ℝ φ₂ x (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ι xL u) := by
    have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) φ₁ (ι xL)
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι xL u) =
        fderiv ℝ φ₁ x (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          ι xL u) := by
      rw [mfderiv_eq_fderiv]; rfl
    have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) φ₂ (ι xL)
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι xL u) =
        fderiv ℝ φ₂ x (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          ι xL u) := by
      rw [mfderiv_eq_fderiv]; rfl
    rw [← h1, ← h2]
    exact hchain1.symm.trans (hchain_eq.trans hchain2)
  have hu' : (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι xL u :
      EuclideanSpace ℝ (Fin n)) = v := hu
  rw [hu'] at hval
  rw [gunterDeriv_eq_fderiv_tangentVec, gunterDeriv_eq_fderiv_tangentVec]
  exact hval

/-- **Lemma 4 (eq. (10))**: for a $C^1$ unitary extension $\mathcal{N}$
of the implicit unit normal $\nu$ of a $C^2$ implicit hypersurface $S$ ($n \ge 1$) to an open
neighborhood $W \supseteq S$, the directional vanishing $\partial_{\mathcal{N}}\mathcal{N}|_S = 0$
is equivalent to Jacobian symmetry $\partial_k \mathcal{N}_j|_S = \partial_j \mathcal{N}_k|_S$
for all $j, k$. -/
theorem fderiv_self_eq_zero_iff_symmetric_on {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hunit : IsUnitaryExtensionOn {t ∈ Ω | Ψ t = 0} W (implicitNormal Ψ) N) :
    (∀ x ∈ {t ∈ Ω | Ψ t = 0}, fderiv ℝ N x (N x) = 0) ↔
      (∀ x ∈ {t ∈ Ω | Ψ t = 0}, ∀ j k : Fin n,
        fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k) =
          fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j)) := by
  obtain ⟨hW, hSW, hNC1, hNunit, hNeq⟩ := hunit
  constructor
  · intro hself x hxS j k
    have hxW : x ∈ W := hSW hxS
    have hN_diff : DifferentiableAt ℝ N x :=
      ((hNC1 x hxW).contDiffAt (hW.mem_nhds hxW)).differentiableAt one_ne_zero
    have hN_coord (m : Fin n) : DifferentiableAt ℝ (fun y ↦ N y m) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) m).differentiableAt.comp x hN_diff
    have hν_cd : ContDiffOn ℝ 1 (implicitNormal Ψ) Ω :=
      contDiffOn_one_implicitNormal hΩ hΨ le_rfl hgrad
    have hν_diff : DifferentiableAt ℝ (implicitNormal Ψ) x :=
      ((hν_cd x hxS.1).contDiffAt (hΩ.mem_nhds hxS.1)).differentiableAt one_ne_zero
    have hν_coord (m : Fin n) : DifferentiableAt ℝ (fun y ↦ implicitNormal Ψ y m) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) m).differentiableAt.comp x hν_diff
    have hself_coord (m : Fin n) : fderiv ℝ (fun y ↦ N y m) x (N x) = 0 := by
      rw [fderiv_coord_eq_proj_comp hN_diff m (N x), hself x hxS]
      rfl
    have hG_N (m r : Fin n) :
        fderiv ℝ (fun y ↦ N y m) x (stdBasisVec r) =
          gunterDeriv (implicitNormal Ψ) r (fun y ↦ N y m) x := by
      rw [gunterDeriv_def, ← hNeq hxS, hself_coord m, mul_zero, sub_zero]
    have hG_eq (m r : Fin n) :
        gunterDeriv (implicitNormal Ψ) r (fun y ↦ N y m) x =
          gunterDeriv (implicitNormal Ψ) r (fun y ↦ implicitNormal Ψ y m) x :=
      gunterDeriv_eq_of_eqOn_implicitLevel hn hΩ (hΨ.of_le (by norm_num)) hgrad hxS
        (hN_coord m) (hν_coord m) (fun y hy ↦ congrArg (fun v ↦ v m) (hNeq hy)) r
    rw [hG_N j k, hG_eq j k, gunterDeriv_implicitNormal_symm hΩ hΨ hgrad hxS.1 j k,
      ← hG_eq k j, ← hG_N k j]
  · intro hsymm x hxS
    have hxW : x ∈ W := hSW hxS
    have hN_diff : DifferentiableAt ℝ N x :=
      ((hNC1 x hxW).contDiffAt (hW.mem_nhds hxW)).differentiableAt one_ne_zero
    apply ext_inner_right ℝ
    intro w
    have hsymm_w := ((partial_inner_symm_iff_fderiv_symm hN_diff).mp
      fun a b ↦ (hsymm x hxS b a)) (N x) w
    rw [hsymm_w, directional_deriv_norm_sq_eq_zero hW hNunit hxW hN_diff w, inner_zero_left]

/-- **Corollary 1 (eq. (11))**: if a $C^1$ unitary extension $\mathcal{N}$
of the implicit unit normal satisfies either condition of `fderiv_self_eq_zero_iff_symmetric_on`,
then $\mathcal{D}_k \mathcal{N}_j(x) = \partial_k \mathcal{N}_j(x) = \partial_j \mathcal{N}_k(x)
= \mathcal{D}_j \mathcal{N}_k(x)$ for all $x \in S$. -/
theorem gunterDeriv_eq_fderiv_symm_on {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hunit : IsUnitaryExtensionOn {t ∈ Ω | Ψ t = 0} W (implicitNormal Ψ) N)
    (hcond : (∀ x ∈ {t ∈ Ω | Ψ t = 0}, fderiv ℝ N x (N x) = 0) ∨
      (∀ x ∈ {t ∈ Ω | Ψ t = 0}, ∀ j k : Fin n,
        fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k) =
          fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {t ∈ Ω | Ψ t = 0}) (j k : Fin n) :
    gunterDeriv (implicitNormal Ψ) k (fun y ↦ N y j) x =
      fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k) ∧
    fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k) =
      fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) ∧
    fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) =
      gunterDeriv (implicitNormal Ψ) j (fun y ↦ N y k) x := by
  have hequiv := fderiv_self_eq_zero_iff_symmetric_on hn hΩ hΨ hgrad hunit
  have hself : ∀ y ∈ {t ∈ Ω | Ψ t = 0}, fderiv ℝ N y (N y) = 0 :=
    hcond.elim id hequiv.mpr
  have hsymm : ∀ y ∈ {t ∈ Ω | Ψ t = 0}, ∀ a b : Fin n,
      fderiv ℝ (fun z ↦ N z a) y (stdBasisVec b) =
        fderiv ℝ (fun z ↦ N z b) y (stdBasisVec a) :=
    hcond.elim hequiv.mp id
  have hxW : x ∈ W := hunit.2.1 hx
  have hN_diff : DifferentiableAt ℝ N x :=
    ((hunit.2.2.1 x hxW).contDiffAt (hunit.1.mem_nhds hxW)).differentiableAt one_ne_zero
  have hself_coord (m : Fin n) : fderiv ℝ (fun y ↦ N y m) x (N x) = 0 := by
    rw [fderiv_coord_eq_proj_comp hN_diff m (N x), hself x hx]
    rfl
  have hG1 : gunterDeriv (implicitNormal Ψ) k (fun y ↦ N y j) x =
      fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k) := by
    rw [gunterDeriv_def, ← hunit.2.2.2.2 hx, hself_coord j, mul_zero, sub_zero]
  have hG2 : gunterDeriv (implicitNormal Ψ) j (fun y ↦ N y k) x =
      fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) := by
    rw [gunterDeriv_def, ← hunit.2.2.2.2 hx, hself_coord k, mul_zero, sub_zero]
  exact ⟨hG1, hsymm x hx j k, hG2.symm⟩

/-- **Lemma 5 (eq. (12))**: any proper extension $\mathcal{N}$ on $W$
satisfies $\partial_{\mathcal{N}} \mathcal{N}(x) = 0$ for all $x \in W$. -/
theorem fderiv_self_eq_zero_of_isProperExtensionOn {n : ℕ}
    {S W : Set (EuclideanSpace ℝ (Fin n))}
    {ν N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hprop : IsProperExtensionOn S W ν N) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W) :
    fderiv ℝ N x (N x) = 0 := by
  have hsymm := (isProperExtensionOn_iff_symmetric_fderiv.mp hprop).2 x hx
  have hW := hprop.1.1
  have hN_diff : DifferentiableAt ℝ N x :=
    ((hprop.1.2.2.1 x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero
  apply ext_inner_right ℝ
  intro w
  rw [hsymm (N x) w, directional_deriv_norm_sq_eq_zero hW hprop.1.2.2.2.1 hx hN_diff w,
    inner_zero_left]

/-- **Lemma 5 (eqs. (13), (14))**: for the extended Gunter
derivatives $\mathcal{D}_k = \partial_k - \mathcal{N}_k \partial_{\mathcal{N}}$ of a proper
extension $\mathcal{N}$ on $W$, we have $\mathcal{D}_k \mathcal{N}_j(x) = \partial_k
\mathcal{N}_j(x) = \partial_j \mathcal{N}_k(x) = \mathcal{D}_j \mathcal{N}_k(x)$ for all
$x \in W$. -/
theorem gunterDeriv_isProperExtensionOn {n : ℕ}
    {S W : Set (EuclideanSpace ℝ (Fin n))}
    {ν N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hprop : IsProperExtensionOn S W ν N) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W)
    (j k : Fin n) :
    gunterDeriv N k (fun y ↦ N y j) x = fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k) ∧
    fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k) =
      fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) ∧
    fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) = gunterDeriv N j (fun y ↦ N y k) x := by
  have hW := hprop.1.1
  have hN_diff : DifferentiableAt ℝ N x :=
    ((hprop.1.2.2.1 x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero
  have hself : fderiv ℝ N x (N x) = 0 := fderiv_self_eq_zero_of_isProperExtensionOn hprop hx
  have hself_coord (m : Fin n) : fderiv ℝ (fun y ↦ N y m) x (N x) = 0 := by
    rw [fderiv_coord_eq_proj_comp hN_diff m (N x), hself]
    rfl
  have hG1 : gunterDeriv N k (fun y ↦ N y j) x =
      fderiv ℝ (fun y ↦ N y j) x (stdBasisVec k) := by
    rw [gunterDeriv_def, hself_coord j, mul_zero, sub_zero]
  have hG2 : gunterDeriv N j (fun y ↦ N y k) x =
      fderiv ℝ (fun y ↦ N y k) x (stdBasisVec j) := by
    rw [gunterDeriv_def, hself_coord k, mul_zero, sub_zero]
  exact ⟨hG1, hprop.2 x hx k j, hG2.symm⟩

/-- **Alternative proof of eq. (15) (Lemma 5, Section 2)**: if $\nu$ admits a proper extension
$\mathcal{N}$ to an open neighborhood $W \supseteq S$ of a $C^1$ implicit hypersurface $S$, then
$\mathcal{D}_k \nu_j(x) = \mathcal{D}_j \nu_k(x)$ for all $x \in S$. -/
theorem gunterDeriv_implicitNormal_symm_of_proper {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hprop : IsProperExtensionOn {t ∈ Ω | Ψ t = 0} W (implicitNormal Ψ) N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {t ∈ Ω | Ψ t = 0})
    (hν_diff : DifferentiableAt ℝ (implicitNormal Ψ) x) (j k : Fin n) :
    gunterDeriv (implicitNormal Ψ) k (fun y ↦ implicitNormal Ψ y j) x =
      gunterDeriv (implicitNormal Ψ) j (fun y ↦ implicitNormal Ψ y k) x := by
  have hxW : x ∈ W := hprop.1.2.1 hx
  have hN_diff : DifferentiableAt ℝ N x :=
    ((hprop.1.2.2.1 x hxW).contDiffAt (hprop.1.1.mem_nhds hxW)).differentiableAt one_ne_zero
  have hN_coord (m : Fin n) : DifferentiableAt ℝ (fun y ↦ N y m) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) m).differentiableAt.comp x hN_diff
  have hν_coord (m : Fin n) : DifferentiableAt ℝ (fun y ↦ implicitNormal Ψ y m) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) m).differentiableAt.comp x hν_diff
  have heq_f (m : Fin n) : Set.EqOn (fun y ↦ implicitNormal Ψ y m) (fun y ↦ N y m)
      {t ∈ Ω | Ψ t = 0} :=
    fun y hy ↦ congrArg (fun v ↦ v m) (hprop.1.2.2.2.2 hy).symm
  have hG1 : gunterDeriv (implicitNormal Ψ) k (fun y ↦ implicitNormal Ψ y j) x =
      gunterDeriv N k (fun y ↦ N y j) x := by
    rw [gunterDeriv_eq_of_eqOn_implicitLevel hn hΩ hΨ hgrad hx (hν_coord j) (hN_coord j)
      (heq_f j) k, gunterDeriv_def, gunterDeriv_def, hprop.1.2.2.2.2 hx]
  have hG2 : gunterDeriv (implicitNormal Ψ) j (fun y ↦ implicitNormal Ψ y k) x =
      gunterDeriv N j (fun y ↦ N y k) x := by
    rw [gunterDeriv_eq_of_eqOn_implicitLevel hn hΩ hΨ hgrad hx (hν_coord k) (hN_coord k)
      (heq_f k) j, gunterDeriv_def, gunterDeriv_def, hprop.1.2.2.2.2 hx]
  obtain ⟨h1, h2, h3⟩ := gunterDeriv_isProperExtensionOn hprop hxW j k
  rw [hG1, hG2, h1, h2, h3]

end GunterCalculus

end Papers.arxiv_1802_05560
