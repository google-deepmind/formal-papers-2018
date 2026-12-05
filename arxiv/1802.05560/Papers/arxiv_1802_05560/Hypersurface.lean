module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Level

import PaperLib.Geometry.Euclidean.SignedDistance.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Hypersurfaces, Unit Normal Vector Fields, and Implicit-to-Parametric Charts

Formalization of parametric and implicit $C^k$-hypersurfaces in Euclidean space $\mathbb{R}^n$,
the implicit unit normal vector field and its orthogonality and regularity properties, the
submanifold bridge via regular level sets, and the local and compact-global implicit-to-parametric
chart constructions.

Adapted from the public-domain (CC0 1.0) preprint: R. Duduchava, E. Shargorodsky, and
G. Tephnadze, *Extension of the unit normal vector field from a hypersurface*, arXiv:1802.05560v1
(2018), https://arxiv.org/abs/1802.05560.

## Main declarations

- `Papers.arxiv_1802_05560.IsParametricHypersurface`,
  `Papers.arxiv_1802_05560.isParametricHypersurface_def`,
  `Papers.arxiv_1802_05560.finrank_range_fderiv_eq_of_isParametricHypersurface`: parametric
  $C^k$-hypersurfaces via bounded open charts with injective differentials and topological
  embeddings.
- `Papers.arxiv_1802_05560.IsImplicitHypersurface`,
  `Papers.arxiv_1802_05560.isImplicitHypersurface_def`: implicit $C^k$-hypersurfaces as regular
  zero sets on bounded connected open domains.
- `Papers.arxiv_1802_05560.implicitNormal`, `Papers.arxiv_1802_05560.implicitNormal_def`,
  `Papers.arxiv_1802_05560.implicitNormal_apply`,
  `Papers.arxiv_1802_05560.norm_implicitNormal_eq_one`,
  `Papers.arxiv_1802_05560.contDiffOn_implicitNormal`,
  `Papers.arxiv_1802_05560.contDiffOn_one_implicitNormal`: normalized gradient field of an
  implicit defining function.
- `Papers.arxiv_1802_05560.implicitNormal_orthogonal_ker`,
  `Papers.arxiv_1802_05560.implicitNormal_orthogonal_tangent_curve`,
  `Papers.arxiv_1802_05560.implicitNormal_orthogonal_chart`: orthogonality of the implicit unit
  normal to the differential kernel, tangent vectors of curves, and chart differentials.
- `Papers.arxiv_1802_05560.isRegularValue_of_gradient_ne_zero`,
  `Papers.arxiv_1802_05560.implicitLevelHomeomorph`,
  `Papers.arxiv_1802_05560.implicitNormal_orthogonal_range_mfderiv`: regular-level submanifold
  bridge identifying the tangent space with the orthogonal complement of the implicit normal.
- `Papers.arxiv_1802_05560.exists_local_chart_on_implicit_level`,
  `Papers.arxiv_1802_05560.isParametricHypersurface_of_isCompact_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.exists_parametric_chart_locally_of_isImplicitHypersurface`: local and
  compact-global chart constructions from implicit $C^k$-hypersurfaces.

## Source correspondence

- Definition 2, eqs. (3), (4):
  `Papers.arxiv_1802_05560.IsParametricHypersurface`,
  `Papers.arxiv_1802_05560.finrank_range_fderiv_eq_of_isParametricHypersurface`.
- Definition 3, eq. (5): `Papers.arxiv_1802_05560.IsImplicitHypersurface`.
- Lemma 2, eq. (6): `Papers.arxiv_1802_05560.implicitNormal`,
  `Papers.arxiv_1802_05560.contDiffOn_implicitNormal`,
  `Papers.arxiv_1802_05560.implicitNormal_orthogonal_ker`,
  `Papers.arxiv_1802_05560.implicitNormal_orthogonal_tangent_curve`,
  `Papers.arxiv_1802_05560.implicitNormal_orthogonal_chart`,
  `Papers.arxiv_1802_05560.implicitNormal_orthogonal_range_mfderiv`.
- Lemma 1 (repaired implicit-to-parametric directions):
  `Papers.arxiv_1802_05560.isParametricHypersurface_of_isCompact_isImplicitHypersurface`,
  `Papers.arxiv_1802_05560.exists_parametric_chart_locally_of_isImplicitHypersurface`.

## Formalization notes

- Lemma 1 in `arXiv:1802.05560v1` asserts global equivalence between parametric and implicit
  hypersurfaces. Globally, a parametric hypersurface need not admit a single global defining
  function when unbounded or non-orientable (`GlobalCounterexamples.lean`). Both directions hold
  locally around any point of the hypersurface (`ParametricImplicit.lean`), and every compact
  implicit hypersurface is globally parametric (see `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_1802_05560

open EuclideanGeometry Filter Function Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Parametric and implicit hypersurfaces -/

/-- A subset $S \subset \mathbb{R}^n$ is a parametric $C^k$-hypersurface if it is covered by
finitely many open subsets $S_j = \Theta_j(\omega_j)$ given by $C^k$ embeddings $\Theta_j$ on
bounded open domains $\omega_j \subset \mathbb{R}^{n-1}$ with injective differentials. -/
def IsParametricHypersurface (n : ℕ) (k : WithTop ℕ∞)
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (M : ℕ) (dom : Fin M → Set (EuclideanSpace ℝ (Fin (n - 1))))
    (Θ : Fin M → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)),
    (∀ j, IsOpen (dom j) ∧ Bornology.IsBounded (dom j)) ∧
    (∀ j, ContDiffOn ℝ k (Θ j) (dom j)) ∧
    (∀ j, ∀ p ∈ dom j, Function.Injective (fderiv ℝ (Θ j) p)) ∧
    (S = ⋃ j, Θ j '' dom j) ∧
    (∀ j, IsOpen ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ j '' dom j)) ∧
      Topology.IsEmbedding (Set.domRestrict (dom j) (Θ j)))

/-- Unfolding lemma for `IsParametricHypersurface`. -/
lemma isParametricHypersurface_def (n : ℕ) (k : WithTop ℕ∞)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsParametricHypersurface n k S =
      ∃ (M : ℕ) (dom : Fin M → Set (EuclideanSpace ℝ (Fin (n - 1))))
        (Θ : Fin M → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)),
        (∀ j, IsOpen (dom j) ∧ Bornology.IsBounded (dom j)) ∧
        (∀ j, ContDiffOn ℝ k (Θ j) (dom j)) ∧
        (∀ j, ∀ p ∈ dom j, Function.Injective (fderiv ℝ (Θ j) p)) ∧
        (S = ⋃ j, Θ j '' dom j) ∧
        (∀ j, IsOpen ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ j '' dom j)) ∧
          Topology.IsEmbedding (Set.domRestrict (dom j) (Θ j))) :=
  rfl

/-- At every point of a parametric chart domain, the differential of a regular chart has image
dimension $n - 1$. -/
theorem finrank_range_fderiv_eq_of_isParametricHypersurface {n : ℕ} {k : WithTop ℕ∞}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsParametricHypersurface n k S) :
    ∃ (M : ℕ) (dom : Fin M → Set (EuclideanSpace ℝ (Fin (n - 1))))
      (Θ : Fin M → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)),
      (∀ j, IsOpen (dom j) ∧ Bornology.IsBounded (dom j)) ∧
      (∀ j, ContDiffOn ℝ k (Θ j) (dom j)) ∧
      (S = ⋃ j, Θ j '' dom j) ∧
      (∀ j, IsOpen ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ j '' dom j)) ∧
        Topology.IsEmbedding (Set.domRestrict (dom j) (Θ j))) ∧
      (∀ j, ∀ p ∈ dom j,
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (Θ j) p).toLinearMap) = n - 1) := by
  obtain ⟨M, dom, Θ, hdom, hΘ, hinj, hcov, hemb⟩ := hS
  refine ⟨M, dom, Θ, hdom, hΘ, hcov, hemb, fun j p hp ↦ ?_⟩
  rw [LinearMap.finrank_range_of_inj (hinj j p hp), finrank_euclideanSpace_fin]

/-- A subset $S \subset \mathbb{R}^n$ is an implicit $C^k$-hypersurface if it is the zero level
set of a $C^k$ function $\Psi$ with nonvanishing gradient on a nonempty bounded connected open
domain $\Omega \subset \mathbb{R}^n$. -/
def IsImplicitHypersurface (n : ℕ) (k : WithTop ℕ∞)
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (Ψ : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
    ContDiffOn ℝ k Ψ Ω ∧ (∀ t ∈ Ω, gradient Ψ t ≠ 0) ∧ S = {t ∈ Ω | Ψ t = 0}

/-- Unfolding lemma for `IsImplicitHypersurface`. -/
lemma isImplicitHypersurface_def (n : ℕ) (k : WithTop ℕ∞)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsImplicitHypersurface n k S =
      ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (Ψ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
        ContDiffOn ℝ k Ψ Ω ∧ (∀ t ∈ Ω, gradient Ψ t ≠ 0) ∧ S = {t ∈ Ω | Ψ t = 0} :=
  rfl

/-! ### The implicit unit normal vector field and orthogonality -/

/-- The normalized gradient vector field $\|\nabla\Psi(x)\|^{-1} \nabla\Psi(x)$ associated to a
scalar function $\Psi$ on $\mathbb{R}^n$. -/
noncomputable def implicitNormal {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (‖gradient Ψ x‖)⁻¹ • gradient Ψ x

/-- Unfolding lemma for `implicitNormal`. -/
lemma implicitNormal_def {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    implicitNormal Ψ x = (‖gradient Ψ x‖)⁻¹ • gradient Ψ x :=
  rfl

@[simp, grind =]
lemma implicitNormal_apply {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    implicitNormal Ψ x i = (‖gradient Ψ x‖)⁻¹ * gradient Ψ x i :=
  rfl

/-- At any point where $\nabla\Psi(x) \ne 0$, the implicit normal vector has unit Euclidean
norm. -/
@[simp]
theorem norm_implicitNormal_eq_one {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : gradient Ψ x ≠ 0) :
    ‖implicitNormal Ψ x‖ = 1 := by
  rw [implicitNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- If $\Psi$ is $C^k$ on an open set $\Omega$ with $m + 1 \le k$ and nonvanishing gradient on
$\Omega$, then `implicitNormal Ψ` is $C^m$ on $\Omega$. -/
theorem contDiffOn_implicitNormal {n : ℕ} {m k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω) (hmk : m + 1 ≤ k)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) :
    ContDiffOn ℝ m (implicitNormal Ψ) Ω := by
  intro x hx
  have hΨx : ContDiffAt ℝ k Ψ x := (hΨ x hx).contDiffAt (hΩ.mem_nhds hx)
  have hgrad_at : ContDiffAt ℝ m (gradient Ψ) x := by
    let L := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    have hcomp : gradient Ψ = L ∘ fderiv ℝ Ψ := by
      ext y i
      rfl
    rw [hcomp]
    exact L.contDiff.contDiffAt.comp x (hΨx.fderiv_right hmk)
  have hnorm_inv : ContDiffAt ℝ m (fun y ↦ (‖gradient Ψ y‖)⁻¹) x :=
    (hgrad_at.norm ℝ (hgrad x hx)).inv (norm_ne_zero_iff.mpr (hgrad x hx))
  exact (hnorm_inv.smul hgrad_at).contDiffWithinAt

/-- When $\Psi$ is at least $C^2$ on an open set $\Omega$ with nonvanishing gradient,
`implicitNormal Ψ` is $C^1$ on $\Omega$. -/
theorem contDiffOn_one_implicitNormal {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hk : (2 : WithTop ℕ∞) ≤ k) (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) :
    ContDiffOn ℝ 1 (implicitNormal Ψ) Ω :=
  contDiffOn_implicitNormal hΩ hΨ (by rwa [show (1 : WithTop ℕ∞) + 1 = 2 from rfl]) hgrad

/-- The implicit normal at $x$ is orthogonal to the kernel of the Fréchet derivative of $\Psi$ at
$x$. -/
theorem implicitNormal_orthogonal_ker {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} (hv : fderiv ℝ Ψ x v = 0) :
    ⟪implicitNormal Ψ x, v⟫ = 0 := by
  rw [implicitNormal_def, real_inner_smul_left, ← InnerProductSpace.toDual_apply_apply,
    toDual_gradient, hv, mul_zero]

/-- If a differentiable curve $\gamma$ maps a neighborhood of $t_0$ into the zero level set
$\{t \in \Omega \mid \Psi(t) = 0\}$ and $\Psi$ is $C^1$ near $\gamma(t_0)$, then the implicit
normal at $\gamma(t_0)$ is orthogonal to $\gamma'(t_0)$. -/
theorem implicitNormal_orthogonal_tangent_curve {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hγ_mem : ∀ᶠ t in 𝓝 t₀, γ t ∈ {t ∈ Ω | Ψ t = 0})
    (hΨ : ContDiffAt ℝ 1 Ψ (γ t₀)) (hγ : DifferentiableAt ℝ γ t₀) :
    ⟪implicitNormal Ψ (γ t₀), deriv γ t₀⟫ = 0 := by
  have hcomp : (fun t ↦ Ψ (γ t)) =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) :=
    hγ_mem.mono fun _ ht ↦ ht.2
  have hchain : HasDerivAt (fun t ↦ Ψ (γ t)) (fderiv ℝ Ψ (γ t₀) (deriv γ t₀)) t₀ :=
    (hΨ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t₀ hγ.hasDerivAt
  have hzero : fderiv ℝ Ψ (γ t₀) (deriv γ t₀) = 0 := by
    rw [← hchain.deriv, hcomp.deriv_eq, deriv_const']
  exact implicitNormal_orthogonal_ker hzero

/-- If a differentiable map $\Theta$ maps a neighborhood of $p$ into $\{t \in \Omega \mid \Psi(t)
= 0\}$ and $\Psi$ is $C^1$ near $\Theta(p)$, then the implicit normal at $\Theta(p)$ is
orthogonal to the image of $D\Theta(p)$. -/
theorem implicitNormal_orthogonal_chart {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Θ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n - 1))}
    (hΘ_mem : ∀ᶠ q in 𝓝 p, Θ q ∈ {t ∈ Ω | Ψ t = 0})
    (hΨ : ContDiffAt ℝ 1 Ψ (Θ p)) (hΘ : DifferentiableAt ℝ Θ p)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪implicitNormal Ψ (Θ p), fderiv ℝ Θ p u⟫ = 0 := by
  have hcomp : (fun q ↦ Ψ (Θ q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    hΘ_mem.mono fun _ hq ↦ hq.2
  have hchain : HasFDerivAt (fun q ↦ Ψ (Θ q)) ((fderiv ℝ Ψ (Θ p)).comp (fderiv ℝ Θ p)) p :=
    (hΨ.differentiableAt one_ne_zero).hasFDerivAt.comp p hΘ.hasFDerivAt
  have hzero : fderiv ℝ Ψ (Θ p) (fderiv ℝ Θ p u) = 0 := by
    have hfd : fderiv ℝ (fun q ↦ Ψ (Θ q)) p = 0 := by
      rw [hcomp.fderiv_eq, fderiv_const_apply]
    have h1 := DFunLike.congr_fun hchain.fderiv u
    rw [hfd, zero_apply] at h1
    exact h1.symm
  exact implicitNormal_orthogonal_ker hzero

/-! ### Submanifold bridge via regular levels -/

/-- A function with nonvanishing gradient on an open set $\Omega$ has $0$ as a regular value on
$\Omega$. -/
theorem isRegularValue_of_gradient_ne_zero {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) (fun y : Ω ↦ Ψ y) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro y _
  have hfd_ne : fderiv ℝ Ψ y.1 ≠ 0 := by
    intro h0
    apply hgrad y.1 y.2
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, h0, map_zero]
  have hsurj : Surjective (fderiv ℝ Ψ y.1) :=
    LinearMap.surjective_iff_ne_zero.mpr (by
      intro h0
      exact hfd_ne (ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h0 v))
  have hpt : TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) Ψ y.1 :=
    TauCeti.isRegularPoint_iff_surjective_fderiv.mpr hsurj
  exact hpt.comp (TauCeti.isRegularPoint_subtype_val y)

/-- Canonical homeomorphism identifying the zero level set of $\Psi$ on the open submanifold
$\langle\Omega, h_\Omega\rangle$ with $\{t \in \Omega \mid \Psi(t) = 0\}$. -/
def implicitLevelHomeomorph {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    {y : (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) // Ψ y = 0} ≃ₜ
      {t ∈ Ω | Ψ t = 0} where
  toFun y := ⟨y.1.1, y.1.2, y.2⟩
  invFun t := ⟨⟨t.1, t.2.1⟩, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp]
lemma implicitLevelHomeomorph_apply {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : {y : (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) // Ψ y = 0}) :
    (implicitLevelHomeomorph hΩ Ψ y : EuclideanSpace ℝ (Fin n)) = y.1.1 :=
  rfl

@[simp]
lemma implicitLevelHomeomorph_symm_apply {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) (t : {t ∈ Ω | Ψ t = 0}) :
    ((implicitLevelHomeomorph hΩ Ψ).symm t).1.1 = t.1 :=
  rfl

/-- Using the regular-level submanifold atlas on $\{y \in \Omega \mid \Psi(y) = 0\}$, the tangent
space at $x$ (image of the differential of the inclusion into $\mathbb{R}^n$) equals the
orthogonal complement of the implicit unit normal at $x$. -/
theorem implicitNormal_orthogonal_range_mfderiv {n : ℕ} (hn : 1 ≤ n)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0)
    (x : {y : Ω // Ψ y = 0}) :
    let := TauCeti.regularLevelChartedSpace
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (f := fun y : Ω ↦ Ψ y) (c := 0) (n := n - 1)
      (fun y _ ↦ ((hΨ y.1 y.2).contDiffAt (Ω.isOpen.mem_nhds y.2)).contMDiffAt.comp y
        contMDiff_subtype_val.contMDiffAt)
      (isRegularValue_of_gradient_ne_zero hgrad)
      (by rw [finrank_euclideanSpace_fin, Module.finrank_self, ← Nat.sub_add_cancel hn])
    (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun y : {y : Ω // Ψ y = 0} ↦ (y.1 : EuclideanSpace ℝ (Fin n))) x).range =
      (Submodule.span ℝ {implicitNormal Ψ x.1.1})ᗮ := by
  let hf : ∀ y : Ω, Ψ y = 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 (fun y : Ω ↦ Ψ y) y :=
    fun y _ ↦ ((hΨ y.1 y.2).contDiffAt (Ω.isOpen.mem_nhds y.2)).contMDiffAt.comp y
      contMDiff_subtype_val.contMDiffAt
  let hreg := isRegularValue_of_gradient_ne_zero hgrad
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self, ← Nat.sub_add_cancel hn]
  let := TauCeti.regularLevelChartedSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (f := fun y : Ω ↦ Ψ y) (c := 0) hf hreg hdim
  have hmem_range (v : EuclideanSpace ℝ (Fin n)) :
      v ∈ (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun y : {y : Ω // Ψ y = 0} ↦ (y.1 : EuclideanSpace ℝ (Fin n))) x).range ↔
        v ∈ (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (Subtype.val : {y : Ω // Ψ y = 0} → Ω) x).range := by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
    · rw [← hu]
      exact (TauCeti.Manifold.mfderiv_subtype_val_comp_apply
        (f := (Subtype.val : {y : Ω // Ψ y = 0} → Ω)) u).symm
    · rw [← hu]
      exact TauCeti.Manifold.mfderiv_subtype_val_comp_apply
        (f := (Subtype.val : {y : Ω // Ψ y = 0} → Ω)) u
  have hrange := TauCeti.range_mfderiv_coe_regularLevel hf hreg hdim x
  refine Submodule.ext fun (v : EuclideanSpace ℝ (Fin n)) ↦ (hmem_range v).trans ?_
  change v ∈ (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (Subtype.val : {y : Ω // Ψ y = 0} → Ω) x).range ↔
    v ∈ (Submodule.span ℝ {implicitNormal Ψ x.1.1})ᗮ
  rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) (fun y : Ω ↦ Ψ y) x.1 v = 0 ↔
    ⟪implicitNormal Ψ x.1.1, v⟫ = 0
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) (fun y : Ω ↦ Ψ y) x.1 v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) Ψ x.1.1 v :=
    TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := Ψ) (x := x.1)
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x.1)
  rw [hv, mfderiv_eq_fderiv]
  change fderiv ℝ Ψ x.1.1 v = 0 ↔ ⟪implicitNormal Ψ x.1.1, v⟫ = 0
  have hnorm_ne : (‖gradient Ψ x.1.1‖)⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (hgrad x.1.1 x.1.2))
  rw [implicitNormal_def, real_inner_smul_left, ← InnerProductSpace.toDual_apply_apply,
    toDual_gradient, mul_eq_zero, or_iff_right_of_imp (fun h ↦ (hnorm_ne h).elim)]

/-! ### Repaired local and compact-global implicit-to-parametric charts -/

/-- Around any point $x_0 \in \{t \in \Omega \mid \Psi(t) = 0\}$ of a regular $C^k$ level
($k \ge 1$), constructs a bounded open chart domain $\omega_0 \subset \mathbb{R}^{n-1}$ and a
$C^k$ regular embedding $\Theta_0$ covering a neighborhood of $x_0$ in the level set. -/
theorem exists_local_chart_on_implicit_level {n : ℕ} (hn : 1 ≤ n) {k : WithTop ℕ∞}
    (hk : (1 : WithTop ℕ∞) ≤ k) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : ContDiffOn ℝ k Ψ Ω)
    (hgrad : ∀ t ∈ Ω, gradient Ψ t ≠ 0) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ {t ∈ Ω | Ψ t = 0}) :
    ∃ (ω₀ : Set (EuclideanSpace ℝ (Fin (n - 1))))
      (Θ₀ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)),
      (IsOpen ω₀ ∧ Bornology.IsBounded ω₀) ∧
      ContDiffOn ℝ k Θ₀ ω₀ ∧
      (∀ p ∈ ω₀, Function.Injective (fderiv ℝ Θ₀ p)) ∧
      x₀ ∈ Θ₀ '' ω₀ ∧
      Θ₀ '' ω₀ ⊆ {t ∈ Ω | Ψ t = 0} ∧
      IsOpen ((Subtype.val : ↥{t ∈ Ω | Ψ t = 0} → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ₀ '' ω₀)) ∧
      Topology.IsEmbedding (Set.domRestrict ω₀ Θ₀) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  let L := {y : U // Ψ y = 0}
  have hfk : ∀ y : U, Ψ y = 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) k (fun y : U ↦ Ψ y) y :=
    fun y _ ↦ ((hΨ y.1 y.2).contDiffAt (hΩ.mem_nhds y.2)).contMDiffAt.comp y
      contMDiff_subtype_val.contMDiffAt
  have hf1 : ∀ y : U, Ψ y = 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 (fun y : U ↦ Ψ y) y :=
    fun y hy ↦ (hfk y hy).of_le hk
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) (fun y : U ↦ Ψ y) 0 :=
    isRegularValue_of_gradient_ne_zero hgrad
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self, ← Nat.sub_add_cancel hn]
  let := TauCeti.regularLevelChartedSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    (f := fun y : U ↦ Ψ y) (c := 0) hf1 hreg hdim
  have hman : IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) k L :=
    TauCeti.isManifold_regularLevel hk hfk hreg hdim
  have hembL : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k (Subtype.val : L → U) :=
    TauCeti.isSmoothEmbedding_coe_regularLevel hk hfk hreg hdim
  let y₀ : L := (implicitLevelHomeomorph hΩ Ψ).symm ⟨x₀, hx₀⟩
  let χ : OpenPartialHomeomorph L (Fin (n - 1) → ℝ) :=
    TauCeti.regularLevelChartAt hf1 hreg hdim y₀
  let eE : EuclideanSpace ℝ (Fin (n - 1)) ≃L[ℝ] (Fin (n - 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (n - 1)) ℝ
  have h0_tgt' : (0 : Fin (n - 1) → ℝ) ∈ χ.target :=
    TauCeti.mem_regularLevelChartAt_target hf1 hreg hdim y₀
  have h0_tgt : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ eE ⁻¹' χ.target := by
    simpa [eE] using h0_tgt'
  have hopen_pre : IsOpen (eE ⁻¹' χ.target) := χ.open_target.preimage eE.continuous
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_tgt
  let ω₀ : Set (EuclideanSpace ℝ (Fin (n - 1))) := Metric.ball 0 r
  let Θ₀ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ ((χ.symm (eE p)).1 : EuclideanSpace ℝ (Fin n))
  have hch : χ = @chartAt (Fin (n - 1) → ℝ) _ L _
      (TauCeti.regularLevelChartedSpace hf1 hreg hdim) y₀ :=
    (TauCeti.regularLevelChartedSpace_chartAt hf1 hreg hdim y₀).symm
  have hsymm_cd : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) k χ.symm χ.target := by
    rw [hch]
    exact contMDiffOn_chart_symm
  have hL_cd : ContMDiff 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k
      (Subtype.val : L → U) := hembL.contMDiff
  have hU_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k
      (Subtype.val : U → EuclideanSpace ℝ (Fin n)) := contMDiff_subtype_val
  have hΘ_cmd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k Θ₀ ω₀ := by
    have hcomp1 : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) k
        (fun q : Fin (n - 1) → ℝ ↦ ((χ.symm q).1 : EuclideanSpace ℝ (Fin n))) χ.target :=
      (hU_cd.comp hL_cd).comp_contMDiffOn hsymm_cd
    exact hcomp1.comp eE.contDiff.contMDiff.contMDiffOn (fun p hp ↦ hr_sub hp)
  have hΘ_cd : ContDiffOn ℝ k Θ₀ ω₀ := contMDiffOn_iff_contDiffOn.mp hΘ_cmd
  have hΘ_inj : ∀ p ∈ ω₀, Function.Injective (fderiv ℝ Θ₀ p) := by
    intro p hp
    have hp_tgt : eE p ∈ χ.target := hr_sub hp
    have hk_ne : k ≠ 0 := (one_pos.trans_le hk).ne'
    have hsymm_diff : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ)
        χ.symm (eE p) :=
      (hsymm_cd.mdifferentiableOn hk_ne).mdifferentiableAt (χ.open_target.mem_nhds hp_tgt)
    have hχ_diff : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ)
        χ (χ.symm (eE p)) := by
      have hcd : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) k χ χ.source := by
        rw [hch]
        exact contMDiffOn_chart
      exact (hcd.mdifferentiableOn hk_ne).mdifferentiableAt
        (χ.open_source.mem_nhds (χ.map_target hp_tgt))
    have hinv_comp : mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) χ (χ.symm (eE p)) ∘L
        mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) χ.symm (eE p) =
        ContinuousLinearMap.id ℝ _ := by
      have hev : (χ ∘ χ.symm) =ᶠ[𝓝 (eE p)] id := by
        filter_upwards [χ.open_target.mem_nhds hp_tgt] with q hq
        exact χ.right_inv hq
      have h1 := mfderiv_comp (eE p) hχ_diff hsymm_diff
      rw [hev.mfderiv_eq, mfderiv_id] at h1
      exact h1.symm
    have hsymm_inj : Function.Injective
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) χ.symm (eE p)) :=
      Function.HasLeftInverse.injective ⟨_, fun v ↦ DFunLike.congr_fun hinv_comp v⟩
    have hL_inj : Function.Injective
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (Subtype.val : L → U) (χ.symm (eE p))) :=
      hembL.isImmersion.mfderiv_injective hk_ne (χ.symm (eE p))
    have hU_inj : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (Subtype.val : U → EuclideanSpace ℝ (Fin n)) (χ.symm (eE p)).1) :=
      TauCeti.Manifold.mfderiv_subtype_val_injective (χ.symm (eE p)).1
    have hL_diff : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (Subtype.val : L → U) (χ.symm (eE p)) :=
      (hL_cd.of_le hk).mdifferentiableAt one_ne_zero
    have hU_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (Subtype.val : U → EuclideanSpace ℝ (Fin n)) (χ.symm (eE p)).1 :=
      (hU_cd.of_le hk).mdifferentiableAt one_ne_zero
    have heE_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)))
        𝓘(ℝ, Fin (n - 1) → ℝ) eE p :=
      eE.differentiableAt.mdifferentiableAt
    have hΘ_mf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        Θ₀ p =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (Subtype.val : U → EuclideanSpace ℝ (Fin n)) (χ.symm (eE p)).1) ∘L
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (Subtype.val : L → U) (χ.symm (eE p))) ∘L
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin (n - 1) → ℝ) χ.symm (eE p)) ∘L
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) 𝓘(ℝ, Fin (n - 1) → ℝ) eE p) := by
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          ((Subtype.val : U → EuclideanSpace ℝ (Fin n)) ∘
            (Subtype.val : L → U) ∘ χ.symm ∘ eE) p = _
      rw [mfderiv_comp p hU_diff (hL_diff.comp p (hsymm_diff.comp p heE_diff)),
        mfderiv_comp p hL_diff (hsymm_diff.comp p heE_diff),
        mfderiv_comp p hsymm_diff heE_diff]
      rfl
    have heE_inj : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) 𝓘(ℝ, Fin (n - 1) → ℝ) eE p) := by
      rw [mfderiv_eq_fderiv, eE.fderiv]
      exact eE.injective
    have hmf_inj : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Θ₀ p) := by
      rw [hΘ_mf]
      exact hU_inj.comp (hL_inj.comp (hsymm_inj.comp heE_inj))
    intro v w hvw
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.injective
    apply hmf_inj
    simp only [mfderiv_eq_fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, hvw]
  have hx₀_mem : x₀ ∈ Θ₀ '' ω₀ := by
    refine ⟨0, Metric.mem_ball_self hr_pos, ?_⟩
    dsimp only [Θ₀]
    rw [eE.map_zero, TauCeti.regularLevelChartAt_symm_zero]
    rfl
  have hsub_S : Θ₀ '' ω₀ ⊆ {t ∈ Ω | Ψ t = 0} := by
    rintro _ ⟨p, _, rfl⟩
    exact ⟨(χ.symm (eE p)).1.2, (χ.symm (eE p)).2⟩
  have hpre_open : IsOpen ((Subtype.val : ↥{t ∈ Ω | Ψ t = 0} → EuclideanSpace ℝ (Fin n)) ⁻¹'
      (Θ₀ '' ω₀)) := by
    let eS := implicitLevelHomeomorph hΩ Ψ
    have hV_open : IsOpen (χ.source ∩ χ ⁻¹' (eE '' ω₀)) :=
      χ.continuousOn.isOpen_inter_preimage χ.open_source (eE.isOpenMap _ Metric.isOpen_ball)
    have hpre_eq : (Subtype.val : ↥{t ∈ Ω | Ψ t = 0} → EuclideanSpace ℝ (Fin n)) ⁻¹'
        (Θ₀ '' ω₀) = eS '' (χ.source ∩ χ ⁻¹' (eE '' ω₀)) := by
      ext s
      simp only [mem_preimage, mem_image, mem_inter_iff]
      constructor
      · rintro ⟨p, hp, hps⟩
        refine ⟨χ.symm (eE p), ⟨χ.map_target (hr_sub hp), ?_⟩, ?_⟩
        · rw [χ.right_inv (hr_sub hp)]
          exact ⟨p, hp, rfl⟩
        · exact Subtype.ext hps
      · rintro ⟨z, ⟨hz_src, p, hp, hzp⟩, rfl⟩
        refine ⟨p, hp, ?_⟩
        have hz' : χ.symm (eE p) = z := by
          rw [hzp, χ.left_inv hz_src]
        change ((χ.symm (eE p)).1 : EuclideanSpace ℝ (Fin n)) = (z.1 : EuclideanSpace ℝ (Fin n))
        rw [hz']
    rw [hpre_eq]
    exact eS.isOpenMap _ hV_open
  have hemb_res : Topology.IsEmbedding (Set.domRestrict ω₀ Θ₀) := by
    let f₁ : ω₀ → χ.target := fun p ↦ ⟨eE p.1, hr_sub p.2⟩
    have hf₁_emb : Topology.IsEmbedding f₁ := by
      refine Topology.IsEmbedding.codRestrict ?_ _ _
      exact eE.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal
    have hf₂_emb : Topology.IsEmbedding (χ.target.domRestrict χ.symm) :=
      χ.symm.isOpenEmbedding_restrict.isEmbedding
    have hf₃_emb : Topology.IsEmbedding (Subtype.val : L → U) :=
      Topology.IsEmbedding.subtypeVal
    have hf₄_emb : Topology.IsEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin n)) :=
      Topology.IsEmbedding.subtypeVal
    exact hf₄_emb.comp (hf₃_emb.comp (hf₂_emb.comp hf₁_emb))
  exact ⟨ω₀, Θ₀, ⟨Metric.isOpen_ball, Metric.isBounded_ball⟩, hΘ_cd, hΘ_inj, hx₀_mem, hsub_S,
    hpre_open, hemb_res⟩

/-- **Repaired global-to-parametric direction**: every compact implicit $C^k$-hypersurface
($k \ge 1$, $n \ge 1$) is a parametric $C^k$-hypersurface. -/
theorem isParametricHypersurface_of_isCompact_isImplicitHypersurface {n : ℕ} (hn : 1 ≤ n)
    {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact S) (himp : IsImplicitHypersurface n k S) :
    IsParametricHypersurface n k S := by
  obtain ⟨Ω, Ψ, hΩ, _, _, _, hΨ, hgrad, rfl⟩ := himp
  choose ω_pt Θ_pt hω_pt hcd_pt hinj_pt hmem_pt hsub_pt hopen_pt hemb_pt using
    fun x : ↥{t ∈ Ω | Ψ t = 0} ↦ exists_local_chart_on_implicit_level hn hk hΩ hΨ hgrad x.2
  have hcompact_sub : IsCompact (univ : Set ↥{t ∈ Ω | Ψ t = 0}) :=
    isCompact_iff_isCompact_univ.mp hcomp
  obtain ⟨t, ht⟩ := hcompact_sub.elim_finite_subcover
    (fun x : ↥{t ∈ Ω | Ψ t = 0} ↦
      (Subtype.val : ↥{t ∈ Ω | Ψ t = 0} → EuclideanSpace ℝ (Fin n)) ⁻¹' (Θ_pt x '' ω_pt x))
    hopen_pt
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hmem_pt x⟩)
  let e : Fin t.card ≃ t := (Finset.equivFin t).symm
  refine ⟨t.card, fun j ↦ ω_pt (e j).1, fun j ↦ Θ_pt (e j).1,
    fun j ↦ hω_pt (e j).1, fun j ↦ hcd_pt (e j).1, fun j ↦ hinj_pt (e j).1, ?_,
    fun j ↦ ⟨hopen_pt (e j).1, hemb_pt (e j).1⟩⟩
  ext y
  constructor
  · intro hy
    have hcov := ht (mem_univ (⟨y, hy⟩ : ↥{t ∈ Ω | Ψ t = 0}))
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨x, hx, hyx⟩ := hcov
    exact mem_iUnion.mpr ⟨e.symm ⟨x, hx⟩, by simpa using hyx⟩
  · intro hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact hsub_pt (e j).1 hj

/-- **Local implicit-to-parametric direction**: every implicit $C^k$-hypersurface ($k \ge 1$,
$n \ge 1$) is locally a parametric $C^k$-hypersurface around each of its points. -/
theorem exists_parametric_chart_locally_of_isImplicitHypersurface {n : ℕ} (hn : 1 ≤ n)
    {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k) {S : Set (EuclideanSpace ℝ (Fin n))}
    (himp : IsImplicitHypersurface n k S) :
    ∀ x₀ ∈ S, ∃ U, IsOpen U ∧ x₀ ∈ U ∧ IsParametricHypersurface n k (S ∩ U) := by
  obtain ⟨Ω, Ψ, hΩ, _, _, _, hΨ, hgrad, rfl⟩ := himp
  intro x₀ hx₀
  obtain ⟨ω₀, Θ₀, hω₀, hcd₀, hinj₀, hx₀_mem, hsub₀, hopen₀, hemb₀⟩ :=
    exists_local_chart_on_implicit_level hn hk hΩ hΨ hgrad hx₀
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hopen₀
  have hSU : {t ∈ Ω | Ψ t = 0} ∩ U = Θ₀ '' ω₀ := by
    ext y
    constructor
    · rintro ⟨hyS, hyU⟩
      have h1 : (⟨y, hyS⟩ : ↥{t ∈ Ω | Ψ t = 0}) ∈
          (Subtype.val : ↥{t ∈ Ω | Ψ t = 0} → EuclideanSpace ℝ (Fin n)) ⁻¹' U := hyU
      rwa [hU_pre] at h1
    · intro hy
      refine ⟨hsub₀ hy, ?_⟩
      have h1 : (⟨y, hsub₀ hy⟩ : ↥{t ∈ Ω | Ψ t = 0}) ∈
          (Subtype.val : ↥{t ∈ Ω | Ψ t = 0} → EuclideanSpace ℝ (Fin n)) ⁻¹' U := by
        rw [hU_pre]
        exact hy
      exact h1
  have hx₀U : x₀ ∈ U := by
    have : x₀ ∈ {t ∈ Ω | Ψ t = 0} ∩ U := hSU.symm ▸ hx₀_mem
    exact this.2
  refine ⟨U, hU_open, hx₀U, 1, fun _ ↦ ω₀, fun _ ↦ Θ₀, fun _ ↦ hω₀, fun _ ↦ hcd₀,
    fun _ ↦ hinj₀, ?_, fun _ ↦ ⟨?_, hemb₀⟩⟩
  · rw [iUnion_const]
    exact hSU
  · have hpre : (Subtype.val : ↥({t ∈ Ω | Ψ t = 0} ∩ U) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        (Θ₀ '' ω₀) = univ := by
      ext y
      simp only [mem_preimage, mem_univ, iff_true]
      exact hSU ▸ y.2
    rw [hpre]
    exact isOpen_univ

end Papers.arxiv_1802_05560
