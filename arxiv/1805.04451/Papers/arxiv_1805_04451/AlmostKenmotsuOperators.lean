module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemah Mofarreh, Uday Chand De, "A note on
   Ricci soliton in almost Kenmotsu manifold", arXiv:1805.04451v2,
   https://arxiv.org/abs/1805.04451. Original paper copyright (c) 2018 Fatemah Mofarreh,
   Uday Chand De, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_04451.AlmostKenmotsu
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Almost Kenmotsu Manifolds: Operators $h$, $l$, $h'$, Curvature, and Divergence

This module formalizes the operators $h = \frac{1}{2}\pounds_\xi \phi$,
$l = R(\cdot, \xi)\xi$, and $h' = h \circ \phi$, along with their symmetry, trace,
anticommutation, covariant-derivative, and curvature properties from Section 2 of
`arXiv:1805.04451v2` (Fatemah Mofarreh and Uday Chand De, *A note on Ricci soliton in almost
Kenmotsu manifold*, `Revise_akm.tex`), under standard Lean axioms on `TauCeti` and `PaperLib`
carriers.

## Main declarations

* `Papers.arxiv_1805_04451.covDerivEndo`, `hOp`, `hOp_apply_eq_lieDeriv`, `contMDiff_hOp_apply`,
  `contMDiff_φ_hOp_apply`, `lOp`, `hPrimeOp`: covariant derivatives of $(1, 1)$-tensor fields and
  the canonical operators $h = \frac{1}{2}\pounds_\xi \phi$, $l = R(\cdot, \xi)\xi$, and
  $h' = h \circ \phi$.
* `Papers.arxiv_1805_04451.IsAlmostKenmotsu.inner_covDeriv_ξ_left`, `covDeriv_ξ_ξ`, `hOp_ξ`,
  `η_hOp`, `hOp_comp_φ_add_φ_comp_hOp`, `covDeriv_ξ`, `covDerivPhi_ξ`, `inner_hOp_left`, `lOp_ξ`,
  `inner_lOp_left`, `trace_hOp`, `trace_hOp_comp_φ`, `trace_φ_comp_hOp`, `divergence_ξ`,
  `curvatureTensor_ξ`, `φ_comp_lOp_comp_φ_sub_lOp`, `inner_hPrimeOp_left`, `inner_φ_hOp_left`,
  `hPrimeOp_comp_φ_add_φ_comp_hPrimeOp`, `hPrimeOp_ξ`, `hOp_eq_zero_iff_hPrimeOp_eq_zero`,
  `IsKenmotsu.hOp_eq_zero`, `hPrimeOp_sq_eq_hOp_sq`, `hPrimeOp_sq_eq_iff_hOp_sq_eq`,
  `hPrimeOp_sq_eq_add_one_iff_hOp_sq_eq_add_one`: complete Section 2 operator and curvature
  identities.
* `Papers.arxiv_1805_04451.isKenmotsu_iff_hOp_eq_zero_of_finrank_eq_three`: $3$-dimensional
  Kenmotsu characterization ($h = 0 \iff$ Kenmotsu).

## Source correspondence

* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2, Eq. (2.2) (lines 140–143): `hOp`, `lOp`,
  `IsAlmostKenmotsu.inner_hOp_left`, `inner_lOp_left`, `hOp_ξ`, `lOp_ξ`,
  `IsAlmostKenmotsu.trace_hOp`, `IsAlmostKenmotsu.trace_hOp_comp_φ`,
  `IsAlmostKenmotsu.trace_φ_comp_hOp`, `IsAlmostKenmotsu.hOp_comp_φ_add_φ_comp_hOp`.
* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2, Eq. (2.3) (lines 144–146):
  `IsAlmostKenmotsu.covDeriv_ξ`, `IsAlmostKenmotsu.covDeriv_ξ_neg_φ_sq`,
  `IsAlmostKenmotsu.covDeriv_ξ_eq_add_hPrimeOp`, `IsAlmostKenmotsu.covDeriv_ξ_ξ`,
  `IsAlmostKenmotsu.divergence_ξ`.
* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2, Eq. (2.4) (lines 147–148):
  `IsAlmostKenmotsu.φ_comp_lOp_comp_φ_sub_lOp`, `IsAlmostKenmotsu.φ_lOp_φ_sub_lOp_apply`.
* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2, Eq. (2.5) (lines 149–151): `covDerivEndo`,
  `IsAlmostKenmotsu.curvatureTensor_ξ`.
* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2, Eq. (2.6) (lines 152–155): `hPrimeOp`,
  `IsAlmostKenmotsu.inner_hPrimeOp_left`, `IsAlmostKenmotsu.inner_φ_hOp_left`,
  `IsAlmostKenmotsu.hPrimeOp_comp_φ_add_φ_comp_hPrimeOp`, `hPrimeOp_ξ`,
  `hOp_eq_zero_iff_hPrimeOp_eq_zero`, `IsKenmotsu.hOp_eq_zero`,
  `isKenmotsu_iff_hOp_eq_zero_of_finrank_eq_three`, `IsAlmostKenmotsu.hPrimeOp_sq_eq_hOp_sq`,
  `IsAlmostKenmotsu.hPrimeOp_sq_eq_iff_hOp_sq_eq`,
  `IsAlmostKenmotsu.hPrimeOp_sq_eq_add_one_iff_hOp_sq_eq_add_one`.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1805_04451

/-! ### 1. Endomorphism Covariant Derivatives and the Operators $h$, $l$, $h'$ -/

section Operators

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_ξ' (S : AlmostContactMetricStructure I M) :
    CMDiff ∞ (T% S.ξ) :=
  S.contMDiff_ξ

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_φ_apply' (S : AlmostContactMetricStructure I M)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) :=
  S.contMDiff_φ_apply hY

omit [T2Space M] in
private theorem leviCivita_torsion_free {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    leviCivitaConnection I M V y (U y) - leviCivitaConnection I M U y (V y) =
      mlieBracket I U V y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hU hV

omit [T2Space M] in
/-- Covariant derivative $(\nabla_X T) Y = \nabla_X (T Y) - T(\nabla_X Y)$ of a $(1, 1)$-tensor
field $T$ along a vector field $X$ acting on $Y$ under the Levi-Civita connection. -/
@[expose] def covDerivEndo (T : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  leviCivitaConnection I M (fun y ↦ T y (Y y)) x (X x) -
    T x (leviCivitaConnection I M Y x (X x))

omit [T2Space M] in
/-- Unfolding lemma for `covDerivEndo`. -/
theorem covDerivEndo_def (T : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivEndo (I := I) T X Y x =
      leviCivitaConnection I M (fun y ↦ T y (Y y)) x (X x) -
        T x (leviCivitaConnection I M Y x (X x)) :=
  rfl

omit [T2Space M] in
/-- Compatibility of `covDerivEndo` with `S.covDerivPhi`: `covDerivEndo S.φ = S.covDerivPhi`. -/
theorem covDerivEndo_φ_eq_covDerivPhi (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivEndo (I := I) S.φ X Y x = S.covDerivPhi X Y x :=
  rfl

private def hOpRaw (S : AlmostContactMetricStructure I M)
    (Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  (1 / 2 : ℝ) •
    (mlieBracket I S.ξ (fun y ↦ S.φ y (Y y)) x - S.φ x (mlieBracket I S.ξ Y x))

omit [T2Space M] in
private theorem hOpRaw_eq_covDerivPhi (S : AlmostContactMetricStructure I M)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M) :
    hOpRaw S Y x =
      (1 / 2 : ℝ) • (S.covDerivPhi S.ξ Y x -
        leviCivitaConnection I M S.ξ x (S.φ x (Y x)) +
        S.φ x (leviCivitaConnection I M S.ξ x (Y x))) := by
  have hξd := S.mdifferentiableAt_ξ x
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hφYd := S.mdifferentiableAt_φ_apply hY x
  rw [hOpRaw, ← leviCivita_torsion_free hξd hφYd, ← leviCivita_torsion_free hξd hYd,
    S.covDerivPhi_def, map_sub]
  module

private theorem hOpRaw_congr (S : AlmostContactMetricStructure I M) (x : M)
    {Y₁ Y₂ : Π y : M, TangentSpace I y}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (hY : Y₁ x = Y₂ x) :
    hOpRaw S Y₁ x = hOpRaw S Y₂ x := by
  have h1 := hOpRaw_eq_covDerivPhi S hY₁ x
  have h2 := hOpRaw_eq_covDerivPhi S hY₂ x
  have hcov : S.covDerivPhi S.ξ Y₁ x = S.covDerivPhi S.ξ Y₂ x := by
    refine eq_of_contMDiff_tensorial (I := I) (G := E) (W := TangentSpace I)
      (Φ := fun Z ↦ S.covDerivPhi S.ξ Z x) x (fun {U V} hU hV ↦ ?_) (fun {f U} hf hU ↦ ?_)
      hY₁ hY₂ hY
    · exact S.covDerivPhi_add_right S.ξ hU hV x
    · exact S.covDerivPhi_smul_right S.ξ hf hU x
  rw [h1, h2, hcov, hY]

omit [T2Space M] in
private theorem hOpRaw_add (S : AlmostContactMetricStructure I M)
    {Y₁ Y₂ : Π y : M, TangentSpace I y}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (x : M) :
    hOpRaw S (Y₁ + Y₂) x = hOpRaw S Y₁ x + hOpRaw S Y₂ x := by
  rw [hOpRaw_eq_covDerivPhi S (hY₁.add_section hY₂) x,
    hOpRaw_eq_covDerivPhi S hY₁ x, hOpRaw_eq_covDerivPhi S hY₂ x,
    S.covDerivPhi_add_right S.ξ hY₁ hY₂ x]
  simp only [Pi.add_apply, map_add]
  module

omit [T2Space M] in
private theorem hOpRaw_smul (S : AlmostContactMetricStructure I M)
    (c : ℝ) {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M) :
    hOpRaw S ((fun _ : M ↦ c) • Y) x = c • hOpRaw S Y x := by
  rw [hOpRaw_eq_covDerivPhi S ((contMDiff_const (c := c)).smul_section hY) x,
    hOpRaw_eq_covDerivPhi S hY x,
    S.covDerivPhi_smul_right S.ξ (contMDiff_const (c := c)) hY x]
  simp only [Pi.smul_apply', map_smul]
  module

/-- The canonical $(1, 1)$-tensor field $h = \frac{1}{2}\mathcal{L}_\xi \phi$ of an almost contact
metric structure: for any smooth vector field $Y$,
$$h(Y) = \frac{1}{2}\bigl([\xi, \phi Y] - \phi([\xi, Y])\bigr).$$
Defined pointwise on $T_x M$ by extending $u \in T_x M$ to a smooth global section. -/
def hOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u :=
    hOpRaw S (FiberBundle.exists_contMDiff_section_eq I E ∞ u).choose x
  map_add' u v := by
    let sU := (FiberBundle.exists_contMDiff_section_eq I E ∞ u).choose
    let hsU : CMDiff ∞ (T% sU) :=
      (FiberBundle.exists_contMDiff_section_eq I E ∞ u).choose_spec.1
    let hUx : sU x = u := (FiberBundle.exists_contMDiff_section_eq I E ∞ u).choose_spec.2
    let sV := (FiberBundle.exists_contMDiff_section_eq I E ∞ v).choose
    let hsV : CMDiff ∞ (T% sV) :=
      (FiberBundle.exists_contMDiff_section_eq I E ∞ v).choose_spec.1
    let hVx : sV x = v := (FiberBundle.exists_contMDiff_section_eq I E ∞ v).choose_spec.2
    let sUV := (FiberBundle.exists_contMDiff_section_eq I E ∞ (u + v)).choose
    let hsUV : CMDiff ∞ (T% sUV) :=
      (FiberBundle.exists_contMDiff_section_eq I E ∞ (u + v)).choose_spec.1
    let hUVx : sUV x = u + v :=
      (FiberBundle.exists_contMDiff_section_eq I E ∞ (u + v)).choose_spec.2
    have heq : sUV x = (sU + sV) x := by rw [hUVx, Pi.add_apply, hUx, hVx]
    rw [hOpRaw_congr S x hsUV (hsU.add_section hsV) heq, hOpRaw_add S hsU hsV x]
  map_smul' c u := by
    let sU := (FiberBundle.exists_contMDiff_section_eq I E ∞ u).choose
    let hsU : CMDiff ∞ (T% sU) :=
      (FiberBundle.exists_contMDiff_section_eq I E ∞ u).choose_spec.1
    let hUx : sU x = u := (FiberBundle.exists_contMDiff_section_eq I E ∞ u).choose_spec.2
    let sCU := (FiberBundle.exists_contMDiff_section_eq I E ∞ (c • u)).choose
    let hsCU : CMDiff ∞ (T% sCU) :=
      (FiberBundle.exists_contMDiff_section_eq I E ∞ (c • u)).choose_spec.1
    let hCUx : sCU x = c • u :=
      (FiberBundle.exists_contMDiff_section_eq I E ∞ (c • u)).choose_spec.2
    have heq : sCU x = ((fun _ : M ↦ c) • sU) x := by rw [hCUx, Pi.smul_apply', hUx]
    rw [hOpRaw_congr S x hsCU ((contMDiff_const (c := c)).smul_section hsU) heq,
      hOpRaw_smul S c hsU x, RingHom.id_apply]

/-- Lie-derivative formula for `hOp`: for every smooth vector field $Y$,
$$h_x(Y_x) = \frac{1}{2}\bigl([\xi, \phi Y]_x - \phi_x([\xi, Y]_x)\bigr).$$ -/
theorem hOp_apply_eq_lieDeriv (S : AlmostContactMetricStructure I M)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    hOp S x (Y x) = (1 / 2 : ℝ) •
      (mlieBracket I S.ξ (fun y ↦ S.φ y (Y y)) x - S.φ x (mlieBracket I S.ξ Y x)) := by
  let s := (FiberBundle.exists_contMDiff_section_eq I E ∞ (Y x)).choose
  let hs : CMDiff ∞ (T% s) :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (Y x)).choose_spec.1
  let hsx : s x = Y x := (FiberBundle.exists_contMDiff_section_eq I E ∞ (Y x)).choose_spec.2
  exact hOpRaw_congr S x hs hY hsx

/-- Covariant-derivative formula for `hOp` on any smooth vector field $Y$:
$$h_x(Y_x) = \frac{1}{2}\bigl((\nabla_\xi \phi)(Y)_x - \nabla_{\phi_x Y_x} \xi +
  \phi_x(\nabla_{Y_x} \xi)\bigr).$$ -/
theorem hOp_apply_eq_covDerivPhi (S : AlmostContactMetricStructure I M)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    hOp S x (Y x) = (1 / 2 : ℝ) • (S.covDerivPhi S.ξ Y x -
      leviCivitaConnection I M S.ξ x (S.φ x (Y x)) +
      S.φ x (leviCivitaConnection I M S.ξ x (Y x))) := by
  let s := (FiberBundle.exists_contMDiff_section_eq I E ∞ (Y x)).choose
  let hs : CMDiff ∞ (T% s) :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (Y x)).choose_spec.1
  let hsx : s x = Y x := (FiberBundle.exists_contMDiff_section_eq I E ∞ (Y x)).choose_spec.2
  exact (hOpRaw_congr S x hs hY hsx).trans (hOpRaw_eq_covDerivPhi S hY x)

/-- Smoothness of `y ↦ hOp S y (Y y)` for every smooth vector field $Y$. -/
theorem contMDiff_hOp_apply (S : AlmostContactMetricStructure I M)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun y ↦ hOp S y (Y y)) := by
  have h1 : CMDiff ∞ (T% fun y ↦ mlieBracket I S.ξ (fun z ↦ S.φ z (Y z)) y) :=
    VectorField.contMDiff_mlieBracket (contMDiff_ξ' S) (contMDiff_φ_apply' S hY)
  have h2 : CMDiff ∞ (T% fun y ↦ S.φ y (mlieBracket I S.ξ Y y)) :=
    contMDiff_φ_apply' S (VectorField.contMDiff_mlieBracket (contMDiff_ξ' S) hY)
  have hs : CMDiff ∞ (T% fun y ↦
      (1 / 2 : ℝ) • (mlieBracket I S.ξ (fun z ↦ S.φ z (Y z)) y -
        S.φ y (mlieBracket I S.ξ Y y))) :=
    (contMDiff_const (c := (1 / 2 : ℝ))).smul_section (h1.sub_section h2)
  exact hs.congr fun y ↦ by simp [hOp_apply_eq_lieDeriv S hY y]

/-- Smoothness of `y ↦ S.φ y (hOp S y (Y y))` for every smooth vector field $Y$. -/
theorem contMDiff_φ_hOp_apply (S : AlmostContactMetricStructure I M)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun y ↦ S.φ y (hOp S y (Y y))) :=
  contMDiff_φ_apply' S (contMDiff_hOp_apply S hY)

/-- The Jacobi operator $l_x(u) = R_x(u, \xi_x)\xi_x$ associated to the characteristic vector
field $\xi$ of an almost contact metric structure. -/
@[expose] def lOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x)
  map_add' u v := by
    have h := LinearMap.map_add ((leviCivitaConnection I M).curvatureTensor x) u v
    exact LinearMap.congr_fun (LinearMap.congr_fun h (S.ξ x)) (S.ξ x)
  map_smul' c u := by
    have h := LinearMap.map_smul ((leviCivitaConnection I M).curvatureTensor x) c u
    exact LinearMap.congr_fun (LinearMap.congr_fun h (S.ξ x)) (S.ξ x)

/-- Unfolding lemma for `lOp`. -/
theorem lOp_def (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    lOp S x u = (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) :=
  rfl

/-- Evaluating `lOp S x u` gives `R_x(u, ξ_x) ξ_x`. -/
@[simp, grind =]
theorem lOp_apply (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    lOp S x u = (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) :=
  rfl

/-- The companion operator $h' = h \circ \phi$ appearing in the covariant derivative of $\xi$ on an
almost Kenmotsu manifold. -/
@[expose] def hPrimeOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (hOp S x).comp (S.φ x)

/-- Unfolding lemma for `hPrimeOp`. -/
theorem hPrimeOp_def (S : AlmostContactMetricStructure I M) (x : M) :
    hPrimeOp S x = (hOp S x).comp (S.φ x) :=
  rfl

/-- Evaluating `hPrimeOp S x u` gives `hOp S x (S.φ x u)`. -/
@[simp, grind =]
theorem hPrimeOp_apply (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    hPrimeOp S x u = hOp S x (S.φ x u) :=
  rfl

/-- Smoothness of `y ↦ hPrimeOp S y (Y y)` for every smooth vector field $Y$. -/
theorem contMDiff_hPrimeOp_apply (S : AlmostContactMetricStructure I M)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun y ↦ hPrimeOp S y (Y y)) := by
  change CMDiff ∞ (T% fun y ↦ hOp S y (S.φ y (Y y)))
  exact contMDiff_hOp_apply S (contMDiff_φ_apply' S hY)

end Operators

/-! ### 2. Structural Identities on Almost Kenmotsu Manifolds -/

section AlmostKenmotsuIdentities

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem leviCivita_torsion_free' {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    leviCivitaConnection I M V y (U y) - leviCivitaConnection I M U y (V y) =
      mlieBracket I U V y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hU hV

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_zero_section :
    CMDiff ∞ (T% (0 : Π y : M, TangentSpace I y)) :=
  (0 : Cₛ^∞⟮I; E, fun y : M ↦ TangentSpace I y⟯).contMDiff

/-- Symmetry of $\nabla \eta$ on an almost Kenmotsu manifold: since $d\eta = 0$,
$\langle \nabla_u \xi, v \rangle = \langle \nabla_v \xi, u \rangle$. -/
theorem IsAlmostKenmotsu.inner_covDeriv_ξ_left {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u v : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M S.ξ x u) v =
      inner ℝ (leviCivitaConnection I M S.ξ x v) u := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hX' : CMDiff ∞ (T% X) := hX
  have hY' : CMDiff ∞ (T% Y) := hY
  have h0 : 2 * S.extDerivEta X Y x = 0 := by rw [hak.1 hX' hY' x, mul_zero]
  rw [S.two_mul_extDerivEta, S.twoDEta_eq_covDerivEta hX' hY' x,
    S.covDerivEta_eq_inner_covDeriv_ξ X hY' x,
    S.covDerivEta_eq_inner_covDeriv_ξ Y hX' x, hXu, hYv] at h0
  linarith

/-- On an almost Kenmotsu manifold, $\xi$ is geodesic: $\nabla_\xi \xi = 0$. -/
theorem IsAlmostKenmotsu.covDeriv_ξ_ξ {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) :
    leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [hak.inner_covDeriv_ξ_left x (S.ξ x) v, S.inner_ξ_right, S.η_covDeriv_ξ, inner_zero_left]

/-- For any almost contact metric structure, $h \xi = 0$. -/
@[simp, grind =]
theorem hOp_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    hOp S x (S.ξ x) = 0 := by
  rw [hOp_apply_eq_lieDeriv S (contMDiff_ξ' S) x]
  have h0 : (fun y : M ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  have hzero : CMDiff ∞ (T% (0 : Π y : M, TangentSpace I y)) := contMDiff_zero_section
  have hbr : mlieBracket I S.ξ (0 : Π y : M, TangentSpace I y) x = 0 := by
    rw [← leviCivita_torsion_free' (S.mdifferentiableAt_ξ x)
        (hzero.contMDiffAt.mdifferentiableAt (by simp)),
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero (Set.mem_univ x),
      zero_apply, Pi.zero_apply, map_zero, sub_self]
  have hbr_ξ : mlieBracket I S.ξ S.ξ x = 0 := by
    rw [← leviCivita_torsion_free' (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_ξ x), sub_self]
  rw [h0, hbr, hbr_ξ, map_zero, sub_self, smul_zero]

/-- On an almost Kenmotsu manifold, $\eta(h u) = 0$ for every tangent vector $u$. -/
theorem IsAlmostKenmotsu.η_hOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    S.η x (hOp S x u) = 0 := by
  obtain ⟨Y, hY, hYu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hY' : CMDiff ∞ (T% Y) := hY
  rw [← hYu, hOp_apply_eq_lieDeriv S hY' x, map_smul, map_sub, S.η_φ, sub_zero, smul_eq_mul]
  have hd : 2 * S.extDerivEta S.ξ (fun y ↦ S.φ y (Y y)) x = 0 := by
    rw [hak.1 (contMDiff_ξ' S) (contMDiff_φ_apply' S hY') x, mul_zero]
  rw [S.two_mul_extDerivEta, S.twoDEta_def] at hd
  have h1 : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.η_ξ
  have h2 : (fun y ↦ S.η y (S.φ y (Y y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_φ y (Y y)
  rw [h1, h2, mvfderiv_const, mvfderiv_const] at hd
  simp only [zero_apply, sub_zero, zero_sub, neg_eq_zero] at hd
  rw [hd, mul_zero]

/-- On an almost Kenmotsu manifold, $h$ anticommutes with $\phi$: $h(\phi u) + \phi(h u) = 0$. -/
theorem IsAlmostKenmotsu.hOp_comp_φ_add_φ_comp_hOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    hOp S x (S.φ x u) + S.φ x (hOp S x u) = 0 := by
  obtain ⟨Y, hY, hYu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hY' : CMDiff ∞ (T% Y) := hY
  rw [← hYu]
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := contMDiff_φ_apply' S hY'
  rw [hOp_apply_eq_lieDeriv S hφY x, hOp_apply_eq_lieDeriv S hY' x]
  have hφφ : (fun y ↦ S.φ y (S.φ y (Y y))) =
      (-Y) + (fun y ↦ S.η y (Y y)) • S.ξ :=
    funext fun y ↦ S.φ_apply_φ y (Y y)
  have hηY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (Y y)) := S.contMDiff_η_apply hY'
  have hξc : CMDiff ∞ (T% S.ξ) := contMDiff_ξ' S
  have hbr_add : mlieBracket I S.ξ ((-Y) + (fun y ↦ S.η y (Y y)) • S.ξ) x =
      mlieBracket I S.ξ (-Y) x + mlieBracket I S.ξ ((fun y ↦ S.η y (Y y)) • S.ξ) x := by
    rw [← leviCivita_torsion_free' (S.mdifferentiableAt_ξ x)
        ((hY'.neg_section.add_section (hηY.smul_section
          hξc)).contMDiffAt.mdifferentiableAt (by simp)),
      ← leviCivita_torsion_free' (S.mdifferentiableAt_ξ x)
        (hY'.neg_section.contMDiffAt.mdifferentiableAt (by simp)),
      ← leviCivita_torsion_free' (S.mdifferentiableAt_ξ x)
        ((hηY.smul_section hξc).contMDiffAt.mdifferentiableAt (by simp))]
    have hcov_add :=
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).add
        (hY'.neg_section.contMDiffAt.mdifferentiableAt (by simp))
        ((hηY.smul_section hξc).contMDiffAt.mdifferentiableAt (by simp))
        (Set.mem_univ x)
    rw [hcov_add]
    simp only [Pi.add_apply, map_add, add_apply]
    abel
  have hbr_neg : mlieBracket I S.ξ (-Y) x = -mlieBracket I S.ξ Y x := by
    rw [← leviCivita_torsion_free' (S.mdifferentiableAt_ξ x)
        (hY'.neg_section.contMDiffAt.mdifferentiableAt (by simp)),
      ← leviCivita_torsion_free' (S.mdifferentiableAt_ξ x)
        (hY'.contMDiffAt.mdifferentiableAt (by simp)),
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).neg
        (hY'.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x)]
    simp only [Pi.neg_apply, map_neg, neg_apply]
    module
  have hbr_smul : mlieBracket I S.ξ ((fun y ↦ S.η y (Y y)) • S.ξ) x =
      mvfderiv I (fun y ↦ S.η y (Y y)) x (S.ξ x) • S.ξ x := by
    rw [← leviCivita_torsion_free' (S.mdifferentiableAt_ξ x)
        ((hηY.smul_section hξc).contMDiffAt.mdifferentiableAt (by simp)),
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).leibniz
        (S.mdifferentiableAt_ξ x) (hηY.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hak.covDeriv_ξ_ξ x, smul_zero, zero_add, Pi.smul_apply', map_smul,
      hak.covDeriv_ξ_ξ x, smul_zero, sub_zero]
  have hd : 2 * S.extDerivEta S.ξ Y x = 0 := by
    rw [hak.1 hξc hY' x, mul_zero]
  rw [S.two_mul_extDerivEta, S.twoDEta_def] at hd
  have h1 : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.η_ξ
  rw [h1, mvfderiv_const, zero_apply, sub_zero] at hd
  have hd_eq : mvfderiv I (fun y ↦ S.η y (Y y)) x (S.ξ x) =
      S.η x (mlieBracket I S.ξ Y x) := sub_eq_zero.mp hd
  rw [hφφ, hbr_add, hbr_neg, hbr_smul, hd_eq, map_smul, map_sub, S.φ_apply_φ]
  module

/-- Pointwise anticommutation $h(\phi u) = -\phi(h u)$ on an almost Kenmotsu manifold. -/
theorem IsAlmostKenmotsu.hOp_φ {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    hOp S x (S.φ x u) = -S.φ x (hOp S x u) :=
  eq_neg_of_add_eq_zero_left (hak.hOp_comp_φ_add_φ_comp_hOp x u)

/-- Pointwise anticommutation $\phi(h u) = -h(\phi u)$ on an almost Kenmotsu manifold. -/
theorem IsAlmostKenmotsu.φ_hOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    S.φ x (hOp S x u) = -hOp S x (S.φ x u) :=
  eq_neg_of_add_eq_zero_right (hak.hOp_comp_φ_add_φ_comp_hOp x u)

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an almost Kenmotsu manifold, the auxiliary torsion $N^{(2)}(U, V)$ vanishes identically. -/
theorem IsAlmostKenmotsu.nijenhuisTwo_eq_zero {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) {U V : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (x : M) :
    S.nijenhuisTwo U V x = 0 := by
  have h1 : 2 * S.extDerivEta (fun y ↦ S.φ y (U y)) V x = 0 := by
    rw [hak.1 (contMDiff_φ_apply' S hU) hV x, mul_zero]
  have h2 : 2 * S.extDerivEta (fun y ↦ S.φ y (V y)) U x = 0 := by
    rw [hak.1 (contMDiff_φ_apply' S hV) hU x, mul_zero]
  have hηU : (fun y ↦ S.η y (S.φ y (U y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_φ y (U y)
  have hηV : (fun y ↦ S.η y (S.φ y (V y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_φ y (V y)
  rw [S.two_mul_extDerivEta, S.twoDEta_def, hηU, mvfderiv_const, zero_apply, sub_zero] at h1
  rw [S.two_mul_extDerivEta, S.twoDEta_def, hηV, mvfderiv_const, zero_apply, sub_zero] at h2
  rw [S.nijenhuisTwo_def, h1, h2, sub_self]

/-- On an almost Kenmotsu manifold, $(\nabla_\xi \phi)(u) = 0$. -/
theorem IsAlmostKenmotsu.covDerivPhi_ξ {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi S.ξ Y x = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hZ' : CMDiff ∞ (T% Z) := hZ
  have hξc : CMDiff ∞ (T% S.ξ) := contMDiff_ξ' S
  have hbk := blair_koszul_covDerivPhi S hξc hY hZ' x
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := contMDiff_φ_apply' S hY
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := contMDiff_φ_apply' S hZ'
  have h2Y : S.twoDEta (fun y ↦ S.φ y (Y y)) S.ξ x = 0 := by
    rw [← S.two_mul_extDerivEta, hak.1 hφY hξc x, mul_zero]
  have h2Z : S.twoDEta (fun y ↦ S.φ y (Z y)) S.ξ x = 0 := by
    rw [← S.two_mul_extDerivEta, hak.1 hφZ hξc x, mul_zero]
  rw [hak.2 hξc hφY hφZ x, hak.2 hξc hY hZ' x, S.φ_ξ, inner_zero_right,
    add_zero, h2Y, h2Z, hak.nijenhuisTwo_eq_zero hY hZ' x] at hbk
  simp only [etaWedgeFundamentalForm_def, S.η_ξ, one_mul, S.η_φ, zero_mul, add_zero,
    S.fundamentalForm_φ_φ] at hbk
  have hlhs : 3 * (2 * ((1 / 3 : ℝ) * S.fundamentalForm x (Y x) (Z x))) -
      3 * (2 * ((1 / 3 : ℝ) * (S.fundamentalForm x (Y x) (Z x) +
        S.η x (Y x) * S.fundamentalForm x (Z x) (S.ξ x) +
        S.η x (Z x) * S.fundamentalForm x (S.ξ x) (Y x)))) = 0 := by
    simp only [S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero, S.inner_ξ_left, S.η_φ]
    ring
  rw [hlhs, hZz] at hbk
  rw [inner_zero_left]
  linarith

/-- **Fundamental covariant derivative formula for $\xi$**: on an almost Kenmotsu manifold,
$$\nabla_u \xi = -\phi^2 u - \phi(h u).$$ -/
theorem IsAlmostKenmotsu.covDeriv_ξ_neg_φ_sq {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = -S.φ x (S.φ x u) - S.φ x (hOp S x u) := by
  have hmain : ∀ a b : TangentSpace I x,
      inner ℝ (leviCivitaConnection I M S.ξ x a) (S.φ x b) =
        inner ℝ a (S.φ x b) - inner ℝ (hOp S x b) a := by
    intro a b
    obtain ⟨A, hA, hAa⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
    obtain ⟨B, hB, hBb⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
    have hA' : CMDiff ∞ (T% A) := hA
    have hB' : CMDiff ∞ (T% B) := hB
    have hξc : CMDiff ∞ (T% S.ξ) := contMDiff_ξ' S
    have hφξc : CMDiff ∞ (T% fun y ↦ S.φ y (S.ξ y)) := contMDiff_φ_apply' S hξc
    have hbk := blair_koszul_covDerivPhi S hA' hξc hB' x
    have hφB : CMDiff ∞ (T% fun y ↦ S.φ y (B y)) := contMDiff_φ_apply' S hB'
    have hφξ : (fun y : M ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
    have hcov : S.covDerivPhi A S.ξ x =
        -S.φ x (leviCivitaConnection I M S.ξ x a) := by
      rw [S.covDerivPhi_def, hφξ,
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero (Set.mem_univ x),
        zero_apply, zero_sub, hAa]
    have hN1 : S.normalityTensor S.ξ B x = (-2 : ℝ) • S.φ x (hOp S x b) := by
      rw [S.normalityTensor_def, S.nijenhuisTorsion_def, hφξ]
      have hηB : S.twoDEta S.ξ B x = 0 := by
        rw [← S.two_mul_extDerivEta, hak.1 hξc hB' x, mul_zero]
      have h0 : CMDiff ∞ (T% (0 : Π y : M, TangentSpace I y)) := contMDiff_zero_section
      have hbr0 : mlieBracket I (0 : Π y : M, TangentSpace I y) (fun y ↦ S.φ y (B y)) x = 0 := by
        rw [mlieBracket_swap_apply (V := 0) (W := fun y ↦ S.φ y (B y)),
          ← leviCivita_torsion_free' (hφB.contMDiffAt.mdifferentiableAt (by simp))
            (h0.contMDiffAt.mdifferentiableAt (by simp)),
          ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
            (Set.mem_univ x),
          zero_apply, Pi.zero_apply, map_zero, sub_self, neg_zero]
      have hbr1 : mlieBracket I (0 : Π y : M, TangentSpace I y) B x = 0 := by
        rw [mlieBracket_swap_apply (V := 0) (W := B),
          ← leviCivita_torsion_free' (hB'.contMDiffAt.mdifferentiableAt (by simp))
            (h0.contMDiffAt.mdifferentiableAt (by simp)),
          ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
            (Set.mem_univ x),
          zero_apply, Pi.zero_apply, map_zero, sub_self, neg_zero]
      rw [hbr0, hbr1, map_zero, sub_zero, hηB, zero_smul, add_zero, ← hBb,
        hOp_apply_eq_lieDeriv S hB' x, map_smul, map_sub]
      module
    have hΦ0 : extDerivFundamentalForm S A (fun y ↦ S.φ y (S.ξ y))
        (fun y ↦ S.φ y (B y)) x = 0 := by
      rw [hak.2 hA' hφξc hφB x, etaWedgeFundamentalForm_def]
      simp [S.φ_ξ, S.η_φ, S.fundamentalForm_def]
    have hdΦ2 : extDerivFundamentalForm S A S.ξ B x =
        2 * ((1 / 3 : ℝ) * (-inner ℝ (A x) (S.φ x (B x)))) := by
      rw [hak.2 hA' hξc hB' x, etaWedgeFundamentalForm_def]
      simp only [S.η_ξ, one_mul, S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero,
        add_zero, S.inner_ξ_left, S.η_φ, zero_add]
      rw [real_inner_comm (S.φ x (A x)) (B x), S.inner_φ_left]
    have hN2 : S.nijenhuisTwo S.ξ B x = 0 := hak.nijenhuisTwo_eq_zero hξc hB' x
    have h2ξ : S.twoDEta (fun y ↦ S.φ y (S.ξ y)) A x = 0 := by
      rw [← S.two_mul_extDerivEta, hak.1 hφξc hA' x, mul_zero]
    have h2B : S.twoDEta (fun y ↦ S.φ y (B y)) A x = 0 := by
      rw [← S.two_mul_extDerivEta, hak.1 hφB hA' x, mul_zero]
    rw [hcov, hΦ0, hdΦ2, hN1, hN2, h2ξ, h2B, hAa, hBb] at hbk
    simp only [mul_zero, zero_sub, zero_mul, add_zero, sub_zero, inner_neg_left,
      inner_smul_left, S.inner_φ_φ', hak.η_hOp, starRingEnd_apply, star_trivial] at hbk
    rw [S.inner_φ_left x (leviCivitaConnection I M S.ξ x a) b] at hbk
    linarith
  have hsymm : ∀ a b : TangentSpace I x, inner ℝ (hOp S x b) a = inner ℝ (hOp S x a) b := by
    intro a b
    have hφsymm : ∀ u v : TangentSpace I x,
        inner ℝ (hOp S x u) (S.φ x v) = inner ℝ (hOp S x v) (S.φ x u) := by
      intro u v
      have h1' := hmain u (S.φ x v)
      have h2' := hmain v (S.φ x u)
      have h3' : inner ℝ (leviCivitaConnection I M S.ξ x u) (S.φ x (S.φ x v)) =
          inner ℝ (leviCivitaConnection I M S.ξ x v) (S.φ x (S.φ x u)) := by
        rw [S.φ_apply_φ, S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right,
          S.inner_ξ_right, inner_add_right, inner_neg_right, inner_smul_right, S.inner_ξ_right,
          S.η_covDeriv_ξ, S.η_covDeriv_ξ, mul_zero, mul_zero, add_zero, add_zero,
          hak.inner_covDeriv_ξ_left x u v]
      have h4' : inner ℝ u (S.φ x (S.φ x v)) = inner ℝ v (S.φ x (S.φ x u)) := by
        rw [S.φ_apply_φ, S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right,
          S.inner_ξ_right, inner_add_right, inner_neg_right, inner_smul_right, S.inner_ξ_right,
          real_inner_comm u v, mul_comm (S.η x v) (S.η x u)]
      have h5' : inner ℝ (hOp S x (S.φ x v)) u = inner ℝ (hOp S x v) (S.φ x u) := by
        rw [hak.hOp_φ, inner_neg_left, real_inner_comm, S.inner_φ_right, real_inner_comm, neg_neg]
      have h6' : inner ℝ (hOp S x (S.φ x u)) v = inner ℝ (hOp S x u) (S.φ x v) := by
        rw [hak.hOp_φ, inner_neg_left, real_inner_comm, S.inner_φ_right, real_inner_comm, neg_neg]
      linarith
    have hs := hφsymm (S.φ x a) b
    rw [hak.hOp_φ, inner_neg_left, S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right,
      S.inner_ξ_right, hak.η_hOp, mul_zero, add_zero, S.inner_φ_φ', hak.η_hOp, zero_mul, sub_zero]
      at hs
    linarith
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv := hmain u (S.φ x v)
  rw [S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right, S.inner_ξ_right,
    S.η_covDeriv_ξ, mul_zero, add_zero, hsymm u (S.φ x v), S.inner_φ_right] at hv
  simp only [inner_sub_left, inner_neg_left, S.φ_apply_φ, inner_add_left, inner_smul_left,
    S.inner_ξ_left, inner_add_right, inner_neg_right, inner_smul_right, S.inner_ξ_right,
    starRingEnd_apply, star_trivial] at hv ⊢
  rw [mul_comm (S.η x v) (S.η x u)] at hv
  linarith

/-- Expanded formula $\nabla_u \xi = u - \eta(u)\xi - \phi(h u)$ on an almost Kenmotsu manifold. -/
theorem IsAlmostKenmotsu.covDeriv_ξ {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x - S.φ x (hOp S x u) := by
  rw [hak.covDeriv_ξ_neg_φ_sq x u, S.φ_apply_φ]
  module

/-- Formula $\nabla_u \xi = -\phi^2 u + h' u$ in terms of $h' = h \circ \phi$. -/
theorem IsAlmostKenmotsu.covDeriv_ξ_eq_add_hPrimeOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = -S.φ x (S.φ x u) + hPrimeOp S x u := by
  rw [hak.covDeriv_ξ_neg_φ_sq x u, hPrimeOp_apply, hak.hOp_φ]
  module

/-- Symmetry of the operator $h = \frac{1}{2}\mathcal{L}_\xi \phi$ with respect to the metric:
$\langle h u, v \rangle = \langle u, h v \rangle$. -/
theorem IsAlmostKenmotsu.inner_hOp_left {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u v : TangentSpace I x) :
    inner ℝ (hOp S x u) v = inner ℝ u (hOp S x v) := by
  have hsymm : inner ℝ (leviCivitaConnection I M S.ξ x (S.φ x u)) v =
      inner ℝ (leviCivitaConnection I M S.ξ x v) (S.φ x u) :=
    hak.inner_covDeriv_ξ_left x (S.φ x u) v
  rw [hak.covDeriv_ξ x (S.φ x u), hak.covDeriv_ξ x v] at hsymm
  simp only [S.η_φ, zero_smul, sub_zero, inner_sub_left, inner_smul_left, S.inner_ξ_left,
    hak.hOp_φ, map_neg, S.φ_apply_φ, hak.η_hOp, add_zero, neg_neg, real_inner_comm v (S.φ x u),
    mul_zero] at hsymm
  have h1 : inner ℝ (S.φ x (hOp S x v)) (S.φ x u) = inner ℝ (hOp S x v) u := by
    rw [S.inner_φ_φ', hak.η_hOp, zero_mul, sub_zero]
  rw [h1, real_inner_comm u (hOp S x v)] at hsymm
  linarith

/-- On any Riemannian manifold with $l = R(\cdot, \xi)\xi$, $l \xi = 0$. -/
theorem lOp_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    lOp S x (S.ξ x) = 0 := by
  rw [lOp_apply, (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply]

/-- Symmetry of the Jacobi operator $l = R(\cdot, \xi)\xi$:
$\langle l u, v \rangle = \langle u, l v \rangle$. -/
theorem inner_lOp_left (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ (lOp S x u) v = inner ℝ u (lOp S x v) := by
  rw [lOp_apply, lOp_apply]
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hskew1 := hmc.inner_curvatureTensor_eq_neg x u (S.ξ x) (S.ξ x) v
  have hskew2 := hmc.inner_curvatureTensor_eq_neg x v (S.ξ x) (S.ξ x) u
  have hswap := hmc.inner_curvatureTensor_swap_pairs ht x u (S.ξ x) v (S.ξ x)
  rw [real_inner_comm _ (S.ξ x)] at hskew1
  rw [real_inner_comm _ (S.ξ x)] at hskew2
  rw [real_inner_comm ((leviCivitaConnection I M).curvatureTensor x v (S.ξ x) (S.ξ x)) u]
  linarith

/-- Trace of $h$ vanishes: $\mathrm{tr}(h_x) = 0$. -/
theorem IsAlmostKenmotsu.trace_hOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (hOp S x) = 0 := by
  have hmul1 : (S.φ x).comp ((hOp S x).comp (S.φ x)) = hOp S x := by
    ext u
    simp only [LinearMap.comp_apply, hak.hOp_φ, map_neg, S.φ_apply_φ, hak.η_hOp, zero_smul,
      add_zero, neg_neg]
  have hmul2 : ((hOp S x).comp (S.φ x)).comp (S.φ x) = -(hOp S x) := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, map_add, map_neg,
      map_smul, hOp_ξ, smul_zero, add_zero]
  have hcomm : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp ((hOp S x).comp (S.φ x))) =
      LinearMap.trace ℝ (TangentSpace I x) (((hOp S x).comp (S.φ x)).comp (S.φ x)) :=
    LinearMap.trace_mul_comm (R := ℝ) (S.φ x) ((hOp S x).comp (S.φ x))
  have htr : LinearMap.trace ℝ (TangentSpace I x) (hOp S x) =
      -LinearMap.trace ℝ (TangentSpace I x) (hOp S x) := by
    calc
      LinearMap.trace ℝ (TangentSpace I x) (hOp S x)
        = LinearMap.trace ℝ (TangentSpace I x)
            ((S.φ x).comp ((hOp S x).comp (S.φ x))) := by rw [hmul1]
      _ = LinearMap.trace ℝ (TangentSpace I x)
            (((hOp S x).comp (S.φ x)).comp (S.φ x)) := hcomm
      _ = LinearMap.trace ℝ (TangentSpace I x) (-(hOp S x)) := by rw [hmul2]
      _ = -LinearMap.trace ℝ (TangentSpace I x) (hOp S x) := map_neg _ _
  linarith

/-- Trace of $h \circ \phi$ vanishes: $\mathrm{tr}(h_x \circ \phi_x) = 0$. -/
theorem IsAlmostKenmotsu.trace_hOp_comp_φ {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) = 0 := by
  have hanticomm : (hOp S x).comp (S.φ x) = -((S.φ x).comp (hOp S x)) := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, hak.hOp_φ]
  have hcomm : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) =
      LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) :=
    LinearMap.trace_mul_comm (R := ℝ) (S.φ x) (hOp S x)
  have htr : LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) =
      -LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) := by
    calc
      LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x))
        = LinearMap.trace ℝ (TangentSpace I x) (-((S.φ x).comp (hOp S x))) := by rw [hanticomm]
      _ = -LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) := map_neg _ _
      _ = -LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) := by rw [hcomm]
  linarith

/-- Trace of $\phi \circ h$ vanishes: $\mathrm{tr}(\phi_x \circ h_x) = 0$. -/
theorem IsAlmostKenmotsu.trace_φ_comp_hOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) = 0 := by
  have hcomm : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) =
      LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) :=
    LinearMap.trace_mul_comm (R := ℝ) (S.φ x) (hOp S x)
  rw [hcomm, hak.trace_hOp_comp_φ x]

/-- Trace of $h'$ vanishes: $\mathrm{tr}(h'_x) = 0$. -/
theorem IsAlmostKenmotsu.trace_hPrimeOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (hPrimeOp S x) = 0 :=
  hak.trace_hOp_comp_φ x

/-- Divergence of the characteristic vector field $\xi$ on an almost Kenmotsu manifold:
$\mathrm{div}(\xi)_x = \mathrm{finrank}(\mathbb{R}, T_x M) - 1$. -/
theorem IsAlmostKenmotsu.divergence_ξ {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) :
    divergence I S.ξ x = (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [divergence_eq_sum_inner I S.ξ x b]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      inner ℝ (leviCivitaConnection I M S.ξ x (b i)) (b i) =
        1 - S.η x (b i) * S.η x (b i) + inner ℝ (hPrimeOp S x (b i)) (b i) := by
    rw [hak.covDeriv_ξ_eq_add_hPrimeOp x (b i), inner_add_left, inner_neg_left, S.φ_apply_φ,
      inner_add_left, inner_neg_left, inner_smul_left, S.inner_ξ_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hη_sq : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), S.η x (b i) * S.η x (b i) = 1 := by
    have hξ : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        inner ℝ (S.ξ x) (b i) * inner ℝ (S.ξ x) (b i) = inner ℝ (S.ξ x) (S.ξ x) := by
      have h := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
      simpa [real_inner_comm] using h
    simp only [S.inner_ξ_left] at hξ
    rw [hξ, S.η_ξ]
  have htr_h' : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      inner ℝ (hPrimeOp S x (b i)) (b i) = 0 := by
    have htr := LinearMap.trace_eq_sum_inner (hPrimeOp S x) b
    rw [hak.trace_hPrimeOp x] at htr
    simpa [real_inner_comm] using htr.symm
  rw [hη_sq, htr_h', add_zero]

/-- On a $(2n + 1)$-dimensional almost Kenmotsu manifold, $\mathrm{div}(\xi)_x = 2n$. -/
theorem IsAlmostKenmotsu.divergence_ξ_of_finrank_eq_two_mul_add_one
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    divergence I S.ξ x = 2 * (n : ℝ) := by
  have htx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hak.divergence_ξ x, htx, hdim]
  push_cast
  ring

/-- **Curvature formula $R(X, Y)\xi$**: on an almost Kenmotsu manifold,
$$R(X, Y)\xi = \eta(X)(Y - \phi h Y) - \eta(Y)(X - \phi h X) + (\nabla_Y \phi h) X -
  (\nabla_X \phi h) Y.$$ -/
theorem IsAlmostKenmotsu.curvatureTensor_ξ {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (S.ξ x) =
      S.η x (X x) • (Y x - S.φ x (hOp S x (Y x))) -
        S.η x (Y x) • (X x - S.φ x (hOp S x (X x))) +
        covDerivEndo (I := I) (fun y ↦ (S.φ y).comp (hOp S y)) Y X x -
        covDerivEndo (I := I) (fun y ↦ (S.φ y).comp (hOp S y)) X Y x := by
  have hξc : CMDiff ∞ (T% S.ξ) := contMDiff_ξ' S
  have hR := (leviCivitaConnection I M).curvatureTensor_apply x hX hY hξc
  rw [hR, curvatureOperator_apply]
  have hcov_X : (fun y ↦ leviCivitaConnection I M S.ξ y (X y)) =
      (X - (fun y ↦ S.η y (X y)) • S.ξ) - fun y ↦ S.φ y (hOp S y (X y)) :=
    funext fun y ↦ hak.covDeriv_ξ y (X y)
  have hcov_Y : (fun y ↦ leviCivitaConnection I M S.ξ y (Y y)) =
      (Y - (fun y ↦ S.η y (Y y)) • S.ξ) - fun y ↦ S.φ y (hOp S y (Y y)) :=
    funext fun y ↦ hak.covDeriv_ξ y (Y y)
  have hCD := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hηXd := S.contMDiff_η_apply hX
  have hηYd := S.contMDiff_η_apply hY
  have hφhX : CMDiff ∞ (T% fun y ↦ S.φ y (hOp S y (X y))) := contMDiff_φ_hOp_apply S hX
  have hφhY : CMDiff ∞ (T% fun y ↦ S.φ y (hOp S y (Y y))) := contMDiff_φ_hOp_apply S hY
  have hηX_ξ : CMDiff ∞ (T% ((fun y ↦ S.η y (X y)) • S.ξ)) := hηXd.smul_section hξc
  have hηY_ξ : CMDiff ∞ (T% ((fun y ↦ S.η y (Y y)) • S.ξ)) := hηYd.smul_section hξc
  have hdXY : leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M S.ξ y (Y y)) x (X x) =
      leviCivitaConnection I M Y x (X x) -
        (mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) • S.ξ x +
          S.η x (Y x) • leviCivitaConnection I M S.ξ x (X x)) -
        leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (Y y))) x (X x) := by
    rw [hcov_Y,
      hCD.sub ((hY.sub_section hηY_ξ).contMDiffAt.mdifferentiableAt (by simp))
        (hφhY.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      sub_apply,
      hCD.sub (hY.contMDiffAt.mdifferentiableAt (by simp))
        (hηY_ξ.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      sub_apply,
      hCD.leibniz (S.mdifferentiableAt_ξ x) (hηYd.contMDiffAt.mdifferentiableAt (by simp))
        (Set.mem_univ x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    simp only [add_comm (S.η x (Y x) • leviCivitaConnection I M S.ξ x (X x))]
  have hdYX : leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M S.ξ y (X y)) x (Y x) =
      leviCivitaConnection I M X x (Y x) -
        (mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) • S.ξ x +
          S.η x (X x) • leviCivitaConnection I M S.ξ x (Y x)) -
        leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (X y))) x (Y x) := by
    rw [hcov_X,
      hCD.sub ((hX.sub_section hηX_ξ).contMDiffAt.mdifferentiableAt (by simp))
        (hφhX.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      sub_apply,
      hCD.sub (hX.contMDiffAt.mdifferentiableAt (by simp))
        (hηX_ξ.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      sub_apply,
      hCD.leibniz (S.mdifferentiableAt_ξ x) (hηXd.contMDiffAt.mdifferentiableAt (by simp))
        (Set.mem_univ x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    simp only [add_comm (S.η x (X x) • leviCivitaConnection I M S.ξ x (Y x))]
  have hbr : mlieBracket I X Y x =
      leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) :=
    (leviCivita_torsion_free' (hX.contMDiffAt.mdifferentiableAt (by simp))
      (hY.contMDiffAt.mdifferentiableAt (by simp))).symm
  have hdη : mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x) = 0 := by
    rw [← S.twoDEta_def, ← S.two_mul_extDerivEta, hak.1 hX hY x, mul_zero]
  have hη_br : mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) =
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) +
        S.η x (leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x)) := by
    rw [← hbr]
    linarith
  rw [hdXY, hdYX, hak.covDeriv_ξ x (mlieBracket I X Y x), hbr, hak.covDeriv_ξ x (X x),
    hak.covDeriv_ξ x (Y x), covDerivEndo_def, covDerivEndo_def, hη_br]
  simp only [LinearMap.comp_apply, map_sub, smul_sub, add_smul, sub_smul]
  module

/-- **Curvature–operator identity**: on an almost Kenmotsu manifold,
$$(\phi \circ l \circ \phi - l)(u) = 2(h^2 - \phi^2)(u).$$ -/
theorem IsAlmostKenmotsu.φ_lOp_φ_sub_lOp_apply {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    S.φ x (lOp S x (S.φ x u)) - lOp S x u =
      (2 : ℝ) • (hOp S x (hOp S x u) - S.φ x (S.φ x u)) := by
  obtain ⟨U, hU, hUu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hU' : CMDiff ∞ (T% U) := hU
  have hφU : CMDiff ∞ (T% fun y ↦ S.φ y (U y)) := contMDiff_φ_apply' S hU'
  have hl_formula : ∀ {V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% V) →
      lOp S x (V x) =
        S.φ x (S.φ x (V x)) + (2 : ℝ) • S.φ x (hOp S x (V x)) -
          hOp S x (hOp S x (V x)) +
          covDerivEndo (I := I) (fun y ↦ (S.φ y).comp (hOp S y)) S.ξ V x := by
    intro V hV
    have hskew : lOp S x (V x) =
        -((leviCivitaConnection I M).curvatureTensor x (S.ξ x) (V x) (S.ξ x)) := by
      rw [lOp_apply, (leviCivitaConnection I M).curvatureTensor_antisymm x (V x) (S.ξ x),
        LinearMap.neg_apply]
    rw [hskew, hak.curvatureTensor_ξ (contMDiff_ξ' S) hV x, S.η_ξ, one_smul, hOp_ξ,
      map_zero, sub_zero]
    have hcov_V_ξ :
        covDerivEndo (I := I) (fun y ↦ (S.φ y).comp (hOp S y)) V S.ξ x =
          -S.φ x (hOp S x (V x)) + hOp S x (hOp S x (V x)) := by
      rw [covDerivEndo_def]
      have h0 : (fun y ↦ ((S.φ y).comp (hOp S y)) (S.ξ y)) = 0 := by
        funext y
        simp only [LinearMap.comp_apply, hOp_ξ, map_zero, Pi.zero_apply]
      rw [h0,
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
          (Set.mem_univ x),
        zero_apply, zero_sub, LinearMap.comp_apply, hak.covDeriv_ξ x (V x)]
      simp only [map_sub, map_smul, hOp_ξ, smul_zero, sub_zero, hak.hOp_φ,
        map_neg, S.φ_apply_φ, hak.η_hOp, zero_smul, add_zero, neg_neg]
      module
    rw [hcov_V_ξ, S.φ_apply_φ]
    module
  have hcov_comm : S.φ x (covDerivEndo (I := I) (fun y ↦ (S.φ y).comp (hOp S y)) S.ξ
      (fun y ↦ S.φ y (U y)) x) =
      covDerivEndo (I := I) (fun y ↦ (S.φ y).comp (hOp S y)) S.ξ U x := by
    rw [covDerivEndo_def, covDerivEndo_def]
    have hφξ_U : leviCivitaConnection I M (fun y ↦ S.φ y (U y)) x (S.ξ x) =
        S.φ x (leviCivitaConnection I M U x (S.ξ x)) := by
      have h0 := hak.covDerivPhi_ξ hU' x
      rw [S.covDerivPhi_def] at h0
      exact sub_eq_zero.mp h0
    have hφξ_hU : S.φ x (leviCivitaConnection I M (fun y ↦ hOp S y (U y)) x (S.ξ x)) =
        leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (U y))) x (S.ξ x) := by
      have h0 := hak.covDerivPhi_ξ (contMDiff_hOp_apply S hU') x
      rw [S.covDerivPhi_def] at h0
      exact (sub_eq_zero.mp h0).symm
    simp only [LinearMap.comp_apply, hφξ_U, hak.hOp_φ, map_neg, S.φ_apply_φ, hak.η_hOp,
      zero_smul, add_zero, neg_neg, map_sub, hφξ_hU]
  have hlu := hl_formula hU'
  have hlφu := hl_formula hφU
  rw [hUu] at hlu hlφu
  have hφh : S.φ x (hOp S x (S.φ x u)) = hOp S x u := by
    rw [hak.hOp_φ, map_neg, S.φ_apply_φ, hak.η_hOp, zero_smul, add_zero, neg_neg]
  have hφh2 : S.φ x (hOp S x (hOp S x (S.φ x u))) = -hOp S x (hOp S x u) := by
    rw [hak.hOp_φ, map_neg, hak.hOp_φ, neg_neg, S.φ_apply_φ, hak.η_hOp, zero_smul, add_zero]
  have hφ4 : S.φ x (S.φ x (S.φ x (S.φ x u))) = -S.φ x (S.φ x u) := by
    rw [S.φ_apply_φ x (S.φ x (S.φ x u)), S.η_φ, zero_smul, add_zero]
  have hφ_hOp_smul : S.φ x ((2 : ℝ) • S.φ x (hOp S x (S.φ x u))) =
      (2 : ℝ) • S.φ x (hOp S x u) := by
    rw [map_smul, hφh]
  rw [hlφu, hlu, map_add, map_sub, map_add, hφ4, hφ_hOp_smul, hφh2, hcov_comm]
  module

/-- Endomorphism form of `φ ∘ l ∘ φ - l = 2 (h² - φ²)`. -/
theorem IsAlmostKenmotsu.φ_comp_lOp_comp_φ_sub_lOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) :
    (S.φ x).comp ((lOp S x).comp (S.φ x)) - lOp S x =
      (2 : ℝ) • ((hOp S x).comp (hOp S x) - (S.φ x).comp (S.φ x)) := by
  ext u
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  exact hak.φ_lOp_φ_sub_lOp_apply x u

/-- Symmetry of $h' = h \circ \phi$: $\langle h' u, v \rangle = \langle u, h' v \rangle$. -/
theorem IsAlmostKenmotsu.inner_hPrimeOp_left {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u v : TangentSpace I x) :
    inner ℝ (hPrimeOp S x u) v = inner ℝ u (hPrimeOp S x v) := by
  rw [hPrimeOp_apply, hPrimeOp_apply, hak.inner_hOp_left, hak.hOp_φ, inner_neg_right,
    S.inner_φ_right, neg_neg]

/-- Symmetry of $\phi \circ h$ on an almost Kenmotsu manifold:
$\langle \phi(h u), v \rangle = \langle u, \phi(h v) \rangle$. -/
theorem IsAlmostKenmotsu.inner_φ_hOp_left {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x (hOp S x u)) v = inner ℝ u (S.φ x (hOp S x v)) := by
  rw [hak.φ_hOp, hak.φ_hOp, ← hPrimeOp_apply, ← hPrimeOp_apply, inner_neg_left,
    inner_neg_right, hak.inner_hPrimeOp_left]

/-- Anticommutation $h'(\phi u) + \phi(h' u) = 0$. -/
theorem IsAlmostKenmotsu.hPrimeOp_comp_φ_add_φ_comp_hPrimeOp {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    hPrimeOp S x (S.φ x u) + S.φ x (hPrimeOp S x u) = 0 := by
  simp only [hPrimeOp_apply, hak.hOp_φ, map_neg]
  abel

/-- Annihilation $h' \xi = 0$. -/
theorem hPrimeOp_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    hPrimeOp S x (S.ξ x) = 0 := by
  simp [hPrimeOp_apply, S.φ_ξ]

/-- Equivalence $h = 0 \iff h' = 0$ at any point $x$ of an almost contact metric manifold. -/
theorem hOp_eq_zero_iff_hPrimeOp_eq_zero (S : AlmostContactMetricStructure I M) (x : M) :
    hOp S x = 0 ↔ hPrimeOp S x = 0 := by
  constructor
  · intro hh
    ext u
    simp [hPrimeOp_apply, hh]
  · intro hh'
    ext u
    have h0 := congrArg (fun f ↦ f (S.φ x u)) hh'
    simp only [hPrimeOp_apply, LinearMap.zero_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
      hOp_ξ, smul_zero, add_zero, neg_eq_zero] at h0
    exact h0

/-- On any Kenmotsu manifold, $h = 0$. -/
theorem IsKenmotsu.hOp_eq_zero {S : AlmostContactMetricStructure I M}
    (hk : IsKenmotsu S) (x : M) :
    hOp S x = 0 := by
  ext u
  obtain ⟨U, hU, hUu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hU' : CMDiff ∞ (T% U) := hU
  rw [← hUu, hOp_apply_eq_covDerivPhi S hU' x, hk.1.covDerivPhi_ξ hU' x,
    hk.covDeriv_ξ x (S.φ x (U x)), hk.covDeriv_ξ x (U x), S.η_φ, zero_smul, sub_zero,
    map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero, LinearMap.zero_apply]
  module

/-- Identity $h'^2 = h^2$ on an almost Kenmotsu manifold. -/
theorem IsAlmostKenmotsu.hPrimeOp_sq_eq_hOp_sq {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) :
    (hPrimeOp S x).comp (hPrimeOp S x) = (hOp S x).comp (hOp S x) := by
  ext u
  simp only [LinearMap.comp_apply, hPrimeOp_apply, hak.hOp_φ, map_neg, S.φ_apply_φ, hak.η_hOp,
    zero_smul, add_zero, neg_neg]

/-- Equivalence $h'^2 = \alpha \phi^2 \iff h^2 = \alpha \phi^2$ on an almost Kenmotsu manifold. -/
theorem IsAlmostKenmotsu.hPrimeOp_sq_eq_iff_hOp_sq_eq {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (α : ℝ) :
    (hPrimeOp S x).comp (hPrimeOp S x) = α • (S.φ x).comp (S.φ x) ↔
      (hOp S x).comp (hOp S x) = α • (S.φ x).comp (S.φ x) := by
  rw [hak.hPrimeOp_sq_eq_hOp_sq x]

/-- Equivalence $h'^2 = (k + 1)\phi^2 \iff h^2 = (k + 1)\phi^2$ on an almost Kenmotsu manifold. -/
theorem IsAlmostKenmotsu.hPrimeOp_sq_eq_add_one_iff_hOp_sq_eq_add_one
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) (x : M) (k : ℝ) :
    (hPrimeOp S x).comp (hPrimeOp S x) = (k + 1) • (S.φ x).comp (S.φ x) ↔
      (hOp S x).comp (hOp S x) = (k + 1) • (S.φ x).comp (S.φ x) :=
  hak.hPrimeOp_sq_eq_iff_hOp_sq_eq x (k + 1)

end AlmostKenmotsuIdentities

/-! ### 3. Three-Dimensional Characterization ($h = 0 \iff$ Kenmotsu) -/

section DimensionThree

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem normalityTensor_eq_zero_ξ_left {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (hh0 : ∀ x : M, hOp S x = 0)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.normalityTensor S.ξ Y x = 0 := by
  have hφξ : (fun y : M ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  have hηY : S.twoDEta (fun y ↦ S.ξ y) Y x = 0 := by
    rw [← S.two_mul_extDerivEta]
    have h0 := hak.1 S.contMDiff_ξ hY x
    change S.extDerivEta (fun y ↦ S.ξ y) Y x = 0 at h0
    rw [h0, mul_zero]
  have h0 : CMDiff ∞ (T% (0 : Π y : M, TangentSpace I y)) := contMDiff_zero_section
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hbr0 : mlieBracket I (0 : Π y : M, TangentSpace I y) (fun y ↦ S.φ y (Y y)) x = 0 := by
    rw [mlieBracket_swap_apply (V := 0) (W := fun y ↦ S.φ y (Y y)),
      ← leviCivita_torsion_free' (hφY.contMDiffAt.mdifferentiableAt (by simp))
        (h0.contMDiffAt.mdifferentiableAt (by simp)),
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
        (Set.mem_univ x),
      zero_apply, Pi.zero_apply, map_zero, sub_self, neg_zero]
  have hbr1 : mlieBracket I (0 : Π y : M, TangentSpace I y) Y x = 0 := by
    rw [mlieBracket_swap_apply (V := 0) (W := Y),
      ← leviCivita_torsion_free' (hY.contMDiffAt.mdifferentiableAt (by simp))
        (h0.contMDiffAt.mdifferentiableAt (by simp)),
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
        (Set.mem_univ x),
      zero_apply, Pi.zero_apply, map_zero, sub_self, neg_zero]
  change S.normalityTensor (fun y ↦ S.ξ y) Y x = 0
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, hφξ, hbr0, hbr1, map_zero, sub_zero,
    hηY, zero_smul, add_zero, zero_add]
  have h2 := congrArg (fun v ↦ (-2 : ℝ) • S.φ x v) (hOp_apply_eq_lieDeriv S hY x)
  rw [hh0 x, LinearMap.zero_apply, map_zero, smul_zero, map_smul, smul_smul,
    show (-2 : ℝ) * (1 / 2 : ℝ) = -1 by norm_num, neg_one_smul] at h2
  have h2' : (S.φ x) (mlieBracket I (fun y ↦ S.ξ y) (fun y ↦ S.φ y (Y y)) x) =
      (S.φ x) (S.φ x (mlieBracket I (fun y ↦ S.ξ y) Y x)) := by
    have hsub := neg_eq_zero.mp h2.symm
    rw [map_sub] at hsub
    exact sub_eq_zero.mp hsub
  rw [h2', sub_self]

omit [T2Space M] in
private theorem normalityTensor_horiz_phi {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) {E_f : Π x : M, TangentSpace I x} (hE : CMDiff ∞ (T% E_f))
    (hED : ∀ y : M, S.η y (E_f y) = 0) (x : M) :
    S.normalityTensor E_f (fun y ↦ S.φ y (E_f y)) x = 0 := by
  have hφE : CMDiff ∞ (T% fun y ↦ S.φ y (E_f y)) := S.contMDiff_φ_apply hE
  have hφ2 : (fun y ↦ S.φ y (S.φ y (E_f y))) = -E_f := by
    funext y; simp [S.φ_apply_φ, hED y]
  have hbr_neg : mlieBracket I (fun y ↦ S.φ y (E_f y)) (-E_f) x =
      mlieBracket I E_f (fun y ↦ S.φ y (E_f y)) x := by
    rw [VectorField.mlieBracket_neg_right, mlieBracket_swap_apply (V := E_f)]
  have hbr_neg2 : mlieBracket I E_f (-E_f) x = 0 := by
    rw [VectorField.mlieBracket_neg_right, ← leviCivita_torsion_free'
        (hE.contMDiffAt.mdifferentiableAt (by simp)) (hE.contMDiffAt.mdifferentiableAt (by simp)),
      sub_self, neg_zero]
  have hbr_φE_self : mlieBracket I (fun y ↦ S.φ y (E_f y)) (fun y ↦ S.φ y (E_f y)) x = 0 := by
    rw [← leviCivita_torsion_free' (hφE.contMDiffAt.mdifferentiableAt (by simp))
        (hφE.contMDiffAt.mdifferentiableAt (by simp)), sub_self]
  have hdη : 2 * S.extDerivEta E_f (fun y ↦ S.φ y (E_f y)) x = 0 := by
    rw [hak.1 hE hφE x, mul_zero]
  rw [S.two_mul_extDerivEta, S.twoDEta_def] at hdη
  have h1 : (fun y ↦ S.η y (E_f y)) = fun _ ↦ (0 : ℝ) := funext hED
  have h2 : (fun y ↦ S.η y (S.φ y (E_f y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_φ y (E_f y)
  rw [h1, h2, mvfderiv_const] at hdη
  simp only [zero_apply, sub_zero, zero_sub, neg_eq_zero] at hdη
  have h2' : S.twoDEta E_f (fun y ↦ S.φ y (E_f y)) x = 0 := by
    rw [← S.two_mul_extDerivEta, hak.1 hE hφE x, mul_zero]
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, hφ2, hbr_neg, hbr_φE_self,
    map_zero, sub_zero, hbr_neg2, map_zero, sub_zero, h2', zero_smul, add_zero, S.φ_apply_φ,
    hdη, zero_smul, add_zero]
  abel

omit [T2Space M] in
private theorem normalityTensor_smul_left {S : AlmostContactMetricStructure I M}
    {X Y : Π x : M, TangentSpace I x} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.normalityTensor (f • X) Y x = f x • S.normalityTensor X Y x := by
  have h_leib : ∀ (U V : Π y : M, TangentSpace I y) (g : M → ℝ),
      ContMDiff I 𝓘(ℝ) ∞ g → CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
        mlieBracket I (g • U) V x =
          g x • mlieBracket I U V x - mvfderiv I g x (V x) • U x := by
    intro U V g hg hU hV
    have hCD := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
    rw [← leviCivita_torsion_free'
        ((hg.smul_section hU).contMDiffAt.mdifferentiableAt (by simp))
        (hV.contMDiffAt.mdifferentiableAt (by simp)),
      ← leviCivita_torsion_free' (hU.contMDiffAt.mdifferentiableAt (by simp))
        (hV.contMDiffAt.mdifferentiableAt (by simp)),
      hCD.leibniz (hU.contMDiffAt.mdifferentiableAt (by simp))
        (hg.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply', map_smul]
    module
  have hφ : (fun y ↦ S.φ y ((f • X) y)) = f • (fun y ↦ S.φ y (X y)) :=
    funext fun y ↦ map_smul (S.φ y) (f y) (X y)
  have hφX := S.contMDiff_φ_apply hX
  have hφY := S.contMDiff_φ_apply hY
  have hηf : (fun y ↦ S.η y ((f • X) y)) = f * (fun y ↦ S.η y (X y)) :=
    funext fun y ↦ map_smul (S.η y) (f y) (X y)
  have hfd : MDiffAt f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hηXd := S.mdifferentiableAt_η_apply hX x
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def, hφ,
    h_leib (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) f hf hφX hφY,
    h_leib X Y f hf hX hY,
    h_leib (fun y ↦ S.φ y (X y)) Y f hf hφX hY,
    h_leib X (fun y ↦ S.φ y (Y y)) f hf hX hφY,
    hηf, mvfderiv_mul hfd hηXd]
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def]
  simp only [Pi.smul_apply', add_apply, smul_apply, smul_eq_mul, map_sub, map_smul,
    S.φ_apply_φ, sub_smul, add_smul, smul_sub, smul_add, smul_smul]
  module

omit [T2Space M] in
private theorem normalityTensor_add_left {S : AlmostContactMetricStructure I M}
    {X₁ X₂ Y : Π x : M, TangentSpace I x}
    (hX₁ : CMDiff ∞ (T% X₁)) (hX₂ : CMDiff ∞ (T% X₂)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.normalityTensor (X₁ + X₂) Y x =
      S.normalityTensor X₁ Y x + S.normalityTensor X₂ Y x := by
  have h_add : ∀ (U₁ U₂ V : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% U₁) → CMDiff ∞ (T% U₂) → CMDiff ∞ (T% V) →
        mlieBracket I (U₁ + U₂) V x = mlieBracket I U₁ V x + mlieBracket I U₂ V x := by
    intro U₁ U₂ V hU₁ hU₂ hV
    have hCD := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
    rw [← leviCivita_torsion_free'
        ((hU₁.add_section hU₂).contMDiffAt.mdifferentiableAt (by simp))
        (hV.contMDiffAt.mdifferentiableAt (by simp)),
      ← leviCivita_torsion_free' (hU₁.contMDiffAt.mdifferentiableAt (by simp))
        (hV.contMDiffAt.mdifferentiableAt (by simp)),
      ← leviCivita_torsion_free' (hU₂.contMDiffAt.mdifferentiableAt (by simp))
        (hV.contMDiffAt.mdifferentiableAt (by simp)),
      hCD.add (hU₁.contMDiffAt.mdifferentiableAt (by simp))
        (hU₂.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      add_apply, Pi.add_apply, map_add]
    abel
  have hφ : (fun y ↦ S.φ y ((X₁ + X₂) y)) =
      (fun y ↦ S.φ y (X₁ y)) + (fun y ↦ S.φ y (X₂ y)) :=
    funext fun y ↦ map_add (S.φ y) (X₁ y) (X₂ y)
  have hφX₁ := S.contMDiff_φ_apply hX₁
  have hφX₂ := S.contMDiff_φ_apply hX₂
  have hφY := S.contMDiff_φ_apply hY
  have hη : (fun y ↦ S.η y ((X₁ + X₂) y)) =
      (fun y ↦ S.η y (X₁ y)) + (fun y ↦ S.η y (X₂ y)) :=
    funext fun y ↦ map_add (S.η y) (X₁ y) (X₂ y)
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def, hφ,
    h_add (fun y ↦ S.φ y (X₁ y)) (fun y ↦ S.φ y (X₂ y)) (fun y ↦ S.φ y (Y y)) hφX₁ hφX₂ hφY,
    h_add X₁ X₂ Y hX₁ hX₂ hY,
    h_add (fun y ↦ S.φ y (X₁ y)) (fun y ↦ S.φ y (X₂ y)) Y hφX₁ hφX₂ hY,
    h_add X₁ X₂ (fun y ↦ S.φ y (Y y)) hX₁ hX₂ hφY,
    hη, mvfderiv_add (S.mdifferentiableAt_η_apply hX₁ x) (S.mdifferentiableAt_η_apply hX₂ x)]
  simp only [Pi.add_apply, add_apply, map_add, sub_add, sub_sub]
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def,
    S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def]
  module

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem normalityTensor_swap {S : AlmostContactMetricStructure I M}
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.normalityTensor X Y x = -S.normalityTensor Y X x := by
  rw [S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def,
    S.normalityTensor_def, S.nijenhuisTorsion_def, S.twoDEta_def,
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (X y)) (W := fun y ↦ S.φ y (Y y)),
    mlieBracket_swap_apply (V := X) (W := Y),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (X y)) (W := Y),
    mlieBracket_swap_apply (V := X) (W := fun y ↦ S.φ y (Y y))]
  simp only [map_neg]
  module

private theorem normalityTensor_eq_of_eq {S : AlmostContactMetricStructure I M}
    {X₁ X₂ Y₁ Y₂ : Π x : M, TangentSpace I x}
    (hX₁ : CMDiff ∞ (T% X₁)) (hX₂ : CMDiff ∞ (T% X₂))
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂))
    (x : M) (hXx : X₁ x = X₂ x) (hYx : Y₁ x = Y₂ x) :
    S.normalityTensor X₁ Y₁ x = S.normalityTensor X₂ Y₂ x := by
  have h1 : S.normalityTensor X₁ Y₁ x = S.normalityTensor X₂ Y₁ x :=
    eq_of_contMDiff_tensorial (I := I) (G := E) (W := TangentSpace I)
      (Φ := fun U ↦ S.normalityTensor U Y₁ x) x
      (fun {U V} hU hV ↦ normalityTensor_add_left hU hV hY₁ x)
      (fun {f U} hf hU ↦ normalityTensor_smul_left hf hU hY₁ x) hX₁ hX₂ hXx
  have h2 : S.normalityTensor X₂ Y₁ x = S.normalityTensor X₂ Y₂ x := by
    rw [normalityTensor_swap X₂ Y₁ x, normalityTensor_swap X₂ Y₂ x]
    congr 1
    exact eq_of_contMDiff_tensorial (I := I) (G := E) (W := TangentSpace I)
      (Φ := fun V ↦ S.normalityTensor V X₂ x) x
      (fun {U V} hU hV ↦ normalityTensor_add_left hU hV hX₂ x)
      (fun {f U} hf hU ↦ normalityTensor_smul_left hf hU hX₂ x) hY₁ hY₂ hYx
  exact h1.trans h2

/-- In dimension $3$ (`Module.finrank ℝ E = 3`), an almost Kenmotsu manifold is Kenmotsu if and
only if $h = 0$ identically. Note: for higher dimensions $2n + 1 \ge 5$, non-normal almost
Kenmotsu manifolds with $h = 0$ exist, so the $\dim M = 3$ hypothesis is essential. -/
theorem isKenmotsu_iff_hOp_eq_zero_of_finrank_eq_three
    (hdim : Module.finrank ℝ E = 3) (S : AlmostContactMetricStructure I M)
    (hak : IsAlmostKenmotsu S) :
    IsKenmotsu S ↔ ∀ x : M, hOp S x = 0 := by
  refine ⟨fun hk x ↦ hk.hOp_eq_zero x, fun hh0 ↦ ⟨hak, ?_⟩⟩
  intro X Y hX hY x
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  have hker_dim : Module.finrank ℝ (contactDistribution S x) = 2 := by
    have hker := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hrange : LinearMap.range (S.η x) = ⊤ :=
      eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩
    rw [hrange, finrank_top, Module.finrank_self, hfin] at hker
    change 1 + Module.finrank ℝ (contactDistribution S x) = 3 at hker
    omega
  have hker_pos : 0 < Module.finrank ℝ (contactDistribution S x) := by omega
  have hne_bot : contactDistribution S x ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨e₀, he₀D, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨e, he_norm, heD⟩ :
      ∃ e : TangentSpace I x, ‖e‖ = 1 ∧ e ∈ contactDistribution S x := by
    refine ⟨‖e₀‖⁻¹ • e₀, ?_, Submodule.smul_mem _ _ he₀D⟩
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne)
  have heη : S.η x e = 0 := (mem_contactDistribution_iff S x e).mp heD
  have hφeη : S.η x (S.φ x e) = 0 := S.η_φ x e
  have hφe_norm : ‖S.φ x e‖ = 1 := by
    have hsq : inner ℝ (S.φ x e) (S.φ x e) = 1 := by
      rw [S.inner_φ_φ', heη, mul_zero, sub_zero, real_inner_self_eq_norm_sq, he_norm, one_pow]
    rw [real_inner_self_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (S.φ x e)]
  have he_orth : inner ℝ e (S.φ x e) = 0 := by
    have h := S.inner_φ_left x e e; rw [real_inner_comm] at h; linarith
  have he_orth' : inner ℝ (S.φ x e) e = 0 := by rwa [real_inner_comm]
  have hlin : LinearIndependent ℝ ![e, S.φ x e] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    have hc1 := congrArg (fun v ↦ inner ℝ v e) hc
    have hc2 := congrArg (fun v ↦ inner ℝ v (S.φ x e)) hc
    simp only [inner_zero_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he_norm, hφe_norm, one_pow, mul_one, he_orth, he_orth',
      mul_zero, add_zero, zero_add] at hc1 hc2
    fin_cases i <;> [exact hc1; exact hc2]
  have hbasis_D : ∃ (a₁ b₁ a₂ b₂ : ℝ),
      X x - S.η x (X x) • S.ξ x = a₁ • e + b₁ • S.φ x e ∧
      Y x - S.η x (Y x) • S.ξ x = a₂ • e + b₂ • S.φ x e := by
    have hsub : Submodule.span ℝ {e, S.φ x e} = contactDistribution S x := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl
        · exact heD
        · exact (mem_contactDistribution_iff S x (S.φ x e)).mpr hφeη
      · have hs : {e, S.φ x e} = Set.range ![e, S.φ x e] := by
          ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
            Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
        rw [hs, finrank_span_eq_card hlin, Fintype.card_fin, hker_dim]
    have hXD : X x - S.η x (X x) • S.ξ x ∈ contactDistribution S x := by
      simp [mem_contactDistribution_iff]
    have hYD : Y x - S.η x (Y x) • S.ξ x ∈ contactDistribution S x := by
      simp [mem_contactDistribution_iff]
    rw [← hsub, Submodule.mem_span_pair] at hXD hYD
    rcases hXD with ⟨a₁, b₁, hXeq⟩; rcases hYD with ⟨a₂, b₂, hYeq⟩
    exact ⟨a₁, b₁, a₂, b₂, hXeq.symm, hYeq.symm⟩
  rcases hbasis_D with ⟨a₁, b₁, a₂, b₂, hXeq, hYeq⟩
  have hξc : CMDiff ∞ (T% S.ξ) := contMDiff_ξ' S
  obtain ⟨E₀, hE₀, hE₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ e
  have hE₀' : CMDiff ∞ (T% E₀) := hE₀
  let Eh : Π y : M, TangentSpace I y := fun y ↦ E₀ y - S.η y (E₀ y) • S.ξ y
  have hEh : CMDiff ∞ (T% Eh) :=
    hE₀'.sub_section ((S.contMDiff_η_apply hE₀').smul_section hξc)
  have hEhD : ∀ y : M, S.η y (Eh y) = 0 := fun y ↦ by simp [Eh]
  have hEhx : Eh x = e := by simp [Eh, hE₀x, heη]
  let φEh : Π y : M, TangentSpace I y := fun y ↦ S.φ y (Eh y)
  have hφEh : CMDiff ∞ (T% φEh) := contMDiff_φ_apply' S hEh
  have hφEhx : φEh x = S.φ x e := by simp [φEh, hEhx]
  have hN_Eh : S.normalityTensor Eh φEh x = 0 := normalityTensor_horiz_phi hak hEh hEhD x
  have hN_φEh_Eh : S.normalityTensor φEh Eh x = 0 := by rw [normalityTensor_swap, hN_Eh, neg_zero]
  have hN_self : ∀ U : Π y : M, TangentSpace I y, S.normalityTensor U U x = 0 := fun U ↦ by
    have h2 : (2 : ℝ) • S.normalityTensor U U x = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (normalityTensor_swap U U x)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  let X' : Π y : M, TangentSpace I y :=
    (fun _ : M ↦ S.η x (X x)) • S.ξ + ((fun _ : M ↦ a₁) • Eh + (fun _ : M ↦ b₁) • φEh)
  let Y' : Π y : M, TangentSpace I y :=
    (fun _ : M ↦ S.η x (Y x)) • S.ξ + ((fun _ : M ↦ a₂) • Eh + (fun _ : M ↦ b₂) • φEh)
  have hX' : CMDiff ∞ (T% X') :=
    ((contMDiff_const (c := S.η x (X x))).smul_section hξc).add_section
      (((contMDiff_const (c := a₁)).smul_section hEh).add_section
        ((contMDiff_const (c := b₁)).smul_section hφEh))
  have hY' : CMDiff ∞ (T% Y') :=
    ((contMDiff_const (c := S.η x (Y x))).smul_section hξc).add_section
      (((contMDiff_const (c := a₂)).smul_section hEh).add_section
        ((contMDiff_const (c := b₂)).smul_section hφEh))
  have hXx' : X x = X' x := by
    simp only [X', Pi.add_apply, Pi.smul_apply', hEhx, hφEhx]
    rw [← hXeq]; module
  have hYx' : Y x = Y' x := by
    simp only [Y', Pi.add_apply, Pi.smul_apply', hEhx, hφEhx]
    rw [← hYeq]; module
  rw [normalityTensor_eq_of_eq hX hX' hY hY' x hXx' hYx']
  have hN_lin_right : ∀ {U : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) →
      S.normalityTensor U S.ξ x = 0 → S.normalityTensor U Eh x = 0 →
      S.normalityTensor U φEh x = 0 → S.normalityTensor U Y' x = 0 := by
    intro U hU hξ h1 h2
    rw [normalityTensor_swap U Y' x]
    have hsum := normalityTensor_add_left (S := S)
      ((contMDiff_const (c := S.η x (Y x))).smul_section hξc)
      (((contMDiff_const (c := a₂)).smul_section hEh).add_section
        ((contMDiff_const (c := b₂)).smul_section hφEh)) hU x
    have hsum2 := normalityTensor_add_left (S := S)
      ((contMDiff_const (c := a₂)).smul_section hEh)
      ((contMDiff_const (c := b₂)).smul_section hφEh) hU x
    have hs0 := normalityTensor_smul_left (S := S) (contMDiff_const (c := S.η x (Y x))) hξc hU x
    have hs1 := normalityTensor_smul_left (S := S) (contMDiff_const (c := a₂)) hEh hU x
    have hs2 := normalityTensor_smul_left (S := S) (contMDiff_const (c := b₂)) hφEh hU x
    rw [normalityTensor_swap S.ξ U x, hξ, neg_zero, smul_zero] at hs0
    rw [normalityTensor_swap Eh U x, h1, neg_zero, smul_zero] at hs1
    rw [normalityTensor_swap φEh U x, h2, neg_zero, smul_zero] at hs2
    rw [hs1, hs2, add_zero] at hsum2
    rw [hs0, hsum2, add_zero] at hsum
    change -S.normalityTensor Y' U x = 0
    rw [hsum, neg_zero]
  have hξ_Y' : S.normalityTensor S.ξ Y' x = 0 :=
    hN_lin_right hξc (normalityTensor_eq_zero_ξ_left hak hh0 hξc x)
      (normalityTensor_eq_zero_ξ_left hak hh0 hEh x)
      (normalityTensor_eq_zero_ξ_left hak hh0 hφEh x)
  have hEh_Y' : S.normalityTensor Eh Y' x = 0 :=
    hN_lin_right hEh
      (by rw [normalityTensor_swap Eh S.ξ x, normalityTensor_eq_zero_ξ_left hak hh0 hEh x,
        neg_zero])
      (hN_self Eh) hN_Eh
  have hφEh_Y' : S.normalityTensor φEh Y' x = 0 :=
    hN_lin_right hφEh
      (by rw [normalityTensor_swap φEh S.ξ x, normalityTensor_eq_zero_ξ_left hak hh0 hφEh x,
        neg_zero])
      hN_φEh_Eh (hN_self φEh)
  have hX1 : S.normalityTensor ((fun _ : M ↦ S.η x (X x)) • S.ξ) Y' x = 0 := by
    rw [normalityTensor_smul_left (contMDiff_const (c := S.η x (X x))) hξc hY' x,
      hξ_Y', smul_zero]
  have hX2 : S.normalityTensor ((fun _ : M ↦ a₁) • Eh + (fun _ : M ↦ b₁) • φEh) Y' x = 0 := by
    rw [normalityTensor_add_left ((contMDiff_const (c := a₁)).smul_section hEh)
        ((contMDiff_const (c := b₁)).smul_section hφEh) hY' x,
      normalityTensor_smul_left (contMDiff_const (c := a₁)) hEh hY' x,
      normalityTensor_smul_left (contMDiff_const (c := b₁)) hφEh hY' x,
      hEh_Y', hφEh_Y', smul_zero, smul_zero, add_zero]
  change S.normalityTensor
    ((fun _ : M ↦ S.η x (X x)) • S.ξ + ((fun _ : M ↦ a₁) • Eh + (fun _ : M ↦ b₁) • φEh)) Y' x = 0
  rw [normalityTensor_add_left
      ((contMDiff_const (c := S.η x (X x))).smul_section hξc)
      (((contMDiff_const (c := a₁)).smul_section hEh).add_section
        ((contMDiff_const (c := b₁)).smul_section hφEh)) hY' x,
    hX1, hX2, add_zero]

end DimensionThree

end Papers.arxiv_1805_04451
