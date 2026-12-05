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

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.Sasakian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Almost Kenmotsu Manifolds: Pointwise, Exterior, and Kenmotsu Foundations

This module formalizes the first part of Section 2 of `arXiv:1805.04451v2` (Fatemah Mofarreh
and Uday Chand De, *A note on Ricci soliton in almost Kenmotsu manifold*, `Revise_akm.tex`),
under standard Lean axioms on `TauCeti` and `PaperLib` smooth Riemannian manifold carriers.

## Main declarations

* `Papers.arxiv_1805_04451.φ_apply_φ`, `η_ξ`, `φ_ξ`, `η_φ`, `η_comp_φ`, `inner_φ_φ`: fundamental
  pointwise almost contact metric identities.
* `Papers.arxiv_1805_04451.contactDistribution`, `contactDistribution_eq_range_φ`,
  `contactDistribution_eq_orthogonal_ξ`, `exists_finrank_eq_two_mul_add_one`,
  `mlieBracket_mem_contactDistribution`: the horizontal distribution $\mathcal{D} = \ker \eta =
  \mathrm{Im}\,\phi$, odd-dimensionality $2n + 1$, and integrability when $d\eta = 0$.
* `Papers.arxiv_1805_04451.extDerivFundamentalForm`, `etaWedgeFundamentalForm`,
  `three_mul_extDerivFundamentalForm_eq_covDerivPhi`, `blair_koszul_covDerivPhi`, `etaRoughForm`,
  `fundamentalRoughForm`, `mextDeriv_etaRoughForm_apply`, `mextDeriv_fundamentalRoughForm_apply`,
  `IsAlmostKenmotsu`, `isAlmostKenmotsu_iff_mextDeriv`, `IsKenmotsu`,
  `isKenmotsu_iff_covDerivPhi`, `isKenmotsu_iff_covDerivPhi_neg_inner`,
  `isKenmotsu_iff_isBetaKenmotsu_one`: exterior derivative and wedge identities, Blair–Koszul
  covariant-derivative decomposition for $\nabla \phi$, bridge to `TauCeti.mextDeriv` and
  `TauCeti.bundleWedgeWith`, almost Kenmotsu and Kenmotsu manifolds, and both directions of
  Kenmotsu's covariant-derivative characterization.

## Source correspondence

* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2, Eq. (2.1) (lines 130–136): `φ_apply_φ`,
  `η_ξ`, `φ_ξ`, `η_φ`, `η_comp_φ`, `inner_φ_φ`, `exists_finrank_eq_two_mul_add_one`.
* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2 (lines 136–140): `extDerivFundamentalForm`,
  `etaWedgeFundamentalForm`, `blair_koszul_covDerivPhi`, `etaRoughForm`, `fundamentalRoughForm`,
  `IsAlmostKenmotsu`, `isAlmostKenmotsu_iff_mextDeriv`, `IsKenmotsu`,
  `isKenmotsu_iff_covDerivPhi`, `isKenmotsu_iff_covDerivPhi_neg_inner`,
  `isKenmotsu_iff_isBetaKenmotsu_one`.
* `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2 (line 140): `contactDistribution`,
  `contactDistribution_eq_range_φ`, `contactDistribution_eq_orthogonal_ξ`,
  `mlieBracket_mem_contactDistribution`.

## Implementation notes

On line 137 of `Revise_akm.tex` (`arXiv:1805.04451v2`), the fundamental $2$-form is printed with a
capital letter on the right-hand side as $\Phi(E, F) = g(E, \Phi F)$, which is a minor
typographical slip for the standard definition $\Phi(E, F) = g(E, \phi F)$ represented by
`TauCeti.Manifold.AlmostContactMetricStructure.fundamentalForm`.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1805_04451

/-! ### 1. Pointwise Almost Contact Metric Identities and Horizontal Distribution -/

section PointwiseAndDistribution

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Defining almost contact endomorphism identity $\phi(\phi u) = -u + \eta(u)\xi$. -/
theorem φ_apply_φ (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + S.η x u • S.ξ x :=
  S.φ_apply_φ x u

/-- Normalization $\eta(\xi) = 1$ of the characteristic vector field and contact $1$-form. -/
theorem η_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    S.η x (S.ξ x) = 1 :=
  S.η_ξ x

/-- The structure endomorphism $\phi$ annihilates the characteristic vector field $\xi$. -/
theorem φ_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    S.φ x (S.ξ x) = 0 :=
  S.φ_ξ x

/-- The contact $1$-form $\eta$ annihilates the image of $\phi$: $\eta(\phi u) = 0$. -/
theorem η_φ (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.η x (S.φ x u) = 0 :=
  S.η_φ x u

/-- Linear-map composition form $\eta \circ \phi = 0$ of the annihilation identity. -/
theorem η_comp_φ (S : AlmostContactMetricStructure I M) (x : M) :
    (S.η x).comp (S.φ x) = 0 := by
  ext u
  exact S.η_φ x u

/-- Metric compatibility $\langle \phi u, \phi v \rangle = \langle u, v \rangle - \eta(u)\eta(v)$
of an almost contact metric structure. -/
theorem inner_φ_φ (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) (S.φ x v) = inner ℝ u v - S.η x u * S.η x v :=
  S.inner_φ_φ' x u v

/-- The horizontal (contact) distribution $\mathcal{D}_x = \ker \eta_x$ of an almost contact
metric structure at $x \in M$. -/
@[expose] def contactDistribution (S : AlmostContactMetricStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (S.η x)

/-- Unfolding lemma for `contactDistribution`. -/
theorem contactDistribution_def (S : AlmostContactMetricStructure I M) (x : M) :
    contactDistribution S x = LinearMap.ker (S.η x) :=
  rfl

/-- Membership in `contactDistribution` is vanishing under $\eta_x$. -/
@[simp, grind =]
theorem mem_contactDistribution_iff (S : AlmostContactMetricStructure I M) (x : M)
    (v : TangentSpace I x) :
    v ∈ contactDistribution S x ↔ S.η x v = 0 :=
  LinearMap.mem_ker

/-- The horizontal distribution equals the image of $\phi$:
$\mathcal{D}_x = \ker \eta_x = \mathrm{Im}\,\phi_x$. -/
theorem contactDistribution_eq_range_φ (S : AlmostContactMetricStructure I M) (x : M) :
    contactDistribution S x = LinearMap.range (S.φ x) :=
  ((S.toAlmostContact x).range_φ).symm

/-- Metric orthogonality characterization of the horizontal distribution:
$v \in \mathcal{D}_x \iff \langle v, \xi_x \rangle = 0$. -/
theorem contactDistribution_eq_orthogonal_ξ (S : AlmostContactMetricStructure I M) (x : M)
    (v : TangentSpace I x) :
    v ∈ contactDistribution S x ↔ inner ℝ v (S.ξ x) = 0 := by
  rw [mem_contactDistribution_iff, ← S.inner_ξ_right]

/-- The horizontal distribution is the orthogonal complement of $\mathbb{R}\xi_x$. -/
theorem contactDistribution_eq_orthogonal_span_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    contactDistribution S x = (ℝ ∙ S.ξ x)ᗮ := by
  ext v
  rw [contactDistribution_eq_orthogonal_ξ, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- Every nonempty finite-dimensional manifold carrying an almost contact metric structure has odd
dimension $2n + 1$, because $\phi$ restricts to an almost complex structure on the codimension-one
contact distribution $\mathcal{D}_x = \ker \eta_x$. -/
theorem exists_finrank_eq_two_mul_add_one [FiniteDimensional ℝ E] [Nonempty M]
    (S : AlmostContactMetricStructure I M) :
    ∃ n : ℕ, Module.finrank ℝ E = 2 * n + 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let J := (S.toAlmostContact x).kerAlmostComplex
  have hsq : J.toLinearMap.comp J.toLinearMap = (-1 : ℝ) • LinearMap.id := by
    simpa only [neg_one_smul] using J.square_neg
  have hdet := congrArg LinearMap.det hsq
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
  have heven : Even (Module.finrank ℝ (LinearMap.ker (S.toAlmostContact x).η)) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hdet
    nlinarith [sq_nonneg (LinearMap.det J.toLinearMap)]
  rcases heven with ⟨n, hn⟩
  have hker := LinearMap.finrank_range_add_finrank_ker (S.η x)
  have hrange : LinearMap.range (S.η x) = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩
  have htx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hker_eq : Module.finrank ℝ (LinearMap.ker (S.η x)) =
      Module.finrank ℝ (LinearMap.ker (S.toAlmostContact x).η) := rfl
  rw [hrange, finrank_top, Module.finrank_self, htx, hker_eq] at hker
  exact ⟨n, by omega⟩

/-- Integrability of the horizontal distribution $\mathcal{D}$ whenever $\eta$ is closed
($d\eta = 0$): for any smooth vector fields $X, Y$ tangent to $\mathcal{D}$, their Lie bracket
$[X, Y]$ is also tangent to $\mathcal{D}$. -/
theorem mlieBracket_mem_contactDistribution
    (S : AlmostContactMetricStructure I M)
    (hclosed : ∀ ⦃U V : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → ∀ y : M, S.extDerivEta U V y = 0)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hXD : ∀ y : M, X y ∈ contactDistribution S y)
    (hYD : ∀ y : M, Y y ∈ contactDistribution S y) (x : M) :
    mlieBracket I X Y x ∈ contactDistribution S x := by
  rw [mem_contactDistribution_iff]
  have hd : 2 * S.extDerivEta X Y x = 0 := by rw [hclosed hX hY x, mul_zero]
  rw [S.two_mul_extDerivEta, S.twoDEta_def] at hd
  have hX0 : (fun y ↦ S.η y (X y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ (mem_contactDistribution_iff S y (X y)).mp (hXD y)
  have hY0 : (fun y ↦ S.η y (Y y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ (mem_contactDistribution_iff S y (Y y)).mp (hYD y)
  rw [hX0, hY0, mvfderiv_const] at hd
  simp only [zero_apply, sub_zero, zero_sub, neg_eq_zero] at hd
  exact hd

end PointwiseAndDistribution

/-! ### 2. Exterior Derivative of $\Phi$, `RoughForm` Bridge, Almost Kenmotsu & Kenmotsu -/

section ExteriorAndKenmotsu

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Blair-normalized exterior derivative $d\Phi(X, Y, Z)$ of the fundamental $2$-form $\Phi$:
$$d\Phi(X, Y, Z) = \frac{1}{3}\bigl(X(\Phi(Y, Z)) + Y(\Phi(Z, X)) + Z(\Phi(X, Y))
  - \Phi([X, Y], Z) - \Phi([Y, Z], X) - \Phi([Z, X], Y)\bigr).$$ -/
@[expose] def extDerivFundamentalForm (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (1 / 3 : ℝ) *
    (mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
      mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
      mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
      S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
      S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
      S.fundamentalForm x (mlieBracket I Z X x) (Y x))

/-- Unfolding lemma for `extDerivFundamentalForm`. -/
theorem extDerivFundamentalForm_def (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    extDerivFundamentalForm S X Y Z x =
      (1 / 3 : ℝ) *
        (mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
          mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
          mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
          S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
          S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
          S.fundamentalForm x (mlieBracket I Z X x) (Y x)) :=
  rfl

/-- Blair-normalized wedge product $(\eta \wedge \Phi)(u, v, w)$ of $\eta$ and $\Phi$:
$$(\eta \wedge \Phi)(u, v, w) =
  \frac{1}{3}\bigl(\eta(u)\Phi(v, w) + \eta(v)\Phi(w, u) + \eta(w)\Phi(u, v)\bigr).$$ -/
@[expose] def etaWedgeFundamentalForm (S : AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : ℝ :=
  (1 / 3 : ℝ) *
    (S.η x u * S.fundamentalForm x v w +
      S.η x v * S.fundamentalForm x w u +
      S.η x w * S.fundamentalForm x u v)

/-- Unfolding lemma for `etaWedgeFundamentalForm`. -/
theorem etaWedgeFundamentalForm_def (S : AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    etaWedgeFundamentalForm S x u v w =
      (1 / 3 : ℝ) *
        (S.η x u * S.fundamentalForm x v w +
          S.η x v * S.fundamentalForm x w u +
          S.η x w * S.fundamentalForm x u v) :=
  rfl

/-- A smooth almost contact metric structure $S = (\phi, \xi, \eta, g)$ is **almost Kenmotsu** if
$\eta$ is closed ($d\eta = 0$) and $d\Phi = 2\,\eta \wedge \Phi$ on smooth vector fields. -/
@[expose] def IsAlmostKenmotsu (S : AlmostContactMetricStructure I M) : Prop :=
  (∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.extDerivEta X Y x = 0) ∧
  (∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      extDerivFundamentalForm S X Y Z x = 2 * etaWedgeFundamentalForm S x (X x) (Y x) (Z x))

/-- Unfolding lemma for `IsAlmostKenmotsu`. -/
theorem isAlmostKenmotsu_def (S : AlmostContactMetricStructure I M) :
    IsAlmostKenmotsu S ↔
      (∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.extDerivEta X Y x = 0) ∧
      (∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
          extDerivFundamentalForm S X Y Z x =
            2 * etaWedgeFundamentalForm S x (X x) (Y x) (Z x)) :=
  Iff.rfl

/-- Unpacked characterization of `IsAlmostKenmotsu`. -/
@[simp, grind =]
theorem isAlmostKenmotsu_iff (S : AlmostContactMetricStructure I M) :
    IsAlmostKenmotsu S ↔
      (∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.extDerivEta X Y x = 0) ∧
      (∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
          extDerivFundamentalForm S X Y Z x =
            2 * etaWedgeFundamentalForm S x (X x) (Y x) (Z x)) :=
  Iff.rfl

/-- On an almost Kenmotsu manifold, the horizontal distribution $\mathcal{D} = \ker \eta$ is
integrable. -/
theorem IsAlmostKenmotsu.mlieBracket_mem_contactDistribution {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hXD : ∀ y : M, X y ∈ contactDistribution S y)
    (hYD : ∀ y : M, Y y ∈ contactDistribution S y) (x : M) :
    mlieBracket I X Y x ∈ contactDistribution S x :=
  Papers.arxiv_1805_04451.mlieBracket_mem_contactDistribution S hak.1 hX hY hXD hYD x

/-- A **Kenmotsu** manifold is a normal almost Kenmotsu manifold. -/
@[expose] def IsKenmotsu (S : AlmostContactMetricStructure I M) : Prop :=
  IsAlmostKenmotsu S ∧ S.IsNormal

/-- Unfolding lemma for `IsKenmotsu`. -/
theorem isKenmotsu_def (S : AlmostContactMetricStructure I M) :
    IsKenmotsu S ↔ IsAlmostKenmotsu S ∧ S.IsNormal :=
  Iff.rfl

/-- Unpacked characterization of `IsKenmotsu`. -/
@[simp, grind =]
theorem isKenmotsu_iff (S : AlmostContactMetricStructure I M) :
    IsKenmotsu S ↔ IsAlmostKenmotsu S ∧ S.IsNormal :=
  Iff.rfl

/-- Every Kenmotsu structure is almost Kenmotsu. -/
theorem IsKenmotsu.isAlmostKenmotsu {S : AlmostContactMetricStructure I M}
    (hk : IsKenmotsu S) : IsAlmostKenmotsu S :=
  hk.1

/-- Every Kenmotsu structure is normal. -/
theorem IsKenmotsu.isNormal {S : AlmostContactMetricStructure I M}
    (hk : IsKenmotsu S) : S.IsNormal :=
  hk.2

/-- The contact $1$-form $\eta$ packaged as a `TauCeti.RoughForm` of degree $1$ via metric duality
$\eta_x(u) = \langle \xi_x, u \rangle$. -/
@[expose] def etaRoughForm (S : AlmostContactMetricStructure I M) : RoughForm I M ℝ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (innerSL ℝ (S.ξ x))

/-- Unfolding lemma for `etaRoughForm`. -/
theorem etaRoughForm_def (S : AlmostContactMetricStructure I M) (x : M) :
    etaRoughForm S x = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (innerSL ℝ (S.ξ x)) :=
  rfl

/-- Evaluating `etaRoughForm S` on a $1$-tuple recovers $\eta_x(v_0)$. -/
@[simp, grind =]
theorem etaRoughForm_apply (S : AlmostContactMetricStructure I M) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    etaRoughForm S x v = S.η x (v 0) := by
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, etaRoughForm_def, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  change inner ℝ (S.ξ x) (v 0) = S.η x (v 0)
  exact S.inner_ξ_left x (v 0)

/-- Continuous linear endomorphism $u \mapsto \phi_x u$ on a finite-dimensional tangent space. -/
def phiCLM [FiniteDimensional ℝ E] (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  have _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  LinearMap.toContinuousLinearMap (S.φ x)

/-- Evaluation of `phiCLM` agrees with `S.φ`. -/
@[simp, grind =]
theorem phiCLM_apply [FiniteDimensional ℝ E] (S : AlmostContactMetricStructure I M)
    (x : M) (u : TangentSpace I x) :
    phiCLM S x u = S.φ x u := by
  simp [phiCLM]

/-- The fundamental $2$-form $\Phi(u, v) = \langle u, \phi v \rangle$ packaged as a
`TauCeti.RoughForm` of degree $2$. -/
def fundamentalRoughForm [FiniteDimensional ℝ E]
    (S : AlmostContactMetricStructure I M) : RoughForm I M ℝ 2 :=
  fun x ↦ (2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ (TangentSpace I x) ℝ
    ((innerSL ℝ (E := TangentSpace I x)).comp (phiCLM S x)).flip

/-- Unfolding lemma for `fundamentalRoughForm`. -/
theorem fundamentalRoughForm_def [FiniteDimensional ℝ E]
    (S : AlmostContactMetricStructure I M) (x : M) :
    fundamentalRoughForm S x =
      (2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ (TangentSpace I x) ℝ
        ((innerSL ℝ (E := TangentSpace I x)).comp (phiCLM S x)).flip := by
  rw [fundamentalRoughForm]

/-- Evaluating `fundamentalRoughForm S` on `![u, v]` recovers $\Phi_x(u, v) = \langle u, \phi_x v
\rangle$. -/
@[simp, grind =]
theorem fundamentalRoughForm_apply_two [FiniteDimensional ℝ E]
    (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    fundamentalRoughForm S x ![u, v] = S.fundamentalForm x u v := by
  rw [fundamentalRoughForm_def, ContinuousAlternatingMap.smul_apply,
    TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, phiCLM_apply, smul_eq_mul]
  rw [S.fundamentalForm_def, S.inner_φ_left x u v, real_inner_comm (S.φ x v) u]
  ring

/-- On any $3$-tuple `![u, v, w]`, the `TauCeti.bundleWedgeWith` wedge product of `etaRoughForm S`
and `fundamentalRoughForm S` equals $3\,(\eta \wedge \Phi)_x(u, v, w)$. -/
theorem bundleWedgeWith_etaRoughForm_fundamentalRoughForm_apply [FiniteDimensional ℝ E]
    (S : AlmostContactMetricStructure I M) (x : M) (u v w : TangentSpace I x) :
    bundleWedgeWith (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
      (fun _ ↦ (ContinuousLinearMap.mul ℝ ℝ).continuous₂)
      (etaRoughForm S) (fundamentalRoughForm S) x ![u, v, w] =
      3 * etaWedgeFundamentalForm S x u v w := by
  rw [bundleWedgeWith_apply']
  let μ := ContinuousLinearMap.mul ℝ ℝ
  have hμ := μ.continuous₂
  have hcur := ContinuousAlternatingMap.curryLeftTopological_pairedWedge
    (k := 0) (l := 1) μ hμ (etaRoughForm S x) (fundamentalRoughForm S x) u ![v, w]
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hcur
  have htuple : Matrix.vecCons u ![v, w] = ![u, v, w] := rfl
  have hcast : (![v, w] ∘ Fin.cast (rfl : 0 + 2 = 0 + 1 + 1)) = ![v, w] := rfl
  rw [htuple, hcast] at hcur
  rw [hcur]
  have hleft : ContinuousAlternatingMap.pairedWedge (k := 0) (l := 2) μ hμ
      (ContinuousAlternatingMap.curryLeftTopological (n := 0) (etaRoughForm S x) u)
      (fundamentalRoughForm S x) ![v, w] = S.η x u * S.fundamentalForm x v w := by
    let f : RoughForm I M ℝ 0 := RoughForm.ofFunction I fun _ ↦ S.η x u
    have hf : ContinuousAlternatingMap.curryLeftTopological (n := 0)
        (etaRoughForm S x) u = f x := by
      ext z
      have hz : z = 0 := Subsingleton.elim _ _
      rw [hz, RoughForm.ofFunction_apply,
        ContinuousAlternatingMap.curryLeftTopological_apply_apply]
      have hcz : Matrix.vecCons u (0 : Fin 0 → TangentSpace I x) = ![u] :=
        funext fun i ↦ by fin_cases i; rfl
      rw [hcz, etaRoughForm_apply, Matrix.cons_val_zero]
    rw [hf, ← RoughForm.wedgeWith_apply' μ f (fundamentalRoughForm S) x,
      ← RoughForm.wedge_def, RoughForm.ofFunction_wedge_apply]
    have hvw : (fun i : Fin 2 ↦ ![v, w] (Fin.cast (zero_add 2).symm i)) = ![v, w] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hvw, fundamentalRoughForm_apply_two]
  have hright : ContinuousAlternatingMap.pairedWedge (k := 1) (l := 1) μ hμ
      (etaRoughForm S x)
      (ContinuousAlternatingMap.curryLeftTopological (n := 1) (fundamentalRoughForm S x) u)
      ![v, w] = S.η x v * S.fundamentalForm x u w - S.η x w * S.fundamentalForm x u v := by
    rw [ContinuousAlternatingMap.pairedWedge_apply_one_one]
    simp only [μ, ContinuousLinearMap.mul_apply', etaRoughForm_apply, Matrix.cons_val_zero,
      ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    have huv : Matrix.vecCons u ![v] = ![u, v] := funext fun i ↦ by fin_cases i <;> rfl
    have huw : Matrix.vecCons u ![w] = ![u, w] := funext fun i ↦ by fin_cases i <;> rfl
    rw [huv, huw, fundamentalRoughForm_apply_two, fundamentalRoughForm_apply_two]
  rw [hleft, hright, etaWedgeFundamentalForm_def, S.fundamentalForm_swap x u w]
  norm_num
  ring

private theorem contMDiff_phiCLM [FiniteDimensional ℝ E] [T2Space M]
    (S : AlmostContactMetricStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E) y (phiCLM S y)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (phiCLM S)).mpr fun X hX ↦ by
    have heq : (fun y ↦ TotalSpace.mk' E y (phiCLM S y (X y))) =
        fun y ↦ TotalSpace.mk' E y (S.φ y (X y)) :=
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (phiCLM_apply S y (X y))
    rw [heq]
    exact S.contMDiff_φ_apply hX

section SmoothRiemannian

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem leviCivita_torsion_free {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    leviCivitaConnection I M V y (U y) - leviCivitaConnection I M U y (V y) =
      mlieBracket I U V y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hU hV

/-- Covariant-derivative formula for $3\,d\Phi(X, Y, Z)$ under the Levi-Civita connection:
$$3\,d\Phi(X, Y, Z) = \langle Y, (\nabla_X \phi) Z \rangle +
  \langle Z, (\nabla_Y \phi) X \rangle + \langle X, (\nabla_Z \phi) Y \rangle.$$ -/
theorem three_mul_extDerivFundamentalForm_eq_covDerivPhi
    (S : AlmostContactMetricStructure I M)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    3 * extDerivFundamentalForm S X Y Z x =
      inner ℝ (Y x) (S.covDerivPhi X Z x) +
        inner ℝ (Z x) (S.covDerivPhi Y X x) +
        inner ℝ (X x) (S.covDerivPhi Z Y x) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hm1 := hmc.mvfderiv_inner_eq X (hmd hY) (S.mdifferentiableAt_φ_apply hZ x)
  have hm2 := hmc.mvfderiv_inner_eq Y (hmd hZ) (S.mdifferentiableAt_φ_apply hX x)
  have hm3 := hmc.mvfderiv_inner_eq Z (hmd hX) (S.mdifferentiableAt_φ_apply hY x)
  dsimp only at hm1 hm2 hm3
  have hf1 : (fun y ↦ S.fundamentalForm y (Y y) (Z y)) = fun y ↦ inner ℝ (Y y) (S.φ y (Z y)) := rfl
  have hf2 : (fun y ↦ S.fundamentalForm y (Z y) (X y)) = fun y ↦ inner ℝ (Z y) (S.φ y (X y)) := rfl
  have hf3 : (fun y ↦ S.fundamentalForm y (X y) (Y y)) = fun y ↦ inner ℝ (X y) (S.φ y (Y y)) := rfl
  rw [extDerivFundamentalForm_def, hf1, hf2, hf3, hm1, hm2, hm3,
    ← leviCivita_torsion_free (hmd hX) (hmd hY),
    ← leviCivita_torsion_free (hmd hY) (hmd hZ),
    ← leviCivita_torsion_free (hmd hZ) (hmd hX),
    S.fundamentalForm_def, S.fundamentalForm_def, S.fundamentalForm_def,
    S.covDerivPhi_def, S.covDerivPhi_def, S.covDerivPhi_def]
  simp only [inner_sub_left, inner_sub_right]
  have hs2 := S.inner_φ_right x (leviCivitaConnection I M X x (Y x)) (Z x)
  have hs4 := S.inner_φ_right x (leviCivitaConnection I M Y x (Z x)) (X x)
  have hs6 := S.inner_φ_right x (leviCivitaConnection I M Z x (X x)) (Y x)
  have hc2 := real_inner_comm (S.φ x (leviCivitaConnection I M X x (Y x))) (Z x)
  have hc4 := real_inner_comm (S.φ x (leviCivitaConnection I M Y x (Z x))) (X x)
  have hc6 := real_inner_comm (S.φ x (leviCivitaConnection I M Z x (X x))) (Y x)
  linarith

/-- Smoothness of `etaRoughForm S` as a differential $1$-form section. -/
theorem isSmoothForm_etaRoughForm (S : AlmostContactMetricStructure I M) :
    IsSmoothForm I ∞ (etaRoughForm S) := by
  refine isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x v ↦ ?_
  have hext (u : E) : CMDiffAt ∞
      (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u :
        Π y : M, TangentSpace I y)) x := by
    have h := FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x) E u
    rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x) u] at h
  have hinner : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ inner ℝ (S.ξ y) ((trivializationAt E (TangentSpace I) x).symm y (v 0))) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      (S.contMDiff_ξ x) (hext (v 0))
  refine hinner.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  rw [etaRoughForm_apply, Function.comp_apply,
    (trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) hy, S.inner_ξ_left]

/-- Smoothness of `fundamentalRoughForm S` as a differential $2$-form section on a Hausdorff
manifold. -/
theorem isSmoothForm_fundamentalRoughForm [T2Space M] (S : AlmostContactMetricStructure I M) :
    IsSmoothForm I ∞ (fundamentalRoughForm S) := by
  refine isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x v ↦ ?_
  have hext (u : E) : CMDiffAt ∞
      (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u :
        Π y : M, TangentSpace I y)) x := by
    have h := FiberBundle.contMDiffAt_extend (I := I) (k := ∞) (V := TangentSpace I) (x := x) E u
    rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := I) (x := x) u] at h
  have hphi := contMDiff_phiCLM S
  have hinner (u w : E) : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ inner ℝ ((trivializationAt E (TangentSpace I) x).symm y u)
        (phiCLM S y ((trivializationAt E (TangentSpace I) x).symm y w))) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      (hext u) ((hphi x).clm_bundle_apply (hext w))
  refine ((hinner (v 0) (v 1)).congr_of_eventuallyEq ?_)
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  have hv : (trivializationAt E (TangentSpace I) x).symmL ℝ y ∘ v =
      ![(trivializationAt E (TangentSpace I) x).symm y (v 0),
        (trivializationAt E (TangentSpace I) x).symm y (v 1)] := by
    funext i; fin_cases i <;> simp [(trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ) hy]
  rw [hv, fundamentalRoughForm_apply_two, S.fundamentalForm_def, phiCLM_apply]

/-- Bridge between `TauCeti.mextDeriv (etaRoughForm S)` and `S.extDerivEta` on smooth vector fields:
`mextDeriv (etaRoughForm S) x ![X x, Y x] = 2 * S.extDerivEta X Y x`. -/
theorem mextDeriv_etaRoughForm_apply (S : AlmostContactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    mextDeriv (etaRoughForm S) x ![X x, Y x] = 2 * S.extDerivEta X Y x := by
  have hηd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (etaRoughForm S y)) x :=
    ((isSmoothForm_def ∞ (etaRoughForm S)).mp
      (isSmoothForm_etaRoughForm S)).contMDiffAt.mdifferentiableAt (by simp)
  rw [mextDeriv_apply_one hηd (hX.contMDiffAt.mdifferentiableAt (by simp))
    (hY.contMDiffAt.mdifferentiableAt (by simp))]
  simp only [etaRoughForm_apply, Matrix.cons_val_zero]
  rw [S.two_mul_extDerivEta, S.twoDEta_def]

/-- Bridge between `TauCeti.mextDeriv (fundamentalRoughForm S)` and `extDerivFundamentalForm S`
on smooth vector fields:
`mextDeriv (fundamentalRoughForm S) x ![X x, Y x, Z x] = 3 * extDerivFundamentalForm S X Y Z x`. -/
theorem mextDeriv_fundamentalRoughForm_apply [T2Space M] (S : AlmostContactMetricStructure I M)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mextDeriv (fundamentalRoughForm S) x ![X x, Y x, Z x] =
      3 * extDerivFundamentalForm S X Y Z x := by
  have hΦd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (fundamentalRoughForm S y)) x :=
    ((isSmoothForm_def ∞ (fundamentalRoughForm S)).mp
      (isSmoothForm_fundamentalRoughForm S)).contMDiffAt.mdifferentiableAt (by simp)
  rw [mextDeriv_apply_two hΦd (hX.contMDiffAt.mdifferentiableAt (by simp))
    (hY.contMDiffAt.mdifferentiableAt (by simp)) (hZ.contMDiffAt.mdifferentiableAt (by simp))]
  simp only [fundamentalRoughForm_apply_two]
  have hfXZ : (fun y ↦ S.fundamentalForm y (X y) (Z y)) =
      -(fun y ↦ S.fundamentalForm y (Z y) (X y)) :=
    funext fun y ↦ S.fundamentalForm_swap y (X y) (Z y)
  have hbr : S.fundamentalForm x (mlieBracket I X Z x) (Y x) =
      -S.fundamentalForm x (mlieBracket I Z X x) (Y x) := by
    rw [mlieBracket_swap_apply (V := X) (W := Z), S.fundamentalForm_def, S.fundamentalForm_def,
      inner_neg_left]
  rw [hfXZ, mvfderiv_neg, neg_apply, hbr, extDerivFundamentalForm_def]
  ring

/-- **De Rham characterization of almost Kenmotsu manifolds**: on a Hausdorff finite-dimensional
smooth Riemannian manifold, `IsAlmostKenmotsu S` is equivalent to the differential-form equations
`mextDeriv (etaRoughForm S) = 0` and
`mextDeriv (fundamentalRoughForm S) = 2 • (etaRoughForm S ∧ fundamentalRoughForm S)` on
`TauCeti.RoughForm`. -/
theorem isAlmostKenmotsu_iff_mextDeriv [T2Space M] (S : AlmostContactMetricStructure I M) :
    IsAlmostKenmotsu S ↔
      mextDeriv (etaRoughForm S) = 0 ∧
        mextDeriv (fundamentalRoughForm S) =
          (2 : ℝ) • bundleWedgeWith (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
            (fun _ ↦ (ContinuousLinearMap.mul ℝ ℝ).continuous₂)
            (etaRoughForm S) (fundamentalRoughForm S) := by
  constructor
  · rintro ⟨hdη, hdΦ⟩
    refine ⟨?_, ?_⟩
    · funext x
      ext v
      obtain ⟨X, hX, hXv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
      obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 1)
      have hv : v = ![X x, Y x] := funext fun i ↦ by fin_cases i <;> simp [hXv, hYv]
      rw [hv, mextDeriv_etaRoughForm_apply S hX hY x, hdη hX hY x, mul_zero]
      rfl
    · funext x
      ext v
      obtain ⟨X, hX, hXv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
      obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 1)
      obtain ⟨Z, hZ, hZv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 2)
      have hv : v = ![X x, Y x, Z x] := funext fun i ↦ by fin_cases i <;> simp [hXv, hYv, hZv]
      rw [hv, mextDeriv_fundamentalRoughForm_apply S hX hY hZ x, hdΦ hX hY hZ x]
      change 3 * (2 * etaWedgeFundamentalForm S x (X x) (Y x) (Z x)) =
        (2 : ℝ) * bundleWedgeWith (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
          (fun _ ↦ (ContinuousLinearMap.mul ℝ ℝ).continuous₂)
          (etaRoughForm S) (fundamentalRoughForm S) x ![X x, Y x, Z x]
      rw [bundleWedgeWith_etaRoughForm_fundamentalRoughForm_apply]
      ring
  · rintro ⟨hdη, hdΦ⟩
    refine ⟨fun X Y hX hY x ↦ ?_, fun X Y Z hX hY hZ x ↦ ?_⟩
    · have h0 := mextDeriv_etaRoughForm_apply S hX hY x
      have hdηx : mextDeriv (etaRoughForm S) x ![X x, Y x] = 0 := by rw [hdη]; rfl
      linarith
    · have h0 := mextDeriv_fundamentalRoughForm_apply S hX hY hZ x
      have hdΦx : mextDeriv (fundamentalRoughForm S) x ![X x, Y x, Z x] =
          (2 : ℝ) * bundleWedgeWith (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
            (fun _ ↦ (ContinuousLinearMap.mul ℝ ℝ).continuous₂)
            (etaRoughForm S) (fundamentalRoughForm S) x ![X x, Y x, Z x] := by
        rw [hdΦ]; rfl
      rw [bundleWedgeWith_etaRoughForm_fundamentalRoughForm_apply] at hdΦx
      linarith

/-! ### 3. Kenmotsu Covariant-Derivative Characterization -/

omit [FiniteDimensional ℝ E] in
private theorem mdiffAt_inner_bundle {U V : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (y : M) :
    MDiffAt (fun z ↦ inner ℝ (U z) (V z)) y := by
  have hc : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ inner ℝ (U z) (V z)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z) hU hV
  exact hc.contMDiffAt.mdifferentiableAt (by simp)

/-- **Blair–Koszul identity for $\nabla \phi$**: for smooth vector fields $X, Y, Z$ on an almost
contact metric manifold, $2\langle (\nabla_X \phi) Y, Z \rangle$ decomposes in terms of $d\Phi$,
the normality tensor $N^{(1)}$, and the auxiliary tensors $N^{(2)}$ and $2\,d\eta$. -/
theorem blair_koszul_covDerivPhi (S : AlmostContactMetricStructure I M)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * inner ℝ (S.covDerivPhi X Y x) (Z x) =
      3 * extDerivFundamentalForm S X (fun y ↦ S.φ y (Y y)) (fun y ↦ S.φ y (Z y)) x -
        3 * extDerivFundamentalForm S X Y Z x +
        inner ℝ (S.normalityTensor Y Z x) (S.φ x (X x)) +
        S.nijenhuisTwo Y Z x * S.η x (X x) +
        S.twoDEta (fun y ↦ S.φ y (Y y)) X x * S.η x (Z x) -
        S.twoDEta (fun y ↦ S.φ y (Z y)) X x * S.η x (Y x) := by
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hηXd := S.mdifferentiableAt_η_apply hX x
  have hηYd := S.mdifferentiableAt_η_apply hY x
  have hηZd := S.mdifferentiableAt_η_apply hZ x
  have hcov_lhs : 2 * inner ℝ (S.covDerivPhi X Y x) (Z x) =
      TauCeti.Manifold.koszul I X (fun y ↦ S.φ y (Y y)) Z x +
        TauCeti.Manifold.koszul I X Y (fun y ↦ S.φ y (Z y)) x := by
    rw [S.covDerivPhi_def, inner_sub_left, S.inner_φ_left, sub_neg_eq_add, mul_add,
      two_inner_leviCivitaConnection_eq_koszul (hmd hX) (S.mdifferentiableAt_φ_apply hY x)
        (hmd hZ),
      two_inner_leviCivitaConnection_eq_koszul (hmd hX) (hmd hY)
        (S.mdifferentiableAt_φ_apply hZ x)]
  have hΦ_φY_φZ : (fun y ↦ S.fundamentalForm y (S.φ y (Y y)) (S.φ y (Z y))) =
      fun y ↦ S.fundamentalForm y (Y y) (Z y) := funext fun y ↦ S.fundamentalForm_φ_φ y (Y y) (Z y)
  have hΦ_φZ_X : (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) =
      (fun y ↦ inner ℝ (Z y) (X y)) - (fun y ↦ S.η y (Z y)) * (fun y ↦ S.η y (X y)) :=
    funext fun y ↦ by rw [S.fundamentalForm_def, S.inner_φ_φ']; rfl
  have hΦ_X_φY : (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) =
      -(fun y ↦ inner ℝ (X y) (Y y)) + (fun y ↦ S.η y (X y)) * (fun y ↦ S.η y (Y y)) :=
    funext fun y ↦ by
      rw [S.fundamentalForm_def, S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right,
        S.inner_ξ_right]
      simp [mul_comm]
  have hd_φZ_X : mvfderiv I (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) x (S.φ x (Y x)) =
      mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (S.φ x (Y x)) -
        S.η x (Z x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Y x)) -
        S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Z y)) x (S.φ x (Y x)) := by
    rw [hΦ_φZ_X, mvfderiv_sub (mdiffAt_inner_bundle hZ hX x) (hηZd.mul hηXd),
      mvfderiv_mul hηZd hηXd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hd_X_φY : mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) x (S.φ x (Z x)) =
      -mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (S.φ x (Z x)) +
        S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (S.φ x (Z x)) +
        S.η x (Y x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Z x)) := by
    rw [hΦ_X_φY, mvfderiv_add (mdiffAt_inner_bundle hX hY x).neg (hηXd.mul hηYd), mvfderiv_neg,
      mvfderiv_mul hηXd hηYd]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  have hK : ∀ (U V : Π y : M, TangentSpace I y),
      (fun y ↦ inner ℝ (S.φ y (U y)) (V y)) = -(fun y ↦ S.fundamentalForm y (U y) (V y)) :=
    fun U V ↦ funext fun y ↦ by rw [Pi.neg_apply, S.fundamentalForm_def, S.inner_φ_left]
  have hdecomp : ∀ w : TangentSpace I x,
      inner ℝ w (X x) = inner ℝ (S.φ x w) (S.φ x (X x)) + S.η x w * S.η x (X x) := fun w ↦ by
    rw [S.inner_φ_φ']
    ring
  have hηφ0 : ∀ (U : Π y : M, TangentSpace I y),
      (fun y ↦ S.η y (S.φ y (U y))) = fun _ ↦ (0 : ℝ) := fun U ↦ funext fun y ↦ S.η_φ y (U y)
  rw [hcov_lhs, TauCeti.Manifold.koszul_apply, TauCeti.Manifold.koszul_apply,
    hK Y Z, hK Z X, mvfderiv_neg, mvfderiv_neg, extDerivFundamentalForm_def,
    extDerivFundamentalForm_def, hΦ_φY_φZ, hd_φZ_X, hd_X_φY,
    S.normalityTensor_def, S.nijenhuisTorsion_def, S.nijenhuisTwo_def, S.twoDEta_def,
    S.twoDEta_def, S.twoDEta_def, hηφ0 Y, hηφ0 Z, mvfderiv_const, zero_apply]
  simp only [neg_apply, S.fundamentalForm_def, S.φ_apply_φ, inner_add_right, inner_neg_right,
    inner_smul_right, inner_add_left, inner_sub_left, inner_smul_left, S.inner_ξ_right,
    S.inner_ξ_left, S.η_φ, hdecomp (mlieBracket I (fun y ↦ S.φ y (Y y)) Z x),
    hdecomp (mlieBracket I Y (fun y ↦ S.φ y (Z y)) x), RCLike.conj_to_real]
  rw [mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := Y),
    S.inner_φ_right x (mlieBracket I X Z x) (Y x),
    S.inner_φ_right x (-mlieBracket I X Z x) (Y x)]
  simp only [inner_neg_left, map_neg, neg_neg]
  ring

/-- **Kenmotsu characterization ($1$-Kenmotsu form)**: on a Hausdorff finite-dimensional smooth
Riemannian manifold, `IsKenmotsu S` holds if and only if $S$ is $1$-Kenmotsu (`S.IsBetaKenmotsu
(fun _ ↦ 1)`). -/
theorem isKenmotsu_iff_isBetaKenmotsu_one [T2Space M] (S : AlmostContactMetricStructure I M) :
    IsKenmotsu S ↔ S.IsBetaKenmotsu (fun _ ↦ 1) := by
  constructor
  · rintro ⟨⟨hdη, hdΦ⟩, hn⟩
    rw [S.isBetaKenmotsu_iff]
    refine ⟨contMDiff_const, fun X Y hX hY x ↦ ext_inner_right ℝ fun z ↦ ?_⟩
    obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    have hbk := blair_koszul_covDerivPhi S hX hY hZ x
    have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
    have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
    have h2Y : S.twoDEta (fun y ↦ S.φ y (Y y)) X x = 0 := by
      rw [← S.two_mul_extDerivEta, hdη hφY hX x, mul_zero]
    have h2Z : S.twoDEta (fun y ↦ S.φ y (Z y)) X x = 0 := by
      rw [← S.two_mul_extDerivEta, hdη hφZ hX x, mul_zero]
    rw [hdΦ hX hφY hφZ x, hdΦ hX hY hZ x, hn hY hZ x, hn.nijenhuisTwo_eq_zero hY hZ x,
      h2Y, h2Z] at hbk
    simp only [etaWedgeFundamentalForm_def, S.η_φ, zero_mul, add_zero,
      S.fundamentalForm_φ_φ, S.fundamentalForm_def, S.φ_apply_φ, inner_add_right,
      inner_neg_right, inner_smul_right, S.inner_ξ_right, inner_zero_left, one_smul,
      inner_sub_left, inner_smul_left, S.inner_ξ_left, RCLike.conj_to_real] at hbk ⊢
    rw [hZz] at hbk
    have h1 : inner ℝ z (S.φ x (X x)) = inner ℝ (S.φ x (X x)) z := real_inner_comm _ _
    have h2 : inner ℝ (X x) (S.φ x (Y x)) = -inner ℝ (S.φ x (X x)) (Y x) := S.inner_φ_right _ _ _
    rw [h1, h2] at hbk
    have hsc : 2 * inner ℝ (S.covDerivPhi X Y x) z =
        2 * (inner ℝ (S.φ x (X x)) (Y x) * S.η x z - S.η x (Y x) * inner ℝ (S.φ x (X x)) z) := by
      rw [hbk]
      ring
    linarith
  · intro h
    refine ⟨⟨fun X Y hX hY x ↦ ?_, fun X Y Z hX hY hZ x ↦ ?_⟩, h.isNormal⟩
    · rw [S.extDerivEta_eq_covDerivEta hX hY x, h.covDerivEta_eq X hY x,
        h.covDerivEta_eq Y hX x]
      simp only [Pi.zero_apply, neg_zero, zero_mul, zero_add, one_mul,
        real_inner_comm (S.φ x (Y x)) (S.φ x (X x))]
      ring
    · have hcov := (S.isBetaKenmotsu_iff (fun _ ↦ 1)).mp h
      have h3 := three_mul_extDerivFundamentalForm_eq_covDerivPhi S hX hY hZ x
      rw [hcov.2 hX hZ x, hcov.2 hY hX x, hcov.2 hZ hY x] at h3
      simp only [one_smul, inner_sub_right, inner_smul_right, S.inner_ξ_right] at h3
      have h1 : inner ℝ (S.φ x (X x)) (Z x) = inner ℝ (Z x) (S.φ x (X x)) := real_inner_comm _ _
      have h2 : inner ℝ (S.φ x (Y x)) (X x) = inner ℝ (X x) (S.φ x (Y x)) := real_inner_comm _ _
      have h4 : inner ℝ (S.φ x (Z x)) (Y x) = inner ℝ (Y x) (S.φ x (Z x)) := real_inner_comm _ _
      have h5 : inner ℝ (Y x) (S.φ x (X x)) = -inner ℝ (X x) (S.φ x (Y x)) := by
        rw [real_inner_comm, S.inner_φ_left]
      have h6 : inner ℝ (Z x) (S.φ x (Y x)) = -inner ℝ (Y x) (S.φ x (Z x)) := by
        rw [real_inner_comm, S.inner_φ_left]
      have h7 : inner ℝ (X x) (S.φ x (Z x)) = -inner ℝ (Z x) (S.φ x (X x)) := by
        rw [real_inner_comm, S.inner_φ_left]
      rw [h1, h2, h4, h5, h6, h7] at h3
      rw [etaWedgeFundamentalForm_def, S.fundamentalForm_def, S.fundamentalForm_def,
        S.fundamentalForm_def]
      have hsub : 3 * extDerivFundamentalForm S X Y Z x =
          3 * (2 * ((1 / 3 : ℝ) * (S.η x (X x) * inner ℝ (Y x) (S.φ x (Z x)) +
            S.η x (Y x) * inner ℝ (Z x) (S.φ x (X x)) +
            S.η x (Z x) * inner ℝ (X x) (S.φ x (Y x))))) := by
        rw [h3]
        ring
      linarith

/-- **Kenmotsu characterization (covariant-derivative form)**: on a Hausdorff finite-dimensional
smooth Riemannian manifold, $S$ is Kenmotsu if and only if
$$(\nabla_X \phi) Y = g(\phi X, Y)\xi - \eta(Y)\phi X$$
for all smooth vector fields $X, Y$. -/
theorem isKenmotsu_iff_covDerivPhi [T2Space M] (S : AlmostContactMetricStructure I M) :
    IsKenmotsu S ↔
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
          S.covDerivPhi X Y x =
            inner ℝ (S.φ x (X x)) (Y x) • S.ξ x - S.η x (Y x) • S.φ x (X x) := by
  rw [isKenmotsu_iff_isBetaKenmotsu_one, S.isBetaKenmotsu_iff]
  simp [contMDiff_const]

/-- Equivalent skew-symmetric form $(\nabla_X \phi) Y = -g(X, \phi Y)\xi - \eta(Y)\phi X$ of the
Kenmotsu covariant-derivative characterization (since $\langle \phi X, Y \rangle =
-\langle X, \phi Y \rangle$). -/
theorem isKenmotsu_iff_covDerivPhi_neg_inner [T2Space M] (S : AlmostContactMetricStructure I M) :
    IsKenmotsu S ↔
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
          S.covDerivPhi X Y x =
            -inner ℝ (X x) (S.φ x (Y x)) • S.ξ x - S.η x (Y x) • S.φ x (X x) := by
  rw [isKenmotsu_iff_covDerivPhi]
  refine forall₄_congr fun X Y _ _ ↦ forall_congr' fun x ↦ ?_
  rw [S.inner_φ_left x (X x) (Y x), neg_smul]

/-- On a Kenmotsu manifold, $\nabla_u \xi = u - \eta(u)\xi$ for every tangent vector $u$. -/
theorem IsKenmotsu.covDeriv_ξ [T2Space M] {S : AlmostContactMetricStructure I M}
    (hk : IsKenmotsu S) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x := by
  simpa using ((isKenmotsu_iff_isBetaKenmotsu_one S).mp hk).covDeriv_ξ x u

end SmoothRiemannian
end ExteriorAndKenmotsu

end Papers.arxiv_1805_04451
