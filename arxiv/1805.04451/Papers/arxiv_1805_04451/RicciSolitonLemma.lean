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

public import PaperLib.Geometry.Contact.TransSasakianCurvature
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Ricci Soliton Equations, Regimes, and Cho's Norm–Divergence Identity

This module formalizes the general Riemannian Ricci soliton preliminaries and Cho's pointwise
norm–divergence identity from `arXiv:1805.04451v2` (Fatemah Mofarreh and Uday Chand De, *A note on
Ricci soliton in almost Kenmotsu manifold*, `Revise_akm.tex`) under standard Lean axioms on
arbitrary smooth finite-dimensional Hausdorff Riemannian manifolds `(M, g)` (without compactness
or boundaryless hypotheses):

1. **Ricci soliton equation, sign regimes, and Einstein / Ricci-flow reductions**: equivalence of
   `TauCeti.Manifold.IsRicciSoliton` with both the Lie-derivative equation
   $\pounds_{\mathcal{V}} g + 2\,\mathrm{Ric} - 2\lambda g = 0$ and the Levi-Civita
   covariant-derivative equation
   $\frac{1}{2}(\langle \nabla_E \mathcal{V}, F \rangle + \langle \nabla_F \mathcal{V}, E \rangle)
   + \mathrm{Ric}(E, F) - \lambda \langle E, F \rangle = 0$; the shrinking ($\lambda > 0$), steady
   ($\lambda = 0$), and expanding ($\lambda < 0$) regimes with their exhaustive mutually exclusive
   trichotomy and Euclidean radial witnesses; Einstein reduction when $\mathcal{V} = 0$ or
   $\mathcal{V}$ is Killing; and the stationary Ricci-flow witness for steady Killing solitons.
2. **Ricci operator smoothness and contracted-Bianchi divergence formula**: smoothness of the
   sections $y \mapsto Q_y(\mathcal{V}_y)$ and
   $y \mapsto \lambda \mathcal{V}_y - Q_y(\mathcal{V}_y)$ for smooth $\mathcal{V}$, together with
   the twice-contracted second Bianchi identity for $\mathrm{div}(Q \mathcal{V})$:
   $$2\,\mathrm{div}(Q \mathcal{V})_x = d\mathrm{Scal}_x(\mathcal{V}_x) +
     2 \sum_i \mathrm{Ric}_x(b_i, \nabla_{b_i} \mathcal{V}).$$
3. **Cho's Ricci soliton norm–divergence identity**: for every Ricci soliton
   $(g, \mathcal{V}, \lambda)$,
   $$\frac{1}{2}\,\|\pounds_{\mathcal{V}} g\|_{\mathrm{HS}}^2 =
     d\mathrm{Scal}(\mathcal{V}) + 2\,\mathrm{div}(\lambda \mathcal{V} - Q \mathcal{V}),$$
   in both intrinsic Hilbert–Schmidt form and orthonormal-basis form, together with the Killing
   characterization $\|\pounds_{\mathcal{V}} g\|_{\mathrm{HS}}^2 = 0 \iff \mathcal{V} \text{ is
   Killing}$ and the constant-scalar-curvature Killing reduction.

## Main declarations

- `Papers.arxiv_1805_04451.isRicciSoliton_iff_lieDerivMetric_add_two_ricci_sub_two_lam`,
  `Papers.arxiv_1805_04451.isRicciSoliton_iff_half_covDeriv_add_ricci_sub_lam`: Lie-derivative
  and Levi-Civita covariant-derivative forms of the Ricci soliton equation.
- `Papers.arxiv_1805_04451.IsShrinkingRicciSoliton`,
  `Papers.arxiv_1805_04451.IsSteadyRicciSoliton`,
  `Papers.arxiv_1805_04451.IsExpandingRicciSoliton`,
  `Papers.arxiv_1805_04451.isShrinking_or_isSteady_or_isExpanding`: shrinking, steady, and
  expanding Ricci soliton regimes and their mutually exclusive trichotomy.
- `Papers.arxiv_1805_04451.ricciTensor_eq_of_isRicciSoliton_zero`,
  `Papers.arxiv_1805_04451.isEinstein_of_isRicciSoliton_zero`,
  `Papers.arxiv_1805_04451.ricciTensor_eq_of_isRicciSoliton_isKillingField`,
  `Papers.arxiv_1805_04451.isEinstein_of_isRicciSoliton_isKillingField`: Einstein reductions.
- `Papers.arxiv_1805_04451.contMDiff_ricciOperator_apply`,
  `Papers.arxiv_1805_04451.contMDiff_lam_smul_sub_ricciOperator`,
  `Papers.arxiv_1805_04451.two_mul_divergence_ricciOperator_apply`: smoothness of $Q \mathcal{V}$
  and contracted-Bianchi divergence formula.
- `Papers.arxiv_1805_04451.half_hilbertSchmidtNormSq_lieDerivMetric_eq`,
  `Papers.arxiv_1805_04451.half_sum_sq_lieDerivMetric_eq`,
  `Papers.arxiv_1805_04451.hilbertSchmidtNormSq_lieDerivMetric_eq_zero_iff_isKillingField`:
  Cho's Ricci soliton norm–divergence identity and Killing-field characterization.

## Source correspondence

- `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 1 (Eq. (1.1), lines 116–120) and Section 3
  (Eq. (3.1), lines 171–173): Ricci soliton equation, covariant form, shrinking/steady/expanding
  classification, Einstein specialization when $\mathcal{V} = 0$ or Killing, and stationary
  Ricci-flow connection.
- `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 2, Lemma 2.1 (Eq. (2.7), lines 162–167) and
  Section 3 (Eqs. (3.7)–(3.8), lines 201–215): Cho's identity
  $\frac{1}{2}\|\pounds_{\mathcal{V}} g\|^2 = dr(\mathcal{V}) + 2\,\mathrm{div}(\lambda \mathcal{V}
  - Q \mathcal{V})$ and vanishing-norm Killing criterion.
-/

public section

open Bundle CovariantDerivative FiberBundle
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_1805_04451

/-! ### 1. Ricci Soliton Equation, Sign Regimes, and Einstein Reduction -/

section SolitonEquationAndRegimes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Characterization of a Riemannian Ricci soliton `(V, λ)` via the Lie-derivative equation
`(𝓛_V g)_x(u, v) + 2 Ric_x(u, v) - 2 λ ⟪u, v⟫ = 0`. -/
theorem isRicciSoliton_iff_lieDerivMetric_add_two_ricci_sub_two_lam
    {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    TauCeti.Manifold.IsRicciSoliton I V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I V x u v +
          2 * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
          2 * lam * inner ℝ u v = 0 := by
  rw [TauCeti.Manifold.isRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  constructor <;> intro h <;> linarith

/-- Characterization of a Riemannian Ricci soliton `(V, λ)` in Levi-Civita covariant-derivative
form `(1 / 2) (⟪∇_u V, v⟫ + ⟪∇_v V, u⟫) + Ric_x(u, v) - λ ⟪u, v⟫ = 0`. -/
theorem isRicciSoliton_iff_half_covDeriv_add_ricci_sub_lam
    {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    TauCeti.Manifold.IsRicciSoliton I V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) *
            (inner ℝ (CovariantDerivative.leviCivitaConnection I M V x u) v +
              inner ℝ (CovariantDerivative.leviCivitaConnection I M V x v) u) +
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v -
          lam * inner ℝ u v = 0 := by
  rw [TauCeti.Manifold.isRicciSoliton_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  rw [TauCeti.Manifold.lieDerivMetric_apply,
    real_inner_comm u (CovariantDerivative.leviCivitaConnection I M V x v)]
  constructor <;> intro h <;> linarith

variable (I) in
/-- A **shrinking Ricci soliton**: a Ricci soliton `(g, V, λ)` with positive soliton constant
`0 < λ`. -/
def IsShrinkingRicciSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop :=
  TauCeti.Manifold.IsRicciSoliton I V lam ∧ 0 < lam

/-- Definitional unfolding of `IsShrinkingRicciSoliton`. -/
theorem isShrinkingRicciSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsShrinkingRicciSoliton I V lam = (TauCeti.Manifold.IsRicciSoliton I V lam ∧ 0 < lam) := by
  rfl

/-- Logical characterization of `IsShrinkingRicciSoliton`. -/
@[simp, grind =]
theorem isShrinkingRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsShrinkingRicciSoliton I V lam ↔ TauCeti.Manifold.IsRicciSoliton I V lam ∧ 0 < lam := by
  rfl

variable (I) in
/-- A **steady Ricci soliton**: a Ricci soliton `(g, V, λ)` with vanishing soliton constant
`λ = 0`. -/
def IsSteadyRicciSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop :=
  TauCeti.Manifold.IsRicciSoliton I V lam ∧ lam = 0

/-- Definitional unfolding of `IsSteadyRicciSoliton`. -/
theorem isSteadyRicciSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsSteadyRicciSoliton I V lam = (TauCeti.Manifold.IsRicciSoliton I V lam ∧ lam = 0) := by
  rfl

/-- Logical characterization of `IsSteadyRicciSoliton`. -/
@[simp, grind =]
theorem isSteadyRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsSteadyRicciSoliton I V lam ↔ TauCeti.Manifold.IsRicciSoliton I V lam ∧ lam = 0 := by
  rfl

variable (I) in
/-- An **expanding Ricci soliton**: a Ricci soliton `(g, V, λ)` with negative soliton constant
`λ < 0`. -/
def IsExpandingRicciSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop :=
  TauCeti.Manifold.IsRicciSoliton I V lam ∧ lam < 0

/-- Definitional unfolding of `IsExpandingRicciSoliton`. -/
theorem isExpandingRicciSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsExpandingRicciSoliton I V lam = (TauCeti.Manifold.IsRicciSoliton I V lam ∧ lam < 0) := by
  rfl

/-- Logical characterization of `IsExpandingRicciSoliton`. -/
@[simp, grind =]
theorem isExpandingRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsExpandingRicciSoliton I V lam ↔ TauCeti.Manifold.IsRicciSoliton I V lam ∧ lam < 0 := by
  rfl

/-- **Soliton sign trichotomy**: every Ricci soliton `(g, V, λ)` is shrinking, steady, or
expanding. -/
theorem isShrinking_or_isSteady_or_isExpanding {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I V lam) :
    IsShrinkingRicciSoliton I V lam ∨ IsSteadyRicciSoliton I V lam ∨
      IsExpandingRicciSoliton I V lam := by
  rcases lt_trichotomy 0 lam with hpos | rfl | hneg
  · exact Or.inl ⟨hsol, hpos⟩
  · exact Or.inr (Or.inl ⟨hsol, rfl⟩)
  · exact Or.inr (Or.inr ⟨hsol, hneg⟩)

/-- Shrinking and steady Ricci soliton regimes are mutually exclusive. -/
theorem not_isShrinking_and_isSteady {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    ¬ (IsShrinkingRicciSoliton I V lam ∧ IsSteadyRicciSoliton I V lam) := by
  rintro ⟨⟨_, hpos⟩, ⟨_, rfl⟩⟩
  exact lt_irrefl 0 hpos

/-- Shrinking and expanding Ricci soliton regimes are mutually exclusive. -/
theorem not_isShrinking_and_isExpanding {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    ¬ (IsShrinkingRicciSoliton I V lam ∧ IsExpandingRicciSoliton I V lam) := by
  rintro ⟨⟨_, hpos⟩, ⟨_, hneg⟩⟩
  exact lt_asymm hpos hneg

/-- Steady and expanding Ricci soliton regimes are mutually exclusive. -/
theorem not_isSteady_and_isExpanding {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    ¬ (IsSteadyRicciSoliton I V lam ∧ IsExpandingRicciSoliton I V lam) := by
  rintro ⟨⟨_, rfl⟩, ⟨_, hneg⟩⟩
  exact lt_irrefl 0 hneg

/-- If the zero vector field defines a Ricci soliton with constant `λ`, then `Ric = λ g`. -/
theorem ricciTensor_eq_of_isRicciSoliton_zero {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I (0 : Π x : M, TangentSpace I x) lam)
    (x : M) (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v :=
  hsol.ricciTensor_eq_of_isKillingField TauCeti.Manifold.isKillingField_zero x u v

/-- A Ricci soliton with zero potential vector field is an Einstein manifold. -/
theorem isEinstein_of_isRicciSoliton_zero {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I (0 : Π x : M, TangentSpace I x) lam) :
    (CovariantDerivative.leviCivitaConnection I M).IsEinstein :=
  hsol.isEinstein_of_isKillingField TauCeti.Manifold.isKillingField_zero

/-- If a Ricci soliton `(g, V, λ)` has a Killing potential vector field `V`, then `Ric = λ g`. -/
theorem ricciTensor_eq_of_isRicciSoliton_isKillingField {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I V lam) (hK : TauCeti.Manifold.IsKillingField I V)
    (x : M) (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v :=
  hsol.ricciTensor_eq_of_isKillingField hK x u v

/-- A Ricci soliton whose potential vector field is Killing is an Einstein manifold. -/
theorem isEinstein_of_isRicciSoliton_isKillingField {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I V lam) (hK : TauCeti.Manifold.IsKillingField I V) :
    (CovariantDerivative.leviCivitaConnection I M).IsEinstein :=
  hsol.isEinstein_of_isKillingField hK

/-- Transporting `ricciTensor` along an equality between the ambient `RiemannianBundle` metric and
an explicitly installed `ContMDiffRiemannianMetric`. -/
private theorem ricciTensor_leviCivitaConnection_eq_of_riemannianBundle_eq
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N]
    [inst : RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : N ↦ TangentSpace I x)}
    (hg : RiemannianBundle.g = g.toRiemannianMetric) (x : N) :
    (let _ : RiemannianBundle (fun x : N ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I N).ricciTensor x) =
      (CovariantDerivative.leviCivitaConnection I N).ricciTensor x := by
  obtain ⟨_⟩ := inst
  subst hg
  rfl

/-- A steady Ricci soliton with a Killing potential vector field is Ricci-flat and therefore
defines a stationary solution of Hamilton's Ricci flow `∂_t g = -2 Ric` on `Set.univ`. -/
theorem isRicciFlowFamily_const_of_isSteadyRicciSoliton_isKillingField
    {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsteady : IsSteadyRicciSoliton I V lam) (hK : TauCeti.Manifold.IsKillingField I V) :
    TauCeti.Manifold.IsRicciFlowFamily (I := I)
      (fun _ ↦ ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x))
      Set.univ := by
  rcases hsteady with ⟨hsol, rfl⟩
  rw [TauCeti.Manifold.isRicciFlowFamily_const_iff]
  intro x u v
  let g₀ : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y) :=
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  have hg₀ : (RiemannianBundle.g (E := fun y : M ↦ TangentSpace I y)) =
      g₀.toRiemannianMetric := by
    cases h1 : (RiemannianBundle.g (E := fun y : M ↦ TangentSpace I y)) with
    | mk i1 s1 p1 c1 b1 =>
      cases h2 : g₀.toRiemannianMetric with
      | mk i2 s2 p2 c2 b2 =>
        congr 1; funext y; ext w₁ w₂
        have heq := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
          (IB := I) (n := ∞) (F := E) (V := fun z : M ↦ TangentSpace I z) y w₁ w₂
        change g₀.toRiemannianMetric.inner y w₁ w₂ =
          (RiemannianBundle.g (E := fun z : M ↦ TangentSpace I z)).inner y w₁ w₂ at heq
        rw [h1, h2] at heq
        exact heq.symm
  have htr := ricciTensor_leviCivitaConnection_eq_of_riemannianBundle_eq (g := g₀) hg₀ x
  rw [congr($htr u v)]
  simpa using ricciTensor_eq_of_isRicciSoliton_isKillingField hsol hK x u v

end SolitonEquationAndRegimes

/-! ### 2. Euclidean Regime Witnesses -/

section EuclideanRegimeWitnesses

/-- Shrinking Euclidean radial Ricci soliton witness on `EuclideanSpace ℝ (Fin d)` for any `λ > 0`.
-/
theorem isShrinkingRicciSoliton_euclideanRadial (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IsShrinkingRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm (lam • x))
      lam :=
  ⟨TauCeti.Manifold.isRicciSoliton_euclideanRadial d lam, hlam⟩

/-- Steady Euclidean radial Ricci soliton witness on `EuclideanSpace ℝ (Fin d)` with `λ = 0`. -/
theorem isSteadyRicciSoliton_euclideanRadial (d : ℕ) :
    IsSteadyRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm ((0 : ℝ) • x))
      0 :=
  ⟨TauCeti.Manifold.isRicciSoliton_euclideanRadial d 0, rfl⟩

/-- Expanding Euclidean radial Ricci soliton witness on `EuclideanSpace ℝ (Fin d)` for any `λ < 0`.
-/
theorem isExpandingRicciSoliton_euclideanRadial (d : ℕ) {lam : ℝ} (hlam : lam < 0) :
    IsExpandingRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x).symm (lam • x))
      lam :=
  ⟨TauCeti.Manifold.isRicciSoliton_euclideanRadial d lam, hlam⟩

end EuclideanRegimeWitnesses

/-! ### 3. Ricci Operator Smoothness and Contracted-Bianchi Divergence Formula -/

section RicciOperatorDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For any smooth vector field `V`, applying the Riemannian Ricci operator `Q` pointwise produces
a smooth vector field `y ↦ Q_y(V_y)`. -/
theorem contMDiff_ricciOperator_apply {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% fun y ↦ TauCeti.Manifold.ricciOperator I y (V y)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  refine Riemannian.Tensor.contMDiffAt_rieszDual x (mem_chart_source H x) fun j ↦ ?_
  have hframe := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j
  rw [TangentBundle.trivializationAt_baseSet] at hframe
  have hframeAt : CMDiffAt ∞ (T% (Riemannian.Tensor.chartLocalFrame (I := I) x j)) x :=
    hframe.contMDiffAt ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  exact (CovariantDerivative.leviCivitaConnection I M).contMDiffAt_ricciTensor_apply
    hV.contMDiffAt hframeAt

/-- For any smooth vector field `V` and constant `λ : ℝ`, the vector field `y ↦ λ • V_y - Q_y(V_y)`
is smooth. -/
theorem contMDiff_lam_smul_sub_ricciOperator {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (lam : ℝ) :
    CMDiff ∞ (T% fun y ↦ lam • V y - TauCeti.Manifold.ricciOperator I y (V y)) :=
  (hV.const_smul_section : CMDiff ∞ (T% (lam • V))).sub_section
    (contMDiff_ricciOperator_apply hV)

/-- **Contracted-Bianchi divergence identity for `Q V`**: for every smooth vector field `V`, point
`x : M`, and orthonormal basis `b` of `T_x M`,
`2 * div (Q V)(x) = d(Scal)_x(V_x) + 2 * ∑ i, Ric_x(b i, ∇_{b i} V)`. -/
theorem two_mul_divergence_ricciOperator_apply {ι : Type*} [Fintype ι]
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    2 * TauCeti.Manifold.divergence I (fun y ↦ TauCeti.Manifold.ricciOperator I y (V y)) x =
      mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x (V x) +
        2 * ∑ i, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b i)
          (CovariantDerivative.leviCivitaConnection I M V x (b i)) := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  set QV : Π y : M, TangentSpace I y := fun y ↦ TauCeti.Manifold.ricciOperator I y (V y)
  have hQV : CMDiff ∞ (T% QV) := contMDiff_ricciOperator_apply hV
  have hterm (i : ι) :
      inner ℝ (cov QV x (b i)) (b i) =
        cov.derivRicciTensor x (b i) (V x) (b i) +
          cov.ricciTensor x (b i) (cov V x (b i)) := by
    obtain ⟨B, hB, hBx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
    have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
    have hBd : MDiffAt (T% B) x := hB.mdifferentiableAt (by simp)
    have hQVd : MDiffAt (T% QV) x := hQV.mdifferentiableAt (by simp)
    have hm := hcov.mvfderiv_inner_eq (FiberBundle.extend E (b i)) hQVd hBd
    simp only [FiberBundle.extend_apply_self] at hm
    have hfun : (fun y ↦ inner ℝ (QV y) (B y)) = fun y ↦ cov.ricciTensor y (V y) (B y) :=
      funext fun y ↦ TauCeti.Manifold.inner_ricciOperator I y (V y) (B y)
    rw [hfun, hBx, TauCeti.Manifold.inner_ricciOperator I x (V x) (cov B x (b i))] at hm
    have hdR := cov.derivRicciTensor_apply hVd hBd (b i)
    rw [hBx] at hdR
    have hcomm1 : cov.derivRicciTensor x (V x) (b i) (b i) =
        cov.derivRicciTensor x (b i) (V x) (b i) :=
      congr($(hcov.derivRicciTensor_comm ht x (V x) (b i)) (b i))
    have hcomm2 : cov.ricciTensor x (cov V x (b i)) (b i) =
        cov.ricciTensor x (b i) (cov V x (b i)) :=
      CovariantDerivative.IsMetricCompatible.ricciTensor_comm cov hcov ht x (cov V x (b i)) (b i)
    linarith
  have hsum : ∑ i, inner ℝ (cov QV x (b i)) (b i) =
      ∑ i, (cov.derivRicciTensor x (b i) (V x) (b i) +
        cov.ricciTensor x (b i) (cov V x (b i))) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [TauCeti.Manifold.divergence_eq_sum_inner I QV x b, hsum, Finset.sum_add_distrib, mul_add,
    hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b (V x)]

end RicciOperatorDivergence

/-! ### 4. Cho's Ricci Soliton Norm–Divergence Identity and Killing Criterion -/

section NormZeroPointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise positive-definiteness of the Hilbert–Schmidt norm of `𝓛_V g`:
`‖(𝓛_V g)_x‖_HS² = 0 ↔ (𝓛_V g)_x = 0`. -/
theorem hilbertSchmidtNormSq_lieDerivMetric_eq_zero_iff
    {V : Π x : M, TangentSpace I x} {x : M} :
    LinearMap.BilinForm.hilbertSchmidtNormSq
        (TauCeti.Manifold.lieDerivMetric I V x).toLinearMap₁₂ = 0 ↔
      TauCeti.Manifold.lieDerivMetric I V x = 0 := by
  rw [LinearMap.BilinForm.hilbertSchmidtNormSq_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext u v
  exact congr($h u v)

end NormZeroPointwise

section ChoRicciSolitonIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise divergence linearity for `y ↦ λ • V_y - Q_y(V_y)` when `V` is smooth. -/
private theorem divergence_lam_smul_sub_ricciOperator {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (lam : ℝ) (x : M) :
    TauCeti.Manifold.divergence I
        (fun y ↦ lam • V y - TauCeti.Manifold.ricciOperator I y (V y)) x =
      lam * TauCeti.Manifold.divergence I V x -
        TauCeti.Manifold.divergence I (fun y ↦ TauCeti.Manifold.ricciOperator I y (V y)) x := by
  set QV : Π y : M, TangentSpace I y := fun y ↦ TauCeti.Manifold.ricciOperator I y (V y)
  have hQV : CMDiff ∞ (T% QV) := contMDiff_ricciOperator_apply hV
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hQVd : MDiffAt (T% QV) x := hQV.mdifferentiableAt (by simp)
  have hlVd : MDiffAt (T% (lam • V)) x :=
    (hV.const_smul_section : CMDiff ∞ (T% (lam • V))).mdifferentiableAt (by simp)
  have hnQVd : MDiffAt (T% ((-1 : ℝ) • QV)) x :=
    (hQV.const_smul_section : CMDiff ∞ (T% ((-1 : ℝ) • QV))).mdifferentiableAt (by simp)
  have hsplit : (fun y ↦ lam • V y - QV y) = (lam • V) + ((-1 : ℝ) • QV) := by
    funext y; simp [sub_eq_add_neg]
  rw [hsplit, TauCeti.Manifold.divergence_add I (lam • V) ((-1 : ℝ) • QV) x hlVd hnQVd,
    TauCeti.Manifold.divergence_smul I lam V x hVd,
    TauCeti.Manifold.divergence_smul I (-1 : ℝ) QV x hQVd]
  ring

/-- **Cho's Ricci soliton norm–divergence identity (orthonormal-basis form)**: for any Ricci
soliton `(g, V, λ)` on a smooth Riemannian manifold `M`, point `x : M`, and orthonormal basis `b`
of `T_x M`,
`(1 / 2) * ∑ i, ∑ j, ((𝓛_V g)_x(b i, b j))² = d(Scal)_x(V_x) + 2 * div (λ V - Q V)(x)`. -/
theorem half_sum_sq_lieDerivMetric_eq {ι : Type*} [Fintype ι]
    {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I V lam) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (1 / 2 : ℝ) * ∑ i, ∑ j, (TauCeti.Manifold.lieDerivMetric I V x (b i) (b j)) ^ 2 =
      mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x (V x) +
        2 * TauCeti.Manifold.divergence I
          (fun y ↦ lam • V y - TauCeti.Manifold.ricciOperator I y (V y)) x := by
  classical
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  have hL_eq (u v : TangentSpace I x) :
      TauCeti.Manifold.lieDerivMetric I V x u v =
        2 * (lam * inner ℝ u v - cov.ricciTensor x u v) := by
    have h := hsol.soliton_eq x u v
    linarith
  have hsq (i j : ι) :
      (1 / 2 : ℝ) * (TauCeti.Manifold.lieDerivMetric I V x (b i) (b j)) ^ 2 =
        (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
            inner ℝ (cov V x (b i)) (b j) +
          (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
            inner ℝ (b i) (cov V x (b j)) := by
    have h1 := hL_eq (b i) (b j)
    have h2 : TauCeti.Manifold.lieDerivMetric I V x (b i) (b j) =
        inner ℝ (cov V x (b i)) (b j) + inner ℝ (b i) (cov V x (b j)) :=
      TauCeti.Manifold.lieDerivMetric_apply V x (b i) (b j)
    calc
      (1 / 2 : ℝ) * (TauCeti.Manifold.lieDerivMetric I V x (b i) (b j)) ^ 2
        = (1 / 2 : ℝ) * (TauCeti.Manifold.lieDerivMetric I V x (b i) (b j) *
            TauCeti.Manifold.lieDerivMetric I V x (b i) (b j)) := by ring
      _ = (1 / 2 : ℝ) * ((2 * (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j))) *
            (inner ℝ (cov V x (b i)) (b j) + inner ℝ (b i) (cov V x (b j)))) := by
            rw [← h1]; conv_rhs => rw [← h2]
      _ = _ := by ring
  have hswap :
      ∑ i, ∑ j, (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
          inner ℝ (b i) (cov V x (b j)) =
        ∑ i, ∑ j, (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
          inner ℝ (cov V x (b i)) (b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (b j) (b i),
      CovariantDerivative.IsMetricCompatible.ricciTensor_comm cov hcov ht x (b j) (b i),
      real_inner_comm (b j) (cov V x (b i))]
  have hsum_lam (i : ι) :
      ∑ j, lam * inner ℝ (b i) (b j) * inner ℝ (cov V x (b i)) (b j) =
        lam * inner ℝ (cov V x (b i)) (b i) := by
    simp only [orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero, zero_mul,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum_ric (i : ι) :
      ∑ j, cov.ricciTensor x (b i) (b j) * inner ℝ (cov V x (b i)) (b j) =
        cov.ricciTensor x (b i) (cov V x (b i)) := by
    conv_rhs => rw [← b.sum_repr' (cov V x (b i))]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (b j) (cov V x (b i)), mul_comm]
  have hinner_sum :
      ∑ i, ∑ j, (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
          inner ℝ (cov V x (b i)) (b j) =
        lam * TauCeti.Manifold.divergence I V x -
          ∑ i, cov.ricciTensor x (b i) (cov V x (b i)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hsum_lam, hsum_ric]
    rw [← Finset.mul_sum, ← TauCeti.Manifold.divergence_eq_sum_inner I V x b]
  have hnorm :
      (1 / 2 : ℝ) * ∑ i, ∑ j, (TauCeti.Manifold.lieDerivMetric I V x (b i) (b j)) ^ 2 =
        2 * lam * TauCeti.Manifold.divergence I V x -
          2 * ∑ i, cov.ricciTensor x (b i) (cov V x (b i)) := by
    calc
      (1 / 2 : ℝ) * ∑ i, ∑ j, (TauCeti.Manifold.lieDerivMetric I V x (b i) (b j)) ^ 2
        = ∑ i, ∑ j, (1 / 2 : ℝ) * (TauCeti.Manifold.lieDerivMetric I V x (b i) (b j)) ^ 2 := by
            simp_rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, ((lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
            inner ℝ (cov V x (b i)) (b j) +
          (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
            inner ℝ (b i) (cov V x (b j))) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsq i j
      _ = (∑ i, ∑ j, (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
            inner ℝ (cov V x (b i)) (b j)) +
          (∑ i, ∑ j, (lam * inner ℝ (b i) (b j) - cov.ricciTensor x (b i) (b j)) *
            inner ℝ (b i) (cov V x (b j))) := by
            simp_rw [Finset.sum_add_distrib]
      _ = _ := by
            rw [hswap, hinner_sum]
            ring
  have hbianchi := two_mul_divergence_ricciOperator_apply hsol.contMDiff x b
  have hdiv := divergence_lam_smul_sub_ricciOperator hsol.contMDiff lam x
  linarith

/-- **Cho's Ricci soliton norm–divergence identity**: for any Ricci soliton `(g, V, λ)` on a
smooth finite-dimensional Hausdorff Riemannian manifold `(M, g)` and any `x : M`,
`(1 / 2) * ‖𝓛_V g‖_HS² = d(Scal)_x(V_x) + 2 * div (λ V - Q V)(x)`. -/
theorem half_hilbertSchmidtNormSq_lieDerivMetric_eq {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I V lam) (x : M) :
    (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq
        (TauCeti.Manifold.lieDerivMetric I V x).toLinearMap₁₂ =
      mvfderiv I (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x (V x) +
        2 * TauCeti.Manifold.divergence I
          (fun y ↦ lam • V y - TauCeti.Manifold.ricciOperator I y (V y)) x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum _ b]
  exact half_sum_sq_lieDerivMetric_eq hsol x b

/-- A smooth vector field `V` is a Killing vector field if and only if the squared Hilbert–Schmidt
norm `‖(𝓛_V g)_x‖_HS²` vanishes at every point `x : M`. -/
theorem hilbertSchmidtNormSq_lieDerivMetric_eq_zero_iff_isKillingField
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    (∀ x : M, LinearMap.BilinForm.hilbertSchmidtNormSq
        (TauCeti.Manifold.lieDerivMetric I V x).toLinearMap₁₂ = 0) ↔
      TauCeti.Manifold.IsKillingField I V := by
  rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero]
  simp only [hilbertSchmidtNormSq_lieDerivMetric_eq_zero_iff, hV, true_and]

/-- Specialization of Cho's identity when the scalar curvature is constant:
`(1 / 2) * ‖(𝓛_V g)_x‖_HS² = 2 * div (λ V - Q V)(x)`. -/
theorem half_hilbertSchmidtNormSq_lieDerivMetric_eq_of_scalarCurvature_eq_const
    {V : Π x : M, TangentSpace I x} {lam c : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I V lam)
    (hscal : ∀ y : M, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature y = c)
    (x : M) :
    (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq
        (TauCeti.Manifold.lieDerivMetric I V x).toLinearMap₁₂ =
      2 * TauCeti.Manifold.divergence I
        (fun y ↦ lam • V y - TauCeti.Manifold.ricciOperator I y (V y)) x := by
  have hc : (CovariantDerivative.leviCivitaConnection I M).scalarCurvature = fun _ ↦ c :=
    funext hscal
  rw [half_hilbertSchmidtNormSq_lieDerivMetric_eq hsol x, hc, mvfderiv_const,
    zero_apply, zero_add]

/-- If `(g, V, λ)` is a Ricci soliton with constant scalar curvature and `Q V = λ V` everywhere,
then `V` is a Killing vector field. -/
theorem isKillingField_of_isRicciSoliton_of_scalarCurvature_eq_const_of_ricciOperator_eq
    {V : Π x : M, TangentSpace I x} {lam c : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I V lam)
    (hscal : ∀ y : M, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature y = c)
    (hQ : ∀ y : M, TauCeti.Manifold.ricciOperator I y (V y) = lam • V y) :
    TauCeti.Manifold.IsKillingField I V := by
  rw [← hilbertSchmidtNormSq_lieDerivMetric_eq_zero_iff_isKillingField hsol.contMDiff]
  intro x
  have hzero_field : (fun y ↦ lam • V y - TauCeti.Manifold.ricciOperator I y (V y)) = 0 := by
    funext y
    rw [hQ y, sub_self, Pi.zero_apply]
  have hid := half_hilbertSchmidtNormSq_lieDerivMetric_eq_of_scalarCurvature_eq_const hsol hscal x
  rw [hzero_field, TauCeti.Manifold.divergence_zero] at hid
  linarith

end ChoRicciSolitonIdentity

end Papers.arxiv_1805_04451
