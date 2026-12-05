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

public import Papers.arxiv_1805_04451.AlmostKenmotsuOperators
public import Papers.arxiv_1805_04451.RicciSolitonLemma

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Trace

/-!
# Non-Existence of Reeb Ricci Solitons in Almost Kenmotsu Manifolds

This module formalizes Section 3 of `arXiv:1805.04451v2` (Fatemah Mofarreh and Uday Chand De,
*A note on Ricci soliton in almost Kenmotsu manifold*, `Revise_akm.tex`), under standard Lean
axioms on smooth finite-dimensional Hausdorff Riemannian manifolds `(M, g)`:

1. **Metric Lie derivative and Reeb Ricci soliton equations**: explicit formula
   $(\pounds_\xi g)(E, F) = 2(\langle E, F \rangle - \eta(E)\eta(F) - \langle \phi h E, F
   \rangle)$ on an almost Kenmotsu manifold, together with the Lie-derivative, covariant-derivative,
   expanded covariant-derivative, and simplified Ricci-tensor characterizations of a Reeb Ricci
   soliton $(g, \xi, \lambda)$ and the resulting Ricci operator formulas
   $Q E = (\lambda - 1) E + \eta(E)\xi + \phi h E$ and $Q\xi = \lambda \xi$.
2. **Scalar curvature constancy and Killing reduction**: orthonormal-basis contraction of the Ricci
   tensor yielding the constant scalar curvature formula
   $r = \lambda\,\dim \mathcal{M} - (\dim \mathcal{M} - 1) = \lambda(2n + 1) - 2n$, vanishing
   derivative $dr = 0$, specialization of Cho's norm–divergence identity to
   $\frac{1}{2}\|\pounds_\xi g\|_{\mathrm{HS}}^2 = 2\,\mathrm{div}(\lambda \xi - Q\xi) = 0$,
   and the deduction that $\xi$ is a Killing vector field whenever $(g, \xi, \lambda)$ is a Ricci
   soliton (valid unconditionally across all dimensions $n \ge 0$).
3. **Non-Killing Reeb field and non-existence of Reeb Ricci solitons**: vanishing divergence of
   every Killing vector field versus $\mathrm{div}(\xi) = \dim \mathcal{M} - 1 = 2n \ge 2$ on every
   nonempty almost Kenmotsu manifold of dimension $\dim \mathcal{M} = 2n + 1 \ge 3$ ($n \ge 1$),
   establishing that $\xi$ is never Killing and hence no Reeb Ricci soliton $(g, \xi, \lambda)$
   (shrinking, steady, or expanding, in either sign convention) exists on an almost Kenmotsu or
   Kenmotsu manifold of dimension at least $3$.

## Main declarations

- `Papers.arxiv_1805_04451.IsAlmostKenmotsu.lieDerivMetric_ξ`: metric Lie derivative along $\xi$
  on an almost Kenmotsu manifold.
- `Papers.arxiv_1805_04451.isRicciSoliton_ξ_iff_lieDerivMetric`,
  `Papers.arxiv_1805_04451.isRicciSoliton_ξ_iff_covDeriv`,
  `Papers.arxiv_1805_04451.IsAlmostKenmotsu.isRicciSoliton_ξ_iff_expanded_covDeriv`,
  `Papers.arxiv_1805_04451.IsAlmostKenmotsu.isRicciSoliton_ξ_iff_ricciTensor`: equivalent forms
  of the Reeb Ricci soliton equation.
- `Papers.arxiv_1805_04451.IsAlmostKenmotsu.ricciTensor_eq_of_isRicciSoliton_ξ`,
  `Papers.arxiv_1805_04451.IsAlmostKenmotsu.ricciOperator_eq_of_isRicciSoliton_ξ`,
  `Papers.arxiv_1805_04451.IsAlmostKenmotsu.ricciOperator_ξ_eq_of_isRicciSoliton_ξ`,
  `Papers.arxiv_1805_04451.IsAlmostKenmotsu.ricciTensor_ξ_ξ_eq_of_isRicciSoliton_ξ`: Ricci tensor
  and Ricci operator formulas for a Reeb Ricci soliton.
- `IsAlmostKenmotsu.scalarCurvature_eq_of_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.scalarCurvature_eq_two_mul_add_one_of_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.mvfderiv_scalarCurvature_eq_zero_of_isRicciSoliton_ξ`: constant scalar
  curvature $r = \lambda(2n + 1) - 2n$ and $dr = 0$.
- `IsAlmostKenmotsu.half_hilbertSchmidtNormSq_lieDerivMetric_ξ_eq`,
  `IsAlmostKenmotsu.hilbertSchmidtNormSq_lieDerivMetric_ξ_eq_zero_of_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.isKillingField_ξ_of_isRicciSoliton_ξ`: norm–divergence reduction and Killing
  deduction for $\xi$.
- `Papers.arxiv_1805_04451.divergence_eq_zero_of_isKillingField`,
  `Papers.arxiv_1805_04451.one_lt_finrank_iff_three_le_finrank`,
  `IsAlmostKenmotsu.not_isKillingField_ξ`,
  `IsAlmostKenmotsu.not_isKillingField_ξ_of_finrank_eq_two_mul_add_one`: non-Killing property of
  the Reeb vector field for $\dim \mathcal{M} = 2n + 1 \ge 3$.
- `IsAlmostKenmotsu.not_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.not_exists_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.not_exists_isRicciSoliton_ξ_of_finrank_eq_two_mul_add_one`,
  `IsAlmostKenmotsu.not_isShrinkingRicciSoliton_ξ`,
  `IsAlmostKenmotsu.not_isSteadyRicciSoliton_ξ`,
  `IsAlmostKenmotsu.not_isExpandingRicciSoliton_ξ`,
  `IsKenmotsu.not_exists_isRicciSoliton_ξ`: main non-existence theorem and regime/Kenmotsu
  specializations.

## Source correspondence

- `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 3, Eq. (3.1) (lines 171–173):
  `isRicciSoliton_ξ_iff_lieDerivMetric`, `isRicciSoliton_ξ_iff_covDeriv`.
- `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 3, Eqs. (3.2)–(3.3) (lines 174–186):
  `IsAlmostKenmotsu.lieDerivMetric_ξ`, `IsAlmostKenmotsu.isRicciSoliton_ξ_iff_expanded_covDeriv`,
  `IsAlmostKenmotsu.isRicciSoliton_ξ_iff_ricciTensor`,
  `IsAlmostKenmotsu.ricciTensor_eq_of_isRicciSoliton_ξ`.
- `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 3, Eqs. (3.4)–(3.5) (lines 187–194):
  `IsAlmostKenmotsu.ricciOperator_eq_of_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.ricciOperator_ξ_eq_of_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.ricciTensor_ξ_ξ_eq_of_isRicciSoliton_ξ`.
- `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 3, Eq. (3.6) (lines 195–200):
  `IsAlmostKenmotsu.scalarCurvature_eq_of_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.scalarCurvature_eq_two_mul_add_one_of_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.mvfderiv_scalarCurvature_eq_zero_of_isRicciSoliton_ξ`.
- `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 3, Eqs. (3.7)–(3.8) (lines 201–215):
  `IsAlmostKenmotsu.half_hilbertSchmidtNormSq_lieDerivMetric_ξ_eq`,
  `IsAlmostKenmotsu.hilbertSchmidtNormSq_lieDerivMetric_ξ_eq_zero_of_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.isKillingField_ξ_of_isRicciSoliton_ξ`,
  `divergence_eq_zero_of_isKillingField`, `one_lt_finrank_iff_three_le_finrank`,
  `IsAlmostKenmotsu.not_isKillingField_ξ`,
  `IsAlmostKenmotsu.not_isKillingField_ξ_of_finrank_eq_two_mul_add_one`.
- `Revise_akm.tex` (`arXiv:1805.04451v2`), Section 3, Theorem 3.1 (lines 217–220):
  `IsAlmostKenmotsu.not_isRicciSoliton_ξ`, `IsAlmostKenmotsu.not_exists_isRicciSoliton_ξ`,
  `IsAlmostKenmotsu.not_exists_isRicciSoliton_ξ_of_finrank_eq_two_mul_add_one`,
  `IsAlmostKenmotsu.not_isShrinkingRicciSoliton_ξ`,
  `IsAlmostKenmotsu.not_isSteadyRicciSoliton_ξ`,
  `IsAlmostKenmotsu.not_isExpandingRicciSoliton_ξ`,
  `IsKenmotsu.not_exists_isRicciSoliton_ξ`.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_1805_04451

/-! ### 1. Metric Lie Derivative Along $\xi$ and Reeb Ricci Soliton Equations -/

section ReebSolitonEquations

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Explicit formula for the metric Lie derivative along the characteristic Reeb vector field $\xi$
on an almost Kenmotsu manifold:
$$(\mathcal{L}_\xi g)_x(u, v) = 2\bigl(\langle u, v \rangle - \eta_x(u)\eta_x(v) -
  \langle \phi_x(h_x u), v \rangle\bigr).$$ -/
theorem IsAlmostKenmotsu.lieDerivMetric_ξ {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (x : M) (u v : TangentSpace I x) :
    TauCeti.Manifold.lieDerivMetric I S.ξ x u v =
      2 * (inner ℝ u v - S.η x u * S.η x v - inner ℝ (S.φ x (hOp S x u)) v) := by
  rw [TauCeti.Manifold.lieDerivMetric_apply, hak.covDeriv_ξ x u, hak.covDeriv_ξ x v]
  simp only [inner_sub_left, inner_smul_left, S.inner_ξ_left, inner_sub_right,
    inner_smul_right, S.inner_ξ_right, RCLike.conj_to_real]
  rw [← hak.inner_φ_hOp_left x u v]
  ring

/-- Characterization of a Reeb Ricci soliton $(g, \xi, \lambda)$ on an almost contact metric
manifold via the metric Lie derivative equation
$(\mathcal{L}_\xi g)_x(u, v) + 2\,\mathrm{Ric}_x(u, v) - 2\lambda\langle u, v \rangle = 0$,
discharging smoothness of $\xi$ automatically. -/
theorem isRicciSoliton_ξ_iff_lieDerivMetric {S : AlmostContactMetricStructure I M} {lam : ℝ} :
    TauCeti.Manifold.IsRicciSoliton I S.ξ lam ↔
      ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I S.ξ x u v +
          2 * (leviCivitaConnection I M).ricciTensor x u v -
          2 * lam * inner ℝ u v = 0 := by
  rw [isRicciSoliton_iff_lieDerivMetric_add_two_ricci_sub_two_lam]
  exact and_iff_right S.contMDiff_ξ

/-- Characterization of a Reeb Ricci soliton $(g, \xi, \lambda)$ on an almost contact metric
manifold in Levi-Civita covariant-derivative form:
$$\frac{1}{2}\bigl(\langle \nabla_u \xi, v \rangle + \langle \nabla_v \xi, u \rangle\bigr) +
  \mathrm{Ric}_x(u, v) - \lambda\langle u, v \rangle = 0.$$ -/
theorem isRicciSoliton_ξ_iff_covDeriv {S : AlmostContactMetricStructure I M} {lam : ℝ} :
    TauCeti.Manifold.IsRicciSoliton I S.ξ lam ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) *
            (inner ℝ (leviCivitaConnection I M S.ξ x u) v +
              inner ℝ (leviCivitaConnection I M S.ξ x v) u) +
          (leviCivitaConnection I M).ricciTensor x u v -
          lam * inner ℝ u v = 0 := by
  rw [isRicciSoliton_iff_half_covDeriv_add_ricci_sub_lam]
  exact and_iff_right S.contMDiff_ξ

/-- Expanded covariant-derivative form of the Reeb Ricci soliton equation on an almost Kenmotsu
manifold after substituting $\nabla_u \xi = u - \eta(u)\xi - \phi(h u)$. -/
theorem IsAlmostKenmotsu.isRicciSoliton_ξ_iff_expanded_covDeriv
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ} :
    TauCeti.Manifold.IsRicciSoliton I S.ξ lam ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) *
            (inner ℝ (u - S.η x u • S.ξ x - S.φ x (hOp S x u)) v +
              inner ℝ (v - S.η x v • S.ξ x - S.φ x (hOp S x v)) u) +
          (leviCivitaConnection I M).ricciTensor x u v -
          lam * inner ℝ u v = 0 := by
  rw [isRicciSoliton_ξ_iff_covDeriv]
  refine forall₃_congr fun x u v ↦ ?_
  rw [hak.covDeriv_ξ x u, hak.covDeriv_ξ x v]

/-- Simplified Ricci-tensor characterization of a Reeb Ricci soliton $(g, \xi, \lambda)$ on an
almost Kenmotsu manifold:
$$\langle u, v \rangle - \eta_x(u)\eta_x(v) - \langle \phi_x(h_x u), v \rangle +
  \mathrm{Ric}_x(u, v) - \lambda\langle u, v \rangle = 0.$$ -/
theorem IsAlmostKenmotsu.isRicciSoliton_ξ_iff_ricciTensor
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ} :
    TauCeti.Manifold.IsRicciSoliton I S.ξ lam ↔
      ∀ (x : M) (u v : TangentSpace I x),
        inner ℝ u v - S.η x u * S.η x v - inner ℝ (S.φ x (hOp S x u)) v +
          (leviCivitaConnection I M).ricciTensor x u v -
          lam * inner ℝ u v = 0 := by
  rw [hak.isRicciSoliton_ξ_iff_expanded_covDeriv]
  refine forall₃_congr fun x u v ↦ ?_
  simp only [inner_sub_left, inner_smul_left, S.inner_ξ_left, RCLike.conj_to_real]
  rw [real_inner_comm u v, real_inner_comm u (S.φ x (hOp S x v)),
    ← hak.inner_φ_hOp_left x u v]
  constructor <;> intro h <;> linarith

/-- Explicit formula for the Ricci tensor of an almost Kenmotsu manifold admitting a Reeb Ricci
soliton $(g, \xi, \lambda)$:
$$\mathrm{Ric}_x(u, v) = (\lambda - 1)\langle u, v \rangle + \eta_x(u)\eta_x(v) +
  \langle \phi_x(h_x u), v \rangle.$$ -/
theorem IsAlmostKenmotsu.ricciTensor_eq_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (lam - 1) * inner ℝ u v + S.η x u * S.η x v + inner ℝ (S.φ x (hOp S x u)) v := by
  have h := (hak.isRicciSoliton_ξ_iff_ricciTensor.mp hsol) x u v
  linarith

/-- Explicit formula for the Ricci operator $Q$ of an almost Kenmotsu manifold admitting a Reeb
Ricci soliton $(g, \xi, \lambda)$:
$$Q_x u = (\lambda - 1) u + \eta_x(u)\xi_x + \phi_x(h_x u).$$ -/
theorem IsAlmostKenmotsu.ricciOperator_eq_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam)
    (x : M) (u : TangentSpace I x) :
    TauCeti.Manifold.ricciOperator I x u =
      (lam - 1) • u + S.η x u • S.ξ x + S.φ x (hOp S x u) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.Manifold.inner_ricciOperator,
    hak.ricciTensor_eq_of_isRicciSoliton_ξ hsol x u v]
  simp only [inner_add_left, inner_smul_left, S.inner_ξ_left, RCLike.conj_to_real]

/-- On an almost Kenmotsu manifold admitting a Reeb Ricci soliton $(g, \xi, \lambda)$, the Reeb
vector field $\xi$ is an eigenvector of the Ricci operator $Q$ with eigenvalue $\lambda$:
$Q_x(\xi_x) = \lambda\,\xi_x$. -/
theorem IsAlmostKenmotsu.ricciOperator_ξ_eq_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam) (x : M) :
    TauCeti.Manifold.ricciOperator I x (S.ξ x) = lam • S.ξ x := by
  rw [hak.ricciOperator_eq_of_isRicciSoliton_ξ hsol x (S.ξ x), S.η_ξ, one_smul,
    hOp_ξ, map_zero, add_zero]
  module

/-- On an almost Kenmotsu manifold admitting a Reeb Ricci soliton $(g, \xi, \lambda)$, the Ricci
curvature in the Reeb direction equals $\lambda$: $\mathrm{Ric}_x(\xi_x, \xi_x) = \lambda$. -/
theorem IsAlmostKenmotsu.ricciTensor_ξ_ξ_eq_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam) (x : M) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) = lam := by
  rw [← TauCeti.Manifold.inner_ricciOperator,
    hak.ricciOperator_ξ_eq_of_isRicciSoliton_ξ hsol x, inner_smul_left,
    S.inner_ξ_left, S.η_ξ, RCLike.conj_to_real, mul_one]

end ReebSolitonEquations

/-! ### 2. Scalar Curvature Constancy, Norm–Divergence Reduction, and Killing Deduction -/

section ScalarCurvatureAndKillingReduction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Scalar curvature of a Reeb Ricci soliton on an almost Kenmotsu manifold (intrinsic dimension
form)**: contracting the Ricci tensor over an orthonormal basis yields the constant value
$$\mathrm{Scal}(x) = \lambda\,\mathrm{finrank}(\mathbb{R}, E) -
  \bigl(\mathrm{finrank}(\mathbb{R}, E) - 1\bigr).$$ -/
theorem IsAlmostKenmotsu.scalarCurvature_eq_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      lam * (Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) - 1) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  have hdiag (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (leviCivitaConnection I M).ricciTensor x (b i) (b i) =
        (lam - 1) + S.η x (b i) * S.η x (b i) + inner ℝ (S.φ x (hOp S x (b i))) (b i) := by
    rw [hak.ricciTensor_eq_of_isRicciSoliton_ξ hsol x (b i) (b i),
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hη_sq : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), S.η x (b i) * S.η x (b i) = 1 := by
    have hξ : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        inner ℝ (S.ξ x) (b i) * inner ℝ (S.ξ x) (b i) = inner ℝ (S.ξ x) (S.ξ x) := by
      have h := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
      simpa [real_inner_comm] using h
    simp only [S.inner_ξ_left] at hξ
    rw [hξ, S.η_ξ]
  have htr_φh : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      inner ℝ (S.φ x (hOp S x (b i))) (b i) = 0 := by
    have htr := LinearMap.trace_eq_sum_inner ((S.φ x).comp (hOp S x)) b
    rw [hak.trace_φ_comp_hOp x] at htr
    simpa [LinearMap.comp_apply, real_inner_comm] using htr.symm
  have htx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hη_sq, htr_φh, htx]
  ring

/-- **Scalar curvature of a Reeb Ricci soliton on a $(2n + 1)$-dimensional almost Kenmotsu
manifold**: when $\dim M = 2n + 1$,
$$\mathrm{Scal}(x) = \lambda(2n + 1) - 2n.$$ -/
theorem IsAlmostKenmotsu.scalarCurvature_eq_two_mul_add_one_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = lam * (2 * (n : ℝ) + 1) - 2 * (n : ℝ) := by
  rw [hak.scalarCurvature_eq_of_isRicciSoliton_ξ hsol x, hdim]
  push_cast
  ring

/-- Constancy of scalar curvature on an almost Kenmotsu manifold admitting a Reeb Ricci soliton:
its manifold exterior derivative $d(\mathrm{Scal})_x$ vanishes at every point $x \in M$. -/
theorem IsAlmostKenmotsu.mvfderiv_scalarCurvature_eq_zero_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam) (x : M) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x = 0 := by
  have hconst : (leviCivitaConnection I M).scalarCurvature =
      fun _ : M ↦ lam * (Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) - 1) :=
    funext (hak.scalarCurvature_eq_of_isRicciSoliton_ξ hsol)
  rw [hconst, mvfderiv_const]

/-- Constant-scalar-curvature reduction of Cho's norm–divergence identity for a Reeb Ricci soliton
$(g, \xi, \lambda)$ on an almost Kenmotsu manifold:
$$\frac{1}{2}\,\|(\mathcal{L}_\xi g)_x\|_{\mathrm{HS}}^2 =
  2\,\mathrm{div}(\lambda \xi - Q \xi)(x).$$ -/
theorem IsAlmostKenmotsu.half_hilbertSchmidtNormSq_lieDerivMetric_ξ_eq
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam) (x : M) :
    (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq
        (TauCeti.Manifold.lieDerivMetric I S.ξ x).toLinearMap₁₂ =
      2 * TauCeti.Manifold.divergence I
        (fun y ↦ lam • S.ξ y - TauCeti.Manifold.ricciOperator I y (S.ξ y)) x :=
  half_hilbertSchmidtNormSq_lieDerivMetric_eq_of_scalarCurvature_eq_const hsol
    (hak.scalarCurvature_eq_of_isRicciSoliton_ξ hsol) x

/-- Vanishing of the squared Hilbert–Schmidt norm $\|(\mathcal{L}_\xi g)_x\|_{\mathrm{HS}}^2 = 0$
for any Reeb Ricci soliton $(g, \xi, \lambda)$ on an almost Kenmotsu manifold. -/
theorem IsAlmostKenmotsu.hilbertSchmidtNormSq_lieDerivMetric_ξ_eq_zero_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam) (x : M) :
    LinearMap.BilinForm.hilbertSchmidtNormSq
      (TauCeti.Manifold.lieDerivMetric I S.ξ x).toLinearMap₁₂ = 0 := by
  have hid := hak.half_hilbertSchmidtNormSq_lieDerivMetric_ξ_eq hsol x
  have hzero : (fun y ↦ lam • S.ξ y - TauCeti.Manifold.ricciOperator I y (S.ξ y)) = 0 := by
    funext y
    rw [hak.ricciOperator_ξ_eq_of_isRicciSoliton_ξ hsol y, sub_self, Pi.zero_apply]
  rw [hzero, TauCeti.Manifold.divergence_zero] at hid
  linarith

/-- On an almost Kenmotsu manifold of any dimension, if $(g, \xi, \lambda)$ is a Reeb Ricci
soliton, then the Reeb vector field $\xi$ is necessarily a Killing vector field. -/
theorem IsAlmostKenmotsu.isKillingField_ξ_of_isRicciSoliton_ξ
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) {lam : ℝ}
    (hsol : TauCeti.Manifold.IsRicciSoliton I S.ξ lam) :
    TauCeti.Manifold.IsKillingField I S.ξ :=
  isKillingField_of_isRicciSoliton_of_scalarCurvature_eq_const_of_ricciOperator_eq hsol
    (hak.scalarCurvature_eq_of_isRicciSoliton_ξ hsol)
    (hak.ricciOperator_ξ_eq_of_isRicciSoliton_ξ hsol)

end ScalarCurvatureAndKillingReduction

/-! ### 3. Non-Killing Reeb Vector Field and Non-Existence of Reeb Ricci Solitons -/

section NonExistence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every Killing vector field on a smooth finite-dimensional Hausdorff Riemannian manifold is
divergence-free: $\mathrm{div}(V)(x) = 0$. -/
theorem divergence_eq_zero_of_isKillingField {V : Π x : M, TangentSpace I x}
    (hK : TauCeti.Manifold.IsKillingField I V) (x : M) :
    TauCeti.Manifold.divergence I V x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum := TauCeti.Manifold.sum_lieDerivMetric_eq_two_mul_divergence V x b
  have h0 : TauCeti.Manifold.lieDerivMetric I V x = 0 :=
    (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hK).2 x
  simp only [h0, zero_apply, Finset.sum_const_zero] at hsum
  linarith

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Because a nonempty finite-dimensional almost contact metric manifold has odd dimension
$2n + 1$, having dimension strictly greater than $1$ is equivalent to having dimension at least
$3$ ($n \ge 1$). -/
theorem one_lt_finrank_iff_three_le_finrank [Nonempty M]
    (S : AlmostContactMetricStructure I M) :
    1 < Module.finrank ℝ E ↔ 3 ≤ Module.finrank ℝ E := by
  obtain ⟨n, hn⟩ := exists_finrank_eq_two_mul_add_one S
  omega

/-- On a nonempty almost Kenmotsu manifold of dimension at least $3$, the characteristic Reeb
vector field $\xi$ is never a Killing vector field (since $\mathrm{div}(\xi) = \dim M - 1 \ge 2$).
-/
theorem IsAlmostKenmotsu.not_isKillingField_ξ [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) :
    ¬ TauCeti.Manifold.IsKillingField I S.ξ := by
  intro hK
  obtain ⟨x⟩ := ‹Nonempty M›
  have hdiv0 := divergence_eq_zero_of_isKillingField hK x
  have hdivξ := hak.divergence_ξ x
  have htx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [htx] at hdivξ
  have hdim_real : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  linarith

/-- Explicit $(2n + 1)$-dimensional form of `IsAlmostKenmotsu.not_isKillingField_ξ` for $n \ge 1$:
the Reeb vector field $\xi$ of a nonempty $(2n + 1)$-dimensional almost Kenmotsu manifold with
$n \ge 1$ is never Killing. -/
theorem IsAlmostKenmotsu.not_isKillingField_ξ_of_finrank_eq_two_mul_add_one [Nonempty M]
    {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = 2 * n + 1)
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) :
    ¬ TauCeti.Manifold.IsKillingField I S.ξ :=
  hak.not_isKillingField_ξ (by omega)

/-- **Non-existence of Reeb Ricci solitons on almost Kenmotsu manifolds**: on a nonempty almost
Kenmotsu manifold of dimension at least $3$, there is no constant $\lambda \in \mathbb{R}$ for
which $(g, \xi, \lambda)$ is a Ricci soliton. -/
theorem IsAlmostKenmotsu.not_isRicciSoliton_ξ [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) :
    ∀ lam : ℝ, ¬ TauCeti.Manifold.IsRicciSoliton I S.ξ lam :=
  fun _ hsol ↦ hak.not_isKillingField_ξ hdim (hak.isKillingField_ξ_of_isRicciSoliton_ξ hsol)

/-- Existential form of the non-existence theorem: a nonempty almost Kenmotsu manifold of
dimension at least $3$ does not admit a Reeb Ricci soliton $(g, \xi, \lambda)$ for any
$\lambda \in \mathbb{R}$. -/
theorem IsAlmostKenmotsu.not_exists_isRicciSoliton_ξ [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) :
    ¬ ∃ lam : ℝ, TauCeti.Manifold.IsRicciSoliton I S.ξ lam :=
  fun ⟨lam, hsol⟩ ↦ hak.not_isRicciSoliton_ξ hdim lam hsol

/-- Explicit $(2n + 1)$-dimensional form of `IsAlmostKenmotsu.not_exists_isRicciSoliton_ξ` for
$n \ge 1$: a nonempty $(2n + 1)$-dimensional almost Kenmotsu manifold with $n \ge 1$ admits no
Reeb Ricci soliton $(g, \xi, \lambda)$. -/
theorem IsAlmostKenmotsu.not_exists_isRicciSoliton_ξ_of_finrank_eq_two_mul_add_one [Nonempty M]
    {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = 2 * n + 1)
    {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S) :
    ¬ ∃ lam : ℝ, TauCeti.Manifold.IsRicciSoliton I S.ξ lam :=
  hak.not_exists_isRicciSoliton_ξ (by omega)

/-- A nonempty almost Kenmotsu manifold of dimension at least $3$ admits no shrinking Reeb Ricci
soliton ($\lambda > 0$). -/
theorem IsAlmostKenmotsu.not_isShrinkingRicciSoliton_ξ [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (lam : ℝ) :
    ¬ IsShrinkingRicciSoliton I S.ξ lam :=
  fun h ↦ hak.not_isRicciSoliton_ξ hdim lam (isShrinkingRicciSoliton_iff.mp h).1

/-- A nonempty almost Kenmotsu manifold of dimension at least $3$ admits no steady Reeb Ricci
soliton ($\lambda = 0$). -/
theorem IsAlmostKenmotsu.not_isSteadyRicciSoliton_ξ [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (lam : ℝ) :
    ¬ IsSteadyRicciSoliton I S.ξ lam :=
  fun h ↦ hak.not_isRicciSoliton_ξ hdim lam (isSteadyRicciSoliton_iff.mp h).1

/-- A nonempty almost Kenmotsu manifold of dimension at least $3$ admits no expanding Reeb Ricci
soliton ($\lambda < 0$). -/
theorem IsAlmostKenmotsu.not_isExpandingRicciSoliton_ξ [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (lam : ℝ) :
    ¬ IsExpandingRicciSoliton I S.ξ lam :=
  fun h ↦ hak.not_isRicciSoliton_ξ hdim lam (isExpandingRicciSoliton_iff.mp h).1

/-- Sign-convention corollary: a nonempty almost Kenmotsu manifold of dimension at least $3$
admits no plus-convention Reeb Ricci soliton
$\frac{1}{2}\mathcal{L}_\xi g + \mathrm{Ric} + \lambda g = 0$. -/
theorem IsAlmostKenmotsu.not_exists_isRicciSolitonPlus_ξ [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) :
    ¬ ∃ lam : ℝ, TauCeti.Manifold.IsRicciSolitonPlus I S.ξ lam :=
  fun ⟨lam, hsol⟩ ↦ hak.not_isRicciSoliton_ξ hdim (-lam)
    (TauCeti.Manifold.isRicciSolitonPlus_iff_isRicciSoliton_neg.mp hsol)

/-- Specialization to Kenmotsu manifolds: a nonempty Kenmotsu manifold of dimension at least $3$
admits no Reeb Ricci soliton $(g, \xi, \lambda)$. -/
theorem IsKenmotsu.not_exists_isRicciSoliton_ξ [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hk : IsKenmotsu S) :
    ¬ ∃ lam : ℝ, TauCeti.Manifold.IsRicciSoliton I S.ξ lam :=
  hk.isAlmostKenmotsu.not_exists_isRicciSoliton_ξ hdim

end NonExistence

end Papers.arxiv_1805_04451
