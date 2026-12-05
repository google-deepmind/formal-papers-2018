module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debabrata Chakraborty, Yadab Chandra
   Mandal, Shyamal Kumar Hui, "Some remarks on Yamabe solitons", arXiv:1803.05204v1,
   https://arxiv.org/abs/1803.05204. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_05204.Defs
public import PaperLib.Geometry.DifferentialGeometry.ConformalKillingCurvature

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Yamabe Solitons and Geodesic Vector Fields

This module formalizes Section 4 of `arXiv:1803.05204v1` on the Yano–Nagano geodesic operator
`□ X`:

1. `Papers.arxiv_1803_05204.geodesicOperator` and `IsGeodesicVectorField`: the covariant
   operator `□ X = -(∑ i, ∇²X(eᵢ, eᵢ) + Ric^♯(X))`, where `⟪□ X(x), w⟫ = -(∑ i,
   ⟪∇²X(eᵢ, eᵢ), w⟫ + Ric(X, w))` for every orthonormal basis `eᵢ` of `T_x M`.
2. **Fundamental identity**: for every conformal Killing field `V` with factor `σ`, `□ V = (n - 2)
   grad σ`; in particular, for any Yamabe soliton `(g, V, c)`, `□ V = (n - 2) grad R`.
3. **Characterization**: on a preconnected smooth Riemannian manifold of dimension `n ≠ 2` (in
   particular `n ≥ 3`), a Yamabe soliton vector field `V` is a geodesic vector field if and only
   if `(M, g)` has constant scalar curvature.
4. **Surface case (`n = 2`)**: on a surface, `Ric = (R / 2) g`, `IsRicciSoliton I V lam` is
   unconditionally equivalent to `IsYamabeSoliton I (2 * lam) ((-2 : ℝ) • V)`, and every
   Yamabe or Ricci soliton vector field is a geodesic vector field (`□ V = 0`).

## Main declarations

- `Papers.arxiv_1803_05204.geodesicOperator`
- `Papers.arxiv_1803_05204.IsGeodesicVectorField`
- `Papers.arxiv_1803_05204.inner_geodesicOperator_eq_sum`
- `Papers.arxiv_1803_05204.geodesicOperator_eq_of_isConformalKillingFieldWith`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.geodesicOperator_eq`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.isGeodesicVectorField_iff_mgradient_eq_zero`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.isGeodesicVectorField_iff_const_scalarCurvature`
- `IsYamabeSoliton.isGeodesicVectorField_iff_const_scalarCurvature_of_three_le`
  (in `Papers.arxiv_1803_05204`)
- `Papers.arxiv_1803_05204.IsYamabeSoliton.isGeodesicVectorField_of_finrank_eq_two`
- `Papers.arxiv_1803_05204.ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two`
- `Papers.arxiv_1803_05204.isConformalKillingFieldWith_of_isRicciSoliton_of_finrank_eq_two`
- `Papers.arxiv_1803_05204.isRicciSoliton_iff_isConformalKillingFieldWith_of_finrank_eq_two`
- `Papers.arxiv_1803_05204.isGeodesicVectorField_of_isRicciSoliton_of_finrank_eq_two`
- `Papers.arxiv_1803_05204.isRicciSoliton_iff_isYamabeSoliton_neg_two_smul`
- `isRicciSoliton_iff_isYamabeSoliton_of_const_scalar`
  (in `Papers.arxiv_1803_05204`)

## Source correspondence

- `main.tex` (`arXiv:1803.05204v1`, Section 4, Definition 4.1,
  Eq. `(4.1)`, lines 172–178): `geodesicOperator`, `IsGeodesicVectorField`,
  `inner_geodesicOperator_eq_sum`.
- `main.tex` (Section 4, Eq. `(4.5)`, line 205):
  `IsYamabeSoliton.geodesicOperator_eq`.
- `main.tex` (Section 4, Theorem 4.1, lines 180–207):
  `IsYamabeSoliton.isGeodesicVectorField_iff_mgradient_eq_zero`,
  `IsYamabeSoliton.isGeodesicVectorField_iff_const_scalarCurvature`,
  `IsYamabeSoliton.isGeodesicVectorField_iff_const_scalarCurvature_of_three_le`.
- `main.tex` (Section 4, Remark 2, line 208):
  `IsYamabeSoliton.isGeodesicVectorField_of_finrank_eq_two`,
  `ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two`,
  `isGeodesicVectorField_of_isRicciSoliton_of_finrank_eq_two`,
  `isRicciSoliton_iff_isYamabeSoliton_neg_two_smul`.

## Formalization notes

On any `2`-dimensional Riemannian manifold (`Ric = (R / 2) g`), `IsRicciSoliton I V lam` and
`IsYamabeSoliton I (2 * lam) ((-2 : ℝ) • V)` are unconditionally equivalent, and every surface
Ricci or Yamabe soliton vector field is a geodesic vector field (`□ = 0`). See
`Papers/arxiv_1803_05204/README.md` and `Papers/arxiv_1803_05204/RemarkErrata.lean`.
-/

@[expose] public section

open Bundle CovariantDerivative Riemannian.Tensor TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_1803_05204

section GeodesicOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **Yano–Nagano geodesic operator** `□ X` of a vector field `X` at `x`:
`□ X(x) = -(∑ i, ∇²X(eᵢ, eᵢ) + Ric^♯(X x))` for an orthonormal basis `eᵢ` of `T_x M`. -/
def geodesicOperator (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  let cov := leviCivitaConnection I M;
  let b := stdOrthonormalBasis ℝ (TangentSpace I x);
  -((∑ i, cov.secondCovariantDerivative cov X x (b i) (b i)) +
    rieszDual x (cov.ricciTensor x (X x)).toContinuousLinearMap)

/-- Definitional unfolding of `geodesicOperator`. -/
theorem geodesicOperator_def (X : Π x : M, TangentSpace I x) (x : M) :
    geodesicOperator I X x =
      -((∑ i, (leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) X x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)) +
        rieszDual x
          ((leviCivitaConnection I M).ricciTensor x (X x)).toContinuousLinearMap) := rfl

/-- Basis-independent inner-product characterization of `geodesicOperator`:
`⟪□ X(x), w⟫ = -(∑ i, ⟪∇²X(b i, b i), w⟫ + Ric(X x, w))` for every orthonormal basis `b` of
`T_x M`. -/
theorem inner_geodesicOperator_eq_sum {ι : Type*} [Fintype ι]
    (X : Π x : M, TangentSpace I x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    inner ℝ (geodesicOperator I X x) w =
      -((∑ i, inner ℝ ((leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) X x (b i) (b i)) w) +
        (leviCivitaConnection I M).ricciTensor x (X x) w) := by
  set cov := leviCivitaConnection I M
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ (cov.secondCovariantDerivative cov X x u v) w)
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, inner_add_left])
      (fun _ _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [map_add, inner_add_left])
      (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul])
  have h1 : ∑ i, inner ℝ (cov.secondCovariantDerivative cov X x
      (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x) i)) w = TauCeti.bilinFormTrace B := by
    rw [TauCeti.bilinFormTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I x))]
    rfl
  have h2 : ∑ i, inner ℝ (cov.secondCovariantDerivative cov X x (b i) (b i)) w =
      TauCeti.bilinFormTrace B := by
    rw [TauCeti.bilinFormTrace_eq_sum B b]
    rfl
  rw [geodesicOperator_def, inner_neg_left, inner_add_left, sum_inner, inner_rieszDual,
    LinearMap.coe_toContinuousLinearMap', h1, ← h2]

variable (I) in
/-- A smooth vector field `X` is a **geodesic vector field** (Yano–Nagano) if `□ X = 0`
everywhere on `M`. -/
def IsGeodesicVectorField (X : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% X) ∧ ∀ x : M, geodesicOperator I X x = 0

/-- Definitional unfolding of `IsGeodesicVectorField`. -/
theorem isGeodesicVectorField_def (X : Π x : M, TangentSpace I x) :
    IsGeodesicVectorField I X = (CMDiff ∞ (T% X) ∧ ∀ x : M, geodesicOperator I X x = 0) := rfl

/-- Characterization of `IsGeodesicVectorField`. -/
@[simp, grind =]
theorem isGeodesicVectorField_iff {X : Π x : M, TangentSpace I x} :
    IsGeodesicVectorField I X ↔ CMDiff ∞ (T% X) ∧ ∀ x : M, geodesicOperator I X x = 0 := Iff.rfl

end GeodesicOperator

section SolitonGeodesicField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma subsingleton_tangent_of_finrank_eq_zero
    (hdim : Module.finrank ℝ E = 0) (x : M) : Subsingleton (TangentSpace I x) :=
  Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hdim])

/-- **Conformal Killing geodesic-operator identity**: for any conformal Killing vector field `V`
with conformal factor `σ`, `□ V(x) = (n - 2) grad σ(x)`. -/
theorem geodesicOperator_eq_of_isConformalKillingFieldWith
    {σ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingFieldWith I σ V)
    (x : M) :
    geodesicOperator I V x = ((Module.finrank ℝ E : ℝ) - 2) • mgradient I σ x := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · exact (subsingleton_tangent_of_finrank_eq_zero hzero x).elim _ _
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hσd : MDiffAt σ x := (hV.contMDiff_conformalFactor hdim).mdifferentiableAt (by simp)
  have hφd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (skewCovariantDeriv I V y)) x :=
    (contMDiff_skewCovariantDeriv hV.contMDiff).mdifferentiableAt (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  choose F_ext hF_ext hF_eq using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
  have h2term (i) :
      cov.secondCovariantDerivative cov V x (b i) (b i) =
        mvfderiv I σ x (b i) • b i +
          cov.hom cov (skewCovariantDeriv I V) x (b i) (b i) := by
    rw [← hF_eq i, cov.secondCovariantDerivative_apply cov hV.contMDiff x (hF_ext i) (F_ext i x)]
    have hfun : (fun y ↦ cov V y (F_ext i y)) =
        (σ • F_ext i) + fun y ↦ skewCovariantDeriv I V y (F_ext i y) :=
      funext fun y ↦ hV.leviCivitaConnection_eq_smul_add_skewCovariantDeriv y (F_ext i y)
    have hFi := ((hF_ext i) x).mdifferentiableAt (by simp)
    rw [hfun, cov.isCovariantDerivativeOnUniv.add (hσd.smul_section hFi) (hφd.clm_bundle_apply hFi),
      add_apply, cov.isCovariantDerivativeOnUniv.leibniz hFi hσd, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply,
      hV.leviCivitaConnection_eq_smul_add_skewCovariantDeriv x (cov (F_ext i) x (F_ext i x)),
      hom_apply cov cov hφd hFi (F_ext i x), hF_eq i]
    abel
  apply ext_inner_right ℝ
  intro w
  rw [inner_geodesicOperator_eq_sum V x b w, real_inner_smul_left, inner_mgradient]
  have hsum : ∑ i, inner ℝ (cov.secondCovariantDerivative cov V x (b i) (b i)) w =
      inner ℝ (mgradient I σ x) w + inner ℝ (divSkewCovariantDeriv I V x) w := by
    have hterm_inner (i) :
        inner ℝ (cov.secondCovariantDerivative cov V x (b i) (b i)) w =
          inner ℝ (mgradient I σ x) (b i) * inner ℝ (b i) w +
            inner ℝ (cov.hom cov (skewCovariantDeriv I V) x (b i) (b i)) w := by
      rw [h2term i, inner_add_left, real_inner_smul_left, ← inner_mgradient]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm_inner i, Finset.sum_add_distrib,
      b.sum_inner_mul_inner, ← sum_inner, ← divSkewCovariantDeriv_eq_sum V x b]
  rw [hsum, hV.ricciTensor_eq x w, inner_mgradient]
  ring

/-- **Fundamental identity for Yamabe solitons**: `□ V(x) = (n - 2) grad R(x)`. -/
theorem IsYamabeSoliton.geodesicOperator_eq {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) (x : M) :
    geodesicOperator I V x =
      ((Module.finrank ℝ E : ℝ) - 2) •
        mgradient I (leviCivitaConnection I M).scalarCurvature x := by
  have h := geodesicOperator_eq_of_isConformalKillingFieldWith hV.isConformalKillingFieldWith x
  have hgrad : mgradient I (fun y ↦ (leviCivitaConnection I M).scalarCurvature y - c) x =
      mgradient I (leviCivitaConnection I M).scalarCurvature x := by
    apply ext_inner_right ℝ
    intro w
    have hR : MDiffAt (leviCivitaConnection I M).scalarCurvature x :=
      ((leviCivitaConnection I M).contMDiff_scalarCurvature.mdifferentiable (by simp)) x
    rw [inner_mgradient, inner_mgradient, mvfderiv_fun_sub hR mdifferentiableAt_const,
      mvfderiv_const, sub_apply, zero_apply, sub_zero]
  rwa [hgrad] at h

/-- **Unconnected gradient form of the geodesic characterization**: for `dim M ≠ 2`, a Yamabe
soliton vector field `V` is a geodesic vector field if and only if `grad R = 0` everywhere (i.e.
scalar curvature is locally constant). -/
theorem IsYamabeSoliton.isGeodesicVectorField_iff_mgradient_eq_zero
    (hdim : Module.finrank ℝ E ≠ 2) {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) :
    IsGeodesicVectorField I V ↔
      ∀ x : M, mgradient I (leviCivitaConnection I M).scalarCurvature x = 0 := by
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    intro h
    apply hdim
    exact Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h)
  refine ⟨fun hG x ↦ ?_, fun hgrad ↦ ⟨hV.contMDiff, fun x ↦ ?_⟩⟩
  · have hbox := hG.2 x
    rw [hV.geodesicOperator_eq x] at hbox
    exact (smul_eq_zero.1 hbox).resolve_left hn2
  · rw [hV.geodesicOperator_eq x, hgrad x, smul_zero]

/-- **Characterization of geodesic Yamabe soliton vector fields**: on a preconnected smooth
Riemannian manifold of dimension `n ≠ 2` (in particular `n ≥ 3`), a Yamabe soliton vector field `V`
is a geodesic vector field if and only if `(M, g)` has constant scalar curvature. -/
theorem IsYamabeSoliton.isGeodesicVectorField_iff_const_scalarCurvature [PreconnectedSpace M]
    (hdim : Module.finrank ℝ E ≠ 2) {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) :
    IsGeodesicVectorField I V ↔
      ∃ C : ℝ, ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = C := by
  rw [hV.isGeodesicVectorField_iff_mgradient_eq_zero hdim]
  refine ⟨fun hgrad0 ↦ ?_, fun ⟨C, hC⟩ x ↦ ?_⟩
  · by_cases hne : Nonempty M
    · obtain ⟨x₀⟩ := hne
      refine ⟨(leviCivitaConnection I M).scalarCurvature x₀, fun x ↦ ?_⟩
      have hmf0 (y : M) :
          mfderiv I 𝓘(ℝ) (leviCivitaConnection I M).scalarCurvature y = 0 := by
        rw [← TauCeti.mvfderiv_eq_zero_iff, ← mgradient_eq_zero_iff]
        exact hgrad0 y
      have hR_md : MDifferentiable I 𝓘(ℝ) (leviCivitaConnection I M).scalarCurvature :=
        (leviCivitaConnection I M).contMDiff_scalarCurvature.mdifferentiable (by simp)
      exact hR_md.apply_eq_of_mfderiv_eq_zero hmf0 x x₀
    · rw [not_nonempty_iff] at hne
      exact ⟨0, fun x ↦ hne.elim x⟩
  · have hR : (leviCivitaConnection I M).scalarCurvature = fun _ ↦ C := funext hC
    rw [hR, mgradient_const, Pi.zero_apply]

/-- Specialization of the geodesic-vector-field characterization to dimension `n ≥ 3`. -/
theorem IsYamabeSoliton.isGeodesicVectorField_iff_const_scalarCurvature_of_three_le
    [PreconnectedSpace M] (hdim : 3 ≤ Module.finrank ℝ E) {c : ℝ}
    {V : Π x : M, TangentSpace I x} (hV : IsYamabeSoliton I c V) :
    IsGeodesicVectorField I V ↔
      ∃ C : ℝ, ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = C :=
  hV.isGeodesicVectorField_iff_const_scalarCurvature (by omega)

/-- **Surface case (`n = 2`)**: on any `2`-dimensional Riemannian manifold, every Yamabe soliton
vector field is unconditionally a geodesic vector field (`□ V = 0`). -/
theorem IsYamabeSoliton.isGeodesicVectorField_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) :
    IsGeodesicVectorField I V := by
  refine ⟨hV.contMDiff, fun x ↦ ?_⟩
  rw [hV.geodesicOperator_eq x, hdim]
  norm_num

/-- **Surface Ricci identity**: on any `2`-dimensional Riemannian manifold, the Ricci tensor
satisfies `Ric = (R / 2) g`, so `IsRicciSoliton I V lam` is unconditionally equivalent to
`IsYamabeSoliton I (2 * lam) ((-2 : ℝ) • V)`. -/
theorem ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x / 2) * inner ℝ u v := by
  set cov := leviCivitaConnection I M
  have hric := (cov.hasSectionalCurvatureAt_scalarCurvature_div_two
    (isMetricCompatible_leviCivitaConnection (M := M) I)
    (x := x) (by rw [TauCeti.finrank_tangentSpace, hdim])).ricciTensor_eq
    (torsion_leviCivitaConnection_eq_zero (M := M) I)
  rw [hric]
  simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply,
    TauCeti.finrank_tangentSpace, hdim]
  dsimp only [cov]
  norm_num

/-- On any `2`-dimensional Riemannian manifold, a Ricci soliton `(V, lam)` is a conformal
Killing vector field with conformal factor `lam - R / 2`. -/
theorem isConformalKillingFieldWith_of_isRicciSoliton_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) {lam : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsRicciSoliton I V lam) :
    IsConformalKillingFieldWith I
      (fun x ↦ lam - (leviCivitaConnection I M).scalarCurvature x / 2) V := by
  rw [isConformalKillingFieldWith_iff_lieDerivMetric_eq]
  refine ⟨hV.contMDiff, fun x u v ↦ ?_⟩
  have hsol := hV.soliton_eq x u v
  have hric := ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two hdim x u v
  linarith

/-- On any `2`-dimensional Riemannian manifold, `IsRicciSoliton I V lam` holds if and only if `V`
is a conformal Killing vector field with conformal factor `lam - R / 2`. -/
theorem isRicciSoliton_iff_isConformalKillingFieldWith_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) {lam : ℝ} {V : Π x : M, TangentSpace I x} :
    IsRicciSoliton I V lam ↔
      IsConformalKillingFieldWith I
        (fun x ↦ lam - (leviCivitaConnection I M).scalarCurvature x / 2) V := by
  rw [isRicciSoliton_iff, isConformalKillingFieldWith_iff_lieDerivMetric_eq]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  have hric := ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two hdim x u v
  constructor <;> intro h <;> linarith

/-- On any `2`-dimensional Riemannian manifold, every Ricci soliton vector field is
unconditionally a geodesic vector field (`□ V = 0`). -/
theorem isGeodesicVectorField_of_isRicciSoliton_of_finrank_eq_two
    (hdim : Module.finrank ℝ E = 2) {lam : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsRicciSoliton I V lam) :
    IsGeodesicVectorField I V := by
  refine ⟨hV.contMDiff, fun x ↦ ?_⟩
  rw [geodesicOperator_eq_of_isConformalKillingFieldWith
    (isConformalKillingFieldWith_of_isRicciSoliton_of_finrank_eq_two hdim hV) x, hdim]
  norm_num

/-- **Surface Ricci–Yamabe soliton equivalence**: on any `2`-dimensional Riemannian manifold, a
vector field `V` satisfies `IsRicciSoliton I V lam` (`(1 / 2) ℒ_V g + Ric = lam g`) if and only
if the rescaled field `(-2 : ℝ) • V` satisfies `IsYamabeSoliton I (2 * lam) ((-2 : ℝ) • V)`
(`ℒ_{-2V} g = 2 (R - 2 lam) g`). -/
theorem isRicciSoliton_iff_isYamabeSoliton_neg_two_smul
    (hdim : Module.finrank ℝ E = 2) {lam : ℝ} {V : Π x : M, TangentSpace I x} :
    IsRicciSoliton I V lam ↔ IsYamabeSoliton I (2 * lam) ((-2 : ℝ) • V) := by
  rw [isRicciSoliton_iff_isConformalKillingFieldWith_of_finrank_eq_two hdim, isYamabeSoliton_iff]
  constructor
  · intro hck
    exact (hck.const_smul (-2 : ℝ)).congr fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · intro hY
    have hVeq : (-(1 / 2 : ℝ)) • ((-2 : ℝ) • V) = V := by
      funext x
      simp [smul_smul]
    rw [← hVeq]
    exact (hY.const_smul (-(1 / 2 : ℝ))).congr fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- **Unrescaled surface constant-scalar equivalence**: on a `2`-dimensional Riemannian manifold
with constant scalar curvature `R ≡ C`, an unrescaled vector field `V` satisfies
`IsRicciSoliton I V lam` if and only if it satisfies `IsYamabeSoliton I (3 * C / 2 - lam) V`. -/
theorem isRicciSoliton_iff_isYamabeSoliton_of_const_scalar
    (hdim : Module.finrank ℝ E = 2) {C : ℝ}
    (hR : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = C)
    {lam : ℝ} {V : Π x : M, TangentSpace I x} :
    IsRicciSoliton I V lam ↔ IsYamabeSoliton I (3 * C / 2 - lam) V := by
  rw [isRicciSoliton_iff, isYamabeSoliton_iff_lieDerivMetric_eq]
  refine and_congr_right fun _ ↦ ⟨fun h x u v ↦ ?_, fun h x u v ↦ ?_⟩
  · have hsol := h x u v
    have hric := ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two hdim x u v
    rw [hR x] at hric ⊢
    linarith
  · have hsol := h x u v
    have hric := ricciTensor_eq_half_scalarCurvature_of_finrank_eq_two hdim x u v
    rw [hR x] at hric hsol
    linarith

end SolitonGeodesicField

end Papers.arxiv_1803_05204

end
