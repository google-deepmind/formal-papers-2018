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
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Evolution Equations and Soliton Constant Lower Bound for Yamabe Solitons

This module formalizes Section 2 of `arXiv:1803.05204v1`, establishing the evolution identities
along a Yamabe soliton vector field `V` satisfying `£_V g = 2 (R - c) g` and the lower bound
on the soliton constant on compact boundaryless Riemannian manifolds:

1. Lie derivatives of the Levi-Civita connection `ℒ_V ∇` and the `(1, 3)` curvature tensor
   `ℒ_V R`.
2. Repaired Yano Lie–Ricci evolution `(ℒ_V Ric)(U, W) = -(n - 2) Hess R(U, W) - ΔR ⟨U, W⟩`
   and scalar curvature evolution `V(R) = -2 (n - 1) ΔR - 2 (R - c) R`.
3. Compact lower bound: on a nonempty compact boundaryless Riemannian manifold of positive
   dimension, `∀ x, α ≤ R(x)` implies `α ≤ c` (and hence `0 < c`, expanding in the paper's
   convention, whenever `0 < α`), proved directly from `div V = n (R - c)` and the divergence
   theorem.

## Main declarations

- `Papers.arxiv_1803_05204.IsYamabeSoliton.lieDerivConnTensor_eq`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.lieDerivCurvature_eq`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.lieDerivRicci_eq`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.mvfderiv_scalarCurvature_eq`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.inner_mgradient_scalarCurvature_eq`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.integral_scalarCurvature_sub_eq_zero_of_compactSpace`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.le_solitonConstant_of_compactSpace`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.le_solitonConstant_and_isExpanding_of_compactSpace`

## Source correspondence

- `main.tex` (`arXiv:1803.05204v1`, Section 2, Lemma 2.1(i)–(ii),
  Eqs. `(2.1)`–`(2.2)`, lines 57–63): `IsYamabeSoliton.lieDerivConnTensor_eq`,
  `IsYamabeSoliton.lieDerivCurvature_eq`.
- `main.tex` (Section 2, Lemma 2.1(iii)–(iv), Eqs. `(2.3)`–`(2.4)`,
  lines 65–69, repaired): `IsYamabeSoliton.lieDerivRicci_eq`,
  `IsYamabeSoliton.mvfderiv_scalarCurvature_eq`.
- `main.tex` (Section 2, Theorem 2.1, lines 105–141):
  `IsYamabeSoliton.le_solitonConstant_of_compactSpace`,
  `IsYamabeSoliton.le_solitonConstant_and_isExpanding_of_compactSpace`.

## Formalization notes

Lemma 2.1(iii)–(iv) and Eqs. `(2.3)`–`(2.5)` in `main.tex`
contain index-contraction and missing-metric-variation discrepancies; see
`Papers/arxiv_1803_05204/README.md` and `Papers/arxiv_1803_05204/ErrataCounterexamples.lean`.
-/

@[expose] public section

open Bundle CovariantDerivative MeasureTheory TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_1803_05204

section EvolutionEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma mvfderiv_scalarCurvature_sub_const (c : ℝ) (x : M) :
    mvfderiv I (fun y ↦ (leviCivitaConnection I M).scalarCurvature y - c) x =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x := by
  have hR : MDiffAt (leviCivitaConnection I M).scalarCurvature x :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature.mdifferentiable (by simp)) x
  rw [mvfderiv_fun_sub hR mdifferentiableAt_const, mvfderiv_const, sub_zero]

private lemma mgradient_scalarCurvature_sub_const (c : ℝ) :
    mgradient I (fun y ↦ (leviCivitaConnection I M).scalarCurvature y - c) =
      mgradient I (leviCivitaConnection I M).scalarCurvature := by
  funext x
  apply ext_inner_right ℝ
  intro w
  rw [inner_mgradient, inner_mgradient, mvfderiv_scalarCurvature_sub_const]

private lemma hessian_scalarCurvature_sub_const (c : ℝ) (x : M) (u v : TangentSpace I x) :
    hessian I (fun y ↦ (leviCivitaConnection I M).scalarCurvature y - c) x u v =
      hessian I (leviCivitaConnection I M).scalarCurvature x u v := by
  rw [hessian_def, mgradient_scalarCurvature_sub_const, ← hessian_def]

private lemma laplaceBeltrami_scalarCurvature_sub_const (c : ℝ) (x : M) :
    laplaceBeltrami I (fun y ↦ (leviCivitaConnection I M).scalarCurvature y - c) x =
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
  rw [laplaceBeltrami_def, mgradient_scalarCurvature_sub_const, ← laplaceBeltrami_def]

/-- **Evolution of the Levi-Civita connection along a Yamabe soliton**:
`(ℒ_V ∇)(u, v) = dR_x(u) v + dR_x(v) u - ⟪u, v⟫ grad R(x)`. -/
theorem IsYamabeSoliton.lieDerivConnTensor_eq {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor I V x u v =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x u • v +
        mvfderiv I (leviCivitaConnection I M).scalarCurvature x v • u -
        inner ℝ u v • mgradient I (leviCivitaConnection I M).scalarCurvature x := by
  simpa only [mvfderiv_scalarCurvature_sub_const, mgradient_scalarCurvature_sub_const] using
    hV.isConformalKillingFieldWith.lieDerivConnTensor_eq x u v

private lemma covDerivLieDerivConn_yamabe {c : ℝ} {V A B C : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) (x : M) :
    let cov := leviCivitaConnection I M
    covDerivLieDerivConn I V A B C x =
      hessian I cov.scalarCurvature x (A x) (B x) • C x +
        hessian I cov.scalarCurvature x (A x) (C x) • B x -
        inner ℝ (B x) (C x) • cov (mgradient I cov.scalarCurvature) x (A x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have hR : ContMDiff I 𝓘(ℝ) ∞ cov.scalarCurvature := cov.contMDiff_scalarCurvature
  have hR2 : ContMDiffAt I 𝓘(ℝ) 2 cov.scalarCurvature x := (hR.of_le (by simp)).contMDiffAt
  have hGd : MDiffAt (T% (mgradient I cov.scalarCurvature)) x :=
    (contMDiff_mgradient (n := ∞) hR).mdifferentiableAt (by simp)
  have hBd : MDiffAt (T% B) x := hB.mdifferentiableAt (by simp)
  have hCd : MDiffAt (T% C) x := hC.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ lieDerivConnTensor I V y (B y) (C y)) =
      ((fun y ↦ mvfderiv I cov.scalarCurvature y (B y)) • C +
        (fun y ↦ mvfderiv I cov.scalarCurvature y (C y)) • B) -
        (fun y ↦ inner ℝ (B y) (C y)) • mgradient I cov.scalarCurvature :=
    funext fun y ↦ hV.lieDerivConnTensor_eq y (B y) (C y)
  have hfB := TauCeti.mdifferentiableAt_mvfderiv_apply (n := 2) hR2 (by simp) hBd
  have hfC := TauCeti.mdifferentiableAt_mvfderiv_apply (n := 2) hR2 (by simp) hCd
  have hHB := eq_add_of_sub_eq (hessian_apply_eq_mvfderiv_sub x hR2 A B hBd).symm
  have hHC := eq_add_of_sub_eq (hessian_apply_eq_mvfderiv_sub x hR2 A C hCd).symm
  rw [covDerivLieDerivConn_def, hfun, cov.isCovariantDerivativeOnUniv.sub
      (mdifferentiableAt_add_section (hfB.smul_section hCd) (hfC.smul_section hBd))
      ((mdifferentiableAt_inner hBd hCd).smul_section hGd),
    sub_apply, cov.isCovariantDerivativeOnUniv.add (hfB.smul_section hCd) (hfC.smul_section hBd),
    add_apply, cov.isCovariantDerivativeOnUniv.leibniz hCd hfB,
    cov.isCovariantDerivativeOnUniv.leibniz hBd hfC,
    cov.isCovariantDerivativeOnUniv.leibniz hGd (mdifferentiableAt_inner hBd hCd)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hHB, hHC, hcov.mvfderiv_inner_eq A hBd hCd,
    hV.lieDerivConnTensor_eq x (cov B x (A x)) (C x),
    hV.lieDerivConnTensor_eq x (B x) (cov C x (A x))]
  simp only [add_smul]
  abel

/-- **Evolution of the `(1, 3)` curvature tensor along a Yamabe soliton**:
`(ℒ_V R)(X, Y) Z = Hess R(X, Z) Y - Hess R(Y, Z) X + ⟪X, Z⟫ ∇_Y grad R - ⟪Y, Z⟫ ∇_X grad R`.
-/
theorem IsYamabeSoliton.lieDerivCurvature_eq {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    lieDerivCurvature I V X Y Z x =
      hessian I (leviCivitaConnection I M).scalarCurvature x (X x) (Z x) • Y x -
        hessian I (leviCivitaConnection I M).scalarCurvature x (Y x) (Z x) • X x +
        inner ℝ (X x) (Z x) •
          leviCivitaConnection I M
            (mgradient I (leviCivitaConnection I M).scalarCurvature) x (Y x) -
        inner ℝ (Y x) (Z x) •
          leviCivitaConnection I M
            (mgradient I (leviCivitaConnection I M).scalarCurvature) x (X x) := by
  set cov := leviCivitaConnection I M
  have hR2 : ContMDiffAt I 𝓘(ℝ) 2 cov.scalarCurvature x :=
    (cov.contMDiff_scalarCurvature.of_le (by simp)).contMDiffAt
  rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn hV.contMDiff hX hY hZ x,
    covDerivLieDerivConn_yamabe hV hY hZ x, covDerivLieDerivConn_yamabe hV hX hZ x,
    hessian_symm x hR2 (Y x) (X x)]
  abel

/-- **Repaired evolution of the Ricci tensor along a Yamabe soliton**:
`(ℒ_V Ric)(U, W) = -(n - 2) Hess R(U, W) - ΔR ⟪U, W⟫`. -/
theorem IsYamabeSoliton.lieDerivRicci_eq {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) {U W : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) (x : M) :
    lieDerivRicci I V U W x =
      -((Module.finrank ℝ E : ℝ) - 2) *
          hessian I (leviCivitaConnection I M).scalarCurvature x (U x) (W x) -
        laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x *
          inner ℝ (U x) (W x) := by
  simpa only [hessian_scalarCurvature_sub_const, laplaceBeltrami_scalarCurvature_sub_const] using
    hV.isConformalKillingFieldWith.lieDerivRicci_eq hU hW x

/-- **Repaired evolution of the scalar curvature along a Yamabe soliton**:
`V(R) = -2 (n - 1) ΔR - 2 (R - c) R`. -/
theorem IsYamabeSoliton.mvfderiv_scalarCurvature_eq {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) (x : M) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x (V x) =
      -2 * ((Module.finrank ℝ E : ℝ) - 1) *
          laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x -
        2 * ((leviCivitaConnection I M).scalarCurvature x - c) *
          (leviCivitaConnection I M).scalarCurvature x := by
  have h := hV.isConformalKillingFieldWith.laplaceBeltrami_conformalFactor_eq x
  rw [laplaceBeltrami_scalarCurvature_sub_const] at h
  linarith

/-- **Repaired gradient-soliton inner product formula**:
`⟪grad R(x), V(x)⟫ = -2 (n - 1) ΔR(x) - 2 (R(x) - c) R(x)`. -/
theorem IsYamabeSoliton.inner_mgradient_scalarCurvature_eq {c : ℝ}
    {V : Π x : M, TangentSpace I x} (hV : IsYamabeSoliton I c V) (x : M) :
    inner ℝ (mgradient I (leviCivitaConnection I M).scalarCurvature x) (V x) =
      -2 * ((Module.finrank ℝ E : ℝ) - 1) *
          laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x -
        2 * ((leviCivitaConnection I M).scalarCurvature x - c) *
          (leviCivitaConnection I M).scalarCurvature x := by
  rw [inner_mgradient, hV.mvfderiv_scalarCurvature_eq x]

end EvolutionEquations

section CompactLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a compact boundaryless Riemannian manifold of positive dimension, every Yamabe soliton
`(g, V, c)` satisfies `∫_M (R - c) dv_g = 0`. -/
theorem IsYamabeSoliton.integral_scalarCurvature_sub_eq_zero_of_compactSpace
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) (hdim : 0 < Module.finrank ℝ E) :
    ∫ x, ((leviCivitaConnection I M).scalarCurvature x - c) ∂TauCeti.riemannianVolume I M = 0 := by
  have hint := integral_divergence_eq_zero (hV.contMDiff.of_le (by simp)) (.of_compactSpace V)
  have hdiv : divergence I V =
      fun x ↦ (Module.finrank ℝ E : ℝ) * ((leviCivitaConnection I M).scalarCurvature x - c) :=
    funext fun x ↦ hV.divergence_eq x
  rw [hdiv, integral_const_mul] at hint
  have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hdim.ne'
  exact (mul_eq_zero.1 hint).resolve_left hdim_ne

/-- On a nonempty compact boundaryless Riemannian manifold of positive dimension, if `(g, V, c)`
is a Yamabe soliton and `R(x) ≥ α` everywhere, then `c ≥ α`. -/
theorem IsYamabeSoliton.le_solitonConstant_of_compactSpace [Nonempty M]
    {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) (hdim : 0 < Module.finrank ℝ E)
    {α : ℝ} (hR : ∀ x, α ≤ (leviCivitaConnection I M).scalarCurvature x) :
    α ≤ c := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hint0 := hV.integral_scalarCurvature_sub_eq_zero_of_compactSpace hdim
  have hcont : Continuous (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c) :=
    (leviCivitaConnection I M).continuous_scalarCurvature.sub continuous_const
  have hint_const : Integrable (fun _ : M ↦ α - c) (TauCeti.riemannianVolume I M) :=
    continuous_const.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_R : Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c)
      (TauCeti.riemannianVolume I M) :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle_int : ∫ _, (α - c) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ((leviCivitaConnection I M).scalarCurvature x - c) ∂TauCeti.riemannianVolume I M :=
    integral_mono hint_const hint_R fun x ↦ sub_le_sub_right (hR x) c
  rw [hint0, integral_const, smul_eq_mul] at hle_int
  have hvol_pos : 0 < TauCeti.riemannianVolume I M Set.univ :=
    isOpen_univ.measure_pos (TauCeti.riemannianVolume I M) Set.univ_nonempty
  have hvol_real : 0 < (TauCeti.riemannianVolume I M).real Set.univ := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨hvol_pos, measure_lt_top (TauCeti.riemannianVolume I M) Set.univ⟩
  have hle_sub : α - c ≤ 0 := by nlinarith
  linarith

/-- On a nonempty compact boundaryless Riemannian manifold of positive dimension, if `(g, V, c)`
is a Yamabe soliton and `R(x) ≥ α` everywhere for some `α > 0`, then `c ≥ α` and the soliton is
expanding (`0 < c`). -/
theorem IsYamabeSoliton.le_solitonConstant_and_isExpanding_of_compactSpace [Nonempty M]
    {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) (hdim : 0 < Module.finrank ℝ E)
    {α : ℝ} (hα : 0 < α) (hR : ∀ x, α ≤ (leviCivitaConnection I M).scalarCurvature x) :
    α ≤ c ∧ IsExpandingSoliton c :=
  have hc : α ≤ c := hV.le_solitonConstant_of_compactSpace hdim hR
  ⟨hc, lt_of_lt_of_le hα hc⟩

end CompactLowerBound

end Papers.arxiv_1803_05204

end
