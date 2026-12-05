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

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# Yamabe Solitons and Almost Yamabe Solitons

This module defines Yamabe solitons, almost Yamabe solitons, and their shrinking/steady/expanding
classification on smooth Riemannian manifolds, following `arXiv:1803.05204v1`:

- `Papers.arxiv_1803_05204.IsYamabeSoliton`: a smooth conformal Killing vector field `V` whose
  conformal factor is `R - c` for a real soliton constant `c`, i.e., `£_V g = 2 (R - c) g`.
- `Papers.arxiv_1803_05204.IsAlmostYamabeSoliton`: the generalization where `c : M → ℝ` is a
  smooth-metric soliton function on `M`.
- `Papers.arxiv_1803_05204.IsShrinkingSoliton`, `Papers.arxiv_1803_05204.IsSteadySoliton`,
  `Papers.arxiv_1803_05204.IsExpandingSoliton`: the paper's sign convention (`c < 0`, `c = 0`,
  `0 < c`).

## Main declarations

- `Papers.arxiv_1803_05204.IsYamabeSoliton`
- `Papers.arxiv_1803_05204.IsAlmostYamabeSoliton`
- `Papers.arxiv_1803_05204.IsShrinkingSoliton`
- `Papers.arxiv_1803_05204.IsSteadySoliton`
- `Papers.arxiv_1803_05204.IsExpandingSoliton`
- `Papers.arxiv_1803_05204.IsYamabeSoliton.divergence_eq`

## Source correspondence

- `main.tex` (`arXiv:1803.05204v1`, Section 1, Eq. `(1.2)`,
  lines 48–54): `IsYamabeSoliton`, `IsAlmostYamabeSoliton`, `IsShrinkingSoliton`,
  `IsSteadySoliton`, `IsExpandingSoliton`.
- `main.tex` (Section 2, Eq. `(2.9)`, lines 127–130):
  `IsYamabeSoliton.divergence_eq`.
-/

@[expose] public section

open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_1803_05204

section SolitonDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A **Yamabe soliton** on a smooth Riemannian manifold `(M, g)` with soliton constant `c : ℝ`
and soliton vector field `V`: `V` is a smooth conformal Killing vector field satisfying
`£_V g = 2 (R - c) g`, where `R` is the scalar curvature of the Levi-Civita connection. -/
def IsYamabeSoliton (c : ℝ) (V : Π x : M, TangentSpace I x) : Prop :=
  IsConformalKillingFieldWith I
    (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c) V

/-- Definitional unfolding of `IsYamabeSoliton`. -/
theorem isYamabeSoliton_def {c : ℝ} {V : Π x : M, TangentSpace I x} :
    IsYamabeSoliton I c V =
      IsConformalKillingFieldWith I
        (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c) V := rfl

/-- Characterization of `IsYamabeSoliton` as `IsConformalKillingFieldWith` for `R - c`. -/
@[simp, grind =]
theorem isYamabeSoliton_iff {c : ℝ} {V : Π x : M, TangentSpace I x} :
    IsYamabeSoliton I c V ↔
      IsConformalKillingFieldWith I
        (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c) V := Iff.rfl

/-- Characterization of `IsYamabeSoliton` in terms of smoothness and the metric Lie derivative
`£_V g = 2 (R - c) g`. -/
theorem isYamabeSoliton_iff_lieDerivMetric_eq {c : ℝ} {V : Π x : M, TangentSpace I x} :
    IsYamabeSoliton I c V ↔
      CMDiff ∞ (T% V) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          lieDerivMetric I V x u v =
            2 * ((leviCivitaConnection I M).scalarCurvature x - c) * inner ℝ u v := by
  rw [isYamabeSoliton_iff, isConformalKillingFieldWith_iff_lieDerivMetric_eq]

/-- A Yamabe soliton vector field is conformal Killing with conformal factor `R - c`. -/
theorem IsYamabeSoliton.isConformalKillingFieldWith {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) :
    IsConformalKillingFieldWith I
      (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c) V := hV

/-- Every Yamabe soliton vector field is smooth. -/
theorem IsYamabeSoliton.contMDiff {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) : CMDiff ∞ (T% V) :=
  hV.isConformalKillingFieldWith.contMDiff

/-- Divergence of a Yamabe soliton vector field: `div V(x) = n (R(x) - c)`. -/
theorem IsYamabeSoliton.divergence_eq {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) (x : M) :
    divergence I V x =
      (Module.finrank ℝ E : ℝ) * ((leviCivitaConnection I M).scalarCurvature x - c) :=
  hV.isConformalKillingFieldWith.divergence_eq x

variable (I) in
/-- An **almost Yamabe soliton** on a smooth Riemannian manifold `(M, g)` with soliton function
`c : M → ℝ` and soliton vector field `V`: `V` is a smooth conformal Killing vector field with
conformal factor `x ↦ R(x) - c(x)`, i.e., `£_V g = 2 (R - c) g`. -/
def IsAlmostYamabeSoliton (c : M → ℝ) (V : Π x : M, TangentSpace I x) : Prop :=
  IsConformalKillingFieldWith I
    (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c x) V

/-- Definitional unfolding of `IsAlmostYamabeSoliton`. -/
theorem isAlmostYamabeSoliton_def {c : M → ℝ} {V : Π x : M, TangentSpace I x} :
    IsAlmostYamabeSoliton I c V =
      IsConformalKillingFieldWith I
        (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c x) V := rfl

/-- Characterization of `IsAlmostYamabeSoliton` as `IsConformalKillingFieldWith` for `R - c`. -/
@[simp, grind =]
theorem isAlmostYamabeSoliton_iff {c : M → ℝ} {V : Π x : M, TangentSpace I x} :
    IsAlmostYamabeSoliton I c V ↔
      IsConformalKillingFieldWith I
        (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c x) V := Iff.rfl

/-- An almost Yamabe soliton vector field is conformal Killing with factor `R - c`. -/
theorem IsAlmostYamabeSoliton.isConformalKillingFieldWith {c : M → ℝ}
    {V : Π x : M, TangentSpace I x} (hV : IsAlmostYamabeSoliton I c V) :
    IsConformalKillingFieldWith I
      (fun x ↦ (leviCivitaConnection I M).scalarCurvature x - c x) V := hV

/-- Every Yamabe soliton with constant `c` is an almost Yamabe soliton with constant function
`fun _ ↦ c`. -/
theorem IsYamabeSoliton.isAlmostYamabeSoliton {c : ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsYamabeSoliton I c V) : IsAlmostYamabeSoliton I (fun _ ↦ c) V := hV

/-- An almost Yamabe soliton with constant soliton function `fun _ ↦ c` is a Yamabe soliton with
constant `c`. -/
theorem isAlmostYamabeSoliton_const_iff {c : ℝ} {V : Π x : M, TangentSpace I x} :
    IsAlmostYamabeSoliton I (fun _ ↦ c) V ↔ IsYamabeSoliton I c V := Iff.rfl

end SolitonDefinitions

section SolitonClassification

/-- A Yamabe soliton is **shrinking** (in the convention `£_V g = 2 (R - c) g`) when `c < 0`. -/
def IsShrinkingSoliton (c : ℝ) : Prop := c < 0

/-- A Yamabe soliton is **steady** (in the convention `£_V g = 2 (R - c) g`) when `c = 0`. -/
def IsSteadySoliton (c : ℝ) : Prop := c = 0

/-- A Yamabe soliton is **expanding** (in the convention `£_V g = 2 (R - c) g`) when `0 < c`. -/
def IsExpandingSoliton (c : ℝ) : Prop := 0 < c

/-- Unfolding of `IsShrinkingSoliton`. -/
@[simp, grind =]
theorem isShrinkingSoliton_iff {c : ℝ} : IsShrinkingSoliton c ↔ c < 0 := Iff.rfl

/-- Unfolding of `IsSteadySoliton`. -/
@[simp, grind =]
theorem isSteadySoliton_iff {c : ℝ} : IsSteadySoliton c ↔ c = 0 := Iff.rfl

/-- Unfolding of `IsExpandingSoliton`. -/
@[simp, grind =]
theorem isExpandingSoliton_iff {c : ℝ} : IsExpandingSoliton c ↔ 0 < c := Iff.rfl

end SolitonClassification

end Papers.arxiv_1803_05204

end
