module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, "Sensitivity Analysis of a Stationary Point
Set Map under Total Perturbations. Part 1: Lipschitzian Stability", arXiv:1811.05144 (v2),
https://arxiv.org/abs/1811.05144 (DOI: 10.1007/s10957-018-1294-5). Original paper copyright (c)
2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_05144.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Second-Order Regularity Conditions and Graph Closedness (`arXiv:1811.05144v2`)

Second-order operators, tangent and normal cones, regularity conditions `(C0)` and `(C1)`,
interior and boundary sufficient and necessary conditions for local Lipschitz-likeness,
Lee–Yen estimate sets `Γ̂(x')` and `Γ(x')`, and local closedness of
`SetValuedMap.graph (stationarySet f₀ F)` under `MFCQ`.

## Main declarations

- **Cones & block operators**: `tangentGradXSubspace`, `degConeDelta1`, `degConeDelta2`,
  `degConeDelta3`, `nondegMatA1`, `nondegMatA2`, `degMatA1`, `degMatA2`.
- **Second-order & coderivative regularity**: `omega1`, `omega2`, `SatisfiesC0`, `SatisfiesC1`,
  `leeYenLowerEst`, `leeYenUpperEst`.
- **Interior & boundary criteria**: `InteriorSuffCond`, `InteriorCQ`, `InteriorNecCond`,
  `interiorCQ_and_interiorNecCond_iff_interiorSuffCond`, `NondegSuffCond`, `NondegCQ`,
  `NondegNecCond`, `nondegCQ_and_nondegNecCond_iff_nondegSuffCond`, `DegCQ`, `DegSuffCond`,
  `DegNecCond`, `DegSuffCond.degNecCond`.
- **Graph closedness**: `eventually_hasMFCQAt_of_contDiffAt`,
  `isClosed_graph_stationarySet_of_hasMFCQAt`.

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v2`): Section 2 `Ω₁` (`omega1`),
condition `(C0)` and eq. (8) (`omega2`, `SatisfiesC0`), eq. (10), condition `(C1)`, and `Γ(x')`
(`SatisfiesC1`, `leeYenLowerEst`, `leeYenUpperEst`), Section 3 eqs. (11)–(13) (`InteriorCQ`,
`InteriorNecCond`, `InteriorSuffCond`), Section 4 nondegenerate boundary case eqs. (19), (22),
and (23) (`nondegMatA1`, `nondegMatA2`, `tangentGradXSubspace`, `NondegCQ`, `NondegNecCond`,
`NondegSuffCond`), and Section 4 degenerate boundary case eqs. (25) and (27)–(31) (`degMatA1`,
`degMatA2`, `degConeDelta1`, `degConeDelta2`, `degConeDelta3`, `DegCQ`, `DegSuffCond`,
`DegNecCond`).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1811_05144

/-! ### Second-Order Operators, Cones, and Regularity Conditions -/

section BlockX

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Linear subspace `ker(∇_x F(p)) × ℝ` inside `WithLp 2 (X × ℝ)`. -/
noncomputable def tangentGradXSubspace (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    Submodule ℝ (WithLp 2 (X × ℝ)) where
  carrier := {q | ⟪partialGradX F p, q.fst⟫_ℝ = 0}
  add_mem' {a b} ha hb := by
    change ⟪partialGradX F p, a.fst + b.fst⟫_ℝ = 0; rw [inner_add_right, ha, hb, add_zero]
  zero_mem' := by change ⟪partialGradX F p, (0 : X)⟫_ℝ = 0; simp
  smul_mem' c {a} ha := by
    change ⟪partialGradX F p, c • a.fst⟫_ℝ = 0; rw [real_inner_smul_right, ha, mul_zero]

theorem tangentGradXSubspace_def (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    (tangentGradXSubspace F p : Set (WithLp 2 (X × ℝ))) =
      {q | ⟪partialGradX F p, q.fst⟫_ℝ = 0} := rfl

@[simp, grind =] theorem mem_tangentGradXSubspace_iff {F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {q : WithLp 2 (X × ℝ)} :
    q ∈ tangentGradXSubspace F p ↔ ⟪partialGradX F p, q.fst⟫_ℝ = 0 := Iff.rfl

/-- Cone `Δ₁ = {(v, γ) | 0 < ⟨∇_x F(p), v⟩ ∧ 0 ≤ γ}`. -/
noncomputable def degConeDelta1 (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    Set (WithLp 2 (X × ℝ)) := {q | 0 < ⟪partialGradX F p, q.fst⟫_ℝ ∧ 0 ≤ q.snd}

theorem degConeDelta1_def (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    degConeDelta1 F p = {q | 0 < ⟪partialGradX F p, q.fst⟫_ℝ ∧ 0 ≤ q.snd} := rfl

@[simp, grind =] theorem mem_degConeDelta1_iff {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    {q : WithLp 2 (X × ℝ)} :
    q ∈ degConeDelta1 F p ↔ 0 < ⟪partialGradX F p, q.fst⟫_ℝ ∧ 0 ≤ q.snd := Iff.rfl

/-- Cone `Δ₂ = {v | ⟨∇_x F(p), v⟩ < 0}`. -/
noncomputable def degConeDelta2 (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Set X :=
  {v | ⟪partialGradX F p, v⟫_ℝ < 0}

theorem degConeDelta2_def (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    degConeDelta2 F p = {v | ⟪partialGradX F p, v⟫_ℝ < 0} := rfl

@[simp, grind =] theorem mem_degConeDelta2_iff {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    {v : X} : v ∈ degConeDelta2 F p ↔ ⟪partialGradX F p, v⟫_ℝ < 0 := Iff.rfl

/-- Cone `Δ₃ = {(v, γ) | 0 ≤ ⟨∇_x F(p), v⟩ ∧ 0 ≤ γ}`. -/
noncomputable def degConeDelta3 (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    Set (WithLp 2 (X × ℝ)) := {q | 0 ≤ ⟪partialGradX F p, q.fst⟫_ℝ ∧ 0 ≤ q.snd}

theorem degConeDelta3_def (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    degConeDelta3 F p = {q | 0 ≤ ⟪partialGradX F p, q.fst⟫_ℝ ∧ 0 ≤ q.snd} := rfl

@[simp, grind =] theorem mem_degConeDelta3_iff {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    {q : WithLp 2 (X × ℝ)} :
    q ∈ degConeDelta3 F p ↔ 0 ≤ ⟪partialGradX F p, q.fst⟫_ℝ ∧ 0 ≤ q.snd := Iff.rfl

/-- Interior-point sufficient condition `ker ∇²_{xx} f₀(p) = {0}`. -/
def InteriorSuffCond (f₀ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  LinearMap.ker (hessianXX f₀ p).toLinearMap = ⊥

theorem interiorSuffCond_def (f₀ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    InteriorSuffCond f₀ p = (LinearMap.ker (hessianXX f₀ p).toLinearMap = ⊥) := rfl

@[simp, grind =] theorem interiorSuffCond_iff {f₀ : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} :
    InteriorSuffCond f₀ p ↔ LinearMap.ker (hessianXX f₀ p).toLinearMap = ⊥ := Iff.rfl

end BlockX

section BlockMat1

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Block operator `A₁(v, γ) = (∇²_{xx} f₀(p) + λ ∇²_{xx} F(p)) v + γ ∇_x F(p)`. -/
noncomputable def nondegMatA1 (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (lam : ℝ) : WithLp 2 (X × ℝ) →L[ℝ] X :=
  (hessianXX f₀ p + lam • hessianXX F p).comp (WithLp.fstL 2 ℝ X ℝ) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (partialGradX F p)).comp (WithLp.sndL 2 ℝ X ℝ)

theorem nondegMatA1_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) :
    nondegMatA1 f₀ F p lam = (hessianXX f₀ p + lam • hessianXX F p).comp (WithLp.fstL 2 ℝ X ℝ) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (partialGradX F p)).comp
        (WithLp.sndL 2 ℝ X ℝ) := rfl

@[simp, grind =] theorem nondegMatA1_apply (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (lam : ℝ) (q : WithLp 2 (X × ℝ)) : nondegMatA1 f₀ F p lam q =
      (hessianXX f₀ p + lam • hessianXX F p) q.fst + q.snd • partialGradX F p := rfl

/-- Degenerate block operator `A'₁(v, γ) = ∇²_{xx} f₀(p) v + γ ∇_x F(p)`. -/
noncomputable def degMatA1 (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    WithLp 2 (X × ℝ) →L[ℝ] X := nondegMatA1 f₀ F p 0

theorem degMatA1_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    degMatA1 f₀ F p = nondegMatA1 f₀ F p 0 := rfl

@[simp, grind =] theorem degMatA1_apply (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (q : WithLp 2 (X × ℝ)) :
    degMatA1 f₀ F p q = hessianXX f₀ p q.fst + q.snd • partialGradX F p := by simp [degMatA1_def]

/-- Nondegenerate boundary sufficient condition `ker A₁ ∩ (ker ∇_x F(p) × ℝ) = {0}`. -/
def NondegSuffCond (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) : Prop :=
  LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓ tangentGradXSubspace F p = ⊥

theorem nondegSuffCond_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) :
    NondegSuffCond f₀ F p lam =
      (LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓ tangentGradXSubspace F p = ⊥) := rfl

@[simp, grind =] theorem nondegSuffCond_iff {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam : ℝ} : NondegSuffCond f₀ F p lam ↔
      LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓ tangentGradXSubspace F p = ⊥ := Iff.rfl

end BlockMat1

section BlockMat2

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Block operator `A₂(v, γ) = (∇²_{wx} f₀(p) + λ ∇²_{wx} F(p)) v + γ ∇_w F(p)`. -/
noncomputable def nondegMatA2 (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (lam : ℝ) : WithLp 2 (X × ℝ) →L[ℝ] W :=
  (hessianWX f₀ p + lam • hessianWX F p).comp (WithLp.fstL 2 ℝ X ℝ) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (partialGradW F p)).comp (WithLp.sndL 2 ℝ X ℝ)

theorem nondegMatA2_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) :
    nondegMatA2 f₀ F p lam = (hessianWX f₀ p + lam • hessianWX F p).comp (WithLp.fstL 2 ℝ X ℝ) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (partialGradW F p)).comp
        (WithLp.sndL 2 ℝ X ℝ) := rfl

@[simp, grind =] theorem nondegMatA2_apply (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (lam : ℝ) (q : WithLp 2 (X × ℝ)) : nondegMatA2 f₀ F p lam q =
      (hessianWX f₀ p + lam • hessianWX F p) q.fst + q.snd • partialGradW F p := rfl

/-- Degenerate block operator `A'₂(v, γ) = ∇²_{wx} f₀(p) v + γ ∇_w F(p)`. -/
noncomputable def degMatA2 (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    WithLp 2 (X × ℝ) →L[ℝ] W := nondegMatA2 f₀ F p 0

theorem degMatA2_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    degMatA2 f₀ F p = nondegMatA2 f₀ F p 0 := rfl

@[simp, grind =] theorem degMatA2_apply (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (q : WithLp 2 (X × ℝ)) :
    degMatA2 f₀ F p q = hessianWX f₀ p q.fst + q.snd • partialGradW F p := by simp [degMatA2_def]

end BlockMat2

section RegularityConditions

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Image operator `Ω₁(ȳ, v') = ∇F(p)^* ∂² δ_{(-∞, 0]}(F(p) | ȳ)(⟨∇F(p), v'⟩)`. -/
noncomputable def omega1 (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (yBar : ℝ)
    (v' : WithLp 2 (X × W)) : Set (WithLp 2 (X × W)) :=
  (fun γ : ℝ ↦ γ • gradient F p) ''
    VariationalAnalysis.innerSecondOrderSubdiff indicatorNonpos (F p) yBar ⟪gradient F p, v'⟫_ℝ

theorem omega1_def (F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (yBar : ℝ)
    (v' : WithLp 2 (X × W)) : omega1 F p yBar v' = (fun γ : ℝ ↦ γ • gradient F p) ''
      VariationalAnalysis.innerSecondOrderSubdiff indicatorNonpos (F p) yBar
        ⟪gradient F p, v'⟫_ℝ := rfl

@[simp, grind =] theorem mem_omega1_iff {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    {yBar : ℝ} {v' u : WithLp 2 (X × W)} :
    u ∈ omega1 F p yBar v' ↔ ∃ γ ∈ VariationalAnalysis.innerSecondOrderSubdiff indicatorNonpos
      (F p) yBar ⟪gradient F p, v'⟫_ℝ, γ • gradient F p = u := Iff.rfl

/-- Composite second-order subdifferential union `Ω₂(v₁')` over Lagrange multipliers `ȳ`. -/
noncomputable def omega2 (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (v₁' : X) :
    Set (WithLp 2 (X × W)) :=
  ⋃ (yBar : ℝ) (_ : IsLagrangeMultiplierAt f₀ F p yBar),
    VariationalAnalysis.innerSecondOrderSubdiff (compositeIndicator F) p (yBar • gradient F p)
      (WithLp.toLp 2 (v₁', (0 : W)))

theorem omega2_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (v₁' : X) :
    omega2 f₀ F p v₁' = ⋃ (yBar : ℝ) (_ : IsLagrangeMultiplierAt f₀ F p yBar),
      VariationalAnalysis.innerSecondOrderSubdiff (compositeIndicator F) p (yBar • gradient F p)
        (WithLp.toLp 2 (v₁', (0 : W))) := rfl

@[simp, grind =] theorem mem_omega2_iff {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    {v₁' : X} {u : WithLp 2 (X × W)} :
    u ∈ omega2 f₀ F p v₁' ↔ ∃ yBar : ℝ, IsLagrangeMultiplierAt f₀ F p yBar ∧
      u ∈ VariationalAnalysis.innerSecondOrderSubdiff (compositeIndicator F) p
        (yBar • gradient F p) (WithLp.toLp 2 (v₁', (0 : W))) := by simp [omega2_def]

/-- Levy–Mordukhovich second-order regularity condition `(C0)` at `p`. -/
def SatisfiesC0 (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  ∀ v₁' : X, -fderiv ℝ (gradient f₀) p (WithLp.toLp 2 (v₁', (0 : W))) ∈ omega2 f₀ F p v₁' →
    v₁' = 0

theorem satisfiesC0_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    SatisfiesC0 f₀ F p = (∀ v₁' : X,
      -fderiv ℝ (gradient f₀) p (WithLp.toLp 2 (v₁', (0 : W))) ∈ omega2 f₀ F p v₁' →
        v₁' = 0) := rfl

@[grind =] theorem satisfiesC0_iff {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    SatisfiesC0 f₀ F p ↔ ∀ v₁' : X,
      -fderiv ℝ (gradient f₀) p (WithLp.toLp 2 (v₁', (0 : W))) ∈ omega2 f₀ F p v₁' →
        v₁' = 0 := Iff.rfl

/-- Lee–Yen coderivative constraint qualification `(C1)` at `p`. -/
def SatisfiesC1 (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  ∀ v₁' : X, -ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
    VariationalAnalysis.innerLimitingCoderivative
      (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
      (-partialGradX f₀ p) v₁' → v₁' = 0

theorem satisfiesC1_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    SatisfiesC1 f₀ F p = (∀ v₁' : X,
      -ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
        VariationalAnalysis.innerLimitingCoderivative
          (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
          (-partialGradX f₀ p) v₁' → v₁' = 0) := rfl

@[simp, grind =] theorem satisfiesC1_iff {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    SatisfiesC1 f₀ F p ↔ ∀ v₁' : X,
      -ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
        VariationalAnalysis.innerLimitingCoderivative
          (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
          (-partialGradX f₀ p) v₁' → v₁' = 0 := Iff.rfl

/-- Lee–Yen Fréchet coderivative lower-estimate set `Γ̂(x')` at `p = (xBar, wBar)`. -/
noncomputable def leeYenLowerEst (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (x' : X) : Set W :=
  {w' : W | ∃ v₁' : X, WithLp.toLp 2 (-x', w') -
    ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
      VariationalAnalysis.innerRegularCoderivative
        (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
        (-partialGradX f₀ p) v₁'}

theorem leeYenLowerEst_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (x' : X) :
    leeYenLowerEst f₀ F p x' = {w' : W | ∃ v₁' : X, WithLp.toLp 2 (-x', w') -
      ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
        VariationalAnalysis.innerRegularCoderivative
          (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
          (-partialGradX f₀ p) v₁'} := rfl

@[simp, grind =] theorem mem_leeYenLowerEst_iff {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {x' : X} {w' : W} :
    w' ∈ leeYenLowerEst f₀ F p x' ↔ ∃ v₁' : X, WithLp.toLp 2 (-x', w') -
      ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
        VariationalAnalysis.innerRegularCoderivative
          (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
          (-partialGradX f₀ p) v₁' := Iff.rfl

/-- Lee–Yen limiting coderivative upper-estimate set `Γ(x')` at `p = (xBar, wBar)`. -/
noncomputable def leeYenUpperEst (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W))
    (x' : X) : Set W :=
  {w' : W | ∃ v₁' : X, WithLp.toLp 2 (-x', w') -
    ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
      VariationalAnalysis.innerLimitingCoderivative
        (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
        (-partialGradX f₀ p) v₁'}

theorem leeYenUpperEst_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (x' : X) :
    leeYenUpperEst f₀ F p x' = {w' : W | ∃ v₁' : X, WithLp.toLp 2 (-x', w') -
      ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
        VariationalAnalysis.innerLimitingCoderivative
          (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
          (-partialGradX f₀ p) v₁'} := rfl

@[simp, grind =] theorem mem_leeYenUpperEst_iff {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {x' : X} {w' : W} :
    w' ∈ leeYenUpperEst f₀ F p x' ↔ ∃ v₁' : X, WithLp.toLp 2 (-x', w') -
      ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' ∈
        VariationalAnalysis.innerLimitingCoderivative
          (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
          (-partialGradX f₀ p) v₁' := Iff.rfl

/-- Interior-point regularity condition `ker ∇²_{xx} f₀(p) ∩ ker ∇²_{wx} f₀(p) = {0}`. -/
def InteriorCQ (f₀ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  LinearMap.ker (hessianXX f₀ p).toLinearMap ⊓ LinearMap.ker (hessianWX f₀ p).toLinearMap = ⊥

theorem interiorCQ_def (f₀ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    InteriorCQ f₀ p = (LinearMap.ker (hessianXX f₀ p).toLinearMap ⊓
      LinearMap.ker (hessianWX f₀ p).toLinearMap = ⊥) := rfl

@[simp, grind =] theorem interiorCQ_iff {f₀ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    InteriorCQ f₀ p ↔ LinearMap.ker (hessianXX f₀ p).toLinearMap ⊓
      LinearMap.ker (hessianWX f₀ p).toLinearMap = ⊥ := Iff.rfl

/-- Interior-point necessary condition `ker ∇²_{xx} f₀(p) ⊆ ker ∇²_{wx} f₀(p)`. -/
def InteriorNecCond (f₀ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  LinearMap.ker (hessianXX f₀ p).toLinearMap ≤ LinearMap.ker (hessianWX f₀ p).toLinearMap

theorem interiorNecCond_def (f₀ : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    InteriorNecCond f₀ p = (LinearMap.ker (hessianXX f₀ p).toLinearMap ≤
      LinearMap.ker (hessianWX f₀ p).toLinearMap) := rfl

@[simp, grind =] theorem interiorNecCond_iff {f₀ : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} : InteriorNecCond f₀ p ↔
      LinearMap.ker (hessianXX f₀ p).toLinearMap ≤
        LinearMap.ker (hessianWX f₀ p).toLinearMap := Iff.rfl

/-- `InteriorCQ ∧ InteriorNecCond ↔ InteriorSuffCond`. -/
theorem interiorCQ_and_interiorNecCond_iff_interiorSuffCond
    {f₀ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    InteriorCQ f₀ p ∧ InteriorNecCond f₀ p ↔ InteriorSuffCond f₀ p := by
  rw [interiorCQ_iff, interiorNecCond_iff, interiorSuffCond_iff]
  exact ⟨fun ⟨hcq, hnec⟩ ↦ (inf_eq_left.2 hnec) ▸ hcq,
    fun h ↦ ⟨by rw [h, bot_inf_eq], by rw [h]; exact bot_le⟩⟩

/-- Nondegenerate boundary constraint qualification
`ker A₁ ∩ ker A₂ ∩ (ker ∇_x F(p) × ℝ) = {0}`. -/
def NondegCQ (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) : Prop :=
  LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓
    LinearMap.ker (nondegMatA2 f₀ F p lam).toLinearMap ⊓ tangentGradXSubspace F p = ⊥

theorem nondegCQ_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) :
    NondegCQ f₀ F p lam = (LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓
      LinearMap.ker (nondegMatA2 f₀ F p lam).toLinearMap ⊓ tangentGradXSubspace F p = ⊥) := rfl

@[simp, grind =] theorem nondegCQ_iff {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    {lam : ℝ} : NondegCQ f₀ F p lam ↔ LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓
      LinearMap.ker (nondegMatA2 f₀ F p lam).toLinearMap ⊓ tangentGradXSubspace F p = ⊥ :=
  Iff.rfl

/-- Nondegenerate boundary necessary condition `ker A₁ ∩ (ker ∇_x F(p) × ℝ) ⊆ ker A₂`. -/
def NondegNecCond (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) : Prop :=
  LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓ tangentGradXSubspace F p ≤
    LinearMap.ker (nondegMatA2 f₀ F p lam).toLinearMap

theorem nondegNecCond_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) (lam : ℝ) :
    NondegNecCond f₀ F p lam = (LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓
      tangentGradXSubspace F p ≤ LinearMap.ker (nondegMatA2 f₀ F p lam).toLinearMap) := rfl

@[simp, grind =] theorem nondegNecCond_iff {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    {lam : ℝ} : NondegNecCond f₀ F p lam ↔ LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓
      tangentGradXSubspace F p ≤ LinearMap.ker (nondegMatA2 f₀ F p lam).toLinearMap := Iff.rfl

/-- `NondegCQ ∧ NondegNecCond ↔ NondegSuffCond`. -/
theorem nondegCQ_and_nondegNecCond_iff_nondegSuffCond {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam : ℝ} :
    NondegCQ f₀ F p lam ∧ NondegNecCond f₀ F p lam ↔ NondegSuffCond f₀ F p lam := by
  rw [nondegCQ_iff, nondegNecCond_iff, nondegSuffCond_iff, inf_right_comm]
  exact ⟨fun ⟨hcq, hnec⟩ ↦ (inf_eq_left.2 hnec) ▸ hcq,
    fun h ↦ ⟨by rw [h, bot_inf_eq], by rw [h]; exact bot_le⟩⟩

/-- Degenerate boundary constraint qualification `ker A'₁ ∩ ker A'₂ = {0}`. -/
def DegCQ (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  LinearMap.ker (degMatA1 f₀ F p).toLinearMap ⊓ LinearMap.ker (degMatA2 f₀ F p).toLinearMap = ⊥

theorem degCQ_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    DegCQ f₀ F p = (LinearMap.ker (degMatA1 f₀ F p).toLinearMap ⊓
      LinearMap.ker (degMatA2 f₀ F p).toLinearMap = ⊥) := rfl

@[simp, grind =] theorem degCQ_iff {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    DegCQ f₀ F p ↔ LinearMap.ker (degMatA1 f₀ F p).toLinearMap ⊓
      LinearMap.ker (degMatA2 f₀ F p).toLinearMap = ⊥ := Iff.rfl

/-- Degenerate boundary sufficient condition combining `DegCQ` with the kernel inclusions across
`ker ∇_x F(p) × ℝ`, `Δ₁`, and `Δ₂`. -/
def DegSuffCond (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  DegCQ f₀ F p ∧
    ((LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩ ↑(tangentGradXSubspace F p) ⊆
      (LinearMap.ker (degMatA2 f₀ F p).toLinearMap : Set (WithLp 2 (X × ℝ)))) ∧
    ((LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩ degConeDelta1 F p ⊆
      (LinearMap.ker (degMatA2 f₀ F p).toLinearMap : Set (WithLp 2 (X × ℝ)))) ∧
    ((LinearMap.ker (hessianXX f₀ p).toLinearMap : Set _) ∩ degConeDelta2 F p ⊆
      (LinearMap.ker (hessianWX f₀ p).toLinearMap : Set X))

theorem degSuffCond_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    DegSuffCond f₀ F p = (DegCQ f₀ F p ∧
      ((LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩ ↑(tangentGradXSubspace F p) ⊆
        (LinearMap.ker (degMatA2 f₀ F p).toLinearMap : Set (WithLp 2 (X × ℝ)))) ∧
      ((LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩ degConeDelta1 F p ⊆
        (LinearMap.ker (degMatA2 f₀ F p).toLinearMap : Set (WithLp 2 (X × ℝ)))) ∧
      ((LinearMap.ker (hessianXX f₀ p).toLinearMap : Set _) ∩ degConeDelta2 F p ⊆
        (LinearMap.ker (hessianWX f₀ p).toLinearMap : Set X))) := rfl

@[simp, grind =] theorem degSuffCond_iff {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    DegSuffCond f₀ F p ↔ DegCQ f₀ F p ∧
      ((LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩ ↑(tangentGradXSubspace F p) ⊆
        (LinearMap.ker (degMatA2 f₀ F p).toLinearMap : Set (WithLp 2 (X × ℝ)))) ∧
      ((LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩ degConeDelta1 F p ⊆
        (LinearMap.ker (degMatA2 f₀ F p).toLinearMap : Set (WithLp 2 (X × ℝ)))) ∧
      ((LinearMap.ker (hessianXX f₀ p).toLinearMap : Set _) ∩ degConeDelta2 F p ⊆
        (LinearMap.ker (hessianWX f₀ p).toLinearMap : Set X)) := Iff.rfl

/-- Degenerate boundary necessary condition `ker A'₁ ∩ Δ₃ ⊆ ker A'₂`. -/
def DegNecCond (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) : Prop :=
  (LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩ degConeDelta3 F p ⊆
    (LinearMap.ker (degMatA2 f₀ F p).toLinearMap : Set (WithLp 2 (X × ℝ)))

theorem degNecCond_def (f₀ F : WithLp 2 (X × W) → ℝ) (p : WithLp 2 (X × W)) :
    DegNecCond f₀ F p = ((LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩
      degConeDelta3 F p ⊆ (LinearMap.ker (degMatA2 f₀ F p).toLinearMap :
        Set (WithLp 2 (X × ℝ)))) := rfl

@[simp, grind =] theorem degNecCond_iff {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} :
    DegNecCond f₀ F p ↔ (LinearMap.ker (degMatA1 f₀ F p).toLinearMap : Set _) ∩
      degConeDelta3 F p ⊆ (LinearMap.ker (degMatA2 f₀ F p).toLinearMap :
        Set (WithLp 2 (X × ℝ))) := Iff.rfl

/-- `DegSuffCond` implies `DegNecCond`. -/
theorem DegSuffCond.degNecCond {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (h : DegSuffCond f₀ F p) : DegNecCond f₀ F p := by
  intro q ⟨hq_ker, hq_d3⟩
  rcases eq_or_lt_of_le hq_d3.1 with hzero | hpos
  · exact h.2.1 ⟨hq_ker, hzero.symm⟩
  · exact h.2.2.1 ⟨hq_ker, hpos, hq_d3.2⟩

end RegularityConditions

/-! ### Graph Closedness under MFCQ -/

section GraphClosedness

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma continuousAt_partialGradX_of_contDiffAt {φ : WithLp 2 (X × W) → ℝ}
    {p₀ : WithLp 2 (X × W)} (hφ : ContDiffAt ℝ 1 φ p₀) : ContinuousAt (partialGradX φ) p₀ :=
  ((WithLp.fstL 2 ℝ X W).continuous.continuousAt.comp
    ((InnerProductSpace.toDual ℝ (WithLp 2 (X × W))).symm.continuous.continuousAt.comp
      (hφ.fderiv_right (m := 0) (by norm_num)).continuousAt)).congr
    ((hφ.eventually (by decide)).mono fun _ hq ↦
      (partialGradX_eq_fst_gradient (hq.differentiableAt one_ne_zero)).symm)

/-- Openness of `HasMFCQAt` around a `C¹` point where `HasMFCQAt` holds. -/
theorem eventually_hasMFCQAt_of_contDiffAt {F : WithLp 2 (X × W) → ℝ} {p₀ : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 1 F p₀) (hmfcq : HasMFCQAt F p₀) : ∀ᶠ p in 𝓝 p₀, HasMFCQAt F p := by
  rcases lt_trichotomy (F p₀) 0 with hlt | heq | hgt
  · exact (hF.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun _ hp hp0 ↦ absurd hp0 hp.ne
  · exact ((continuousAt_partialGradX_of_contDiffAt hF).eventually_ne (hmfcq heq)).mono
      fun _ hne _ ↦ hne
  · exact (hF.continuousAt.eventually (Ioi_mem_nhds hgt)).mono fun _ hp hp0 ↦ absurd hp0 hp.ne'

/-- Local closedness of `SetValuedMap.graph (stationarySet f₀ F)` around `(wBar, xBar)` under `C¹`
regularity and `HasMFCQAt`. -/
theorem isClosed_graph_stationarySet_of_hasMFCQAt {f₀ F : WithLp 2 (X × W) → ℝ}
    {xBar : X} {wBar : W}
    (hf₀ : ∀ᶠ p in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 1 f₀ p)
    (hF : ∀ᶠ p in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 1 F p)
    (hmfcq : HasMFCQAt F (WithLp.toLp 2 (xBar, wBar))) :
    ∃ W₀ ∈ 𝓝 (wBar, xBar), IsClosed (SetValuedMap.graph (stationarySet f₀ F) ∩ W₀) := by
  let p₀ : WithLp 2 (X × W) := WithLp.toLp 2 (xBar, wBar)
  have hmfcq_ev : ∀ᶠ p in 𝓝 p₀, HasMFCQAt F p :=
    eventually_hasMFCQAt_of_contDiffAt hF.self_of_nhds hmfcq
  have hall : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 1 f₀ p ∧ ContDiffAt ℝ 1 F p ∧ HasMFCQAt F p :=
    hf₀.and (hF.and hmfcq_ev)
  rcases Metric.mem_nhds_iff.1 hall with ⟨δ, hδ, hball⟩
  have hδ4 : 0 < δ / 4 := by positivity
  refine ⟨Metric.closedBall wBar (δ / 4) ×ˢ Metric.closedBall xBar (δ / 4), ?_,
    isSeqClosed_iff_isClosed.1 fun seq lim hseq hlim ↦ ?_⟩
  · rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds wBar hδ4)
      (Metric.closedBall_mem_nhds xBar hδ4)
  have hlim_mem : lim ∈ Metric.closedBall wBar (δ / 4) ×ˢ Metric.closedBall xBar (δ / 4) :=
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).isSeqClosed
      (fun n ↦ (hseq n).2) hlim
  refine ⟨?_, hlim_mem⟩
  have h_in_ball : ∀ w ∈ Metric.closedBall wBar (δ / 4), ∀ x ∈ Metric.closedBall xBar (δ / 4),
      WithLp.toLp 2 (x, w) ∈ Metric.ball p₀ δ := by
    intro w hw x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖WithLp.toLp 2 (x, w) - p₀‖ ≤ max ‖x - xBar‖ ‖w - wBar‖ * Real.sqrt 2 := by
      have heq : WithLp.toLp 2 (x, w) - p₀ = WithLp.toLp 2 (x - xBar, w - wBar) :=
        WithLp.ofLp_injective 2 rfl
      rw [heq, WithLp.prod_norm_eq_of_L2]
      have hm : 0 ≤ max ‖x - xBar‖ ‖w - wBar‖ := le_max_of_le_left (norm_nonneg _)
      rw [Real.sqrt_le_iff]
      refine ⟨mul_nonneg hm (Real.sqrt_nonneg 2), ?_⟩
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      change ‖x - xBar‖ ^ 2 + ‖w - wBar‖ ^ 2 ≤ _
      nlinarith [norm_nonneg (x - xBar), norm_nonneg (w - wBar),
        le_max_left ‖x - xBar‖ ‖w - wBar‖, le_max_right ‖x - xBar‖ ‖w - wBar‖]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw hx
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    nlinarith [max_le hx hw, Real.sqrt_nonneg 2]
  have hkkt : ∀ n : ℕ, IsLagrangeMultiplierAt f₀ F
      (WithLp.toLp 2 ((seq n).2, (seq n).1))
      (Classical.choose (existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt
        (hball (h_in_ball _ (hseq n).2.1 _ (hseq n).2.2)).2.1
        (hball (h_in_ball _ (hseq n).2.1 _ (hseq n).2.2)).2.2 (hseq n).1)) := fun n ↦
    (Classical.choose_spec (existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt
      (hball (h_in_ball _ (hseq n).2.1 _ (hseq n).2.2)).2.1
      (hball (h_in_ball _ (hseq n).2.1 _ (hseq n).2.2)).2.2 (hseq n).1)).1
  let lamSeq : ℕ → ℝ := fun n ↦ Classical.choose
    (existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt
      (hball (h_in_ball _ (hseq n).2.1 _ (hseq n).2.2)).2.1
      (hball (h_in_ball _ (hseq n).2.1 _ (hseq n).2.2)).2.2 (hseq n).1)
  let plim : WithLp 2 (X × W) := WithLp.toLp 2 (lim.2, lim.1)
  have hplim_ball : plim ∈ Metric.ball p₀ δ := h_in_ball lim.1 hlim_mem.1 lim.2 hlim_mem.2
  have hplim_tendsto : Tendsto (fun n ↦ WithLp.toLp 2 ((seq n).2, (seq n).1)) atTop (𝓝 plim) := by
    refine (WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.continuous.continuousAt.tendsto.comp ?_
    rw [nhds_prod_eq]
    exact ((continuous_snd.tendsto lim).comp hlim).prodMk ((continuous_fst.tendsto lim).comp hlim)
  have hF_lim_le : F plim ≤ 0 := le_of_tendsto'
    ((hball hplim_ball).2.1.continuousAt.tendsto.comp hplim_tendsto)
    (fun n ↦ (isLagrangeMultiplierAt_iff_kkt.1 (hkkt n)).1)
  have hbdd : ∃ M : ℝ, ∀ n, lamSeq n ∈ Set.Icc 0 M := by
    rcases eq_or_lt_of_le hF_lim_le with hF0 | hFlt
    · have hgx_ne : partialGradX F plim ≠ 0 := (hball hplim_ball).2.2 hF0
      have hgx_cont : ContinuousAt (partialGradX F) plim :=
        continuousAt_partialGradX_of_contDiffAt (hball hplim_ball).2.1
      have hgf_cont : ContinuousAt (partialGradX f₀) plim :=
        continuousAt_partialGradX_of_contDiffAt (hball hplim_ball).1
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (((hgx_cont.norm.tendsto.comp hplim_tendsto).eventually
          (Ioi_mem_nhds (half_lt_self (norm_pos_iff.2 hgx_ne)))))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (((hgf_cont.norm.tendsto.comp hplim_tendsto).eventually
          (Iio_mem_nhds (lt_add_one ‖partialGradX f₀ plim‖))))
      let N := max N₁ N₂
      let M0 := (‖partialGradX f₀ plim‖ + 1) / (‖partialGradX F plim‖ / 2)
      refine ⟨max M0 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
        lamSeq), fun n ↦ ⟨(isLagrangeMultiplierAt_iff_kkt.1 (hkkt n)).2.1, ?_⟩⟩
      by_cases hn : n ≤ N
      · exact le_max_of_le_right (Finset.le_sup' lamSeq (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
      · push Not at hn
        have heq_n := (isLagrangeMultiplierAt_iff_kkt.1 (hkkt n)).2.2.2
        have hnorm_eq : lamSeq n * ‖partialGradX F (WithLp.toLp 2 ((seq n).2, (seq n).1))‖ =
            ‖partialGradX f₀ (WithLp.toLp 2 ((seq n).2, (seq n).1))‖ := by
          have h1 : lamSeq n • partialGradX F (WithLp.toLp 2 ((seq n).2, (seq n).1)) =
              -partialGradX f₀ (WithLp.toLp 2 ((seq n).2, (seq n).1)) :=
            eq_neg_of_add_eq_zero_right heq_n
          rw [← norm_neg (partialGradX f₀ _), ← h1, norm_smul,
            Real.norm_of_nonneg (isLagrangeMultiplierAt_iff_kkt.1 (hkkt n)).2.1]
        have hden : ‖partialGradX F plim‖ / 2 ≤
            ‖partialGradX F (WithLp.toLp 2 ((seq n).2, (seq n).1))‖ :=
          (hN₁ n ((le_max_left N₁ N₂).trans hn.le)).le
        have hnum : ‖partialGradX f₀ (WithLp.toLp 2 ((seq n).2, (seq n).1))‖ ≤
            ‖partialGradX f₀ plim‖ + 1 :=
          (hN₂ n ((le_max_right N₁ N₂).trans hn.le)).le
        have hpos_d : 0 < ‖partialGradX F plim‖ / 2 := half_pos (norm_pos_iff.2 hgx_ne)
        refine le_max_of_le_left ((le_div_iff₀ hpos_d).2 ?_)
        nlinarith [hnorm_eq, hden, hnum, (isLagrangeMultiplierAt_iff_kkt.1 (hkkt n)).2.1]
    · obtain ⟨N, hN⟩ := eventually_atTop.1
        (((hball hplim_ball).2.1.continuousAt.tendsto.comp hplim_tendsto).eventually
          (Iio_mem_nhds hFlt))
      refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ lamSeq,
        fun n ↦ ⟨(isLagrangeMultiplierAt_iff_kkt.1 (hkkt n)).2.1, ?_⟩⟩
      by_cases hn : n ≤ N
      · exact Finset.le_sup' lamSeq (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
      · push Not at hn
        have hlt_n := hN n hn.le
        have hl0 : lamSeq n = 0 :=
          (mul_eq_zero.1 (isLagrangeMultiplierAt_iff_kkt.1 (hkkt n)).2.2.1).resolve_right hlt_n.ne
        rw [hl0]
        exact le_trans (isLagrangeMultiplierAt_iff_kkt.1 (hkkt 0)).2.1
          (Finset.le_sup' lamSeq (Finset.mem_range.2 (Nat.zero_lt_succ N)))
  rcases hbdd with ⟨M, hM⟩
  obtain ⟨lamBar, hlamBar_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hM
  have hsub_tendsto := hplim_tendsto.comp hφ_mono.tendsto_atTop
  have hcomp_lim : lamBar * F plim = 0 := tendsto_nhds_unique
    (hφ_lim.mul ((hball hplim_ball).2.1.continuousAt.tendsto.comp hsub_tendsto))
    (tendsto_const_nhds.congr fun n ↦
      ((isLagrangeMultiplierAt_iff_kkt.1 (hkkt (φ n))).2.2.1).symm)
  have heq_lim : partialGradX f₀ plim + lamBar • partialGradX F plim = 0 := tendsto_nhds_unique
    (((continuousAt_partialGradX_of_contDiffAt (hball hplim_ball).1).tendsto.comp hsub_tendsto).add
      (hφ_lim.smul ((continuousAt_partialGradX_of_contDiffAt (hball hplim_ball).2.1).tendsto.comp
        hsub_tendsto)))
    (tendsto_const_nhds.congr fun n ↦
      ((isLagrangeMultiplierAt_iff_kkt.1 (hkkt (φ n))).2.2.2).symm)
  have hmult_lim : IsLagrangeMultiplierAt f₀ F plim lamBar :=
    isLagrangeMultiplierAt_iff_kkt.2 ⟨hF_lim_le, hlamBar_mem.1, hcomp_lim, heq_lim⟩
  rw [SetValuedMap.mem_graph_iff, mem_stationarySet_iff]
  change -partialGradX f₀ plim ∈
    VariationalAnalysis.innerLimitingNormalCone (constraintSet F plim.snd) plim.fst
  rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt (hball hplim_ball).2.1
    hF_lim_le (hball hplim_ball).2.2, mem_image]
  exact ⟨lamBar, hmult_lim.1, eq_neg_of_add_eq_zero_right hmult_lim.2⟩

end GraphClosedness

end Papers.arxiv_1811_05144
