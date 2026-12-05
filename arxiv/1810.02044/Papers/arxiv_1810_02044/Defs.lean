module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Hung Cuong, Yongdo Lim, Nguyen Dong
   Yen, "Convergence of a Solution Algorithm in Indefinite Quadratic Programming",
   arXiv:1810.02044, https://arxiv.org/abs/1810.02044. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Indefinite Quadratic Programming and DC Decomposition Algorithms: Core Definitions

Core definitions, APIs, and bridges for the formalization of Cuong, Lim, and Yen,
"Convergence of a Solution Algorithm in Indefinite Quadratic Programming" (`arXiv:1810.02044`),
built on `Mathlib`, `TauCeti`, and `PaperLib` optimization/matrix infrastructure:

1. **IQP problem geometry & calculus**: quadratic objective `iqpObj`, polyhedral constraint set
   `iqpConstraintSet`, gradient `iqpGrad`, Hilbert metric projection `iqpProj`, active index set
   `iqpActiveSet`, pseudo-faces `iqpPseudoFace`, feasible-direction tangent cone `iqpTangentCone`,
   and normal cone `iqpNormalCone`.
2. **Stationarity and solution concepts**: KKT multipliers `IsIQPKKTPoint`, variational-inequality
   stationarity `IsStationaryPoint` and KKT set `iqpKKTSet`, global solutions `IsGlobalSolution`,
   local solutions `IsLocalSolution`, and locally unique solutions `IsLocallyUniqueSolution`.
3. **DC decomposition, Algorithm A, and Algorithm B**: auxiliary subproblems `dcAuxObj`,
   `dcAuxStep`, `dcSeq`, Projection DC decomposition (`algAQ1`, `algAQ2`, `algAStep`, `algASeq`),
   and Proximal DC decomposition (`algBQ1`, `algBQ2`, `algBSubprobObj`, `algBM`, `algBqk`,
   `algBStep`, `algBSeq`).
4. **Stability and R-linear convergence**: iterate bridges to
   `Dynamics.IsDiscreteLyapunovStableIn`, `Dynamics.IsDiscreteLyapunovStable`,
   `Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`, and
   `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, plus the `limsup` characterization of
   `Optimization.ConvergesRLinearlyTo`.

## Main declarations

- `iqpObj`, `iqpConstraintSet`, `isConvexPolyhedron_iqpConstraintSet`, `iqpGrad`,
  `hasGradientAt_iqpObj`, `iqpProj`, `iqpActiveSet`, `iqpPseudoFace`, `iqpTangentCone`,
  `iqpNormalCone`, `mem_iqpNormalCone_iff_polar_tangentCone`,
  `iqpNormalCone_eq_polarCone_iqpTangentCone`, `mem_iqpNormalCone_iff_exists_nonneg_mulVec`,
  `mem_iqpNormalCone_iff_neg_mem_pointedCone_hull`.
- `IsIQPKKTPoint`, `IsStationaryPoint`, `iqpKKTSet`, `isStationaryPoint_iff_exists_isIQPKKTPoint`,
  `isStationaryPoint_iff_iqpProj_eq`, `IsGlobalSolution`, `iqpGlobalSolSet`,
  `iqpGlobalSolSet_subset_iqpKKTSet`, `IsLocalSolution`, `IsLocallyUniqueSolution`.
- `dcPhi`, `dcPsi`, `dcAuxObj`, `dcAuxStep`, `dcSeq`, `dcSeq_eq_iterate`, `algAStep`, `algASeq`,
  `algASeq_eq_iterate`, `algBSubprobObj`, `algBStep`, `algBSeq`, `algBSeq_eq_iterate`,
  `algBStep_eq_iqpProj_fixedPoint`.
- `isDiscreteLyapunovStableIn_algBStep_iff_ball`, `isDiscreteLyapunovStable_algBStep_iff_ball`,
  `isDiscreteLocallyAsymptoticallyStableIn_algBStep_iff_ball`,
  `isDiscreteLocallyAsymptoticallyStable_algBStep_iff_ball`,
  `limsup_rpow_norm_sub_lt_one_iff_convergesRLinearlyTo`.

## Source correspondence

- Problem (1), tangent/normal cones, pseudo-faces, KKT conditions, and DC
  decompositions/algorithms in Section 2.
- Algorithm B projected fixed-point equation and
  R-linear convergence definition in Section 3.
- Stability definitions and locally unique solutions in
  Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_1810_02044

/-! ### 1. IQP Problem Geometry and Calculus -/

section IQPProblem

variable {m n : ℕ}

/-- Quadratic objective $f(x) = \tfrac{1}{2} x^\top Q x + q^\top x$ of the indefinite quadratic
program on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def iqpObj (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.qpObj Q q x.ofLp

lemma iqpObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q x = Optimization.qpObj Q q x.ofLp := rfl

@[simp, grind =]
lemma iqpObj_apply (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q x = q ⬝ᵥ x.ofLp + (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := rfl

lemma iqpObj_eq_inner (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q x = (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪WithLp.toLp 2 q, x⟫_ℝ := by
  have h1 : ⟪x, Q.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : ⟪WithLp.toLp 2 q, x⟫_ℝ = q ⬝ᵥ x.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [iqpObj_apply, h1, h2]
  ring

/-- Second-order Taylor expansion of `iqpObj Q q` at `x + d` when `Q` is symmetric. -/
theorem iqpObj_add {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q (x + d) =
      iqpObj Q q x + ⟪Q.toEuclideanLin x + WithLp.toLp 2 q, d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪d, Q.toEuclideanLin d⟫_ℝ := by
  have hq := Optimization.qpObj_add hQ q x.ofLp d.ofLp
  have h1 : ⟪Q.toEuclideanLin x + WithLp.toLp 2 q, d⟫_ℝ = (q + Q *ᵥ x.ofLp) ⬝ᵥ d.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply, toLpLin_apply,
      dotProduct, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ⟪d, Q.toEuclideanLin d⟫_ℝ = d.ofLp ⬝ᵥ (Q *ᵥ d.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  change Optimization.qpObj Q q (x.ofLp + d.ofLp) = _
  rw [hq, h1, h2]; rfl

/-- Difference expansion of `iqpObj Q q y - iqpObj Q q x` when `Q` is symmetric. -/
theorem iqpObj_sub_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q y - iqpObj Q q x =
      ⟪Q.toEuclideanLin x + WithLp.toLp 2 q, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ := by
  have h := iqpObj_add hQ q x (y - x)
  rw [add_sub_cancel] at h
  linarith

/-- Continuity of the quadratic objective `iqpObj Q q` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_iqpObj (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    Continuous (iqpObj Q q) :=
  (Optimization.continuous_qpObj Q q).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- Feasible polyhedral constraint set $C = \{x \in \mathbb{R}^n \mid A x \ge b\}$. -/
def iqpConstraintSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Optimization.IsQPFeasible (-A) (-b) x.ofLp}

lemma iqpConstraintSet_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    iqpConstraintSet A b = {x | Optimization.IsQPFeasible (-A) (-b) x.ofLp} := rfl

@[simp, grind =]
lemma mem_iqpConstraintSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ iqpConstraintSet A b ↔ ∀ i, b i ≤ (A *ᵥ x.ofLp) i := by
  simp only [iqpConstraintSet_def, Set.mem_ofPred_eq, Optimization.isQPFeasible_iff,
    neg_mulVec, Pi.neg_apply, neg_le_neg_iff]

lemma mem_iqpConstraintSet_iff_isQPFeasible {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ iqpConstraintSet A b ↔ Optimization.IsQPFeasible (-A) (-b) x.ofLp := Iff.rfl

/-- The feasible set `iqpConstraintSet A b` is a convex polyhedron. -/
theorem isConvexPolyhedron_iqpConstraintSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (iqpConstraintSet A b) := by
  let e : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
      |>.toContinuousAffineMap
  have hpre : iqpConstraintSet A b = e ⁻¹' Optimization.qpFeasibleSet (-A) (-b) := by
    ext x; rfl
  rw [hpre]
  exact (Optimization.isConvexPolyhedron_qpFeasibleSet (-A) (-b)).preimage e

/-- The feasible set `iqpConstraintSet A b` is closed. -/
theorem isClosed_iqpConstraintSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (iqpConstraintSet A b) :=
  (isConvexPolyhedron_iqpConstraintSet A b).isClosed

/-- The feasible set `iqpConstraintSet A b` is convex. -/
theorem convex_iqpConstraintSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (iqpConstraintSet A b) :=
  (isConvexPolyhedron_iqpConstraintSet A b).convex

/-- Gradient $\nabla f(x) = Q x + q$ of `iqpObj Q q` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def iqpGrad (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Q.toEuclideanLin x + WithLp.toLp 2 q

lemma iqpGrad_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iqpGrad Q q x = Q.toEuclideanLin x + WithLp.toLp 2 q := rfl

@[simp, grind =]
lemma iqpGrad_apply (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    iqpGrad Q q x i = (Q *ᵥ x.ofLp) i + q i := rfl

lemma iqpGrad_ofLp (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (iqpGrad Q q x).ofLp = Q *ᵥ x.ofLp + q := rfl

/-- Continuity of the affine gradient map `iqpGrad Q q`. -/
theorem continuous_iqpGrad (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    Continuous (iqpGrad Q q) :=
  (toEuclideanCLM (𝕜 := ℝ) Q).continuous.add continuous_const

/-- Fréchet gradient of `iqpObj Q q` at `x` when `Q` is symmetric. -/
theorem hasGradientAt_iqpObj {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (iqpObj Q q) (iqpGrad Q q x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hQ_norm : ∀ d : EuclideanSpace ℝ (Fin n),
      |⟪d, Q.toEuclideanLin d⟫_ℝ| ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖d‖ ^ 2 := fun d ↦ by
    calc |⟪d, Q.toEuclideanLin d⟫_ℝ|
        ≤ ‖d‖ * ‖Q.toEuclideanLin d‖ := abs_real_inner_le_norm d _
      _ ≤ ‖d‖ * (‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖d‖) :=
          mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm d) (norm_nonneg d)
      _ = ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖d‖ ^ 2 := by ring
  have hbound : ∀ d : EuclideanSpace ℝ (Fin n),
      ‖iqpObj Q q (x + d) - iqpObj Q q x -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (iqpGrad Q q x)) d‖ ≤
        (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖d‖ ^ 2 := fun d ↦ by
    rw [iqpObj_add hQ q x d, InnerProductSpace.toDual_apply_apply, iqpGrad_def]
    have hsub : iqpObj Q q x + ⟪Q.toEuclideanLin x + WithLp.toLp 2 q, d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪d, Q.toEuclideanLin d⟫_ℝ - iqpObj Q q x -
        ⟪Q.toEuclideanLin x + WithLp.toLp 2 q, d⟫_ℝ =
        (1 / 2 : ℝ) * ⟪d, Q.toEuclideanLin d⟫_ℝ := by ring
    rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hQ_norm d) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine Asymptotics.IsBigO.trans_isLittleO
    (g := fun d : EuclideanSpace ℝ (Fin n) ↦ ‖d‖ ^ 2)
    (Asymptotics.isBigO_iff.2 ⟨(1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖,
      Filter.Eventually.of_forall fun d ↦ by simpa [Real.norm_eq_abs, sq] using hbound d⟩) ?_
  have h2 : (fun d : EuclideanSpace ℝ (Fin n) ↦ ‖d‖ ^ 2) =o[𝓝 0] fun d ↦ ‖d‖ :=
    (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).comp_tendsto tendsto_norm_zero
  exact Asymptotics.isLittleO_norm_right.mp h2

/-- Metric projection $P_C(x)$ onto `iqpConstraintSet A b`. -/
noncomputable def iqpProj (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (iqpConstraintSet A b) x

lemma iqpProj_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iqpProj A b x = Optimization.metricProj (iqpConstraintSet A b) x := rfl

/-- When `iqpConstraintSet A b` is nonempty, `iqpProj A b x` lies in `iqpConstraintSet A b`. -/
theorem iqpProj_mem {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (iqpConstraintSet A b).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    iqpProj A b x ∈ iqpConstraintSet A b :=
  Optimization.metricProj_mem hne (isClosed_iqpConstraintSet A b) (convex_iqpConstraintSet A b) x

/-- Variational-inequality characterization of the metric projection `iqpProj A b x` when the
feasible set is nonempty. -/
theorem eq_iqpProj_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (iqpConstraintSet A b).Nonempty) {x p : EuclideanSpace ℝ (Fin n)} :
    p = iqpProj A b x ↔
      p ∈ iqpConstraintSet A b ∧ ∀ y ∈ iqpConstraintSet A b, ⟪x - p, y - p⟫_ℝ ≤ 0 :=
  Optimization.eq_metricProj_iff hne (isClosed_iqpConstraintSet A b) (convex_iqpConstraintSet A b)

/-- Nonexpansiveness (`LipschitzWith 1`) of the metric projection `iqpProj A b`. -/
theorem lipschitzWith_one_iqpProj (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    LipschitzWith 1 (iqpProj A b) :=
  Optimization.lipschitzWith_one_metricProj (iqpConstraintSet A b)

/-- Norm nonexpansiveness `‖iqpProj A b x - iqpProj A b y‖ ≤ ‖x - y‖`. -/
theorem norm_iqpProj_sub_le (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖iqpProj A b x - iqpProj A b y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_iqpProj A b).dist_le_mul x y

/-- Active constraint index set $\alpha(x) = \{i \mid (Ax)_i = b_i\}$. -/
def iqpActiveSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {i | (A *ᵥ x.ofLp) i = b i}

lemma iqpActiveSet_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iqpActiveSet A b x = {i | (A *ᵥ x.ofLp) i = b i} := rfl

@[simp, grind =]
lemma mem_iqpActiveSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ iqpActiveSet A b x ↔ (A *ᵥ x.ofLp) i = b i := Iff.rfl

/-- Pseudo-face $F_\alpha$ of `iqpConstraintSet A b` with active equalities on `α` and strict
inequalities off `α`. -/
def iqpPseudoFace (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Set (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i ∈ α, (A *ᵥ x.ofLp) i = b i) ∧ (∀ i ∉ α, b i < (A *ᵥ x.ofLp) i)}

lemma iqpPseudoFace_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Set (Fin m)) :
    iqpPseudoFace A b α =
      {x | (∀ i ∈ α, (A *ᵥ x.ofLp) i = b i) ∧ (∀ i ∉ α, b i < (A *ᵥ x.ofLp) i)} := rfl

@[simp, grind =]
lemma mem_iqpPseudoFace_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {α : Set (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ iqpPseudoFace A b α ↔
      (∀ i ∈ α, (A *ᵥ x.ofLp) i = b i) ∧ (∀ i ∉ α, b i < (A *ᵥ x.ofLp) i) := Iff.rfl

/-- Every pseudo-face `iqpPseudoFace A b α` is contained in `iqpConstraintSet A b`. -/
theorem iqpPseudoFace_subset_iqpConstraintSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (α : Set (Fin m)) : iqpPseudoFace A b α ⊆ iqpConstraintSet A b := by
  intro x hx
  rw [mem_iqpConstraintSet_iff]
  intro i
  by_cases hi : i ∈ α
  · exact (hx.1 i hi).ge
  · exact (hx.2 i hi).le

/-- Any feasible point `x ∈ iqpConstraintSet A b` belongs to the pseudo-face indexed by its
active set `iqpActiveSet A b x`. -/
theorem mem_iqpPseudoFace_iqpActiveSet {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpConstraintSet A b) :
    x ∈ iqpPseudoFace A b (iqpActiveSet A b x) := by
  rw [mem_iqpConstraintSet_iff] at hx
  exact ⟨fun _ hi ↦ hi, fun i hi ↦ lt_of_le_of_ne (hx i) (Ne.symm hi)⟩

/-- Every pseudo-face `iqpPseudoFace A b α` is convex. -/
theorem convex_iqpPseudoFace (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Set (Fin m)) :
    Convex ℝ (iqpPseudoFace A b α) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hlin : (A *ᵥ (s • x + t • y).ofLp) i = s * (A *ᵥ x.ofLp) i + t * (A *ᵥ y.ofLp) i := by
      simp [mulVec_add, mulVec_smul]
    rw [hlin, hx.1 i hi, hy.1 i hi, ← add_mul, hst, one_mul]
  · have hlin : (A *ᵥ (s • x + t • y).ofLp) i = s * (A *ᵥ x.ofLp) i + t * (A *ᵥ y.ofLp) i := by
      simp [mulVec_add, mulVec_smul]
    rw [hlin]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      simpa [ht1] using hy.2 i hi
    · calc b i = (s + t) * b i := by rw [hst, one_mul]
        _ = s * b i + t * b i := add_mul s t (b i)
        _ < s * (A *ᵥ x.ofLp) i + t * (A *ᵥ y.ofLp) i :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx.2 i hi) hs_pos)
              (mul_le_mul_of_nonneg_left (hy.2 i hi).le ht)

/-- Tangent cone $T_C(x)$ to `iqpConstraintSet A b` at `x`. -/
def iqpTangentCone (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  VariationalAnalysis.feasibleDirCone (iqpConstraintSet A b) x

lemma iqpTangentCone_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iqpTangentCone A b x = VariationalAnalysis.feasibleDirCone (iqpConstraintSet A b) x := rfl

/-- Ray characterization of `iqpTangentCone A b x` at a feasible point `x`. -/
theorem mem_iqpTangentCone_iff_ray {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpConstraintSet A b)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ iqpTangentCone A b x ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ iqpConstraintSet A b, v = t • (y - x) := by
  rw [iqpTangentCone_def, VariationalAnalysis.mem_feasibleDirCone_iff]
  refine ⟨fun ⟨α, hα, hmem⟩ ↦ ⟨α⁻¹, (inv_pos.mpr hα).le, x + α • v, hmem, ?_⟩, ?_⟩
  · rw [add_sub_cancel_left, inv_smul_smul₀ hα.ne']
  · rintro ⟨t, ht, y, hy, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact ⟨1, one_pos, by simpa using hx⟩
    · refine ⟨t⁻¹, inv_pos.mpr hpos, ?_⟩
      simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using hy

/-- Active-constraint characterization of `iqpTangentCone A b x` at a feasible point `x`. -/
theorem mem_iqpTangentCone_iff_active {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpConstraintSet A b)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ iqpTangentCone A b x ↔ ∀ i ∈ iqpActiveSet A b x, 0 ≤ (A *ᵥ v.ofLp) i := by
  let g : Fin m → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun i ↦
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (b i) -
      (innerSL ℝ (WithLp.toLp 2 (A i))).toContinuousAffineMap
  have hg_apply : ∀ (i : Fin m) (y : EuclideanSpace ℝ (Fin n)), g i y = b i - (A *ᵥ y.ofLp) i :=
    fun i y ↦ by
      have hin : ⟪WithLp.toLp 2 (A i), y⟫_ℝ = (A *ᵥ y.ofLp) i := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      change b i - ⟪WithLp.toLp 2 (A i), y⟫_ℝ = b i - (A *ᵥ y.ofLp) i
      rw [hin]
  have hg_lin : ∀ (i : Fin m) (w : EuclideanSpace ℝ (Fin n)),
      (g i).contLinear w = -(A *ᵥ w.ofLp) i := fun i w ↦ by
    have hv := (g i).contLinear_apply_vsub w 0
    have h0 : (0 : EuclideanSpace ℝ (Fin n)).ofLp = 0 := rfl
    rw [vsub_eq_sub, sub_zero, vsub_eq_sub, hg_apply, hg_apply, h0, mulVec_zero, Pi.zero_apply,
      sub_zero] at hv
    linarith
  have hX : iqpConstraintSet A b = {y | ∀ i, g i y ≤ 0} := by
    ext y; simp [mem_iqpConstraintSet_iff, hg_apply]
  rw [iqpTangentCone_def, VariationalAnalysis.feasibleDirCone_eq_active_cone g hX hx]
  simp only [Set.mem_ofPred_eq, Subtype.forall, hg_lin, neg_nonpos, mem_iqpActiveSet_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hg_apply, sub_eq_zero, eq_comm]

/-- Normal cone $N_C(x)$ to `iqpConstraintSet A b` at `x`. -/
noncomputable def iqpNormalCone (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.normalCone (iqpConstraintSet A b) x

lemma iqpNormalCone_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iqpNormalCone A b x = Optimization.normalCone (iqpConstraintSet A b) x := rfl

@[simp, grind =]
lemma mem_iqpNormalCone_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ iqpNormalCone A b x ↔
      x ∈ iqpConstraintSet A b ∧ ∀ y ∈ iqpConstraintSet A b, ⟪v, y - x⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- Characterization of the normal cone $N_C(x)$ as the polar cone of the tangent cone
$T_C(x)$ at any feasible point $x \in C$. -/
theorem mem_iqpNormalCone_iff_polar_tangentCone {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpConstraintSet A b)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ iqpNormalCone A b x ↔ ∀ d ∈ iqpTangentCone A b x, ⟪v, d⟫_ℝ ≤ 0 := by
  rw [mem_iqpNormalCone_iff]
  refine ⟨fun ⟨_, h⟩ d hd ↦ ?_, fun h ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · obtain ⟨t, ht, y, hy, rfl⟩ := (mem_iqpTangentCone_iff_ray hx).mp hd
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos ht (h y hy)
  · exact h (y - x) ((mem_iqpTangentCone_iff_ray hx).mpr ⟨1, zero_le_one, y, hy, by simp⟩)

/-- Equality between the normal cone `iqpNormalCone A b x` and the polar cone
`Optimization.polarCone (iqpTangentCone A b x)` for any feasible point `x ∈ iqpConstraintSet A b`.
-/
theorem iqpNormalCone_eq_polarCone_iqpTangentCone {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpConstraintSet A b) :
    iqpNormalCone A b x = Optimization.polarCone (iqpTangentCone A b x) := by
  ext v
  rw [mem_iqpNormalCone_iff_polar_tangentCone hx, Optimization.mem_polarCone_iff]

end IQPProblem

/-! ### 2. Stationarity and Solution Concepts -/

section StationarityAndSolutions

variable {m n : ℕ}

/-- Primal-dual KKT condition for the IQP: `A x ≥ b`, `lam ≥ 0`, complementary slackness
`lam i * ((A x)_i - b_i) = 0`, and stationarity `Q x + q - Aᵀ lam = 0`. -/
def IsIQPKKTPoint (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) : Prop :=
  Optimization.IsQPKKT Q q (-A) (-b) x.ofLp lam

lemma isIQPKKTPoint_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) :
    IsIQPKKTPoint Q q A b x lam = Optimization.IsQPKKT Q q (-A) (-b) x.ofLp lam := rfl

lemma isIQPKKTPoint_iff {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} :
    IsIQPKKTPoint Q q A b x lam ↔
      x ∈ iqpConstraintSet A b ∧ (∀ i, 0 ≤ lam i) ∧
        (∀ i, lam i * ((A *ᵥ x.ofLp) i - b i) = 0) ∧
        q + Q *ᵥ x.ofLp - Aᵀ *ᵥ lam = 0 := by
  rw [isIQPKKTPoint_def, Optimization.isQPKKT_neg_iff, mem_iqpConstraintSet_iff]
  simp only [Pi.neg_apply, neg_add_eq_sub, sub_nonneg]

/-- Primal KKT / stationary point condition formulated as the affine variational inequality
`x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪Q x + q, y - x⟫`. -/
noncomputable def IsStationaryPoint (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  GameTheory.IsVariationalInequalitySol (iqpConstraintSet A b) (iqpGrad Q q) x

lemma isStationaryPoint_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint Q q A b x =
      GameTheory.IsVariationalInequalitySol (iqpConstraintSet A b) (iqpGrad Q q) x := rfl

@[simp, grind =]
lemma isStationaryPoint_iff {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint Q q A b x ↔
      x ∈ iqpConstraintSet A b ∧ ∀ y ∈ iqpConstraintSet A b, 0 ≤ ⟪iqpGrad Q q x, y - x⟫_ℝ :=
  Iff.rfl

/-- The KKT point set $C^*$ of the IQP. -/
def iqpKKTSet (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | IsStationaryPoint Q q A b x}

lemma iqpKKTSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : iqpKKTSet Q q A b = {x | IsStationaryPoint Q q A b x} := rfl

@[simp, grind =]
lemma mem_iqpKKTSet_iff {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ iqpKKTSet Q q A b ↔ IsStationaryPoint Q q A b x := Iff.rfl

private lemma inner_withLp_eq_dotProduct {k : ℕ} (u : Fin k → ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    ⟪WithLp.toLp 2 u, v⟫_ℝ = u ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Equivalence between variational-inequality stationarity `IsStationaryPoint Q q A b x` and
existence of a KKT multiplier `lam` satisfying `IsIQPKKTPoint Q q A b x lam`. -/
theorem isStationaryPoint_iff_exists_isIQPKKTPoint (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint Q q A b x ↔ ∃ lam : Fin m → ℝ, IsIQPKKTPoint Q q A b x lam := by
  let g : Fin n → ℝ := Q *ᵥ x.ofLp + q
  have hg_inner : ∀ y : EuclideanSpace ℝ (Fin n),
      ⟪iqpGrad Q q x, y - x⟫_ℝ = g ⬝ᵥ (y.ofLp - x.ofLp) := fun y ↦ by
    have hgrad : iqpGrad Q q x = WithLp.toLp 2 g := by
      ext i; simp [iqpGrad_apply, g, add_comm]
    rw [hgrad, inner_withLp_eq_dotProduct]
    rfl
  have hlin_opt : IsStationaryPoint Q q A b x ↔
      Optimization.IsQPPrimalOpt (0 : Matrix (Fin n) (Fin n) ℝ) g (-A) (-b) x.ofLp := by
    rw [isStationaryPoint_iff, Optimization.isQPPrimalOpt_iff,
      mem_iqpConstraintSet_iff_isQPFeasible]
    refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have h1 := h (WithLp.toLp 2 y) hy
      rw [hg_inner] at h1
      change g ⬝ᵥ x.ofLp + (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ ((0 : Matrix _ _ ℝ) *ᵥ x.ofLp)) ≤
        g ⬝ᵥ y + (1 / 2 : ℝ) * (y ⬝ᵥ ((0 : Matrix _ _ ℝ) *ᵥ y))
      simp only [zero_mulVec, dotProduct_zero, mul_zero, add_zero]
      rw [dotProduct_sub] at h1
      linarith
    · have h1 := h y.ofLp hy
      simp only [Optimization.qpObj_zero_hessian] at h1
      rw [hg_inner, dotProduct_sub]
      linarith
  rw [hlin_opt, Optimization.isQPPrimalOpt_iff_exists_isQPKKT Matrix.PosSemidef.zero]
  refine exists_congr fun lam ↦ ?_
  rw [isIQPKKTPoint_def, Optimization.isQPKKT_iff, Optimization.isQPKKT_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hstat : g + (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp + (-A)ᵀ *ᵥ lam =
      q + Q *ᵥ x.ofLp + (-A)ᵀ *ᵥ lam := by
    simp only [g, zero_mulVec, add_zero]; ext i; simp [add_comm]
  rw [hstat]

/-- Tangent-cone characterization of `IsStationaryPoint Q q A b x`. -/
theorem isStationaryPoint_iff_tangentCone {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint Q q A b x ↔
      x ∈ iqpConstraintSet A b ∧ ∀ v ∈ iqpTangentCone A b x, 0 ≤ ⟪iqpGrad Q q x, v⟫_ℝ := by
  rw [isStationaryPoint_iff]
  refine and_congr_right fun hx ↦ ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨t, ht, y, hy, rfl⟩ := (mem_iqpTangentCone_iff_ray hx).mp hv
    rw [real_inner_smul_right]
    exact mul_nonneg ht (h y hy)
  · exact h (y - x) ((mem_iqpTangentCone_iff_ray hx).mpr ⟨1, zero_le_one, y, hy, by simp⟩)

/-- Normal-cone inclusion characterization `-iqpGrad Q q x ∈ iqpNormalCone A b x` of
stationarity. -/
theorem isStationaryPoint_iff_neg_grad_mem_normalCone {Q : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint Q q A b x ↔ -(iqpGrad Q q x) ∈ iqpNormalCone A b x := by
  rw [isStationaryPoint_iff, mem_iqpNormalCone_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [inner_neg_left, neg_nonpos]

/-- Active-multiplier characterization of the normal cone $N_C(x)$ at $x \in C$:
$v \in N_C(x)$ if and only if $v = -A^\top \lambda$ for some $\lambda \ge 0$ supported on the
active index set $\alpha(x)$. -/
theorem mem_iqpNormalCone_iff_exists_nonneg_mulVec {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpConstraintSet A b)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ iqpNormalCone A b x ↔
      ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i ∉ iqpActiveSet A b x, lam i = 0) ∧
        v.ofLp = -(Aᵀ *ᵥ lam) := by
  have hgrad : iqpGrad (0 : Matrix (Fin n) (Fin n) ℝ) (-v).ofLp x = -v := by
    ext i; simp [iqpGrad_apply]
  have hstat_iff : v ∈ iqpNormalCone A b x ↔
      IsStationaryPoint (0 : Matrix (Fin n) (Fin n) ℝ) (-v).ofLp A b x := by
    rw [isStationaryPoint_iff_neg_grad_mem_normalCone, hgrad, neg_neg]
  rw [hstat_iff, isStationaryPoint_iff_exists_isIQPKKTPoint]
  refine exists_congr fun lam ↦ ?_
  rw [isIQPKKTPoint_iff]
  constructor
  · rintro ⟨_, hnn, hcomp, hstat⟩
    refine ⟨hnn, fun i hi ↦ ?_, ?_⟩
    · have hne : (A *ᵥ x.ofLp) i - b i ≠ 0 := sub_ne_zero.mpr hi
      exact (mul_eq_zero.mp (hcomp i)).resolve_right hne
    · ext j
      have hj := congrFun hstat j
      simp only [Pi.zero_apply, Pi.sub_apply, zero_mulVec, add_zero, WithLp.ofLp_neg,
        Pi.neg_apply] at hj
      change v.ofLp j = -((Aᵀ *ᵥ lam) j)
      linarith
  · rintro ⟨hnn, hsupp, hv⟩
    refine ⟨hx, hnn, fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ iqpActiveSet A b x
      · simp [mem_iqpActiveSet_iff.mp hi]
      · simp [hsupp i hi]
    · ext j
      have hj := congrFun hv j
      simp only [Pi.neg_apply] at hj
      simp only [Pi.zero_apply, Pi.sub_apply, zero_mulVec, add_zero, WithLp.ofLp_neg,
        Pi.neg_apply]
      linarith

/-- Conic hull characterization of the normal cone $N_C(x) = -\mathrm{pos}\{A_i : i \in \alpha(x)\}$
at any feasible point $x \in C$. -/
theorem mem_iqpNormalCone_iff_neg_mem_pointedCone_hull {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ iqpConstraintSet A b)
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ iqpNormalCone A b x ↔
      -v ∈ (PointedCone.hull ℝ ((fun i ↦ WithLp.toLp 2 (A i)) '' iqpActiveSet A b x) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin n)) := (fun i ↦ WithLp.toLp 2 (A i)) '' iqpActiveSet A b x
  constructor
  · intro hv
    obtain ⟨lam, hnn, hsupp, hvec⟩ := (mem_iqpNormalCone_iff_exists_nonneg_mulVec hx).mp hv
    let αFin : Finset (Fin m) := Finset.univ.filter fun i ↦ i ∈ iqpActiveSet A b x
    have hv_sum : -v = ∑ i ∈ αFin, lam i • WithLp.toLp 2 (A i) := by
      ext j
      have hj := congrFun hvec j
      have hsub_sum : (∑ i : Fin m, lam i * A i j) = ∑ i ∈ αFin, lam i * A i j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hnot : i ∉ iqpActiveSet A b x := fun hmem ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
        rw [hsupp i hnot, zero_mul]
      have hlhs : (-v) j = -v.ofLp j := rfl
      have hrhs : (∑ i ∈ αFin, lam i • WithLp.toLp 2 (A i)) j =
          ∑ i ∈ αFin, lam i * A i j := by
        change (∑ i ∈ αFin, lam i • WithLp.toLp 2 (A i)).ofLp j = _
        rw [WithLp.ofLp_sum]
        simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [hlhs, hrhs, hj]
      simp only [Pi.neg_apply, neg_neg, mulVec, dotProduct, transpose_apply]
      rw [← hsub_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hv_sum]
    refine (PointedCone.hull ℝ S).sum_mem fun i hi ↦ ?_
    exact PointedCone.smul_mem _ (hnn i)
      (PointedCone.subset_hull ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
  · intro hv_hull
    rw [mem_iqpNormalCone_iff]
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hnonneg : ∀ w ∈ PointedCone.hull ℝ S, ∀ z ∈ iqpConstraintSet A b,
        0 ≤ ⟪w, z - x⟫_ℝ := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, hi, rfl⟩ := hu
        intro z hz
        have hin : ⟪WithLp.toLp 2 (A i), z - x⟫_ℝ = (A *ᵥ z.ofLp) i - (A *ᵥ x.ofLp) i := by
          rw [inner_withLp_eq_dotProduct]
          simp only [mulVec, dotProduct, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hin, mem_iqpActiveSet_iff.mp hi]
        exact sub_nonneg.mpr (mem_iqpConstraintSet_iff.mp hz i)
      | zero => intro _ _; simp
      | add _ _ _ _ ih1 ih2 =>
        intro z hz; rw [inner_add_left]; exact add_nonneg (ih1 z hz) (ih2 z hz)
      | smul r _ _ ih =>
        intro z hz
        change 0 ≤ ⟪(r : ℝ) • _, z - x⟫_ℝ
        rw [real_inner_smul_left]
        exact mul_nonneg r.2 (ih z hz)
    have hge := hnonneg (-v) hv_hull y hy
    rw [inner_neg_left, neg_nonneg] at hge
    exact hge

/-- Projected-gradient fixed-point characterization of `IsStationaryPoint Q q A b x` when
`iqpConstraintSet A b` is nonempty and `0 < ρ`. -/
theorem isStationaryPoint_iff_iqpProj_eq {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} (hne : (iqpConstraintSet A b).Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint Q q A b x ↔ iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x) = x := by
  rw [isStationaryPoint_def, iqpProj_def,
    Optimization.metricProj_eq_hilbertProjection hne (isClosed_iqpConstraintSet A b)
      (convex_iqpConstraintSet A b)]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne
    (isClosed_iqpConstraintSet A b).isComplete (convex_iqpConstraintSet A b) (inv_pos.mpr hρ)

/-- Global solution predicate for the IQP. -/
def IsGlobalSolution (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ iqpConstraintSet A b ∧ IsMinOn (iqpObj Q q) (iqpConstraintSet A b) x

lemma isGlobalSolution_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsGlobalSolution Q q A b x =
      (x ∈ iqpConstraintSet A b ∧ IsMinOn (iqpObj Q q) (iqpConstraintSet A b) x) := rfl

/-- Equivalence between `IsGlobalSolution Q q A b x` and `Optimization.IsQPPrimalOpt`. -/
theorem isGlobalSolution_iff_isQPPrimalOpt {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsGlobalSolution Q q A b x ↔ Optimization.IsQPPrimalOpt Q q (-A) (-b) x.ofLp := by
  rw [isGlobalSolution_def, Optimization.isQPPrimalOpt_iff, mem_iqpConstraintSet_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ h (by exact hy), fun h y hy ↦ h y.ofLp hy⟩

/-- Global solution set $\mathcal{S}$ of the IQP. -/
def iqpGlobalSolSet (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | IsGlobalSolution Q q A b x}

lemma iqpGlobalSolSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    iqpGlobalSolSet Q q A b = {x | IsGlobalSolution Q q A b x} := rfl

@[simp, grind =]
lemma mem_iqpGlobalSolSet_iff {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ iqpGlobalSolSet Q q A b ↔ IsGlobalSolution Q q A b x := Iff.rfl

/-- Local solution predicate for the IQP. -/
def IsLocalSolution (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ iqpConstraintSet A b ∧ IsLocalMinOn (iqpObj Q q) (iqpConstraintSet A b) x

lemma isLocalSolution_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsLocalSolution Q q A b x =
      (x ∈ iqpConstraintSet A b ∧ IsLocalMinOn (iqpObj Q q) (iqpConstraintSet A b) x) := rfl

/-- Locally unique solution predicate (strict local minimizer on `iqpConstraintSet A b`). -/
def IsLocallyUniqueSolution (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Optimization.IsStrictLocalMinOn (iqpObj Q q) (iqpConstraintSet A b) x

lemma isLocallyUniqueSolution_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsLocallyUniqueSolution Q q A b x =
      Optimization.IsStrictLocalMinOn (iqpObj Q q) (iqpConstraintSet A b) x := rfl

lemma isLocallyUniqueSolution_iff_ball {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsLocallyUniqueSolution Q q A b x ↔
      x ∈ iqpConstraintSet A b ∧ ∃ ε > 0,
        ∀ y ∈ iqpConstraintSet A b ∩ Metric.ball x ε, y ≠ x →
          iqpObj Q q x < iqpObj Q q y := by
  rw [isLocallyUniqueSolution_def, Optimization.isStrictLocalMinOn_iff,
    Metric.eventually_nhds_iff]
  simp only [Set.mem_inter_iff, Metric.mem_ball, and_imp]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun y hy hdist hne ↦ h hdist hy hne⟩,
      fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun y hdist hy hne ↦ h y hy hdist hne⟩⟩

/-- Every locally unique solution is a local solution. -/
theorem IsLocallyUniqueSolution.isLocalSolution {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsLocallyUniqueSolution Q q A b x) : IsLocalSolution Q q A b x :=
  ⟨hx.mem, hx.isLocalMinOn⟩

/-- Every global solution is a local solution. -/
theorem IsGlobalSolution.isLocalSolution {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsGlobalSolution Q q A b x) : IsLocalSolution Q q A b x :=
  ⟨hx.1, hx.2.isLocalMinOn⟩

/-- Every local solution is a stationary point when `Q` is symmetric. -/
theorem IsLocalSolution.isStationaryPoint {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsLocalSolution Q q A b x) :
    IsStationaryPoint Q q A b x := by
  rw [isStationaryPoint_iff_tangentCone]
  refine ⟨hx.1, fun v hv ↦ ?_⟩
  exact VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
    hx.1 (convex_iqpConstraintSet A b) hx.2 (hasGradientAt_iqpObj hQ q x) v hv

/-- Every global solution is a stationary point when `Q` is symmetric. -/
theorem IsGlobalSolution.isStationaryPoint {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsGlobalSolution Q q A b x) :
    IsStationaryPoint Q q A b x :=
  hx.isLocalSolution.isStationaryPoint hQ

/-- Every global solution of the IQP belongs to the KKT point set $\mathcal{S} \subseteq C^*$. -/
theorem iqpGlobalSolSet_subset_iqpKKTSet {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    iqpGlobalSolSet Q q A b ⊆ iqpKKTSet Q q A b :=
  fun _ hx ↦ hx.isStationaryPoint hQ

end StationarityAndSolutions

/-! ### 3. DC Decomposition, Algorithm A, and Algorithm B -/

section Algorithms

variable {m n : ℕ}

/-- Every real symmetric matrix is Hermitian. -/
lemma isHermitian_of_isSymm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) : Q.IsHermitian := by
  ext i j; simp [Matrix.conjTranspose, hQ.apply i j]

/-- First DC component $\varphi(x) = \tfrac{1}{2} x^\top Q_1 x + q^\top x$. -/
noncomputable def dcPhi (Q₁ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iqpObj Q₁ q x

lemma dcPhi_def (Q₁ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dcPhi Q₁ q x = iqpObj Q₁ q x := rfl

/-- Second DC component $\psi(x) = \tfrac{1}{2} x^\top Q_2 x$. -/
noncomputable def dcPsi (Q₂ : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iqpObj Q₂ 0 x

lemma dcPsi_def (Q₂ : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dcPsi Q₂ x = iqpObj Q₂ 0 x := rfl

/-- DC decomposition `iqpObj Q q x = dcPhi Q₁ q x - dcPsi Q₂ x` whenever `Q = Q₁ - Q₂`. -/
theorem iqpObj_eq_dcPhi_sub_dcPsi {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : Q = Q₁ - Q₂)
    (q : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    iqpObj Q q x = dcPhi Q₁ q x - dcPsi Q₂ x := by
  subst hQ
  simp only [dcPhi_def, dcPsi_def, iqpObj_apply, zero_dotProduct, zero_add, sub_mulVec,
    dotProduct_sub]
  ring

/-- Auxiliary DC subproblem objective at iterate `xk`:
$\tfrac{1}{2} x^\top Q_1 x + q^\top x - x^\top Q_2 x^k$. -/
noncomputable def dcAuxObj (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (xk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iqpObj Q₁ (q - Q₂ *ᵥ xk.ofLp) x

lemma dcAuxObj_def (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (xk x : EuclideanSpace ℝ (Fin n)) :
    dcAuxObj Q₁ Q₂ q xk x = iqpObj Q₁ (q - Q₂ *ᵥ xk.ofLp) x := rfl

/-- Linearization identity relating `dcAuxObj Q₁ Q₂ q xk x` to `dcPhi` minus the affine
majorant of `dcPsi` at `xk`. -/
theorem dcAuxObj_eq_sub_linear (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    dcAuxObj Q₁ Q₂ q xk x + dcPsi Q₂ xk =
      dcPhi Q₁ q x - (dcPsi Q₂ xk + ⟪WithLp.toLp 2 (Q₂ *ᵥ xk.ofLp), x - xk⟫_ℝ) := by
  have hsym : x.ofLp ⬝ᵥ (Q₂ *ᵥ xk.ofLp) = xk.ofLp ⬝ᵥ (Q₂ *ᵥ xk.ofLp) +
      (Q₂ *ᵥ xk.ofLp) ⬝ᵥ (x.ofLp - xk.ofLp) := by
    rw [dotProduct_sub, dotProduct_comm x.ofLp, dotProduct_comm xk.ofLp]; ring
  have hin : ⟪WithLp.toLp 2 (Q₂ *ᵥ xk.ofLp), x - xk⟫_ℝ =
      (Q₂ *ᵥ xk.ofLp) ⬝ᵥ (x.ofLp - xk.ofLp) := inner_withLp_eq_dotProduct _ _
  have hx0 : xk.ofLp ⬝ᵥ (Q₂ *ᵥ xk.ofLp) = 2 * dcPsi Q₂ xk := by
    simp only [dcPsi_def, iqpObj_apply, zero_dotProduct, zero_add]; ring
  simp only [dcAuxObj_def, dcPhi_def, dcPsi_def, iqpObj_apply, zero_dotProduct, zero_add,
    sub_dotProduct, dotProduct_comm (Q₂ *ᵥ xk.ofLp)]
  rw [hin]
  have hx0' : xk.ofLp ⬝ᵥ (Q₂ *ᵥ xk.ofLp) = 2 * (1 / 2 * (xk.ofLp ⬝ᵥ (Q₂ *ᵥ xk.ofLp))) := by ring
  linarith [hsym]

/-- Existence and uniqueness of the minimizer of `dcAuxObj Q₁ Q₂ q xk` on a nonempty feasible
set `iqpConstraintSet A b` when `Q₁` is positive definite. -/
theorem existsUnique_dcAuxOpt_of_posDef {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.PosDef)
    (Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hne : (iqpConstraintSet A b).Nonempty)
    (xk : EuclideanSpace ℝ (Fin n)) :
    ∃! x : EuclideanSpace ℝ (Fin n),
      x ∈ iqpConstraintSet A b ∧ IsMinOn (dcAuxObj Q₁ Q₂ q xk) (iqpConstraintSet A b) x := by
  obtain ⟨p₀, hp₀⟩ := hne
  have hfeas : ∃ p : Fin n → ℝ, Optimization.IsQPFeasible (-A) (-b) p := ⟨p₀.ofLp, hp₀⟩
  obtain ⟨pStar, hpStar, huniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef hQ₁
    (q - Q₂ *ᵥ xk.ofLp) (-A) (-b) hfeas
  refine ⟨WithLp.toLp 2 pStar, ?_, fun y hy ↦ ?_⟩
  · exact (isGlobalSolution_iff_isQPPrimalOpt (Q := Q₁)).mpr hpStar
  · exact WithLp.ofLp_injective 2 (huniq y.ofLp ((isGlobalSolution_iff_isQPPrimalOpt).mp hy))

/-- Canonical DC auxiliary subproblem minimizer step (totalized to `0` if unattained). -/
noncomputable def dcAuxStep (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite (EuclideanSpace ℝ (Fin n))
    (∃ x, x ∈ iqpConstraintSet A b ∧ IsMinOn (dcAuxObj Q₁ Q₂ q xk) (iqpConstraintSet A b) x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma dcAuxStep_def (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    dcAuxStep Q₁ Q₂ q A b xk =
      @dite (EuclideanSpace ℝ (Fin n))
        (∃ x, x ∈ iqpConstraintSet A b ∧ IsMinOn (dcAuxObj Q₁ Q₂ q xk) (iqpConstraintSet A b) x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Feasibility and minimality of `dcAuxStep Q₁ Q₂ q A b xk` when `Q₁` is positive definite
and `iqpConstraintSet A b` is nonempty. -/
theorem isMinOn_dcAuxStep {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.PosDef)
    (Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hne : (iqpConstraintSet A b).Nonempty)
    (xk : EuclideanSpace ℝ (Fin n)) :
    dcAuxStep Q₁ Q₂ q A b xk ∈ iqpConstraintSet A b ∧
      IsMinOn (dcAuxObj Q₁ Q₂ q xk) (iqpConstraintSet A b) (dcAuxStep Q₁ Q₂ q A b xk) := by
  obtain ⟨x, hx, _⟩ := existsUnique_dcAuxOpt_of_posDef hQ₁ Q₂ q A b hne xk
  have hex : ∃ x, x ∈ iqpConstraintSet A b ∧
      IsMinOn (dcAuxObj Q₁ Q₂ q xk) (iqpConstraintSet A b) x := ⟨x, hx⟩
  rw [dcAuxStep_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Feasibility of `dcAuxStep Q₁ Q₂ q A b xk` when `Q₁` is positive definite and
`iqpConstraintSet A b` is nonempty. -/
theorem dcAuxStep_mem {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.PosDef)
    (Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hne : (iqpConstraintSet A b).Nonempty)
    (xk : EuclideanSpace ℝ (Fin n)) :
    dcAuxStep Q₁ Q₂ q A b xk ∈ iqpConstraintSet A b :=
  (isMinOn_dcAuxStep hQ₁ Q₂ q A b hne xk).1

/-- Uniqueness characterization: any feasible minimizer of `dcAuxObj Q₁ Q₂ q xk` equals
`dcAuxStep Q₁ Q₂ q A b xk` when `Q₁` is positive definite. -/
theorem eq_dcAuxStep_of_isMinOn {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.PosDef)
    {Q₂ : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {xk x : EuclideanSpace ℝ (Fin n)} (hx_mem : x ∈ iqpConstraintSet A b)
    (hx_min : IsMinOn (dcAuxObj Q₁ Q₂ q xk) (iqpConstraintSet A b) x) :
    x = dcAuxStep Q₁ Q₂ q A b xk := by
  obtain ⟨_, _, huniq⟩ := existsUnique_dcAuxOpt_of_posDef hQ₁ Q₂ q A b ⟨x, hx_mem⟩ xk
  have hstep := isMinOn_dcAuxStep hQ₁ Q₂ q A b ⟨x, hx_mem⟩ xk
  exact (huniq x ⟨hx_mem, hx_min⟩).trans (huniq _ hstep).symm

/-- Generic DCA sequence generated from `x₀` by iterating `dcAuxStep`. -/
noncomputable def dcSeq (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Nat.rec x₀ fun _ xk ↦ dcAuxStep Q₁ Q₂ q A b xk

@[simp, grind =]
lemma dcSeq_zero (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    dcSeq Q₁ Q₂ q A b x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma dcSeq_succ (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dcSeq Q₁ Q₂ q A b x₀ (k + 1) = dcAuxStep Q₁ Q₂ q A b (dcSeq Q₁ Q₂ q A b x₀ k) := rfl

/-- Relation between `dcSeq` and function iteration of `dcAuxStep`. -/
theorem dcSeq_eq_iterate (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    dcSeq Q₁ Q₂ q A b x₀ k = (dcAuxStep Q₁ Q₂ q A b)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dcSeq_succ, ih, Function.iterate_succ_apply']

/-- Feasibility of `dcSeq Q₁ Q₂ q A b x₀ k` for every `k > 0` when `Q₁` is positive definite
and `iqpConstraintSet A b` is nonempty. -/
theorem dcSeq_mem_of_pos {Q₁ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.PosDef)
    (Q₂ : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hne : (iqpConstraintSet A b).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 0 < k) :
    dcSeq Q₁ Q₂ q A b x₀ k ∈ iqpConstraintSet A b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact dcAuxStep_mem hQ₁ Q₂ q A b hne _

/-- Algorithm A first DC matrix $Q_1 = \rho I$. -/
noncomputable def algAQ1 (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ρ • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma algAQ1_def (n : ℕ) (ρ : ℝ) :
    algAQ1 n ρ = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Algorithm A second DC matrix $Q_2 = \rho I - Q$. -/
noncomputable def algAQ2 (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q

lemma algAQ2_def (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    algAQ2 Q ρ = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q := rfl

lemma algAQ1_sub_algAQ2 (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    algAQ1 n ρ - algAQ2 Q ρ = Q := by
  simp [algAQ1, algAQ2]

/-- Positive definiteness of `algAQ1 n ρ` when `0 < ρ`. -/
theorem posDef_algAQ1 {ρ : ℝ} (hρ : 0 < ρ) : (algAQ1 n ρ).PosDef := by
  rw [algAQ1]
  simpa using (Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hρ

/-- Positive semidefiniteness of `algAQ2 Q ρ` when `n ≠ 0`, `Q` is symmetric, and `ρ` bounds
the maximum eigenvalue of `Q` from above. -/
theorem posSemidef_algAQ2 [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {ρ : ℝ}
    (hρ : (isHermitian_of_isSymm hQ).maxEigenvalue ≤ ρ) : (algAQ2 Q ρ).PosSemidef := by
  have hmat : algAQ2 Q ρ = -Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [algAQ2, sub_eq_add_neg, add_comm]
  rw [hmat]
  refine ((isHermitian_of_isSymm hQ).neg.add_smul_one ρ).posSemidef_iff_minEigenvalue_nonneg.mpr ?_
  rw [(isHermitian_of_isSymm hQ).neg.minEigenvalue_add_smul_one,
    (isHermitian_of_isSymm hQ).minEigenvalue_neg]
  linarith

/-- One step of Algorithm A (Projection DC decomposition algorithm):
$x^{k+1} = P_C(x^k - \rho^{-1} (Q x^k + q))$. -/
noncomputable def algAStep (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x)

lemma algAStep_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    algAStep Q q A b ρ x = iqpProj A b (x - ρ⁻¹ • iqpGrad Q q x) := rfl

/-- Sequence generated by Algorithm A from initial point `x₀`. -/
noncomputable def algASeq (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Nat.rec x₀ fun _ xk ↦ algAStep Q q A b ρ xk

@[simp, grind =]
lemma algASeq_zero (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    algASeq Q q A b ρ x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma algASeq_succ (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algASeq Q q A b ρ x₀ (k + 1) = algAStep Q q A b ρ (algASeq Q q A b ρ x₀ k) := rfl

/-- Relation between `algASeq` and function iteration of `algAStep`. -/
theorem algASeq_eq_iterate (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algASeq Q q A b ρ x₀ k = (algAStep Q q A b ρ)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [algASeq_succ, ih, Function.iterate_succ_apply']

/-- Identification of `algAStep` with `dcAuxStep (algAQ1 n ρ) (algAQ2 Q ρ)` when `0 < ρ` and
`iqpConstraintSet A b` is nonempty. -/
theorem algAStep_eq_dcAuxStep (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hne : (iqpConstraintSet A b).Nonempty) (xk : EuclideanSpace ℝ (Fin n)) :
    algAStep Q q A b ρ xk = dcAuxStep (algAQ1 n ρ) (algAQ2 Q ρ) q A b xk := by
  set p := algAStep Q q A b ρ xk
  have hp_proj : p ∈ iqpConstraintSet A b ∧
      ∀ y ∈ iqpConstraintSet A b, ⟪(xk - ρ⁻¹ • iqpGrad Q q xk) - p, y - p⟫_ℝ ≤ 0 :=
    (eq_iqpProj_iff hne).mp rfl
  have hsym : (algAQ1 n ρ).IsSymm := by
    ext i j; simp [algAQ1, Matrix.one_apply, eq_comm]
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin n),
      ⟪(algAQ1 n ρ).toEuclideanLin p + WithLp.toLp 2 (q - algAQ2 Q ρ *ᵥ xk.ofLp), y - p⟫_ℝ =
        ρ * ⟪p - (xk - ρ⁻¹ • iqpGrad Q q xk), y - p⟫_ℝ := fun y ↦ by
    have hvec : (algAQ1 n ρ).toEuclideanLin p + WithLp.toLp 2 (q - algAQ2 Q ρ *ᵥ xk.ofLp) =
        ρ • (p - (xk - ρ⁻¹ • iqpGrad Q q xk)) := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toLpLin_apply,
        smul_eq_mul, algAQ1, algAQ2, sub_mulVec, smul_mulVec, one_mulVec,
        Pi.sub_apply, Pi.smul_apply, iqpGrad_apply]
      field_simp [hρ.ne']
      ring
    rw [hvec, real_inner_smul_left]
  refine eq_dcAuxStep_of_isMinOn (posDef_algAQ1 hρ) hp_proj.1 fun y hy ↦ ?_
  change dcAuxObj (algAQ1 n ρ) (algAQ2 Q ρ) q xk p ≤ dcAuxObj (algAQ1 n ρ) (algAQ2 Q ρ) q xk y
  rw [← sub_nonneg]; simp only [dcAuxObj_def]
  rw [iqpObj_sub_eq hsym, hgrad y]
  have h1 : 0 ≤ ρ * ⟪p - (xk - ρ⁻¹ • iqpGrad Q q xk), y - p⟫_ℝ := by
    have hneg : ⟪p - (xk - ρ⁻¹ • iqpGrad Q q xk), y - p⟫_ℝ =
        -⟪(xk - ρ⁻¹ • iqpGrad Q q xk) - p, y - p⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    rw [hneg]
    exact mul_nonneg hρ.le (neg_nonneg.mpr (hp_proj.2 y hy))
  have h2 : 0 ≤ (1 / 2 : ℝ) * ⟪y - p, (algAQ1 n ρ).toEuclideanLin (y - p)⟫_ℝ := by
    have hq : ⟪y - p, (algAQ1 n ρ).toEuclideanLin (y - p)⟫_ℝ = ρ * ‖y - p‖ ^ 2 := by
      have hl : (algAQ1 n ρ).toEuclideanLin (y - p) = ρ • (y - p) := by
        ext i; simp [algAQ1]
      rw [hl, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hq]
    positivity
  linarith

/-- Algorithm B first DC matrix $Q_1 = Q + \rho I$. -/
noncomputable def algBQ1 (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma algBQ1_def (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    algBQ1 Q ρ = Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Algorithm B second DC matrix $Q_2 = \rho I$. -/
noncomputable def algBQ2 (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ρ • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma algBQ2_def (n : ℕ) (ρ : ℝ) :
    algBQ2 n ρ = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

lemma algBQ1_sub_algBQ2 (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    algBQ1 Q ρ - algBQ2 n ρ = Q := by
  simp [algBQ1, algBQ2]

/-- Positive definiteness of `algBQ1 Q ρ` when `n ≠ 0`, `Q` is symmetric, and
`-λ_min(Q) < ρ`. -/
theorem posDef_algBQ1 [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {ρ : ℝ}
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ) : (algBQ1 Q ρ).PosDef := by
  rw [algBQ1]
  refine ((isHermitian_of_isSymm hQ).add_smul_one ρ).posDef_iff_minEigenvalue_pos.mpr ?_
  rw [(isHermitian_of_isSymm hQ).minEigenvalue_add_smul_one]
  linarith

/-- Algorithm B subproblem objective
$\psi_k(x) = \tfrac{1}{2} x^\top Q x + q^\top x + \tfrac{\rho}{2} \|x - x^k\|^2$. -/
noncomputable def algBSubprobObj (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (ρ : ℝ)
    (xk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iqpObj Q q x + (ρ / 2 : ℝ) * ‖x - xk‖ ^ 2

lemma algBSubprobObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (ρ : ℝ)
    (xk x : EuclideanSpace ℝ (Fin n)) :
    algBSubprobObj Q q ρ xk x = iqpObj Q q x + (ρ / 2 : ℝ) * ‖x - xk‖ ^ 2 := rfl

/-- Constant-shift identity equating `algBSubprobObj Q q ρ xk x` with
`dcAuxObj (algBQ1 Q ρ) (algBQ2 n ρ) q xk x + (ρ / 2) * ‖xk‖ ^ 2`. -/
theorem algBSubprobObj_eq_dcAuxObj_add (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (ρ : ℝ)
    (xk x : EuclideanSpace ℝ (Fin n)) :
    algBSubprobObj Q q ρ xk x =
      dcAuxObj (algBQ1 Q ρ) (algBQ2 n ρ) q xk x + (ρ / 2 : ℝ) * ‖xk‖ ^ 2 := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hdx : (x - xk).ofLp = x.ofLp - xk.ofLp := rfl
  simp only [algBSubprobObj_def, dcAuxObj_def, iqpObj_apply, algBQ1, algBQ2, hn, hdx,
    add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm xk.ofLp x.ofLp]
  ring

/-- Matrix $M = Q + \rho I$ in the affine variational inequality reformulation of Algorithm B. -/
noncomputable def algBM (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Affine vector $q^k = q - \rho x^k$ in the affine variational inequality reformulation of
Algorithm B. -/
noncomputable def algBqk (q : Fin n → ℝ) (ρ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 q - ρ • xk

lemma algBM_def (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    algBM Q ρ = Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

lemma algBqk_def (q : Fin n → ℝ) (ρ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    algBqk q ρ xk = WithLp.toLp 2 q - ρ • xk := rfl

/-- One step of Algorithm B (Proximal DC decomposition algorithm). -/
noncomputable def algBStep (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  dcAuxStep (algBQ1 Q ρ) (algBQ2 n ρ) q A b xk

lemma algBStep_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    algBStep Q q A b ρ xk = dcAuxStep (algBQ1 Q ρ) (algBQ2 n ρ) q A b xk := rfl

/-- Sequence generated by Algorithm B from initial point `x₀`. -/
noncomputable def algBSeq (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Nat.rec x₀ fun _ xk ↦ algBStep Q q A b ρ xk

@[simp, grind =]
lemma algBSeq_zero (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    algBSeq Q q A b ρ x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma algBSeq_succ (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algBSeq Q q A b ρ x₀ (k + 1) = algBStep Q q A b ρ (algBSeq Q q A b ρ x₀ k) := rfl

/-- Relation between `algBSeq` and function iteration of `algBStep`. -/
theorem algBSeq_eq_iterate (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algBSeq Q q A b ρ x₀ k = (algBStep Q q A b ρ)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [algBSeq_succ, ih, Function.iterate_succ_apply']

/-- Feasibility and minimality of `algBStep Q q A b ρ xk` for `algBSubprobObj Q q ρ xk` when
`n ≠ 0`, `Q` is symmetric, `iqpConstraintSet A b` is nonempty, and `-λ_min(Q) < ρ`. -/
theorem isMinOn_algBSubprobObj_algBStep [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ}
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ) (xk : EuclideanSpace ℝ (Fin n)) :
    algBStep Q q A b ρ xk ∈ iqpConstraintSet A b ∧
      IsMinOn (algBSubprobObj Q q ρ xk) (iqpConstraintSet A b) (algBStep Q q A b ρ xk) := by
  have h := isMinOn_dcAuxStep (posDef_algBQ1 hQ hρ) (algBQ2 n ρ) q A b hne xk
  refine ⟨h.1, fun y hy ↦ ?_⟩
  change algBSubprobObj Q q ρ xk (algBStep Q q A b ρ xk) ≤ algBSubprobObj Q q ρ xk y
  rw [algBSubprobObj_eq_dcAuxObj_add, algBSubprobObj_eq_dcAuxObj_add, add_le_add_iff_right]
  exact h.2 hy

/-- Feasibility of `algBStep Q q A b ρ xk` when `n ≠ 0`, `Q` is symmetric, the feasible set
is nonempty, and `-λ_min(Q) < ρ`. -/
theorem algBStep_mem [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (hne : (iqpConstraintSet A b).Nonempty)
    {ρ : ℝ} (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    algBStep Q q A b ρ xk ∈ iqpConstraintSet A b :=
  (isMinOn_algBSubprobObj_algBStep hQ q A b hne hρ xk).1

/-- Feasibility of `algBSeq Q q A b ρ x₀ k` for `k > 0` when `n ≠ 0`, `Q` is symmetric, the
feasible set is nonempty, and `-λ_min(Q) < ρ`. -/
theorem algBSeq_mem_of_pos [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ}
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 0 < k) :
    algBSeq Q q A b ρ x₀ k ∈ iqpConstraintSet A b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact algBStep_mem hQ q A b hne hρ _

/-- Uniqueness characterization: any feasible minimizer of `algBSubprobObj Q q ρ xk` equals
`algBStep Q q A b ρ xk` when `n ≠ 0`, `Q` is symmetric, and `-λ_min(Q) < ρ`. -/
theorem eq_algBStep_of_isMinOn [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {ρ : ℝ}
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ) {xk x : EuclideanSpace ℝ (Fin n)}
    (hx_mem : x ∈ iqpConstraintSet A b)
    (hx_min : IsMinOn (algBSubprobObj Q q ρ xk) (iqpConstraintSet A b) x) :
    x = algBStep Q q A b ρ xk := by
  refine eq_dcAuxStep_of_isMinOn (posDef_algBQ1 hQ hρ) hx_mem fun y hy ↦ ?_
  have hle := hx_min hy
  change algBSubprobObj Q q ρ xk x ≤ algBSubprobObj Q q ρ xk y at hle
  rw [algBSubprobObj_eq_dcAuxObj_add, algBSubprobObj_eq_dcAuxObj_add, add_le_add_iff_right] at hle
  exact hle

/-- Projected variational-inequality fixed-point equation for `algBStep Q q A b ρ xk` when
`n ≠ 0`, `Q` is symmetric, `iqpConstraintSet A b` is nonempty, `0 < ρ`, and `-λ_min(Q) < ρ`. -/
theorem algBStep_eq_iqpProj_fixedPoint [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ) (xk : EuclideanSpace ℝ (Fin n)) :
    algBStep Q q A b ρ xk =
      iqpProj A b (algBStep Q q A b ρ xk -
        ρ⁻¹ • ((algBM Q ρ).toEuclideanLin (algBStep Q q A b ρ xk) + algBqk q ρ xk)) := by
  set p := algBStep Q q A b ρ xk
  have hp_min : p ∈ iqpConstraintSet A b ∧
      IsMinOn (dcAuxObj (algBQ1 Q ρ) (algBQ2 n ρ) q xk) (iqpConstraintSet A b) p :=
    isMinOn_dcAuxStep (posDef_algBQ1 hQ hρ) (algBQ2 n ρ) q A b hne xk
  have hQ1_symm : (algBQ1 Q ρ).IsSymm := by
    ext i j; simp [algBQ1, Matrix.one_apply, hQ.apply i j, eq_comm]
  have hvi : ∀ y ∈ iqpConstraintSet A b,
      0 ≤ ⟪(algBM Q ρ).toEuclideanLin p + algBqk q ρ xk, y - p⟫_ℝ := by
    intro y hy
    have hstat := VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
      hp_min.1 (convex_iqpConstraintSet A b) hp_min.2.isLocalMinOn
      (hasGradientAt_iqpObj hQ1_symm (q - algBQ2 n ρ *ᵥ xk.ofLp) p) (y - p)
      (VariationalAnalysis.sub_mem_feasibleDirCone hy)
    have hgrad_eq : iqpGrad (algBQ1 Q ρ) (q - algBQ2 n ρ *ᵥ xk.ofLp) p =
        (algBM Q ρ).toEuclideanLin p + algBqk q ρ xk := by
      ext i
      simp [algBM, algBqk, algBQ1, algBQ2, iqpGrad_apply, add_mulVec, smul_mulVec, one_mulVec,
        sub_eq_add_neg]
    rwa [← hgrad_eq]
  refine (eq_iqpProj_iff hne).mpr ⟨hp_min.1, fun y hy ↦ ?_⟩
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact mul_nonneg (inv_pos.mpr hρ_pos).le (hvi y hy)

end Algorithms

/-! ### 4. Stability and R-Linear Convergence -/

section StabilityAndConvergence

variable {m n : ℕ}

/-- Characterization of `Dynamics.IsDiscreteLyapunovStableIn` for `algBStep Q q A b ρ` on `Ω`
in terms of `algBSeq` and metric balls. -/
theorem isDiscreteLyapunovStableIn_algBStep_iff_ball {Q : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {ρ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)} :
    Dynamics.IsDiscreteLyapunovStableIn (algBStep Q q A b ρ) Ω xStar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Ω ∩ Metric.ball xStar δ,
        ∀ k : ℕ, algBSeq Q q A b ρ x₀ k ∈ Metric.ball xStar ε := by
  rw [Dynamics.isDiscreteLyapunovStableIn_iff_dist]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x₀ hx₀ k
    rw [Metric.mem_ball, algBSeq_eq_iterate]
    exact h x₀ hx₀.1 (Metric.mem_ball.mp hx₀.2) k
  · intro h x₀ hx₀ hδ k
    rw [← algBSeq_eq_iterate]
    exact Metric.mem_ball.mp (h x₀ ⟨hx₀, Metric.mem_ball.mpr hδ⟩ k)

/-- Characterization of `Dynamics.IsDiscreteLyapunovStable` for `algBStep Q q A b ρ` in terms of
`algBSeq` and metric balls (matching Definition 4.1(i)). -/
theorem isDiscreteLyapunovStable_algBStep_iff_ball {Q : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {ρ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    Dynamics.IsDiscreteLyapunovStable (algBStep Q q A b ρ) xStar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ,
        ∀ k : ℕ, algBSeq Q q A b ρ x₀ k ∈ Metric.ball xStar ε := by
  rw [Dynamics.isDiscreteLyapunovStable_iff_in_univ, isDiscreteLyapunovStableIn_algBStep_iff_ball]
  simp

/-- Characterization of `Dynamics.IsDiscreteLocallyAsymptoticallyStableIn` for
`algBStep Q q A b ρ` on `Ω` in terms of `algBSeq`, metric balls, and `Tendsto`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_algBStep_iff_ball
    {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {ρ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (algBStep Q q A b ρ) Ω xStar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Ω ∩ Metric.ball xStar δ,
        ∀ k : ℕ, algBSeq Q q A b ρ x₀ k ∈ Metric.ball xStar ε) ∧
      ∃ r > 0, ∀ x₀ ∈ Ω ∩ Metric.ball xStar r,
        Tendsto (algBSeq Q q A b ρ x₀) atTop (𝓝 xStar) := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStableIn_iff_dist,
    ← Dynamics.isDiscreteLyapunovStableIn_iff_dist,
    isDiscreteLyapunovStableIn_algBStep_iff_ball]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun x₀ hx₀ ↦ (tendsto_iff_dist_tendsto_zero.mpr
      (h x₀ hx₀.1 (Metric.mem_ball.mp hx₀.2))).congr
      (fun k ↦ (algBSeq_eq_iterate Q q A b ρ x₀ k).symm)⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun x₀ hx₀ hr₀ ↦ tendsto_iff_dist_tendsto_zero.mp ?_⟩
    exact (h x₀ ⟨hx₀, Metric.mem_ball.mpr hr₀⟩).congr
      (fun k ↦ algBSeq_eq_iterate Q q A b ρ x₀ k)

/-- Characterization of `Dynamics.IsDiscreteLocallyAsymptoticallyStable` for
`algBStep Q q A b ρ` in terms of `algBSeq`, metric balls, and `Tendsto`
(matching Definition 4.1(iii)). -/
theorem isDiscreteLocallyAsymptoticallyStable_algBStep_iff_ball
    {Q : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {ρ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (algBStep Q q A b ρ) xStar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ,
        ∀ k : ℕ, algBSeq Q q A b ρ x₀ k ∈ Metric.ball xStar ε) ∧
      ∃ r > 0, ∀ x₀ ∈ Metric.ball xStar r,
        Tendsto (algBSeq Q q A b ρ x₀) atTop (𝓝 xStar) := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_in_univ,
    isDiscreteLocallyAsymptoticallyStableIn_algBStep_iff_ball]
  simp

/-- Equivalence between `Optimization.ConvergesRLinearlyTo x xStar` and the root-test
`limsup` condition $\limsup_{k \to \infty} \|x^k - x^*\|^{1/k} < 1$. -/
theorem limsup_rpow_norm_sub_lt_one_iff_convergesRLinearlyTo
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)} :
    (Filter.limsup (fun k : ℕ ↦ ((‖x k - xStar‖ ^ ((k : ℝ)⁻¹) : ℝ) : EReal))
        Filter.atTop < 1) ↔
      Optimization.ConvergesRLinearlyTo x xStar := by
  constructor
  · intro hlt
    obtain ⟨r, hlim_lt, hr1⟩ := EReal.exists_between_coe_real hlt
    have hr_pos : 0 < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right r (1 / 2))
    have hr_lt : max r (1 / 2) < 1 := max_lt (EReal.coe_lt_coe_iff.mp hr1) (by norm_num)
    have hlt_max : Filter.limsup (fun k : ℕ ↦ ((‖x k - xStar‖ ^ ((k : ℝ)⁻¹) : ℝ) : EReal))
        atTop < ((max r (1 / 2) : ℝ) : EReal) :=
      hlim_lt.trans_le (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    have hevt : ∀ᶠ k : ℕ in atTop, ‖x k - xStar‖ ^ ((k : ℝ)⁻¹) < max r (1 / 2) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_max] with k hk
      exact EReal.coe_lt_coe_iff.mp hk
    refine Optimization.convergesRLinearlyTo_iff_exists_norm_le.mpr
      ⟨max r (1 / 2), ⟨hr_pos, hr_lt⟩, 1, one_pos, ?_⟩
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hevt.and (eventually_ge_atTop 1))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨hroot, hk1⟩ := hk₀ k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hrpow : (‖x k - xStar‖ ^ ((k : ℝ)⁻¹)) ^ (k : ℝ) ≤ (max r (1 / 2)) ^ (k : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hroot.le hkpos.le
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hkpos.ne', Real.rpow_one,
      Real.rpow_natCast] at hrpow
    simpa using hrpow
  · intro hconv
    obtain ⟨μ, hμ, C, hC, k₀, hk₀⟩ :=
      Optimization.convergesRLinearlyTo_iff_exists_norm_le.mp hconv
    have hC_lim : Tendsto (fun k : ℕ ↦ C ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hc : Tendsto (fun x : ℝ ↦ C ^ x) (𝓝 0) (𝓝 (C ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hC.ne').tendsto
      rw [Real.rpow_zero] at hc
      exact hc.comp h0
    let μ' : ℝ := (μ + 1) / 2
    have hμ_lt : μ < μ' := by dsimp [μ']; linarith [hμ.2]
    have hμ'_lt : μ' < 1 := by dsimp [μ']; linarith [hμ.2]
    have hevt_C : ∀ᶠ k : ℕ in atTop, C ^ ((k : ℝ)⁻¹) * μ ≤ μ' := by
      have hmul : Tendsto (fun k : ℕ ↦ C ^ ((k : ℝ)⁻¹) * μ) atTop (𝓝 (1 * μ)) :=
        hC_lim.mul_const μ
      rw [one_mul] at hmul
      exact hmul.eventually_le_const hμ_lt
    have hevt : ∀ᶠ k : ℕ in atTop,
        ((‖x k - xStar‖ ^ ((k : ℝ)⁻¹) : ℝ) : EReal) ≤ (μ' : EReal) := by
      filter_upwards [hevt_C, eventually_ge_atTop (max k₀ 1)] with k hCμ hk
      have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hnorm : ‖x k - xStar‖ ≤ C * μ ^ k := hk₀ k ((le_max_left k₀ 1).trans hk)
      have hr1 : ‖x k - xStar‖ ^ ((k : ℝ)⁻¹) ≤ (C * μ ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm (inv_nonneg.mpr hkpos.le)
      have hr2 : (C * μ ^ k) ^ ((k : ℝ)⁻¹) = C ^ ((k : ℝ)⁻¹) * μ := by
        rw [Real.mul_rpow hC.le (pow_nonneg hμ.1.le k), ← Real.rpow_natCast μ k,
          ← Real.rpow_mul hμ.1.le, mul_inv_cancel₀ hkpos.ne', Real.rpow_one]
      exact EReal.coe_le_coe_iff.mpr (hr1.trans (hr2 ▸ hCμ))
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hevt).trans_lt
      (EReal.coe_lt_coe_iff.mpr hμ'_lt)

end StabilityAndConvergence

end Papers.arxiv_1810_02044
