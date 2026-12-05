module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazim Shakhatreh, Abdallah Khreishah,
   "Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices", arXiv:1804.02144
   (v1), https://arxiv.org/abs/1804.02144. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1804_02144.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gradient Projection Algorithm and Section IV Numerical Parameters

Formalizes Section III (Equations (20)–(21) and Algorithm 2: The Gradient Projection Algorithm)
and the concrete Section IV Table I parameter instance of Hazim Shakhatreh and Abdallah
Khreishah, *Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices*
(`arXiv:1804.02144v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1804_02144.UAVPlacementNetwork.reducedObjectiveGrad`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.hasGradientAt_reducedObjective`: explicit
  gradient `∇F(X_u, Y_u)` of the reduced 2D objective (10) and differentiability proof for
  `z_min ≠ 0`.
- `Papers.arxiv_1804_02144.orthProj`, `Papers.arxiv_1804_02144.orthProj_mem`,
  `Papers.arxiv_1804_02144.orthProj_isMinOn`: Euclidean orthogonal projection `[q]^+` onto a
  closed convex set `Q` (Equation (21)) and its minimum-distance characterization.
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.gradProjStep`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.gradProjIter`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.gradientProjectionAlgorithm`: gradient projection
  update (Equation (20)) and bounded-iteration Algorithm 2.
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.gradProjStep_eq_self_iff`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.concaveOn_le_add_inner_grad`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.isMaxOn_of_gradProjStep_eq_self`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.approx_maxOn_of_step_lt`: variational fixed-point
  characterization, first-order concavity inequality, global optimality of fixed points on concave
  loci, and approximate optimality under the stopping tolerance `‖xy^n - xy^{n+1}‖ < ε`.
- `Papers.arxiv_1804_02144.tableINetwork`,
  `Papers.arxiv_1804_02144.tableINetwork_isWellPosed`,
  `Papers.arxiv_1804_02144.tableINetwork_altitude_condition`,
  `Papers.arxiv_1804_02144.tableINetwork_not_isFeasible3D`,
  `Papers.arxiv_1804_02144.tableIFeasibleNetwork`,
  `Papers.arxiv_1804_02144.tableIFeasibleNetwork_center_feasible`: concrete 200-user Section IV
  Table I parameter witness and feasibility analysis.

## Source correspondence

- `bare_conf.tex` (`arXiv:1804.02144v1`): Section III (`L311–339`, Eqs. (20)–(21),
  Algorithm 2) and Section IV (`L340–378`, Table I).
-/

public section

namespace Papers.arxiv_1804_02144

open scoped BigOperators InnerProductSpace

/-! ### Gradient of the Reduced 2D Objective -/

namespace UAVPlacementNetwork

variable {I : Type*} [Fintype I]

/-- Gradient `∇F(X_u, Y_u)` of the reduced 2D objective (10), with components
`∑_{i ∈ I} (-2 E_i (X_u - x_i)) / d_i^4` and `∑_{i ∈ I} (-2 E_i (Y_u - y_i)) / d_i^4`. -/
@[expose] noncomputable def reducedObjectiveGrad (net : UAVPlacementNetwork I)
    (xy : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k : Fin 2 ↦
    ∑ i : I, (-2 * net.energy i * (xy k - net.userPos i k)) /
      ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2

/-- Definitional unfolding of `reducedObjectiveGrad`. -/
theorem reducedObjectiveGrad_def (net : UAVPlacementNetwork I) :
    net.reducedObjectiveGrad = fun xy ↦ WithLp.toLp 2 fun k : Fin 2 ↦
      ∑ i : I, (-2 * net.energy i * (xy k - net.userPos i k)) /
        ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2 :=
  rfl

/-- Coordinate evaluation of `reducedObjectiveGrad`. -/
@[simp] theorem reducedObjectiveGrad_apply (net : UAVPlacementNetwork I)
    (xy : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    net.reducedObjectiveGrad xy k =
      ∑ i : I, (-2 * net.energy i * (xy k - net.userPos i k)) /
        ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2 :=
  rfl

private lemma hasFDerivAt_reducedObjective_term {z : ℝ} (hz : z ≠ 0) (E : ℝ)
    (p xy : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ E / ((u 0 - p 0) ^ 2 + (u 1 - p 1) ^ 2 + z ^ 2))
      (((-2 * E * (xy 0 - p 0)) / ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + z ^ 2) ^ 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        ((-2 * E * (xy 1 - p 1)) / ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + z ^ 2) ^ 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) xy := by
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 - p 0) ^ 2)
      ((2 * (xy 0 - p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xy := by
    simpa [pow_one, mul_smul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const (p 0)).pow 2
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 1 - p 1) ^ 2)
      ((2 * (xy 1 - p 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) xy := by
    simpa [pow_one, mul_smul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const (p 1)).pow 2
  have hden : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 - p 0) ^ 2 + (u 1 - p 1) ^ 2 + z ^ 2)
      ((2 * (xy 0 - p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * (xy 1 - p 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) xy :=
    (h0.add h1).add_const (z ^ 2)
  set D : ℝ := (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + z ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hinv := ((hasFDerivAt_inv hD_pos.ne').comp xy hden).const_mul E
  simp only [Function.comp_apply, ← div_eq_mul_inv] at hinv
  refine hinv.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, add_apply, smul_apply, smul_eq_mul]
  change E * ((2 * (xy 0 - p 0) * v 0 + 2 * (xy 1 - p 1) * v 1) * -(D ^ 2)⁻¹) =
    -2 * E * (xy 0 - p 0) / D ^ 2 * v 0 + -2 * E * (xy 1 - p 1) / D ^ 2 * v 1
  field_simp [hD_pos.ne']
  ring

/-- The reduced 2D objective `net.reducedObjective` has gradient `net.reducedObjectiveGrad xy` at
every `xy : EuclideanSpace ℝ (Fin 2)` whenever `net.zMin ≠ 0`. -/
theorem hasGradientAt_reducedObjective (net : UAVPlacementNetwork I) (hz : net.zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt net.reducedObjective (net.reducedObjectiveGrad xy) xy := by
  have hsum : HasFDerivAt net.reducedObjective
      (∑ i : I,
        (((-2 * net.energy i * (xy 0 - net.userPos i 0)) /
            ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        ((-2 * net.energy i * (xy 1 - net.userPos i 1)) /
            ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) xy := by
    have h := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset I)) ↦
      hasFDerivAt_reducedObjective_term hz (net.energy i) (net.userPos i) xy
    convert h using 1
    ext u
    rw [reducedObjective_def, Finset.sum_apply]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [reducedObjectiveGrad_apply, sum_apply, add_apply, smul_apply, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, Finset.sum_add_distrib]
  change (∑ i : I, (-2 * net.energy i * (xy 0 - net.userPos i 0)) /
      ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2 * v 0) +
    (∑ i : I, (-2 * net.energy i * (xy 1 - net.userPos i 1)) /
      ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2 * v 1) =
    v 0 * ∑ i : I, (-2 * net.energy i * (xy 0 - net.userPos i 0)) /
      ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2 +
    v 1 * ∑ i : I, (-2 * net.energy i * (xy 1 - net.userPos i 1)) /
      ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) ^ 2
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Differentiability of `net.reducedObjective` on `EuclideanSpace ℝ (Fin 2)` when
`net.zMin ≠ 0`. -/
theorem differentiableAt_reducedObjective (net : UAVPlacementNetwork I) (hz : net.zMin ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ net.reducedObjective xy :=
  (net.hasGradientAt_reducedObjective hz xy).differentiableAt

end UAVPlacementNetwork

/-! ### Euclidean Orthogonal Projection (Equation (21)) -/

/-- Orthogonal projection `[q]^+ = arg min_{w ∈ Q} ‖w - q‖_2` onto a subset
`Q : Set (EuclideanSpace ℝ (Fin 2))` (Equation (21)). -/
@[expose] noncomputable def orthProj (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Optimization.metricProj Q q

/-- Definitional unfolding of `orthProj`. -/
theorem orthProj_def (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    orthProj Q = Optimization.metricProj Q :=
  rfl

/-- Points in `Q` are fixed by `orthProj Q`. -/
@[simp] theorem orthProj_eq_self {Q : Set (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Q) :
    orthProj Q q = q :=
  Optimization.metricProj_eq_self hq

/-- For nonempty closed convex `Q`, `orthProj Q q` lies in `Q`. -/
theorem orthProj_mem {Q : Set (EuclideanSpace ℝ (Fin 2))} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) (q : EuclideanSpace ℝ (Fin 2)) :
    orthProj Q q ∈ Q :=
  Optimization.metricProj_mem hne hclosed hconv q

/-- Variational characterization of `orthProj Q q`: `⟪q - [q]^+, w - [q]^+⟫_ℝ ≤ 0` for `w ∈ Q`. -/
theorem orthProj_inner_le_zero {Q : Set (EuclideanSpace ℝ (Fin 2))} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) (q : EuclideanSpace ℝ (Fin 2))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Q) :
    ⟪q - orthProj Q q, w - orthProj Q q⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero hne hclosed hconv q hw

/-- Pythagoras inequality for orthogonal projection onto a nonempty closed convex set `Q`. -/
theorem orthProj_norm_sq_add_le {Q : Set (EuclideanSpace ℝ (Fin 2))} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) (q : EuclideanSpace ℝ (Fin 2))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Q) :
    ‖orthProj Q q - q‖ ^ 2 + ‖w - orthProj Q q‖ ^ 2 ≤ ‖w - q‖ ^ 2 := by
  set p := orthProj Q q
  have hvi : ⟪q - p, w - p⟫_ℝ ≤ 0 := orthProj_inner_le_zero hne hclosed hconv q hw
  have hsplit : w - q = (w - p) + (p - q) := by abel
  have hnorm : ‖w - q‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * ⟪w - p, p - q⟫_ℝ + ‖p - q‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have hinner : ⟪w - p, p - q⟫_ℝ = -⟪q - p, w - p⟫_ℝ := by
    rw [real_inner_comm, show p - q = -(q - p) by abel, inner_neg_left]
  linarith

/-- Minimum-distance property `[q]^+ = arg min_{w ∈ Q} ‖w - q‖_2` (Equation (21)). -/
theorem orthProj_isMinOn {Q : Set (EuclideanSpace ℝ (Fin 2))} (hne : Q.Nonempty)
    (hclosed : IsClosed Q) (hconv : Convex ℝ Q) (q : EuclideanSpace ℝ (Fin 2)) :
    ∀ w ∈ Q, ‖orthProj Q q - q‖ ≤ ‖w - q‖ := by
  intro w hw
  have hsq : ‖orthProj Q q - q‖ ^ 2 ≤ ‖w - q‖ ^ 2 := by
    linarith [orthProj_norm_sq_add_le hne hclosed hconv q hw, sq_nonneg ‖w - orthProj Q q‖]
  nlinarith [norm_nonneg (orthProj Q q - q), norm_nonneg (w - q)]

/-! ### Gradient Projection Update (Eq. (20)) and Algorithm 2 -/

namespace UAVPlacementNetwork

variable {I : Type*} [Fintype I]

/-- Single gradient projection step `[(X_u, Y_u)^n + γ ∇F((X_u, Y_u)^n)]^+` (Equation (20)). -/
@[expose] noncomputable def gradProjStep (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  orthProj Q (xy + γ • net.reducedObjectiveGrad xy)

/-- Definitional unfolding of `gradProjStep`. -/
theorem gradProjStep_def (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    net.gradProjStep Q γ xy = orthProj Q (xy + γ • net.reducedObjectiveGrad xy) :=
  rfl

/-- Unbounded iterate sequence `(X_u, Y_u)^n` generated by Equation (20) from `(X_u, Y_u)^0`. -/
@[expose] noncomputable def gradProjIter (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ) (xy₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => xy₀
  | n + 1 => net.gradProjStep Q γ (net.gradProjIter Q γ xy₀ n)

/-- Zeroth iterate of `gradProjIter`. -/
@[simp] theorem gradProjIter_zero (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ) (xy₀ : EuclideanSpace ℝ (Fin 2)) :
    net.gradProjIter Q γ xy₀ 0 = xy₀ :=
  rfl

/-- Recursive step of `gradProjIter` (Equation (20)). -/
@[simp] theorem gradProjIter_succ (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ) (xy₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    net.gradProjIter Q γ xy₀ (n + 1) = net.gradProjStep Q γ (net.gradProjIter Q γ xy₀ n) :=
  rfl

private lemma gradProjIter_succ_start (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ) (xy₀ : EuclideanSpace ℝ (Fin 2)) :
    ∀ n : ℕ, net.gradProjIter Q γ xy₀ (n + 1) =
      net.gradProjIter Q γ (net.gradProjStep Q γ xy₀) n
  | 0 => rfl
  | n + 1 => by
    rw [gradProjIter_succ, gradProjIter_succ_start net Q γ xy₀ n, gradProjIter_succ]

/-- Algorithm 2 (The Gradient Projection Algorithm): executes at most `nMax` projected gradient
ascent steps with step size `γ`, terminating early and returning `(X_u, Y_u)^{n+1}` as soon as
`‖(X_u, Y_u)^n - (X_u, Y_u)^{n+1}‖ < ε`. -/
@[expose] noncomputable def gradientProjectionAlgorithm (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (ε γ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, xy => xy
  | n + 1, xy =>
    let xyNext := net.gradProjStep Q γ xy
    if ‖xy - xyNext‖ < ε then xyNext
    else net.gradientProjectionAlgorithm Q ε γ n xyNext

/-- Zero-iteration base case of `gradientProjectionAlgorithm`. -/
@[simp] theorem gradientProjectionAlgorithm_zero (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (ε γ : ℝ) (xy₀ : EuclideanSpace ℝ (Fin 2)) :
    net.gradientProjectionAlgorithm Q ε γ 0 xy₀ = xy₀ :=
  rfl

/-- One outer loop step of `gradientProjectionAlgorithm`. -/
theorem gradientProjectionAlgorithm_succ (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (ε γ : ℝ) (n : ℕ)
    (xy₀ : EuclideanSpace ℝ (Fin 2)) :
    net.gradientProjectionAlgorithm Q ε γ (n + 1) xy₀ =
      let xyNext := net.gradProjStep Q γ xy₀
      if ‖xy₀ - xyNext‖ < ε then xyNext
      else net.gradientProjectionAlgorithm Q ε γ n xyNext :=
  rfl

/-- When the stopping criterion `‖xy^k - xy^{k+1}‖ < ε` does not trigger before step `nMax`,
`gradientProjectionAlgorithm` returns `gradProjIter net Q γ xy₀ nMax`. -/
theorem gradientProjectionAlgorithm_eq_gradProjIter_of_not_lt (net : UAVPlacementNetwork I)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) (ε γ : ℝ) :
    ∀ (nMax : ℕ) (xy₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ k < nMax, ¬ ‖net.gradProjIter Q γ xy₀ k - net.gradProjIter Q γ xy₀ (k + 1)‖ < ε) →
        net.gradientProjectionAlgorithm Q ε γ nMax xy₀ = net.gradProjIter Q γ xy₀ nMax
  | 0, _, _ => rfl
  | n + 1, xy₀, hnot => by
    rw [gradientProjectionAlgorithm_succ, gradProjIter_succ_start]
    dsimp only
    have h0 : ¬ ‖xy₀ - net.gradProjStep Q γ xy₀‖ < ε := by
      simpa using hnot 0 (Nat.zero_lt_succ n)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    refine net.gradientProjectionAlgorithm_eq_gradProjIter_of_not_lt Q ε γ n
      (net.gradProjStep Q γ xy₀) fun k hk ↦ ?_
    have hk' := hnot (k + 1) (Nat.succ_lt_succ hk)
    rwa [gradProjIter_succ_start, gradProjIter_succ_start] at hk'

/-! ### Feasibility Invariance and Optimality Theorems -/

/-- Each gradient projection step lands in `Q` when `Q` is nonempty, closed, and convex. -/
theorem gradProjStep_mem (net : UAVPlacementNetwork I)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (γ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    net.gradProjStep Q γ xy ∈ Q :=
  orthProj_mem hne hclosed hconv _

/-- Every positive iterate `gradProjIter net Q γ xy₀ n` (`1 ≤ n`) belongs to `Q`. -/
theorem gradProjIter_mem (net : UAVPlacementNetwork I)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (γ : ℝ) (xy₀ : EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n) :
    net.gradProjIter Q γ xy₀ n ∈ Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact net.gradProjStep_mem hne hclosed hconv γ _

/-- For `1 ≤ nMax` and nonempty closed convex `Q`, Algorithm 2 returns a feasible point in `Q`. -/
theorem gradientProjectionAlgorithm_mem (net : UAVPlacementNetwork I)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) (ε γ : ℝ) :
    ∀ {nMax : ℕ}, 1 ≤ nMax → ∀ xy₀ : EuclideanSpace ℝ (Fin 2),
      net.gradientProjectionAlgorithm Q ε γ nMax xy₀ ∈ Q
  | 0, hn, _ => absurd hn (Nat.not_succ_le_zero 0)
  | n + 1, _, xy₀ => by
    rw [gradientProjectionAlgorithm_succ]
    dsimp only
    split_ifs with hlt
    · exact net.gradProjStep_mem hne hclosed hconv γ xy₀
    · cases n with
      | zero => exact net.gradProjStep_mem hne hclosed hconv γ xy₀
      | succ m =>
        exact net.gradientProjectionAlgorithm_mem hne hclosed hconv ε γ (Nat.succ_pos m) _

/-- Variational stationarity equivalence: for `0 < γ` and `xy ∈ Q`, `xy` is a fixed point of
`gradProjStep` if and only if `⟪∇F(xy), y - xy⟫_ℝ ≤ 0` for all `y ∈ Q`. -/
theorem gradProjStep_eq_self_iff (net : UAVPlacementNetwork I)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) {γ : ℝ} (hγ : 0 < γ) {xy : EuclideanSpace ℝ (Fin 2)}
    (hxy : xy ∈ Q) :
    net.gradProjStep Q γ xy = xy ↔ ∀ y ∈ Q, ⟪net.reducedObjectiveGrad xy, y - xy⟫_ℝ ≤ 0 := by
  rw [gradProjStep_def, orthProj_def, eq_comm,
    Optimization.eq_metricProj_iff hne hclosed hconv]
  simp only [hxy, true_and, add_sub_cancel_left, real_inner_smul_left]
  refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hγ,
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hγ.le h⟩

/-- First-order concavity inequality: when `net.reducedObjective` is concave on convex `Q` and
`net.zMin ≠ 0`, `F(y) ≤ F(x) + ⟪∇F(x), y - x⟫_ℝ` for all `x, y ∈ Q`. -/
theorem concaveOn_le_add_inner_grad (net : UAVPlacementNetwork I)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ Q)
    (hconc : ConcaveOn ℝ Q net.reducedObjective) (hz : net.zMin ≠ 0)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Q) (hy : y ∈ Q) :
    net.reducedObjective y ≤
      net.reducedObjective x + ⟪net.reducedObjectiveGrad x, y - x⟫_ℝ := by
  let g : ℝ → ℝ := fun t ↦ net.reducedObjective (x + t • (y - x))
  have hg0 : g 0 = net.reducedObjective x := by simp [g]
  have hg1 : g 1 = net.reducedObjective y := by simp [g]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Q := by
    intro t ht
    have hlin : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hlin]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hg_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hcomb : x + (a * t₁ + b * t₂) • (y - x) =
        a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
      have hxab : (a + b) • x = x := by rw [hab, one_smul]
      calc x + (a * t₁ + b * t₂) • (y - x)
          = (a + b) • x + (a * t₁) • (y - x) + (b * t₂) • (y - x) := by
            rw [hxab, add_smul, add_assoc]
        _ = a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
            rw [add_smul, smul_add, smul_add, mul_smul, mul_smul]
            abel
    simp only [g, smul_eq_mul] at *
    rw [hcomb]
    exact hconc.2 (hseg t₁ ht₁) (hseg t₂ ht₂) ha hb hab
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hgrad0 : HasFDerivAt net.reducedObjective
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (net.reducedObjectiveGrad x))
      (x + (0 : ℝ) • (y - x)) := by
    simpa using (net.hasGradientAt_reducedObjective hz x).hasFDerivAt
  have hg_deriv : HasDerivAt g ⟪net.reducedObjectiveGrad x, y - x⟫_ℝ 0 := by
    simpa [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad0.comp_hasDerivAt 0 hpath
  have hslope := hg_conc.slope_le_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_lt_one hg_deriv
  rw [slope_def_field, hg1, hg0, sub_zero, div_one] at hslope
  linarith

/-- **Global optimality of Algorithm 2 fixed points**: on any closed convex set `Q` where
`net.reducedObjective` is concave (`net.zMin ≠ 0`), any fixed point `xyStar ∈ Q` of
`gradProjStep` globally maximizes `net.reducedObjective` over `Q`. -/
theorem isMaxOn_of_gradProjStep_eq_self (net : UAVPlacementNetwork I)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hclosed : IsClosed Q) (hconv : Convex ℝ Q)
    (hconc : ConcaveOn ℝ Q net.reducedObjective) (hz : net.zMin ≠ 0) {γ : ℝ} (hγ : 0 < γ)
    {xyStar : EuclideanSpace ℝ (Fin 2)} (hxyStar : xyStar ∈ Q)
    (hfix : net.gradProjStep Q γ xyStar = xyStar) :
    ∀ y ∈ Q, net.reducedObjective y ≤ net.reducedObjective xyStar := by
  intro y hy
  have h1 := net.concaveOn_le_add_inner_grad hconv hconc hz hxyStar hy
  have h2 := (net.gradProjStep_eq_self_iff ⟨xyStar, hxyStar⟩ hclosed hconv hγ hxyStar).mp hfix y hy
  linarith

/-- **Approximate optimality under the stopping condition `‖xy - xy'‖ < ε`**: if `xy ∈ Q`,
`xy' = gradProjStep net Q γ xy` satisfies `‖xy - xy'‖ < ε`, `Q` has radius bound `D` around `xy'`,
and `∇F` is `L`-Lipschitz on `Q`, then `F(y) ≤ F(xy') + (1 / γ + L) * D * ε` for all `y ∈ Q`. -/
theorem approx_maxOn_of_step_lt (net : UAVPlacementNetwork I)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hclosed : IsClosed Q) (hconv : Convex ℝ Q)
    (hconc : ConcaveOn ℝ Q net.reducedObjective) (hz : net.zMin ≠ 0) {γ ε D L : ℝ}
    (hγ : 0 < γ) (hD_nonneg : 0 ≤ D) (hL_nonneg : 0 ≤ L)
    {xy xy' : EuclideanSpace ℝ (Fin 2)} (hxy : xy ∈ Q) (hxy'_eq : xy' = net.gradProjStep Q γ xy)
    (hstep : ‖xy - xy'‖ < ε) (hD : ∀ y ∈ Q, ‖y - xy'‖ ≤ D)
    (hL_lip : ∀ u ∈ Q, ∀ v ∈ Q,
      ‖net.reducedObjectiveGrad u - net.reducedObjectiveGrad v‖ ≤ L * ‖u - v‖) :
    ∀ y ∈ Q, net.reducedObjective y ≤ net.reducedObjective xy' + (1 / γ + L) * D * ε := by
  have hxy' : xy' ∈ Q := hxy'_eq ▸ net.gradProjStep_mem ⟨xy, hxy⟩ hclosed hconv γ xy
  intro y hy
  have hconc_ineq := net.concaveOn_le_add_inner_grad hconv hconc hz hxy' hy
  have hvi : ⟪(xy + γ • net.reducedObjectiveGrad xy) - xy', y - xy'⟫_ℝ ≤ 0 := by
    rw [hxy'_eq, gradProjStep_def]
    exact orthProj_inner_le_zero ⟨xy, hxy⟩ hclosed hconv (xy + γ • net.reducedObjectiveGrad xy) hy
  have hvi' : ⟪xy - xy', y - xy'⟫_ℝ + γ * ⟪net.reducedObjectiveGrad xy, y - xy'⟫_ℝ ≤ 0 := by
    have hsplit : (xy + γ • net.reducedObjectiveGrad xy) - xy' =
        (xy - xy') + γ • net.reducedObjectiveGrad xy := by abel
    rwa [hsplit, inner_add_left, real_inner_smul_left] at hvi
  have hgrad_xy : ⟪net.reducedObjectiveGrad xy, y - xy'⟫_ℝ ≤
      (1 / γ) * (‖xy - xy'‖ * ‖y - xy'‖) := by
    have hneg : γ * ⟪net.reducedObjectiveGrad xy, y - xy'⟫_ℝ ≤ ⟪xy' - xy, y - xy'⟫_ℝ := by
      have : ⟪xy' - xy, y - xy'⟫_ℝ = -⟪xy - xy', y - xy'⟫_ℝ := by
        rw [show xy' - xy = -(xy - xy') by abel, inner_neg_left]
      linarith
    have hcs : ⟪xy' - xy, y - xy'⟫_ℝ ≤ ‖xy - xy'‖ * ‖y - xy'‖ := by
      rw [← norm_sub_rev xy' xy]
      exact real_inner_le_norm (xy' - xy) (y - xy')
    calc ⟪net.reducedObjectiveGrad xy, y - xy'⟫_ℝ
        = (γ * ⟪net.reducedObjectiveGrad xy, y - xy'⟫_ℝ) / γ := by field_simp [hγ.ne']
      _ ≤ (‖xy - xy'‖ * ‖y - xy'‖) / γ := div_le_div_of_nonneg_right (hneg.trans hcs) hγ.le
      _ = (1 / γ) * (‖xy - xy'‖ * ‖y - xy'‖) := by ring
  have hgrad_diff : ⟪net.reducedObjectiveGrad xy' - net.reducedObjectiveGrad xy, y - xy'⟫_ℝ ≤
      L * (‖xy - xy'‖ * ‖y - xy'‖) := by
    have hcs := real_inner_le_norm
      (net.reducedObjectiveGrad xy' - net.reducedObjectiveGrad xy) (y - xy')
    have hlip := hL_lip xy' hxy' xy hxy
    rw [norm_sub_rev xy' xy] at hlip
    calc ⟪net.reducedObjectiveGrad xy' - net.reducedObjectiveGrad xy, y - xy'⟫_ℝ
        ≤ ‖net.reducedObjectiveGrad xy' - net.reducedObjectiveGrad xy‖ * ‖y - xy'‖ := hcs
      _ ≤ (L * ‖xy - xy'‖) * ‖y - xy'‖ :=
        mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = L * (‖xy - xy'‖ * ‖y - xy'‖) := by ring
  have hgrad_xy' : ⟪net.reducedObjectiveGrad xy', y - xy'⟫_ℝ ≤
      (1 / γ + L) * (‖xy - xy'‖ * ‖y - xy'‖) := by
    have hdecomp : net.reducedObjectiveGrad xy' =
        net.reducedObjectiveGrad xy +
          (net.reducedObjectiveGrad xy' - net.reducedObjectiveGrad xy) := by abel
    rw [hdecomp, inner_add_left]
    linarith
  have hprod : ‖xy - xy'‖ * ‖y - xy'‖ ≤ D * ε := by
    calc ‖xy - xy'‖ * ‖y - xy'‖ = ‖y - xy'‖ * ‖xy - xy'‖ := mul_comm _ _
      _ ≤ D * ε := mul_le_mul (hD y hy) hstep.le (norm_nonneg _) hD_nonneg
  have hcoeff : 0 ≤ 1 / γ + L := add_nonneg (one_div_nonneg.mpr hγ.le) hL_nonneg
  have hbound : ⟪net.reducedObjectiveGrad xy', y - xy'⟫_ℝ ≤ (1 / γ + L) * D * ε := by
    calc ⟪net.reducedObjectiveGrad xy', y - xy'⟫_ℝ
        ≤ (1 / γ + L) * (‖xy - xy'‖ * ‖y - xy'‖) := hgrad_xy'
      _ ≤ (1 / γ + L) * (D * ε) := mul_le_mul_of_nonneg_left hprod hcoeff
      _ = (1 / γ + L) * D * ε := by ring
  linarith

end UAVPlacementNetwork

/-! ### Concrete Section IV Table I Non-Vacuity Witness -/

/-- Deterministic `20 × 10` cell-centered grid of 200 ground users in `[0, 250] × [0, 250]`
matching the deployment region and user count of Section IV Table I. -/
@[expose] noncomputable def tableIUserPos (i : Fin 200) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((i.val / 10 : ℕ) : ℝ) * (25 / 2) + 25 / 4,
    ((i.val % 10 : ℕ) : ℝ) * 25 + 25 / 2]

/-- Definitional unfolding of `tableIUserPos`. -/
theorem tableIUserPos_def (i : Fin 200) :
    tableIUserPos i = WithLp.toLp 2 ![((i.val / 10 : ℕ) : ℝ) * (25 / 2) + 25 / 4,
      ((i.val % 10 : ℕ) : ℝ) * 25 + 25 / 2] :=
  rfl

/-- First coordinate of `tableIUserPos i`. -/
@[simp] theorem tableIUserPos_zero (i : Fin 200) :
    tableIUserPos i 0 = ((i.val / 10 : ℕ) : ℝ) * (25 / 2) + 25 / 4 :=
  rfl

/-- Second coordinate of `tableIUserPos i`. -/
@[simp] theorem tableIUserPos_one (i : Fin 200) :
    tableIUserPos i 1 = ((i.val % 10 : ℕ) : ℝ) * 25 + 25 / 2 :=
  rfl

/-- Every user in `tableIUserPos` lies inside the `[0, 250] × [0, 250]` deployment square. -/
theorem tableIUserPos_mem_box (i : Fin 200) :
    (0 ≤ tableIUserPos i 0 ∧ tableIUserPos i 0 ≤ 250) ∧
      (0 ≤ tableIUserPos i 1 ∧ tableIUserPos i 1 ≤ 250) := by
  have hdiv : ((i.val / 10 : ℕ) : ℝ) ≤ 19 := by exact_mod_cast (show i.val / 10 ≤ 19 by omega)
  have hmod : ((i.val % 10 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show i.val % 10 ≤ 9 by omega)
  have hdiv0 : (0 : ℝ) ≤ ((i.val / 10 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmod0 : (0 : ℝ) ≤ ((i.val % 10 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [tableIUserPos_zero, tableIUserPos_one]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- All 200 ground user positions in `tableIUserPos` are pairwise distinct. -/
theorem tableIUserPos_injective : Function.Injective tableIUserPos := by
  intro i j hij
  have hx : tableIUserPos i 0 = tableIUserPos j 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (0 : Fin 2)) hij
  have hy : tableIUserPos i 1 = tableIUserPos j 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v (1 : Fin 2)) hij
  simp only [tableIUserPos_zero, tableIUserPos_one] at hx hy
  have hq : i.val / 10 = j.val / 10 := Nat.cast_injective (R := ℝ) (by linarith)
  have hr : i.val % 10 = j.val % 10 := Nat.cast_injective (R := ℝ) (by linarith)
  ext
  omega

/-- Concrete Section IV Table I parameter instance (`bare_conf.tex`, Table I):
area `[0, 250] × [0, 250]`, `200` users, `P_max = 0.5` W, `E_i = 9000` J, `R = 4` Mbps,
`B = 50` MHz, `N = 10^{-14}` W, `f = 4` GHz, `c = 3 × 10^8` m/s, `τ_th = 900` s,
`z_min = 650` m, and `z_max = 1000` m. -/
@[expose] noncomputable def tableINetwork : UAVPlacementNetwork (Fin 200) where
  userPos := tableIUserPos
  energy := fun _ ↦ 9000
  maxPower := 0.5
  dataRate := 4 * 10 ^ 6
  bandwidth := 50 * 10 ^ 6
  noisePower := 1e-14
  frequency := 4 * 10 ^ 9
  speedOfLight := 3 * 10 ^ 8
  minDuration := 900
  xMin := 0
  xMax := 250
  yMin := 0
  yMax := 250
  zMin := 650
  zMax := 1000

/-- `tableINetwork` satisfies all positivity and box-consistency conditions of `IsWellPosed`. -/
theorem tableINetwork_isWellPosed : tableINetwork.IsWellPosed where
  nonempty_users := inferInstance
  energy_pos := fun _ ↦ by norm_num [tableINetwork]
  maxPower_pos := by norm_num [tableINetwork]
  dataRate_pos := by norm_num [tableINetwork]
  bandwidth_pos := by norm_num [tableINetwork]
  noisePower_pos := by norm_num [tableINetwork]
  frequency_pos := by norm_num [tableINetwork]
  speedOfLight_pos := by norm_num [tableINetwork]
  minDuration_pos := by norm_num [tableINetwork]
  zMin_pos := by norm_num [tableINetwork]
  zMin_le_zMax := by norm_num [tableINetwork]
  xMin_le_xMax := by norm_num [tableINetwork]
  yMin_le_yMax := by norm_num [tableINetwork]

/-- Table I satisfies the Theorem 2 altitude concavity condition `√3 d_max < z_min` for a
`250 m × 250 m` square (`d_max = 250 √2 m`, `√3 · 250 √2 ≈ 612.37 m < 650 m`). -/
theorem tableINetwork_altitude_condition :
    Real.sqrt 3 * (250 * Real.sqrt 2) < tableINetwork.zMin := by
  have hlhs_nonneg : 0 ≤ Real.sqrt 3 * (250 * Real.sqrt 2) := by positivity
  have hsq : (Real.sqrt 3 * (250 * Real.sqrt 2)) ^ 2 = 375000 := by
    calc (Real.sqrt 3 * (250 * Real.sqrt 2)) ^ 2
        = (Real.sqrt 3) ^ 2 * 250 ^ 2 * (Real.sqrt 2) ^ 2 := by ring
      _ = 3 * 250 ^ 2 * 2 := by
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      _ = 375000 := by norm_num
  have hz : tableINetwork.zMin = 650 := rfl
  rw [hz]
  nlinarith

/-- Under the literal Table I constants (`P_max = 0.5` W, `N = 10^{-14}` W, `R = 4` Mbps,
`B = 50` MHz, `f = 4` GHz, `z_min = 650` m), `K · d_i^2 ≥ K · 650^2 > 7.08 W > P_max`, so
constraint (4.a) has no feasible 3D placement. -/
theorem tableINetwork_not_isFeasible3D (u : EuclideanSpace ℝ (Fin 3)) (τ : Fin 200 → ℝ) :
    ¬ tableINetwork.IsFeasible3D u τ := by
  rintro ⟨h4a, _, _, _, _, hz⟩
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hfreq_val : 4 * Real.pi * tableINetwork.frequency / tableINetwork.speedOfLight =
      (160 / 3) * Real.pi := by
    dsimp [tableINetwork]
    ring
  have hfreq_gt : (160 : ℝ) <
      4 * Real.pi * tableINetwork.frequency / tableINetwork.speedOfLight := by
    rw [hfreq_val]
    linarith
  have hexp : tableINetwork.dataRate * (Fintype.card (Fin 200) : ℝ) / tableINetwork.bandwidth =
      (16 : ℕ) := by
    norm_num [tableINetwork]
  have hK_gt : (65535 : ℝ) * 1e-14 * 160 ^ 2 < tableINetwork.pathLossFactor := by
    rw [UAVPlacementNetwork.pathLossFactor_def, hexp, Real.rpow_natCast]
    have hnoise : tableINetwork.noisePower = 1e-14 := rfl
    rw [hnoise]
    have hsq : (160 : ℝ) ^ 2 <
        (4 * Real.pi * tableINetwork.frequency / tableINetwork.speedOfLight) ^ 2 := by
      nlinarith
    nlinarith
  have hd_ge : (650 : ℝ) ^ 2 ≤ uavDistance3D u (tableINetwork.userPos 0) ^ 2 := by
    rw [uavDistance3D_sq]
    have hz_ge : (650 : ℝ) ≤ u 2 := hz.1
    nlinarith [sq_nonneg (u 0 - tableINetwork.userPos 0 0),
      sq_nonneg (u 1 - tableINetwork.userPos 0 1)]
  have hp0 := h4a 0
  rw [tableINetwork.requiredTransmitPower_freeSpacePathLoss] at hp0
  have hmax : tableINetwork.maxPower = 0.5 := rfl
  nlinarith [tableINetwork.pathLossFactor_pos tableINetwork_isWellPosed]

/-- Feasible Table I parameter instance with `P_max = 15` W and `E_i = 18000` J (within Table I's
interval `[4500, 18000]`), where at `(125, 125, 650)` we have `K d_i^2 ≤ 8.35 W`
(`≤ 13.54 W` under the coarse `π < 4` bound) `< 15 = min P_max (E_i / τ_th)`. -/
@[expose] noncomputable def tableIFeasibleNetwork : UAVPlacementNetwork (Fin 200) :=
  { tableINetwork with maxPower := 15, energy := fun _ ↦ 18000 }

/-- `tableIFeasibleNetwork` is well-posed. -/
theorem tableIFeasibleNetwork_isWellPosed : tableIFeasibleNetwork.IsWellPosed :=
  { tableINetwork_isWellPosed with
    energy_pos := fun _ ↦ by norm_num [tableIFeasibleNetwork]
    maxPower_pos := by norm_num [tableIFeasibleNetwork] }

/-- `tableIFeasibleNetwork` satisfies `√3 d_max < z_min`. -/
theorem tableIFeasibleNetwork_altitude_condition :
    Real.sqrt 3 * (250 * Real.sqrt 2) < tableIFeasibleNetwork.zMin :=
  tableINetwork_altitude_condition

/-- Non-vacuity witness at the center `(125, 125, 650)` of `[0, 250] × [0, 250]` for
`tableIFeasibleNetwork`, proved via `exists_feasible_durations_iff` and `π < 4`. -/
theorem tableIFeasibleNetwork_center_feasible :
    ∃ τ, tableIFeasibleNetwork.IsFeasible3D
      (lift2DWithZ (WithLp.toLp 2 ![125, 125]) tableIFeasibleNetwork.zMin) τ := by
  rw [tableIFeasibleNetwork.exists_feasible_durations_iff tableIFeasibleNetwork_isWellPosed]
  refine ⟨fun i ↦ ?_,
    ⟨by norm_num [tableIFeasibleNetwork, tableINetwork],
      by norm_num [tableIFeasibleNetwork, tableINetwork]⟩,
    ⟨by norm_num [tableIFeasibleNetwork, tableINetwork],
      by norm_num [tableIFeasibleNetwork, tableINetwork]⟩⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hfreq_val :
      4 * Real.pi * tableIFeasibleNetwork.frequency / tableIFeasibleNetwork.speedOfLight =
        (160 / 3) * Real.pi := by
    dsimp [tableIFeasibleNetwork, tableINetwork]
    ring
  have hfreq_nonneg : 0 ≤
      4 * Real.pi * tableIFeasibleNetwork.frequency / tableIFeasibleNetwork.speedOfLight := by
    rw [hfreq_val]
    positivity
  have hfreq_lt :
      4 * Real.pi * tableIFeasibleNetwork.frequency / tableIFeasibleNetwork.speedOfLight <
        640 / 3 := by
    rw [hfreq_val]
    linarith
  have hexp :
      tableIFeasibleNetwork.dataRate * (Fintype.card (Fin 200) : ℝ) /
        tableIFeasibleNetwork.bandwidth = (16 : ℕ) := by
    norm_num [tableIFeasibleNetwork, tableINetwork]
  have hK_le :
      tableIFeasibleNetwork.pathLossFactor ≤ (65535 : ℝ) * (1 / 10 ^ 14) * (640 / 3) ^ 2 := by
    rw [UAVPlacementNetwork.pathLossFactor_def, hexp, Real.rpow_natCast]
    have hnoise : tableIFeasibleNetwork.noisePower = 1 / 10 ^ 14 := by
      norm_num [tableIFeasibleNetwork, tableINetwork]
    rw [hnoise]
    have hsq :
        (4 * Real.pi * tableIFeasibleNetwork.frequency / tableIFeasibleNetwork.speedOfLight) ^ 2 ≤
          (640 / 3) ^ 2 := by
      nlinarith
    nlinarith
  have hbox := tableIUserPos_mem_box i
  have hd_le : uavDistanceAtZ tableIFeasibleNetwork.zMin (WithLp.toLp 2 ![125, 125])
      (tableIFeasibleNetwork.userPos i) ^ 2 ≤ 453750 := by
    rw [uavDistanceAtZ_sq]
    have hz : tableIFeasibleNetwork.zMin = 650 := rfl
    have hupos : tableIFeasibleNetwork.userPos i = tableIUserPos i := rfl
    rw [hz, hupos]
    change (125 - tableIUserPos i 0) ^ 2 + (125 - tableIUserPos i 1) ^ 2 + 650 ^ 2 ≤ 453750
    nlinarith [hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2]
  have hmin : min tableIFeasibleNetwork.maxPower
      (tableIFeasibleNetwork.energy i / tableIFeasibleNetwork.minDuration) = 15 := by
    norm_num [tableIFeasibleNetwork, tableINetwork]
  rw [hmin]
  have hK_pos : 0 < tableIFeasibleNetwork.pathLossFactor :=
    tableIFeasibleNetwork.pathLossFactor_pos tableIFeasibleNetwork_isWellPosed
  have hd_nonneg : 0 ≤ uavDistanceAtZ tableIFeasibleNetwork.zMin (WithLp.toLp 2 ![125, 125])
      (tableIFeasibleNetwork.userPos i) ^ 2 := sq_nonneg _
  calc tableIFeasibleNetwork.pathLossFactor *
        uavDistanceAtZ tableIFeasibleNetwork.zMin (WithLp.toLp 2 ![125, 125])
          (tableIFeasibleNetwork.userPos i) ^ 2
      ≤ ((65535 : ℝ) * (1 / 10 ^ 14) * (640 / 3) ^ 2) * 453750 :=
        mul_le_mul hK_le hd_le hd_nonneg (by positivity)
    _ ≤ 15 := by norm_num

end Papers.arxiv_1804_02144
