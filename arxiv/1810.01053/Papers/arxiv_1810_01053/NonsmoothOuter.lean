module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Cong Fang, Wotao Yin, Zhouchen
   Lin, "Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters",
   arXiv:1810.01053 (updated 2020-08-18), https://arxiv.org/abs/1810.01053. Original paper
   copyright (c) 2018-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_1810_01053.SupportingLemmas

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Nonsmooth Outer Loop, Proximal Reduction, and Subgradient-Sliding Trajectories for APM

Formalizes the nonsmooth consensus reformulation, outer extrapolated penalty-gradient procedure,
proximal-operator subproblem characterization (together with a counterexample to the unscaled
proximal formula), subgradient-sliding inner step and trajectories, and outer anchor and
Lagrangian-gap step inequalities from `APM.tex` (Huan Li, Cong Fang, Wotao Yin, and Zhouchen Lin,
*Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters*, arXiv:1810.01053).

## Main declarations

- **Reformulation & outer procedure**:
  `gossipSqrt_mul_eq_zero_iff_exists_consensusMat`,
  `isMinOn_distAvgObj_iff_isMinOn_gossipSqrt_ker`,
  `apmExtrap`, `apmSmoothPenGrad`, `apmSmoothPenGrad_eq_one_sub`, `agentRow_apmSmoothPenGrad`,
  `apmProxSubproblemObj`.
- **Proximal characterization & unscaled-prox counterexample**:
  `apmProxSubproblemObj_isMinOn_proximalMap`, `isGossipWeightMatrix_two_agent_uniform`,
  `apm_eq12_unscaled_prox_counterexample`.
- **Subgradient-sliding inner step & trajectories**:
  `apmInnerStep`, `apmInnerStep_opt_eq`, `isMinOn_apmInnerStep_iff`,
  `isMinOn_agentRow_apmInnerStep_iff`, `apmAnchor`, `apmAuxV`,
  `IsAPMRawTrajectory`, `IsAPMTrajectory`, `apmTrajectory`, `isAPMTrajectory_apmTrajectory`,
  `exists_isAPMTrajectory`, `exists_isAPMRawTrajectory`.
- **Extrapolation-anchor identities & Lagrangian-gap step bound**:
  `apmExtrap_anchor_eq`, `apmAnchor_step_eq`, `apmAuxV_sub_eq`, `apmTheta_recurrence_iff`,
  `nonsmoothLagGap`, `nonsmoothLagGap_step_le`.

## Source correspondence

Read against `APM.tex`:
- Reformulated problem `(10)` (line 764):
  `gossipSqrt_mul_eq_zero_iff_exists_consensusMat`,
  `isMinOn_distAvgObj_iff_isMinOn_gossipSqrt_ker`.
- Outer procedure `(11a)`–`(11c)` (lines 771–773):
  `apmExtrap`, `apmSmoothPenGrad`, `apmSmoothPenGrad_eq_one_sub`, `agentRow_apmSmoothPenGrad`,
  `apmProxSubproblemObj`.
- Closed-form proximal reduction `(12)` (lines 777–782):
  `apm_eq12_unscaled_prox_counterexample`, `apmProxSubproblemObj_isMinOn_proximalMap`.
- Algorithm 2 (lines 788–809) & optimality Eq. `(31)` (lines 1373–1378):
  `apmInnerStep`, `apmInnerStep_opt_eq`, `isMinOn_apmInnerStep_iff`,
  `isMinOn_agentRow_apmInnerStep_iff`, `IsAPMRawTrajectory`, `IsAPMTrajectory`, `apmTrajectory`,
  `exists_isAPMTrajectory`, `exists_isAPMRawTrajectory`.
- Lemma 10 (Eq. `(25)`, lines 1282–1290), `v^{k,t}` (Eq. `(26)`, line 1293), & weight schedule
  (Lemma 11, line 1304):
  `apmAnchor`, `apmAuxV`, `apmExtrap_anchor_eq`, `apmAnchor_step_eq`, `apmAuxV_sub_eq`,
  `apmTheta_recurrence_iff`.
- Lemma 12 (Eq. `(29)`, lines 1314–1358):
  `nonsmoothLagGap`, `nonsmoothLagGap_step_le`.

## Formalization notes

In `APM.tex` line 777, `\mathrm{Prox}_h(z)` is defined with unit proximal step size `1`
(`\arg\min_x h(x) + \frac{1}{2} ‖x - z‖^2`), and Eq. `(12)` (line 780) writes
`x^{k+1} = \mathrm{Prox}_h(y^k - (L + β₀ / ϑ_k)⁻¹ s^k)` without scaling `h` by
`τ = (L + β₀ / ϑ_k)⁻¹`, witnessed by `apm_eq12_unscaled_prox_counterexample` and repaired by
`apmProxSubproblemObj_isMinOn_proximalMap`.
-/

public section

noncomputable section

open Filter Optimization Set Topology
open scoped NNReal Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### 1. Nonsmooth Consensus Reformulation and Outer Penalty-Gradient Procedure -/

section OuterProcedure

/-- Under `IsGossipWeightMatrix G W hm`, the linear constraint `gossipSqrt W * x = 0` holds if
and only if `x` is a consensus matrix `consensusMat m u` with identical agent rows. -/
theorem gossipSqrt_mul_eq_zero_iff_exists_consensusMat {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    gossipSqrt W * x = 0 ↔ ∃ u, x = consensusMat m u := by
  have hm0 : 0 < m := by omega
  rw [gossipSqrt_mul_eq_zero_iff hg x, consensusProjMatrix_mul_eq_zero_iff hm0 x]

/-- Equivalence between global optimality for the distributed average composite objective and
constrained optimality for `aggTotalObj f h` on `{x | gossipSqrt W * x = 0}`. -/
theorem isMinOn_distAvgObj_iff_isMinOn_gossipSqrt_ker {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar₀ : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (distAvgObj (fun i u ↦ f i u + h i u)) Set.univ xStar₀ ↔
      IsMinOn (aggTotalObj f h) {x | gossipSqrt W * x = 0} (consensusMat m xStar₀) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [isMinOn_univ_iff, isMinOn_iff]
  constructor
  · intro hmin x hx
    obtain ⟨u, rfl⟩ := (gossipSqrt_mul_eq_zero_iff_exists_consensusMat hg x).mp hx
    have hle := hmin u
    rw [distAvgObj_eq_inv_mul_aggTotalObj_consensusMat,
      distAvgObj_eq_inv_mul_aggTotalObj_consensusMat] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr hm_pos)
  · intro hmin u
    rw [distAvgObj_eq_inv_mul_aggTotalObj_consensusMat,
      distAvgObj_eq_inv_mul_aggTotalObj_consensusMat]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
    exact hmin (consensusMat m u) (gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix u)

/-- Outer extrapolation sequence `y^k` for the nonsmooth accelerated penalty method, initialized
with `y^0 = x^0` (`x^{-1} = x^0`) and
`y^{k+1} = x^{k+1} + (θ_{k+1} (1 - θ_k) / θ_k) (x^{k+1} - x^k)`. -/
def apmExtrap {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => x 0
  | k + 1 => x (k + 1) + (θ (k + 1) * (1 - θ k) / θ k) • (x (k + 1) - x k)

theorem apmExtrap_def {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmExtrap θ x k =
      match k with
      | 0 => x 0
      | k + 1 => x (k + 1) + (θ (k + 1) * (1 - θ k) / θ k) • (x (k + 1) - x k) := by
  cases k <;> rfl

@[simp, grind =]
theorem apmExtrap_zero {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    apmExtrap θ x 0 = x 0 := by rfl

@[simp, grind =]
theorem apmExtrap_succ {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmExtrap θ x (k + 1) =
      x (k + 1) + (θ (k + 1) * (1 - θ k) / θ k) • (x (k + 1) - x k) := by rfl

/-- Agentwise formula for the extrapolated iterate `apmExtrap θ x (k + 1)`. -/
theorem agentRow_apmExtrap_succ {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (i : Fin m) :
    agentRow (apmExtrap θ x (k + 1)) i =
      agentRow (x (k + 1)) i +
        (θ (k + 1) * (1 - θ k) / θ k) • (agentRow (x (k + 1)) i - agentRow (x k) i) := by
  simp [apmExtrap_succ]

/-- Penalized smooth gradient `s = ∇f(y) + (β₀ / ϑ) U² y` at an extrapolated matrix `y`. -/
def apmSmoothPenGrad {m n : ℕ} (β₀ ϑ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  aggSmoothGrad g y + (β₀ / ϑ) • (gossipSqrt W * (gossipSqrt W * y))

theorem apmSmoothPenGrad_def {m n : ℕ} (β₀ ϑ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    apmSmoothPenGrad β₀ ϑ W g =
      fun y ↦ aggSmoothGrad g y + (β₀ / ϑ) • (gossipSqrt W * (gossipSqrt W * y)) := by rfl

@[simp, grind =]
theorem apmSmoothPenGrad_apply {m n : ℕ} (β₀ ϑ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) :
    apmSmoothPenGrad β₀ ϑ W g y =
      aggSmoothGrad g y + (β₀ / ϑ) • (gossipSqrt W * (gossipSqrt W * y)) := by rfl

/-- Under `IsNetworkWeightMatrix G W`, `U² = 1 - W`, so `apmSmoothPenGrad` simplifies to
`aggSmoothGrad g y + (β₀ / ϑ) • ((1 - W) * y)`. -/
theorem apmSmoothPenGrad_eq_one_sub {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) (β₀ ϑ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) :
    apmSmoothPenGrad β₀ ϑ W g y = aggSmoothGrad g y + (β₀ / ϑ) • ((1 - W) * y) := by
  rw [apmSmoothPenGrad_apply, ← Matrix.mul_assoc, gossipSqrt_mul_self hnet]

/-- Decentralized agentwise gossip formula for `apmSmoothPenGrad` under `IsNetworkWeightMatrix`. -/
theorem agentRow_apmSmoothPenGrad {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) (β₀ ϑ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow (apmSmoothPenGrad β₀ ϑ W g y) i =
      g i (agentRow y i) + (β₀ / ϑ) • (agentRow y i - ∑ j, W i j • agentRow y j) := by
  rw [apmSmoothPenGrad_eq_one_sub hnet, Matrix.sub_mul, Matrix.one_mul, agentRow_add,
    aggSmoothGrad_apply, agentRow_smul, agentRow_sub, agentRow_mul]

/-- Composite proximal subproblem objective
`x ↦ h(x) + ⟪s, x⟫_ℝ + (L / 2 + β₀ / (2 * ϑ)) * ‖x - y‖ ^ 2`. -/
def apmProxSubproblemObj {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (s y : Matrix (Fin m) (Fin n) ℝ) (L β₀ ϑ : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  aggNonsmoothObj h x + ⟪s, x⟫_ℝ + (L / 2 + β₀ / (2 * ϑ)) * ‖x - y‖ ^ 2

theorem apmProxSubproblemObj_def {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (s y : Matrix (Fin m) (Fin n) ℝ) (L β₀ ϑ : ℝ) :
    apmProxSubproblemObj h s y L β₀ ϑ =
      fun x ↦ aggNonsmoothObj h x + ⟪s, x⟫_ℝ + (L / 2 + β₀ / (2 * ϑ)) * ‖x - y‖ ^ 2 := by rfl

@[simp, grind =]
theorem apmProxSubproblemObj_apply {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (s y : Matrix (Fin m) (Fin n) ℝ) (L β₀ ϑ : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    apmProxSubproblemObj h s y L β₀ ϑ x =
      aggNonsmoothObj h x + ⟪s, x⟫_ℝ + (L / 2 + β₀ / (2 * ϑ)) * ‖x - y‖ ^ 2 := by rfl

end OuterProcedure

/-! ### 2. Scaled Proximal Characterization and Unscaled-Proximal Counterexample -/

section ProximalReduction

private lemma frobenius_inner_smul_left {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪c • x, y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, inner_smul_left, conj_trivial, matrixPiLpEquiv_inner]

private lemma frobenius_inner_smul_right {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪x, c • y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, inner_smul_right, matrixPiLpEquiv_inner]

private lemma frobenius_smul_eq {m n : ℕ} (c : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    @SMul.smul ℝ (Matrix (Fin m) (Fin n) ℝ)
      (@SMulZeroClass.toSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@DistribSMul.toSMulZeroClass ℝ (Matrix (Fin m) (Fin n) ℝ) _
          (@DistribMulAction.toDistribSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
            (@Module.toDistribMulAction ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
              (@NormedSpace.toModule ℝ (Matrix (Fin m) (Fin n) ℝ) _
                Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
                Matrix.frobeniusInnerProductSpace.toNormedSpace)))))
      c x = c • x := by
  have h1 : ∀ w, ⟪@SMul.smul ℝ (Matrix (Fin m) (Fin n) ℝ)
      (@SMulZeroClass.toSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@DistribSMul.toSMulZeroClass ℝ (Matrix (Fin m) (Fin n) ℝ) _
          (@DistribMulAction.toDistribSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
            (@Module.toDistribMulAction ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
              (@NormedSpace.toModule ℝ (Matrix (Fin m) (Fin n) ℝ) _
                Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
                Matrix.frobeniusInnerProductSpace.toNormedSpace))))) c x, w⟫_ℝ = c * ⟪x, w⟫_ℝ :=
    fun w ↦ by
      have hi := @inner_smul_left ℝ (Matrix (Fin m) (Fin n) ℝ) Real.instRCLike
        Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
        Matrix.frobeniusInnerProductSpace x w c
      rw [conj_trivial] at hi
      exact hi
  let diff := @SMul.smul ℝ (Matrix (Fin m) (Fin n) ℝ)
    (@SMulZeroClass.toSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
      (@DistribSMul.toSMulZeroClass ℝ (Matrix (Fin m) (Fin n) ℝ) _
        (@DistribMulAction.toDistribSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
          (@Module.toDistribMulAction ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
            (@NormedSpace.toModule ℝ (Matrix (Fin m) (Fin n) ℝ) _
              Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
              Matrix.frobeniusInnerProductSpace.toNormedSpace))))) c x - c • x
  have h0 : ⟪diff, diff⟫_ℝ = 0 := by
    dsimp only [diff]
    rw [inner_sub_left, h1, frobenius_inner_smul_left, sub_self]
  have hd0 : diff = 0 := inner_self_eq_zero.mp h0
  exact sub_eq_zero.mp hd0

private lemma continuous_aggNonsmoothObj {m n : ℕ} {M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsConvexLipschitzFamily M h) :
    Continuous (aggNonsmoothObj h) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  let C : ℝ := max (Real.sqrt m * M) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have hle := aggNonsmoothObj_lipschitz hh x y
  have hMC : (Real.sqrt m * M) * ‖y - x‖ ≤ C * ‖y - x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hlt : C * ‖y - x‖ < ε := by
    have := mul_lt_mul_of_pos_left hy hC_pos
    rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
  exact (hle.trans hMC).trans_lt hlt

/-- Exact proximal characterization of `apmProxSubproblemObj`: when `0 < L + β₀ / ϑ` and
`IsConvexLipschitzFamily M h`, `x` globally minimizes `apmProxSubproblemObj h s y L β₀ ϑ` if and
only if `x` equals the Hilbert proximal point `TauCeti.proximalMap` of `aggNonsmoothObj h` with
step size `τ = Real.toNNReal (L + β₀ / ϑ)⁻¹` at `y - (L + β₀ / ϑ)⁻¹ • s`. -/
theorem apmProxSubproblemObj_isMinOn_proximalMap {m n : ℕ} {M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsConvexLipschitzFamily M h)
    (s y : Matrix (Fin m) (Fin n) ℝ) {L β₀ ϑ : ℝ} (hden : 0 < L + β₀ / ϑ) :
    let τ : ℝ≥0 := Real.toNNReal (L + β₀ / ϑ)⁻¹
    let xNext := TauCeti.proximalMap (fun x ↦ (aggNonsmoothObj h x : EReal)) τ
      (y - (L + β₀ / ϑ)⁻¹ • s)
    (∀ x, apmProxSubproblemObj h s y L β₀ ϑ xNext + (L / 2 + β₀ / (2 * ϑ)) * ‖x - xNext‖ ^ 2 ≤
      apmProxSubproblemObj h s y L β₀ ϑ x) ∧
      ∀ x, IsMinOn (apmProxSubproblemObj h s y L β₀ ϑ) Set.univ x ↔ x = xNext := by
  dsimp only
  let α : ℝ := L + β₀ / ϑ
  have hα_pos : 0 < α := hden
  have hα_ne : α ≠ 0 := hα_pos.ne'
  let τ : ℝ≥0 := Real.toNNReal α⁻¹
  have hτ_coe : (τ : ℝ) = α⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hα_pos.le)
  have hτ_pos : 0 < τ := NNReal.coe_pos.mp (by rw [hτ_coe]; exact inv_pos.mpr hα_pos)
  let φ : Matrix (Fin m) (Fin n) ℝ → EReal := fun x ↦ (aggNonsmoothObj h x : EReal)
  let z : Matrix (Fin m) (Fin n) ℝ := y - α⁻¹ • s
  let xNext : Matrix (Fin m) (Fin n) ℝ := TauCeti.proximalMap φ τ z
  have hcpl : @CompleteSpace (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace :=
    ((matrixPiLpEquiv m n).isometry.isUniformInducing.completeSpace_congr
      (matrixPiLpEquiv m n).surjective).mpr inferInstance
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe (aggNonsmoothObj h)
  have hconv : @Convex ℝ (Matrix (Fin m) (Fin n) ℝ × ℝ) Real.semiring Real.partialOrder
      Prod.instAddCommMonoid
      (@Prod.instSMul ℝ (Matrix (Fin m) (Fin n) ℝ) ℝ
        (@SMulZeroClass.toSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _
          (@DistribSMul.toSMulZeroClass ℝ (Matrix (Fin m) (Fin n) ℝ) _
            (@DistribMulAction.toDistribSMul ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
              (@Module.toDistribMulAction ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
                (@NormedSpace.toModule ℝ (Matrix (Fin m) (Fin n) ℝ) _
                  Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
                  Matrix.frobeniusInnerProductSpace.toNormedSpace)))))
        instSMulOfMul)
      {p | φ p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    rw [Set.mem_ofPred_eq]
    dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    dsimp only [HSMul.hSMul]
    rw [frobenius_smul_eq a p.1, frobenius_smul_eq b q.1]
    have hp' : aggNonsmoothObj h p.1 ≤ p.2 := EReal.coe_le_coe_iff.mp hp
    have hq' : aggNonsmoothObj h q.1 ≤ q.2 := EReal.coe_le_coe_iff.mp hq
    have hc := (convexOn_aggNonsmoothObj hh).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hc
    exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (continuous_aggNonsmoothObj hh)).lowerSemicontinuous
  have hcoeff : L / 2 + β₀ / (2 * ϑ) = α / 2 := by dsimp [α]; ring
  have hdiv_eq : ∀ u : Matrix (Fin m) (Fin n) ℝ, ‖u‖ ^ 2 / (2 * (τ : ℝ)) = (α / 2) * ‖u‖ ^ 2 := by
    intro u
    rw [hτ_coe]
    field_simp [hα_ne]
  have hobj_eq : ∀ x : Matrix (Fin m) (Fin n) ℝ,
      apmProxSubproblemObj h s y L β₀ ϑ x =
        aggNonsmoothObj h x + ‖z - x‖ ^ 2 / (2 * (τ : ℝ)) +
          (⟪s, y⟫_ℝ - ‖s‖ ^ 2 / (2 * α)) := by
    intro x
    rw [apmProxSubproblemObj_apply, hcoeff, hdiv_eq]
    have hzx : z - x = -((x - y) + α⁻¹ • s) := by dsimp [z]; abel
    have hsq : ‖z - x‖ ^ 2 =
        ‖x - y‖ ^ 2 + 2 * α⁻¹ * ⟪x - y, s⟫_ℝ + (α⁻¹) ^ 2 * ‖s‖ ^ 2 := by
      rw [hzx, norm_neg, norm_add_sq_real, frobenius_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hin : ⟪x - y, s⟫_ℝ = ⟪s, x⟫_ℝ - ⟪s, y⟫_ℝ := by
      rw [real_inner_comm, inner_sub_right]
    rw [hsq, hin]
    field_simp [hα_ne]
    ring
  have hstrong : ∀ x : Matrix (Fin m) (Fin n) ℝ,
      apmProxSubproblemObj h s y L β₀ ϑ xNext + (L / 2 + β₀ / (2 * ϑ)) * ‖x - xNext‖ ^ 2 ≤
        apmProxSubproblemObj h s y L β₀ ϑ x := by
    intro x
    have hprox := @TauCeti.moreauEnvelope_add_div_le_toReal_add_div (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace hcpl φ τ
      hφ hconv hlsc hτ_pos z x (EReal.coe_ne_top (aggNonsmoothObj h x))
    have henv := @TauCeti.moreauEnvelope_eq_toReal_add_div (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace hcpl φ τ
      hφ hconv hlsc hτ_pos z
    rw [henv] at hprox
    simp only [φ, EReal.toReal_coe] at hprox
    change apmProxSubproblemObj h s y L β₀ ϑ xNext + (L / 2 + β₀ / (2 * ϑ)) * ‖x - xNext‖ ^ 2 ≤
      apmProxSubproblemObj h s y L β₀ ϑ x
    rw [hobj_eq xNext, hobj_eq x, hcoeff, ← hdiv_eq (x - xNext)]
    linarith
  refine ⟨hstrong, fun x ↦ ⟨fun hmin ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hle : apmProxSubproblemObj h s y L β₀ ϑ x ≤ apmProxSubproblemObj h s y L β₀ ϑ xNext :=
      hmin (mem_univ xNext)
    have hsq0 : (α / 2) * ‖x - xNext‖ ^ 2 ≤ 0 := by
      have h1 := hstrong x
      rw [hcoeff] at h1
      linarith
    have hnorm0 : ‖x - xNext‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq0 (half_pos hα_pos)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hnorm0 (sq_nonneg _))))
  · subst hx
    rw [isMinOn_univ_iff]
    intro w
    have hnn : 0 ≤ (L / 2 + β₀ / (2 * ϑ)) * ‖w - xNext‖ ^ 2 := by
      rw [hcoeff]; positivity
    linarith [hstrong w]

/-- The uniform two-agent averaging matrix `W = (1 / 2) • 1` on the complete graph `⊤` satisfies
`IsGossipWeightMatrix` with `secondSingularValue = 0`. -/
theorem isGossipWeightMatrix_two_agent_uniform :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    ∃ hg : IsGossipWeightMatrix G W (by decide),
      secondSingularValue hg.isNetworkWeightMatrix.1 (by decide) = 0 := by
  dsimp only
  let G : SimpleGraph (Fin 2) := ⊤
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  have hsym : W.IsSymm := by ext i j; simp [W]
  have hWh : W.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hsupp : ∀ i j, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W, G]
  have hpsd : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ W := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hWh fun z ↦ ?_
    rw [star_trivial]
    have hq : z ⬝ᵥ (W *ᵥ z) = (1 / 2 : ℝ) * (z 0 + z 1) ^ 2 := by
      simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]; positivity
  have hle1 : W ≤ 1 := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub hWh) fun z ↦ ?_
    rw [star_trivial]
    have hq : z ⬝ᵥ ((1 - W) *ᵥ z) = (1 / 2 : ℝ) * (z 0 - z 1) ^ 2 := by
      simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]; positivity
  have hone : W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct]
  have hnet : IsNetworkWeightMatrix G W := ⟨hsym, hsupp, hpsd, hle1, hone⟩
  have hnonneg : ∀ i j, 0 ≤ W i j := fun i j ↦ by simp [W]
  have hg : IsGossipWeightMatrix G W (by decide) :=
    isGossipWeightMatrix_of_nonneg (by decide) SimpleGraph.connected_top hnet hnonneg
  refine ⟨hg, ?_⟩
  have hnonneg_s2 : 0 ≤ secondSingularValue hg.isNetworkWeightMatrix.1 (by decide) :=
    secondSingularValue_nonneg hg.isNetworkWeightMatrix (by decide)
  by_contra hne
  have hpos_s2 : 0 < secondSingularValue hg.isNetworkWeightMatrix.1 (by decide) :=
    lt_of_le_of_ne hnonneg_s2 (Ne.symm hne)
  let hWh' := Matrix.isHermitian_iff_isSymm.mpr hg.isNetworkWeightMatrix.1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let v : Fin 2 → ℝ := ⇑(hWh'.eigenvectorBasis (e ⟨1, by simp⟩))
  have heig : hWh'.eigenvalues (e ⟨1, by simp⟩) =
      secondSingularValue hg.isNetworkWeightMatrix.1 (by decide) := by
    rw [secondSingularValue_def]
    exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh' ⟨1, by simp⟩
  have hWv : W *ᵥ v = (secondSingularValue hg.isNetworkWeightMatrix.1 (by decide)) • v := by
    rw [← heig]
    exact hWh'.mulVec_eigenvectorBasis (e ⟨1, by simp⟩)
  have hW_idem : W * W = W := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply]
  have hWWv : W *ᵥ (W *ᵥ v) = W *ᵥ v := by rw [Matrix.mulVec_mulVec, hW_idem]
  rw [hWv, Matrix.mulVec_smul, hWv] at hWWv
  have hvn : v ⬝ᵥ v = 1 := by
    have h := hWh'.eigenvectorBasis.inner_eq_one (e ⟨1, by simp⟩)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hdot := congrArg (v ⬝ᵥ ·) hWWv
  simp only [dotProduct_smul, smul_eq_mul, hvn, mul_one] at hdot
  have hs_lt1 := hg.secondSingularValue_lt_one
  nlinarith

/-- Counterexample to the unscaled closed-form proximal step: for `m = 2, n = 1`, `h_i(u) = ‖u‖`,
`f_i = 0`, `L = 1, β₀ = 2, ϑ = 1`, and `y = consensusMat 2 (WithLp.toLp 2 ![2])`, the unique global
minimizer of `apmProxSubproblemObj` is `consensusMat 2 (WithLp.toLp 2 ![5 / 3])`, whereas the
unit-step proximal point `TauCeti.proximalMap _ 1 (y - (L + β₀ / ϑ)⁻¹ • s)` equals
`consensusMat 2 (WithLp.toLp 2 ![1])`. -/
theorem apm_eq12_unscaled_prox_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
    let L : ℝ := 1
    let β₀ : ℝ := 2
    let ϑ : ℝ := 1
    let y : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![2])
    let s : Matrix (Fin 2) (Fin 1) ℝ := apmSmoothPenGrad β₀ ϑ W g y
    let xOpt : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![5 / 3])
    let xUnscaled : Matrix (Fin 2) (Fin 1) ℝ :=
      TauCeti.proximalMap (fun x ↦ (aggNonsmoothObj h x : EReal)) 1 (y - (L + β₀ / ϑ)⁻¹ • s)
    IsGossipWeightMatrix G W (by decide) ∧
      IsSmoothStronglyConvexFamily 0 L f g ∧
      IsConvexLipschitzFamily 1 h ∧
      (∀ x, IsMinOn (apmProxSubproblemObj h s y L β₀ ϑ) Set.univ x ↔ x = xOpt) ∧
      xUnscaled = consensusMat 2 (WithLp.toLp 2 ![1]) ∧
      xUnscaled ≠ xOpt := by
  dsimp only
  obtain ⟨hg, _⟩ := isGossipWeightMatrix_two_agent_uniform
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
  let y : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![2])
  let s : Matrix (Fin 2) (Fin 1) ℝ := apmSmoothPenGrad 2 1 W g y
  let xOpt : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![5 / 3])
  let xOne : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![1])
  have hf : IsSmoothStronglyConvexFamily 0 1 f g := by
    refine ⟨le_rfl, zero_le_one, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [strongConvexOn_zero]; exact convexOn_const 0 convex_univ
    · refine ⟨zero_le_one, fun _ ↦ ?_, fun u v ↦ by simp [g]⟩
      simpa [f, g] using hasFDerivAt_const (0 : ℝ) _
  have hh : IsConvexLipschitzFamily 1 h :=
    ⟨zero_le_one, fun _ ↦ convexOn_norm convex_univ,
      fun _ u v ↦ by simpa [h] using abs_norm_sub_norm_le v u⟩
  have hs0 : s = 0 := by
    dsimp [s]
    rw [apmSmoothPenGrad_apply, gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix,
      Matrix.mul_zero, smul_zero, add_zero]
    ext i j; simp [aggSmoothGrad_def, g]
  have h1d_norm : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u 0| := fun u ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have hmin_opt : IsMinOn (apmProxSubproblemObj h s y 1 2 1) Set.univ xOpt := by
    rw [isMinOn_univ_iff]
    intro x
    rw [apmProxSubproblemObj_apply, apmProxSubproblemObj_apply, hs0, inner_zero_left,
      inner_zero_left, add_zero, add_zero, frobenius_norm_sq_eq_sum_agentRow,
      frobenius_norm_sq_eq_sum_agentRow, aggNonsmoothObj_apply, aggNonsmoothObj_apply]
    simp only [Fin.sum_univ_two, h, agentRow_sub, h1d_norm, sq_abs, PiLp.sub_apply,
      agentRow_apply, y, xOpt, consensusMat_apply, Matrix.cons_val_zero]
    have hq : ∀ t : ℝ, |(5 / 3 : ℝ)| + (1 / 2 + 2 / (2 * 1)) * (5 / 3 - 2) ^ 2 ≤
        |t| + (1 / 2 + 2 / (2 * 1)) * (t - 2) ^ 2 := fun t ↦ by
      have ht : t ≤ |t| := le_abs_self t
      have hsq : 0 ≤ (t - 5 / 3) ^ 2 := sq_nonneg _
      have habs53 : |(5 / 3 : ℝ)| = 5 / 3 := abs_of_pos (by positivity)
      rw [habs53]; nlinarith
    linarith [hq (x 0 0), hq (x 1 0)]
  have hprox_opt := (apmProxSubproblemObj_isMinOn_proximalMap hh s y (L := 1) (β₀ := 2) (ϑ := 1)
    (by norm_num)).2
  have hxOpt_eq := (hprox_opt xOpt).mp hmin_opt
  have hmin_one : IsMinOn (apmProxSubproblemObj h 0 y 1 0 1) Set.univ xOne := by
    rw [isMinOn_univ_iff]
    intro x
    rw [apmProxSubproblemObj_apply, apmProxSubproblemObj_apply, inner_zero_left,
      inner_zero_left, add_zero, add_zero, frobenius_norm_sq_eq_sum_agentRow,
      frobenius_norm_sq_eq_sum_agentRow, aggNonsmoothObj_apply, aggNonsmoothObj_apply]
    simp only [Fin.sum_univ_two, h, agentRow_sub, h1d_norm, sq_abs, PiLp.sub_apply,
      agentRow_apply, y, xOne, consensusMat_apply, Matrix.cons_val_zero]
    have hq : ∀ t : ℝ, |(1 : ℝ)| + (1 / 2 + 0 / (2 * 1)) * (1 - 2) ^ 2 ≤
        |t| + (1 / 2 + 0 / (2 * 1)) * (t - 2) ^ 2 := fun t ↦ by
      have ht : t ≤ |t| := le_abs_self t
      have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
      norm_num; nlinarith
    linarith [hq (x 0 0), hq (x 1 0)]
  have hprox_one := ((apmProxSubproblemObj_isMinOn_proximalMap hh 0 y (L := 1) (β₀ := 0) (ϑ := 1)
    (by norm_num)).2 xOne).mp hmin_one
  have htau1 : Real.toNNReal (1 + (0 : ℝ) / 1)⁻¹ = 1 := by ext; simp
  have hUnscaled_eq :
      TauCeti.proximalMap (fun x ↦ (aggNonsmoothObj h x : EReal)) 1
        (y - (1 + (2 : ℝ) / 1)⁻¹ • s) = xOne := by
    rw [hs0, smul_zero, sub_zero]
    rw [htau1, smul_zero, sub_zero] at hprox_one
    exact hprox_one.symm
  refine ⟨hg, hf, hh, fun x ↦ ?_, hUnscaled_eq, ?_⟩
  · rw [hprox_opt x, ← hxOpt_eq]
  · rw [hUnscaled_eq]
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) heq
    change (1 : ℝ) = 5 / 3 at h00
    norm_num at h00

end ProximalReduction

/-! ### 3. Subgradient-Sliding Inner Step, Optimality, and Trajectories -/

section SlidingTrajectory

/-- Closed-form inner subgradient-sliding update
`zNext = (L + β₀ / ϑ + η⁻¹)⁻¹ • ((L + β₀ / ϑ) • y + η⁻¹ • zCurr - (gh + s))`. -/
def apmInnerStep {m n : ℕ} (L β₀ ϑ η : ℝ)
    (y s zCurr gh : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (L + β₀ / ϑ + η⁻¹)⁻¹ • ((L + β₀ / ϑ) • y + η⁻¹ • zCurr - (gh + s))

theorem apmInnerStep_def {m n : ℕ} (L β₀ ϑ η : ℝ)
    (y s zCurr gh : Matrix (Fin m) (Fin n) ℝ) :
    apmInnerStep L β₀ ϑ η y s zCurr gh =
      (L + β₀ / ϑ + η⁻¹)⁻¹ • ((L + β₀ / ϑ) • y + η⁻¹ • zCurr - (gh + s)) := by rfl

@[simp, grind =]
theorem agentRow_apmInnerStep {m n : ℕ} (L β₀ ϑ η : ℝ)
    (y s zCurr gh : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow (apmInnerStep L β₀ ϑ η y s zCurr gh) i =
      (L + β₀ / ϑ + η⁻¹)⁻¹ •
        ((L + β₀ / ϑ) • agentRow y i + η⁻¹ • agentRow zCurr i -
          (agentRow gh i + agentRow s i)) := by
  simp [apmInnerStep_def]

/-- Exact first-order optimality identity for `apmInnerStep`: whenever `L + β₀ / ϑ + η⁻¹ ≠ 0`,
`gh + s + (L + β₀ / ϑ) • (zNext - y) + η⁻¹ • (zNext - zCurr) = 0`. -/
theorem apmInnerStep_opt_eq {m n : ℕ} {L β₀ ϑ η : ℝ} (hden : L + β₀ / ϑ + η⁻¹ ≠ 0)
    (y s zCurr gh : Matrix (Fin m) (Fin n) ℝ) :
    let zNext := apmInnerStep L β₀ ϑ η y s zCurr gh
    gh + s + (L + β₀ / ϑ) • (zNext - y) + η⁻¹ • (zNext - zCurr) = 0 := by
  dsimp only
  let γ : ℝ := L + β₀ / ϑ + η⁻¹
  let zNext := apmInnerStep L β₀ ϑ η y s zCurr gh
  have hγz : γ • zNext = (L + β₀ / ϑ) • y + η⁻¹ • zCurr - (gh + s) := by
    dsimp [zNext]
    rw [apmInnerStep_def]
    exact smul_inv_smul₀ hden _
  have hsplit : gh + s + (L + β₀ / ϑ) • (zNext - y) + η⁻¹ • (zNext - zCurr) =
      gh + s + γ • zNext - ((L + β₀ / ϑ) • y + η⁻¹ • zCurr) := by
    ext i j
    simp [γ]
    ring
  rw [hsplit, hγz]
  abel

/-- Aggregate global optimality and uniqueness of `apmInnerStep` for the linearized quadratic
sliding subproblem when `0 ≤ L`, `0 < β₀`, `0 < ϑ`, and `0 < η`. -/
theorem isMinOn_apmInnerStep_iff {m n : ℕ} {L β₀ ϑ η : ℝ}
    (hL : 0 ≤ L) (hβ : 0 < β₀) (hϑ : 0 < ϑ) (hη : 0 < η)
    (y s zCurr gh z : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (fun w ↦ ⟪gh + s, w⟫_ℝ + (L / 2 + β₀ / (2 * ϑ)) * ‖w - y‖ ^ 2 +
        (1 / (2 * η)) * ‖w - zCurr‖ ^ 2) Set.univ z ↔
      z = apmInnerStep L β₀ ϑ η y s zCurr gh := by
  let γ : ℝ := L + β₀ / ϑ + η⁻¹
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let zNext := apmInnerStep L β₀ ϑ η y s zCurr gh
  have hopt := apmInnerStep_opt_eq hγ_pos.ne' y s zCurr gh
  let Q : Matrix (Fin m) (Fin n) ℝ → ℝ := fun w ↦
    ⟪gh + s, w⟫_ℝ + (L / 2 + β₀ / (2 * ϑ)) * ‖w - y‖ ^ 2 + (1 / (2 * η)) * ‖w - zCurr‖ ^ 2
  have hquad : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      Q w - Q zNext = (γ / 2) * ‖w - zNext‖ ^ 2 := by
    intro w
    dsimp [Q]
    have hwy : ‖w - y‖ ^ 2 =
        ‖zNext - y‖ ^ 2 + 2 * ⟪zNext - y, w - zNext⟫_ℝ + ‖w - zNext‖ ^ 2 := by
      rw [show w - y = (zNext - y) + (w - zNext) by abel, norm_add_sq_real]
    have hwz : ‖w - zCurr‖ ^ 2 =
        ‖zNext - zCurr‖ ^ 2 + 2 * ⟪zNext - zCurr, w - zNext⟫_ℝ + ‖w - zNext‖ ^ 2 := by
      rw [show w - zCurr = (zNext - zCurr) + (w - zNext) by abel, norm_add_sq_real]
    have hlin : ⟪gh + s, w⟫_ℝ - ⟪gh + s, zNext⟫_ℝ = ⟪gh, w - zNext⟫_ℝ + ⟪s, w - zNext⟫_ℝ := by
      rw [← inner_sub_right, inner_add_left]
    have hzero : ⟪gh + s + (L + β₀ / ϑ) • (zNext - y) + η⁻¹ • (zNext - zCurr),
        w - zNext⟫_ℝ = 0 := by
      rw [hopt, inner_zero_left]
    simp only [inner_add_left, frobenius_inner_smul_left] at hzero
    have hc1 : 2 * (L / 2 + β₀ / (2 * ϑ)) = L + β₀ / ϑ := by ring
    have hc2 : 2 * (1 / (2 * η)) = η⁻¹ := by field_simp [hη.ne']
    have hc3 : (L / 2 + β₀ / (2 * ϑ)) + 1 / (2 * η) = γ / 2 := by
      dsimp [γ]; field_simp [hη.ne']
    rw [hwy, hwz]
    nlinarith
  constructor
  · intro hmin
    have hle : Q z ≤ Q zNext := hmin (mem_univ zNext)
    have hsq : (γ / 2) * ‖z - zNext‖ ^ 2 ≤ 0 := by linarith [hquad z]
    have hn0 : ‖z - zNext‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq (half_pos hγ_pos)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn0 (sq_nonneg _))))
  · rintro rfl w _
    change Q zNext ≤ Q w
    have hnn : 0 ≤ (γ / 2) * ‖w - zNext‖ ^ 2 := by positivity
    linarith [hquad w]

/-- Agentwise global optimality and uniqueness of row `i` of `apmInnerStep` on
`EuclideanSpace ℝ (Fin n)` when `0 ≤ L`, `0 < β₀`, `0 < ϑ`, and `0 < η`. -/
theorem isMinOn_agentRow_apmInnerStep_iff {m n : ℕ} {L β₀ ϑ η : ℝ}
    (hL : 0 ≤ L) (hβ : 0 < β₀) (hϑ : 0 < ϑ) (hη : 0 < η)
    (y s zCurr gh : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (u : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun v ↦ ⟪agentRow gh i + agentRow s i, v⟫_ℝ +
        (L / 2 + β₀ / (2 * ϑ)) * ‖v - agentRow y i‖ ^ 2 +
        (1 / (2 * η)) * ‖v - agentRow zCurr i‖ ^ 2) Set.univ u ↔
      u = agentRow (apmInnerStep L β₀ ϑ η y s zCurr gh) i := by
  let γ : ℝ := L + β₀ / ϑ + η⁻¹
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  let uNext := agentRow (apmInnerStep L β₀ ϑ η y s zCurr gh) i
  have hopt_mat := apmInnerStep_opt_eq hγ_pos.ne' y s zCurr gh
  have hopt_row : agentRow gh i + agentRow s i + (L + β₀ / ϑ) • (uNext - agentRow y i) +
      η⁻¹ • (uNext - agentRow zCurr i) = 0 := by
    have h := congrArg (fun M ↦ agentRow M i) hopt_mat
    simpa [uNext] using h
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦
    ⟪agentRow gh i + agentRow s i, v⟫_ℝ +
      (L / 2 + β₀ / (2 * ϑ)) * ‖v - agentRow y i‖ ^ 2 +
      (1 / (2 * η)) * ‖v - agentRow zCurr i‖ ^ 2
  have hquad : ∀ v : EuclideanSpace ℝ (Fin n), q v - q uNext = (γ / 2) * ‖v - uNext‖ ^ 2 := by
    intro v
    dsimp [q]
    have hvy : ‖v - agentRow y i‖ ^ 2 =
        ‖uNext - agentRow y i‖ ^ 2 + 2 * ⟪uNext - agentRow y i, v - uNext⟫_ℝ +
          ‖v - uNext‖ ^ 2 := by
      rw [show v - agentRow y i = (uNext - agentRow y i) + (v - uNext) by abel, norm_add_sq_real]
    have hvz : ‖v - agentRow zCurr i‖ ^ 2 =
        ‖uNext - agentRow zCurr i‖ ^ 2 + 2 * ⟪uNext - agentRow zCurr i, v - uNext⟫_ℝ +
          ‖v - uNext‖ ^ 2 := by
      rw [show v - agentRow zCurr i = (uNext - agentRow zCurr i) + (v - uNext) by abel,
        norm_add_sq_real]
    have hzero : ⟪agentRow gh i + agentRow s i + (L + β₀ / ϑ) • (uNext - agentRow y i) +
        η⁻¹ • (uNext - agentRow zCurr i), v - uNext⟫_ℝ = 0 := by
      rw [hopt_row, inner_zero_left]
    simp only [inner_add_left, inner_smul_left, conj_trivial] at hzero
    have hlin : ⟪agentRow gh i + agentRow s i, v⟫_ℝ - ⟪agentRow gh i + agentRow s i, uNext⟫_ℝ =
        ⟪agentRow gh i, v - uNext⟫_ℝ + ⟪agentRow s i, v - uNext⟫_ℝ := by
      rw [← inner_sub_right, inner_add_left]
    have hc1 : 2 * (L / 2 + β₀ / (2 * ϑ)) = L + β₀ / ϑ := by ring
    have hc2 : 2 * (1 / (2 * η)) = η⁻¹ := by field_simp [hη.ne']
    have hc3 : (L / 2 + β₀ / (2 * ϑ)) + 1 / (2 * η) = γ / 2 := by
      dsimp [γ]; field_simp [hη.ne']
    rw [hvy, hvz]
    nlinarith
  constructor
  · intro hmin
    have hle : q u ≤ q uNext := hmin (mem_univ uNext)
    have hsq : (γ / 2) * ‖u - uNext‖ ^ 2 ≤ 0 := by linarith [hquad u]
    have hn0 : ‖u - uNext‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq (half_pos hγ_pos)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn0 (sq_nonneg _))))
  · rintro rfl v _
    change q uNext ≤ q v
    have hnn : 0 ≤ (γ / 2) * ‖v - uNext‖ ^ 2 := by positivity
    linarith [hquad v]

/-- Outer anchor sequence `w^k` (`w^0 = x^0` and
`w^{k+1} = (θ_k)⁻¹ • x^{k+1} - ((1 - θ_k) / θ_k) • x^k`). -/
def apmAnchor {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => x 0
  | k + 1 => (θ k)⁻¹ • x (k + 1) - ((1 - θ k) / θ k) • x k

theorem apmAnchor_def {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmAnchor θ x k =
      match k with
      | 0 => x 0
      | k + 1 => (θ k)⁻¹ • x (k + 1) - ((1 - θ k) / θ k) • x k := by
  cases k <;> rfl

@[simp, grind =]
theorem apmAnchor_zero {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    apmAnchor θ x 0 = x 0 := by rfl

@[simp, grind =]
theorem apmAnchor_succ {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmAnchor θ x (k + 1) = (θ k)⁻¹ • x (k + 1) - ((1 - θ k) / θ k) • x k := by rfl

/-- Auxiliary inner anchor sequence `v^{k,t} = (θ_k)⁻¹ • z^{k,t} - ((1 - θ_k) / θ_k) • x^k`. -/
def apmAuxV {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) (k t : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  (θ k)⁻¹ • z k t - ((1 - θ k) / θ k) • x k

theorem apmAuxV_def {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) (k t : ℕ) :
    apmAuxV θ x z k t = (θ k)⁻¹ • z k t - ((1 - θ k) / θ k) • x k := by rfl

@[simp, grind =]
theorem apmAuxV_apply {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) (k t : ℕ) :
    apmAuxV θ x z k t = (θ k)⁻¹ • z k t - ((1 - θ k) / θ k) • x k := by rfl

/-- Literal uncoupled inner warm-start trajectory predicate (`z^{k+1,0} = z^{k,T_k}`,
Algorithm 2, `APM.tex:793–809`). -/
def IsAPMRawTrajectory {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) (T : ℕ → ℕ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  z 0 0 = x 0 ∧
    ∀ k, 1 ≤ T k ∧
      z (k + 1) 0 = z k (T k) ∧
      (∀ t < T k, IsAggSubgrad h (z k t) (gh k t) ∧
        z k (t + 1) = apmInnerStep L β₀ (ϑ k) (η k) (apmExtrap θ x k)
          (apmSmoothPenGrad β₀ (ϑ k) W g (apmExtrap θ x k)) (z k t) (gh k t)) ∧
      x (k + 1) = (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), z k (t + 1)

theorem isAPMRawTrajectory_def {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) (T : ℕ → ℕ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) :
    IsAPMRawTrajectory g h W L β₀ θ ϑ η T x z gh ↔
      z 0 0 = x 0 ∧
        ∀ k, 1 ≤ T k ∧
          z (k + 1) 0 = z k (T k) ∧
          (∀ t < T k, IsAggSubgrad h (z k t) (gh k t) ∧
            z k (t + 1) = apmInnerStep L β₀ (ϑ k) (η k) (apmExtrap θ x k)
              (apmSmoothPenGrad β₀ (ϑ k) W g (apmExtrap θ x k)) (z k t) (gh k t)) ∧
          x (k + 1) = (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), z k (t + 1) := by rfl

@[simp, grind =]
theorem isAPMRawTrajectory_iff {m n : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {L β₀ : ℝ} {θ ϑ η : ℕ → ℝ} {T : ℕ → ℕ}
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ} :
    IsAPMRawTrajectory g h W L β₀ θ ϑ η T x z gh ↔
      z 0 0 = x 0 ∧
        ∀ k, 1 ≤ T k ∧
          z (k + 1) 0 = z k (T k) ∧
          (∀ t < T k, IsAggSubgrad h (z k t) (gh k t) ∧
            z k (t + 1) = apmInnerStep L β₀ (ϑ k) (η k) (apmExtrap θ x k)
              (apmSmoothPenGrad β₀ (ϑ k) W g (apmExtrap θ x k)) (z k t) (gh k t)) ∧
          x (k + 1) = (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), z k (t + 1) := by rfl

/-- Coupled subgradient-sliding trajectory predicate for the nonsmooth accelerated penalty method
(Algorithm 2, `APM.tex:793–809`), with local sliding anchor warm-start
`z (k + 1) 0 = (1 - θ (k + 1)) • x (k + 1) + θ (k + 1) • apmAuxV θ x z k (T k)` ensuring
`v^{k+1,0} = v^{k,T_k}`. -/
def IsAPMTrajectory {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) (T : ℕ → ℕ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  z 0 0 = x 0 ∧
    ∀ k, 1 ≤ T k ∧
      z (k + 1) 0 = (1 - θ (k + 1)) • x (k + 1) + θ (k + 1) • apmAuxV θ x z k (T k) ∧
      (∀ t < T k, IsAggSubgrad h (z k t) (gh k t) ∧
        z k (t + 1) = apmInnerStep L β₀ (ϑ k) (η k) (apmExtrap θ x k)
          (apmSmoothPenGrad β₀ (ϑ k) W g (apmExtrap θ x k)) (z k t) (gh k t)) ∧
      x (k + 1) = (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), z k (t + 1)

theorem isAPMTrajectory_def {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) (T : ℕ → ℕ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) :
    IsAPMTrajectory g h W L β₀ θ ϑ η T x z gh ↔
      z 0 0 = x 0 ∧
        ∀ k, 1 ≤ T k ∧
          z (k + 1) 0 = (1 - θ (k + 1)) • x (k + 1) + θ (k + 1) • apmAuxV θ x z k (T k) ∧
          (∀ t < T k, IsAggSubgrad h (z k t) (gh k t) ∧
            z k (t + 1) = apmInnerStep L β₀ (ϑ k) (η k) (apmExtrap θ x k)
              (apmSmoothPenGrad β₀ (ϑ k) W g (apmExtrap θ x k)) (z k t) (gh k t)) ∧
          x (k + 1) = (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), z k (t + 1) := by rfl

@[simp, grind =]
theorem isAPMTrajectory_iff {m n : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {L β₀ : ℝ} {θ ϑ η : ℕ → ℝ} {T : ℕ → ℕ}
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ} :
    IsAPMTrajectory g h W L β₀ θ ϑ η T x z gh ↔
      z 0 0 = x 0 ∧
        ∀ k, 1 ≤ T k ∧
          z (k + 1) 0 = (1 - θ (k + 1)) • x (k + 1) + θ (k + 1) • apmAuxV θ x z k (T k) ∧
          (∀ t < T k, IsAggSubgrad h (z k t) (gh k t) ∧
            z k (t + 1) = apmInnerStep L β₀ (ϑ k) (η k) (apmExtrap θ x k)
              (apmSmoothPenGrad β₀ (ϑ k) W g (apmExtrap θ x k)) (z k t) (gh k t)) ∧
          x (k + 1) = (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), z k (t + 1) := by rfl

private def apmInnerSeq {m n : ℕ}
    (subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L β₀ ϑ η : ℝ) (y s zInit : Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => zInit
  | t + 1 =>
      let zCurr := apmInnerSeq subgrad L β₀ ϑ η y s zInit t
      apmInnerStep L β₀ ϑ η y s zCurr (ofAgentRows fun i ↦ subgrad i (agentRow zCurr i))

private def apmOuterState {m n : ℕ}
    (g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) (T : ℕ → ℕ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ
  | 0 => (x₀, x₀, x₀)
  | k + 1 =>
      let st := apmOuterState g subgrad W L β₀ θ ϑ η T x₀ k
      let xCurr := st.1
      let xPrev := st.2.1
      let zInit := st.2.2
      let yCurr := match k with
        | 0 => xCurr
        | k' + 1 => xCurr + (θ (k' + 1) * (1 - θ k') / θ k') • (xCurr - xPrev)
      let sCurr := apmSmoothPenGrad β₀ (ϑ k) W g yCurr
      let zSeq := apmInnerSeq subgrad L β₀ (ϑ k) (η k) yCurr sCurr zInit
      let xNext := (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), zSeq (t + 1)
      let vEnd := (θ k)⁻¹ • zSeq (T k) - ((1 - θ k) / θ k) • xCurr
      let zNextInit := (1 - θ (k + 1)) • xNext + θ (k + 1) • vEnd
      (xNext, xCurr, zNextInit)

/-- Canonical APM trajectory `(x, z, gh)` generated from an initial matrix `x₀` and any local
subgradient selector `subgrad` (Algorithm 2, `APM.tex:793–809`). -/
def apmTrajectory {m n : ℕ}
    (g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) (T : ℕ → ℕ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    (ℕ → Matrix (Fin m) (Fin n) ℝ) ×
      (ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) ×
      (ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ) :=
  let x : ℕ → Matrix (Fin m) (Fin n) ℝ :=
    fun k ↦ (apmOuterState g subgrad W L β₀ θ ϑ η T x₀ k).1
  let z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ := fun k t ↦
    let yCurr := apmExtrap θ x k
    let sCurr := apmSmoothPenGrad β₀ (ϑ k) W g yCurr
    let zInit := (apmOuterState g subgrad W L β₀ θ ϑ η T x₀ k).2.2
    apmInnerSeq subgrad L β₀ (ϑ k) (η k) yCurr sCurr zInit t
  let gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ := fun k t ↦
    ofAgentRows fun i ↦ subgrad i (agentRow (z k t) i)
  (x, z, gh)

@[simp]
theorem apmTrajectory_x_zero {m n : ℕ}
    (g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) (T : ℕ → ℕ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    (apmTrajectory g subgrad W L β₀ θ ϑ η T x₀).1 0 = x₀ := by rfl

/-- Any subgradient selector `subgrad` with `∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u` makes
`apmTrajectory` satisfy `IsAPMTrajectory` whenever `∀ k, 1 ≤ T k`. -/
theorem isAPMTrajectory_apmTrajectory {m n : ℕ}
    (g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (hsub : ∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) {T : ℕ → ℕ} (hT : ∀ k, 1 ≤ T k)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    let traj := apmTrajectory g subgrad W L β₀ θ ϑ η T x₀
    IsAPMTrajectory g h W L β₀ θ ϑ η T traj.1 traj.2.1 traj.2.2 := by
  rw [isAPMTrajectory_def]
  dsimp only [apmTrajectory]
  let st := apmOuterState g subgrad W L β₀ θ ϑ η T x₀
  let x : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ (st k).1
  have hy_eq : ∀ k, (match k with
      | 0 => (st k).1
      | k' + 1 => (st k).1 +
          (θ (k' + 1) * (1 - θ k') / θ k') • ((st k).1 - (st k).2.1)) =
      apmExtrap θ x k := by
    intro k
    cases k <;> rfl
  refine ⟨rfl, fun k ↦ ⟨hT k, ?_, fun t _ ↦ ⟨fun i ↦ ?_, rfl⟩, ?_⟩⟩
  · change (st (k + 1)).2.2 = _
    dsimp only [st, apmOuterState]
    change _ = _ + θ (k + 1) • apmAuxV θ x _ k (T k)
    rw [apmAuxV_apply]
    have hyk := hy_eq k
    dsimp only [st, x] at hyk
    rw [hyk]
  · simp only [agentRow_ofAgentRows]
    exact hsub i _
  · change (st (k + 1)).1 = _
    dsimp only [st, apmOuterState]
    have hyk := hy_eq k
    dsimp only [st, x] at hyk
    rw [hyk]

/-- Under `IsConvexLipschitzFamily M h` and `∀ k, 1 ≤ T k`, there exists a subgradient selector
and an `IsAPMTrajectory` starting from any initial matrix `x₀`. -/
theorem exists_isAPMTrajectory {m n : ℕ} {M : ℝ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsConvexLipschitzFamily M h)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) {T : ℕ → ℕ} (hT : ∀ k, 1 ≤ T k)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ),
      x 0 = x₀ ∧ IsAPMTrajectory g h W L β₀ θ ϑ η T x z gh := by
  let subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i u ↦ (nonempty_hilbertSubdiff_of_convex_lipschitz (hh.2.1 i) (hh.2.2 i) u).some
  have hsub : ∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u :=
    fun i u ↦ (nonempty_hilbertSubdiff_of_convex_lipschitz (hh.2.1 i) (hh.2.2 i) u).some_mem
  let traj := apmTrajectory g subgrad W L β₀ θ ϑ η T x₀
  exact ⟨traj.1, traj.2.1, traj.2.2, apmTrajectory_x_zero _ _ _ _ _ _ _ _ _ _,
    isAPMTrajectory_apmTrajectory g subgrad h hsub W L β₀ θ ϑ η hT x₀⟩

private def apmRawOuterState {m n : ℕ}
    (g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (W : Matrix (Fin m) (Fin m) ℝ) (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) (T : ℕ → ℕ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ
  | 0 => (x₀, x₀, x₀)
  | k + 1 =>
      let st := apmRawOuterState g subgrad W L β₀ θ ϑ η T x₀ k
      let yCurr := match k with
        | 0 => st.1
        | k' + 1 => st.1 + (θ (k' + 1) * (1 - θ k') / θ k') • (st.1 - st.2.1)
      let zSeq := apmInnerSeq subgrad L β₀ (ϑ k) (η k) yCurr
        (apmSmoothPenGrad β₀ (ϑ k) W g yCurr) st.2.2
      ((T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), zSeq (t + 1), st.1, zSeq (T k))

/-- Under `IsConvexLipschitzFamily M h` and `∀ k, 1 ≤ T k`, there exists an uncoupled-warm-start
`IsAPMRawTrajectory` starting from any initial matrix `x₀`. -/
theorem exists_isAPMRawTrajectory {m n : ℕ} {M : ℝ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsConvexLipschitzFamily M h)
    (W : Matrix (Fin m) (Fin m) ℝ) (L β₀ : ℝ) (θ ϑ η : ℕ → ℝ) {T : ℕ → ℕ} (hT : ∀ k, 1 ≤ T k)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ),
      x 0 = x₀ ∧ IsAPMRawTrajectory g h W L β₀ θ ϑ η T x z gh := by
  let subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i u ↦ (nonempty_hilbertSubdiff_of_convex_lipschitz (hh.2.1 i) (hh.2.2 i) u).some
  have hsub : ∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u :=
    fun i u ↦ (nonempty_hilbertSubdiff_of_convex_lipschitz (hh.2.1 i) (hh.2.2 i) u).some_mem
  let st := apmRawOuterState g subgrad W L β₀ θ ϑ η T x₀
  let x : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ (st k).1
  let z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ := fun k t ↦
    apmInnerSeq subgrad L β₀ (ϑ k) (η k) (apmExtrap θ x k)
      (apmSmoothPenGrad β₀ (ϑ k) W g (apmExtrap θ x k)) (st k).2.2 t
  let gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ := fun k t ↦
    ofAgentRows fun i ↦ subgrad i (agentRow (z k t) i)
  have hy_eq : ∀ k, (match k with
      | 0 => (st k).1
      | k' + 1 => (st k).1 +
          (θ (k' + 1) * (1 - θ k') / θ k') • ((st k).1 - (st k).2.1)) = apmExtrap θ x k := by
    intro k; cases k <;> rfl
  refine ⟨x, z, gh, rfl, rfl, fun k ↦ ⟨hT k, ?_, fun t _ ↦ ⟨fun i ↦ ?_, rfl⟩, ?_⟩⟩
  · change (st (k + 1)).2.2 = _; dsimp only [st, apmRawOuterState, z]; rw [hy_eq k]
  · simp only [gh, agentRow_ofAgentRows]; exact hsub i _
  · change (st (k + 1)).1 = _; dsimp only [st, apmRawOuterState, z]; rw [hy_eq k]

end SlidingTrajectory

/-! ### 4. Extrapolation-Anchor Identities, Step Schedule, and Lagrangian-Gap Step Bound -/

section AnchorAndLagGap

/-- Lemma 10 (`APM.tex:1282–1290`), first outer anchor identity:
`θ k • xStar + (1 - θ k) • x k - apmExtrap θ x k = θ k • (xStar - apmAnchor θ x k)`. -/
theorem apmExtrap_anchor_eq {m n : ℕ} {θ : ℕ → ℝ} (hθ : ∀ k, θ k ≠ 0)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (xStar : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    θ k • xStar + (1 - θ k) • x k - apmExtrap θ x k = θ k • (xStar - apmAnchor θ x k) := by
  cases k with
  | zero =>
    rw [apmExtrap_zero, apmAnchor_zero]
    ext i j
    simp
    ring
  | succ k =>
    have hk : θ k ≠ 0 := hθ k
    rw [apmExtrap_succ, apmAnchor_succ]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hk]
    ring

/-- Lemma 10 (`APM.tex:1282–1290`), second outer anchor identity:
`θ k • xStar + (1 - θ k) • x k - x (k + 1) = θ k • (xStar - apmAnchor θ x (k + 1))`. -/
theorem apmAnchor_step_eq {m n : ℕ} {θ : ℕ → ℝ} {k : ℕ} (hk : θ k ≠ 0)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (xStar : Matrix (Fin m) (Fin n) ℝ) :
    θ k • xStar + (1 - θ k) • x k - x (k + 1) = θ k • (xStar - apmAnchor θ x (k + 1)) := by
  rw [apmAnchor_succ]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hk]
  ring

/-- Auxiliary inner anchor identity:
`z k t - ((1 - θ k) • x k + θ k • xStar) = θ k • (apmAuxV θ x z k t - xStar)`. -/
theorem apmAuxV_sub_eq {m n : ℕ} {θ : ℕ → ℝ} {k : ℕ} (hk : θ k ≠ 0)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ)
    (xStar : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    z k t - ((1 - θ k) • x k + θ k • xStar) = θ k • (apmAuxV θ x z k t - xStar) := by
  rw [apmAuxV_apply]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hk]
  ring

/-- Equivalence between the outer weight recurrence `θ 0 = 1`, `∀ k, 0 < θ k`,
`∀ k, (1 - θ (k + 1)) / θ (k + 1) = 1 / θ k` and the closed form `∀ k, θ k = (k + 1 : ℝ)⁻¹`. -/
theorem apmTheta_recurrence_iff (θ : ℕ → ℝ) :
    (θ 0 = 1 ∧ (∀ k, 0 < θ k) ∧ ∀ k, (1 - θ (k + 1)) / θ (k + 1) = 1 / θ k) ↔
      ∀ k, θ k = (k + 1 : ℝ)⁻¹ := by
  constructor
  · rintro ⟨h0, hpos, hrec⟩ k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hk1_ne : θ (k + 1) ≠ 0 := (hpos (k + 1)).ne'
      have hstep := hrec k
      rw [ih, one_div, inv_inv] at hstep
      have h1 : 1 / θ (k + 1) = (k : ℝ) + 2 := by
        have hdiv : (1 - θ (k + 1)) / θ (k + 1) = 1 / θ (k + 1) - 1 := by
          field_simp [hk1_ne]
        linarith
      have h2 : θ (k + 1) = ((k : ℝ) + 2)⁻¹ := by
        have hc : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hk1_ne, hc] at h1 ⊢
        linarith
      rw [h2]
      congr 1
      push_cast
      ring
  · intro hclosed
    refine ⟨by simpa using hclosed 0, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hclosed k]; positivity
    · rw [hclosed k, hclosed (k + 1)]
      have hc1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hc2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hc1, hc2]
      ring

/-- Nonsmooth Lagrangian gap `ρ(x) = F(x) - F(xStar) + ⟪lamStar, U * x⟫_ℝ`. -/
def nonsmoothLagGap {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (xStar lamStar x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  aggTotalObj f h x - aggTotalObj f h xStar + ⟪lamStar, gossipSqrt W * x⟫_ℝ

theorem nonsmoothLagGap_def {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (xStar lamStar x : Matrix (Fin m) (Fin n) ℝ) :
    nonsmoothLagGap f h W xStar lamStar x =
      aggTotalObj f h x - aggTotalObj f h xStar + ⟪lamStar, gossipSqrt W * x⟫_ℝ := by rfl

@[simp, grind =]
theorem nonsmoothLagGap_apply {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (xStar lamStar x : Matrix (Fin m) (Fin n) ℝ) :
    nonsmoothLagGap f h W xStar lamStar x =
      aggTotalObj f h x - aggTotalObj f h xStar + ⟪lamStar, gossipSqrt W * x⟫_ℝ := by rfl

/-- Single-step upper bound on `ρ_{k+1} - (1 - θ_k) ρ_k` around an extrapolated matrix `y`
(Lemma 12, `APM.tex:1314–1323`). -/
theorem nonsmoothLagGap_step_le {m n : ℕ} {μ L M : ℝ}
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily μ L f g) (hh : IsConvexLipschitzFamily M h)
    {W : Matrix (Fin m) (Fin m) ℝ} {xStar : Matrix (Fin m) (Fin n) ℝ}
    (hfeas : gossipSqrt W * xStar = 0) (lamStar : Matrix (Fin m) (Fin n) ℝ)
    {θk : ℝ} (hθ0 : 0 ≤ θk) (hθ1 : θk ≤ 1)
    (xCurr xNext y : Matrix (Fin m) (Fin n) ℝ) :
    let xTilde := (1 - θk) • xCurr + θk • xStar
    nonsmoothLagGap f h W xStar lamStar xNext -
        (1 - θk) * nonsmoothLagGap f h W xStar lamStar xCurr ≤
      ⟪aggSmoothGrad g y, xNext - xTilde⟫_ℝ + L / 2 * ‖xNext - y‖ ^ 2 +
        aggNonsmoothObj h xNext - aggNonsmoothObj h xTilde +
        ⟪lamStar, gossipSqrt W * xNext - gossipSqrt W * xTilde⟫_ℝ := by
  dsimp only
  let xTilde := (1 - θk) • xCurr + θk • xStar
  have h1θ : 0 ≤ 1 - θk := sub_nonneg.mpr hθ1
  have htan : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      aggSmoothObj f xNext ≤
        aggSmoothObj f w + ⟪aggSmoothGrad g y, xNext - w⟫_ℝ + L / 2 * ‖xNext - y‖ ^ 2 := by
    intro w
    have hup := aggSmoothObj_tangent_upper_bound hf y xNext
    have hlow := aggSmoothObj_tangent_lower_bound hf y w
    have hμ_nn : 0 ≤ μ / 2 * ‖w - y‖ ^ 2 :=
      mul_nonneg (div_nonneg hf.1 zero_le_two) (sq_nonneg _)
    have hin : ⟪aggSmoothGrad g y, xNext - y⟫_ℝ - ⟪aggSmoothGrad g y, w - y⟫_ℝ =
        ⟪aggSmoothGrad g y, xNext - w⟫_ℝ := by
      rw [← inner_sub_right, show (xNext - y) - (w - y) = xNext - w by abel]
    linarith
  have htan_curr := mul_le_mul_of_nonneg_left (htan xCurr) h1θ
  have htan_star := mul_le_mul_of_nonneg_left (htan xStar) hθ0
  have hsmooth : aggSmoothObj f xNext - (1 - θk) * aggSmoothObj f xCurr -
      θk * aggSmoothObj f xStar ≤
      ⟪aggSmoothGrad g y, xNext - xTilde⟫_ℝ + L / 2 * ‖xNext - y‖ ^ 2 := by
    have hin : (1 - θk) * ⟪aggSmoothGrad g y, xNext - xCurr⟫_ℝ +
        θk * ⟪aggSmoothGrad g y, xNext - xStar⟫_ℝ =
        ⟪aggSmoothGrad g y, xNext - xTilde⟫_ℝ := by
      rw [← frobenius_inner_smul_right, ← frobenius_inner_smul_right, ← inner_add_right]
      congr 1
      ext i j
      simp only [xTilde, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    linarith
  have hconv_h : aggNonsmoothObj h xTilde ≤
      (1 - θk) * aggNonsmoothObj h xCurr + θk * aggNonsmoothObj h xStar := by
    simpa [xTilde, smul_eq_mul] using
      (convexOn_aggNonsmoothObj hh).2 (mem_univ xCurr) (mem_univ xStar) h1θ hθ0 (by ring)
  have hUxTilde : gossipSqrt W * xTilde = (1 - θk) • (gossipSqrt W * xCurr) := by
    dsimp [xTilde]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hfeas, smul_zero, add_zero]
  have hdual : ⟪lamStar, gossipSqrt W * xNext⟫_ℝ -
      (1 - θk) * ⟪lamStar, gossipSqrt W * xCurr⟫_ℝ =
      ⟪lamStar, gossipSqrt W * xNext - gossipSqrt W * xTilde⟫_ℝ := by
    rw [hUxTilde, inner_sub_right, frobenius_inner_smul_right]
  simp only [nonsmoothLagGap_apply, aggTotalObj_apply]
  linarith

end AnchorAndLagGap

end Papers.arxiv_1810_01053

