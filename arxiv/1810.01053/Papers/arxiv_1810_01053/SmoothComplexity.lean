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

public import Papers.arxiv_1810_01053.SmoothNonStronglyConvex

/-!
# Closed-Loop Smooth Accelerated Penalty Method and Gradient / Communication Complexities

Formalizes the linearly constrained consensus reformulation of smooth distributed optimization,
the closed-loop decentralized Accelerated Penalty Method with Consensus (`apmcClosedLoop`) coupling
Nesterov outer gradient steps with Chebyshev-accelerated average consensus inner loops, the
inductive uniform bounds on `‖Π z^k‖` and closed-loop `IsInexactAPMCSeq` verification, the explicit
gradient-evaluation and neighbor-communication complexity theorems in both the strongly convex
(`0 < μ < L`) and non-strongly convex (`μ = 0 < L`) regimes, and a concrete three-agent planar
(`m = 3, n = 2`) multi-agent instance jointly inhabiting all standing hypotheses from `APM.tex`
(Huan Li, Cong Fang, Wotao Yin, and Zhouchen Lin, *Decentralized Accelerated Gradient Methods With
Increasing Penalty Parameters*, arXiv:1810.01053).

## Main declarations

- **Smooth consensus reformulation & residual bridges**: `isMinOn_distAvgObj_iff_isMinOn_sum`,
  `isMinOn_distAvgObj_iff_isMinOn_consensusProj_ker`, `inv_mul_sum_norm_agentRow_sub_rowAvg_sq`,
  `distAvgObj_rowAvg_sub`.
- **Closed-loop APM-C dynamics**: `apmcClosedLoop`, `apmcClosedLoop_zero`, `apmcClosedLoop_succ`,
  `agentRow_apmcClosedLoop_succ`, `agentRow_aacIter_add_two`, `apmcTotalComm`.
- **Uniform `‖Π z^k‖` bounds & closed-loop rates / `ε`-complexities**: `apmcSCGradStepBound`,
  `apmcClosedLoop_stronglyConvex_gradStep_and_inexact`, `apmcNSGradStepBound`,
  `apmcClosedLoop_nonStronglyConvex_gradStep_and_inexact`, `apmcSCTau`, `apmcSCGradCompConst`,
  `apmcSCCommConst`, `apmc_stronglyConvex_closedLoop_rate`, `apmc_stronglyConvex_complexity`,
  `apmc_nesterovWeight_inv_recurrence`, `apmcNSGradCompConst`, `apmcNSCommConst`,
  `apmc_nonStronglyConvex_closedLoop_rate`, `apmc_nonStronglyConvex_complexity`,
  `apmc_smooth_three_agent_nonvacuity`.

## Source correspondence

Read against `APM.tex`:
- Smooth reformulation `(4)` (lines 693–698) and criterion `(9)` (lines 747–750):
  `isMinOn_distAvgObj_iff_isMinOn_consensusProj_ker`,
  `inv_mul_sum_norm_agentRow_sub_rowAvg_sq`, `distAvgObj_rowAvg_sub`.
- Algorithm 1 (lines 724–739) & uniform `‖Π z^k‖` bounds (lines 1231–1244, 1260–1261):
  `apmcClosedLoop`, `apmcClosedLoop_stronglyConvex_gradStep_and_inexact`,
  `apmcClosedLoop_nonStronglyConvex_gradStep_and_inexact`.
- Theorem 1 (lines 744–752 & 1245–1257) and Theorem 2 (lines 755–757 & 1260–1270):
  `apmc_stronglyConvex_closedLoop_rate`, `apmc_stronglyConvex_complexity`,
  `apmc_nonStronglyConvex_closedLoop_rate`, `apmc_nonStronglyConvex_complexity`
  (using the factor-`2` repaired inner-loop iteration count `aacInnerSteps` from
  `ConsensusInner`, which preserves all asymptotic and explicit parameter scalings).
-/

public section

noncomputable section

open Optimization Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### 1. Smooth Consensus Reformulation and Optimality / Residual Bridges -/

section SmoothReformulation

/-- Equivalence between global minimization of `distAvgObj f` and global minimization of the
unscaled sum `u ↦ ∑ i, f i u` when `0 < m`. -/
theorem isMinOn_distAvgObj_iff_isMinOn_sum {m n : ℕ} (hm : 0 < m)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar₀ : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (distAvgObj f) Set.univ xStar₀ ↔ IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀ := by
  have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    distAvgObj_apply]
  exact ⟨fun h u ↦ le_of_mul_le_mul_left (h u) hm_pos,
    fun h u ↦ mul_le_mul_of_nonneg_left (h u) hm_pos.le⟩

/-- Equivalence between unconstrained distributed minimization of `distAvgObj f` on
`EuclideanSpace ℝ (Fin n)` and consensus-constrained minimization of `aggSmoothObj f` over
`{x | Π * x = 0}` when `0 < m`. -/
theorem isMinOn_distAvgObj_iff_isMinOn_consensusProj_ker {m n : ℕ} (hm : 0 < m)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar₀ : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (distAvgObj f) Set.univ xStar₀ ↔
      IsMinOn (aggSmoothObj f) {x | Matrix.consensusProjMatrix (Fin m) * x = 0}
        (consensusMat m xStar₀) := by
  rw [isMinOn_distAvgObj_iff_isMinOn_sum hm]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, Set.mem_ofPred_eq,
    forall_true_left]
  refine ⟨fun h x hx ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (consensusProjMatrix_mul_eq_zero_iff hm x).mp hx
    simpa only [aggSmoothObj_consensusMat] using h u
  · simpa only [aggSmoothObj_consensusMat] using
      h (consensusMat m u) (consensusProjMatrix_mul_consensusMat u)

/-- Normalized squared agent-to-average disagreement equals `(1 / m) * ‖Π * x‖²` when `0 < m`. -/
theorem inv_mul_sum_norm_agentRow_sub_rowAvg_sq {m n : ℕ} (hm : 0 < m)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖agentRow x i - rowAvg x‖ ^ 2 =
      (m : ℝ)⁻¹ * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 := by
  rw [frobenius_norm_sq_consensusProjMatrix_mul hm x]

/-- Distributed average objective gap at `rowAvg x` equals `(1 / m)` times the aggregate smooth
objective gap between `consensusMat m (rowAvg x)` and `consensusMat m xStar₀`. -/
theorem distAvgObj_rowAvg_sub {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (xStar₀ : EuclideanSpace ℝ (Fin n)) :
    distAvgObj f (rowAvg x) - distAvgObj f xStar₀ =
      (m : ℝ)⁻¹ *
        (aggSmoothObj f (consensusMat m (rowAvg x)) - aggSmoothObj f (consensusMat m xStar₀)) := by
  rw [distAvgObj_apply, distAvgObj_apply, aggSmoothObj_consensusMat, aggSmoothObj_consensusMat,
    mul_sub]

end SmoothReformulation

/-! ### 2. Closed-Loop Accelerated Penalty Method with Consensus (APM-C) -/

section ClosedLoopAlgorithm

private def apmcStateStep {m n : ℕ} (μ L β₀ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ : ℕ → ℝ) (T : ℕ → ℕ) (k : ℕ)
    (st : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  let y : Matrix (Fin m) (Fin n) ℝ := match k with
    | 0 => st.1
    | j + 1 => st.1 + (((L * θ (j + 1) - μ) / (L - μ)) * ((1 - θ j) / θ j)) • (st.1 - st.2)
  let z := apmcGradStep L g y
  ((L * ϑ k + β₀)⁻¹ • ((L * ϑ k) • z + β₀ • aacIter W η z (T k)), st.1)

private def apmcState {m n : ℕ} (μ L β₀ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ : ℕ → ℝ) (T : ℕ → ℕ) (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ
  | 0 => (x₀, x₀)
  | k + 1 => apmcStateStep μ L β₀ W η g θ ϑ T k (apmcState μ L β₀ W η g θ ϑ T x₀ k)

/-- Closed-loop iterate sequence of the decentralized Accelerated Penalty Method with Consensus
(initialized with `x^0 = x^{-1} = x₀` and inner consensus momentum `aacMomentum σ₂`, Algorithm 1,
`APM.tex:724–739`). -/
def apmcClosedLoop {m n : ℕ} (μ L β₀ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (σ₂ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ : ℕ → ℝ) (T : ℕ → ℕ) (x₀ : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (apmcState μ L β₀ W (aacMomentum σ₂) g θ ϑ T x₀ k).1

@[simp, grind =]
theorem apmcClosedLoop_zero {m n : ℕ} (μ L β₀ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (σ₂ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ : ℕ → ℝ) (T : ℕ → ℕ) (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem apmcClosedLoop_succ {m n : ℕ} (μ L β₀ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (σ₂ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ : ℕ → ℝ) (T : ℕ → ℕ) (x₀ : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀ (k + 1) =
      (L * ϑ k + β₀)⁻¹ •
        ((L * ϑ k) •
            apmcGradStep L g (apmcExtrap μ L θ (apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀) k) +
          β₀ •
            aacIter W (aacMomentum σ₂)
              (apmcGradStep L g (apmcExtrap μ L θ (apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀) k))
              (T k)) := by
  cases k with
  | zero => rw [apmcExtrap_zero]; rfl
  | succ j => rw [apmcExtrap_succ]; rfl

/-- Recursive characterization of `apmcClosedLoop` via `apmcExtrap`, `apmcGradStep`, `aacIter`. -/
theorem apmcClosedLoop_def {m n : ℕ} (μ L β₀ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (σ₂ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ : ℕ → ℝ) (T : ℕ → ℕ) (x₀ : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀ k =
      Nat.casesOn k x₀ (fun j ↦
        let z := apmcGradStep L g (apmcExtrap μ L θ (apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀) j)
        (L * ϑ j + β₀)⁻¹ • ((L * ϑ j) • z + β₀ • aacIter W (aacMomentum σ₂) z (T j))) := by
  cases k with
  | zero => exact apmcClosedLoop_zero μ L β₀ W σ₂ g θ ϑ T x₀
  | succ j => exact apmcClosedLoop_succ μ L β₀ W σ₂ g θ ϑ T x₀ j

/-- Agent-wise closed-loop update rule: each agent `i` forms `x_{(i)}^{k + 1}` as the convex
combination `(L * ϑ_k + β₀)⁻¹ • ((L * ϑ_k) • z_{(i)}^k + β₀ • z_{(i)}^{k, T_k})`. -/
theorem agentRow_apmcClosedLoop_succ {m n : ℕ} (μ L β₀ : ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (σ₂ : ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ : ℕ → ℝ) (T : ℕ → ℕ) (x₀ : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (i : Fin m) :
    let x := apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀
    let z := apmcGradStep L g (apmcExtrap μ L θ x k)
    agentRow (x (k + 1)) i =
      (L * ϑ k + β₀)⁻¹ • ((L * ϑ k) • agentRow z i +
        β₀ • agentRow (aacIter W (aacMomentum σ₂) z (T k)) i) := by
  dsimp only
  rw [apmcClosedLoop_succ, agentRow_smul, agentRow_add, agentRow_smul, agentRow_smul]

/-- Agent-wise neighbor-exchange step of the inner accelerated average consensus loop:
`z_{(i)}^{t + 2} = (1 + η) • ∑ j, W i j • z_{(j)}^{t + 1} - η • z_{(i)}^t`. -/
theorem agentRow_aacIter_add_two {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) (i : Fin m) :
    agentRow (aacIter W η z (t + 2)) i =
      (1 + η) • (∑ j : Fin m, W i j • agentRow (aacIter W η z (t + 1)) j) -
        η • agentRow (aacIter W η z t) i := by
  rw [aacIter_add_two, agentRow_sub, agentRow_smul, agentRow_smul, agentRow_mul]

/-- Total neighbor-communication rounds `∑ k ∈ Finset.range N, T k` across `N` outer steps. -/
def apmcTotalComm (T : ℕ → ℕ) (N : ℕ) : ℕ := ∑ k ∈ Finset.range N, T k

/-- Defining equation for `apmcTotalComm`. -/
theorem apmcTotalComm_def (T : ℕ → ℕ) (N : ℕ) :
    apmcTotalComm T N = ∑ k ∈ Finset.range N, T k := by rfl

@[simp, grind =]
theorem apmcTotalComm_zero (T : ℕ → ℕ) : apmcTotalComm T 0 = 0 := by simp [apmcTotalComm]

@[simp, grind =]
theorem apmcTotalComm_succ (T : ℕ → ℕ) (N : ℕ) :
    apmcTotalComm T (N + 1) = apmcTotalComm T N + T N := Finset.sum_range_succ T N

end ClosedLoopAlgorithm

/-! ### 3. Uniform Gradient-Step Disagreement Bounds and Closed-Loop Inexactness -/

section UniformGradStepBounds

private lemma norm_consensusProj_apmcGradStep_le {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (hL : 0 < L)
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (y : Matrix (Fin m) (Fin n) ℝ) :
    ‖Matrix.consensusProjMatrix (Fin m) * apmcGradStep L g y‖ ≤
      L⁻¹ * ‖aggSmoothGrad g (consensusMat m xStar₀)‖ + 2 * ‖y - consensusMat m xStar₀‖ := by
  set xStar := consensusMat m xStar₀
  set P := Matrix.consensusProjMatrix (Fin m)
  have hPx_star : P * xStar = 0 := consensusProjMatrix_mul_consensusMat xStar₀
  have hPz_eq : P * apmcGradStep L g y = P * (y - xStar) - L⁻¹ • (P * aggSmoothGrad g y) := by
    rw [apmcGradStep_def, Matrix.mul_sub, Matrix.mul_sub, hPx_star, sub_zero, Matrix.mul_smul]
  have htri1 : ‖P * apmcGradStep L g y‖ ≤ ‖P * (y - xStar)‖ + L⁻¹ * ‖P * aggSmoothGrad g y‖ := by
    rw [hPz_eq]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)])
  have hPy : ‖P * (y - xStar)‖ ≤ ‖y - xStar‖ := frobenius_norm_consensusProjMatrix_mul_le _
  have hPg : ‖P * aggSmoothGrad g y‖ ≤ ‖aggSmoothGrad g xStar‖ + L * ‖y - xStar‖ := by
    calc ‖P * aggSmoothGrad g y‖
        ≤ ‖aggSmoothGrad g y‖ := frobenius_norm_consensusProjMatrix_mul_le _
      _ = ‖aggSmoothGrad g xStar + (aggSmoothGrad g y - aggSmoothGrad g xStar)‖ := by
          congr 1; abel
      _ ≤ ‖aggSmoothGrad g xStar‖ + L * ‖y - xStar‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (aggSmoothGrad_lipschitz hfam y xStar))
  have hmul : L⁻¹ * ‖P * aggSmoothGrad g y‖ ≤ L⁻¹ * ‖aggSmoothGrad g xStar‖ + ‖y - xStar‖ :=
    (mul_le_mul_of_nonneg_left hPg (inv_nonneg.mpr hL.le)).trans_eq (by field_simp [hL.ne'])
  linarith

private lemma norm_apmcExtrap_succ_sub_le {m n : ℕ} {μ L : ℝ} {θ : ℕ → ℝ}
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {xStar : Matrix (Fin m) (Fin n) ℝ} {j : ℕ}
    (hc0 : 0 ≤ ((L * θ (j + 1) - μ) / (L - μ)) * ((1 - θ j) / θ j))
    (hc1 : ((L * θ (j + 1) - μ) / (L - μ)) * ((1 - θ j) / θ j) ≤ 1) :
    ‖apmcExtrap μ L θ x (j + 1) - xStar‖ ≤ 2 * ‖x (j + 1) - xStar‖ + ‖x j - xStar‖ := by
  set c := ((L * θ (j + 1) - μ) / (L - μ)) * ((1 - θ j) / θ j)
  have hsplit : apmcExtrap μ L θ x (j + 1) - xStar =
      (x (j + 1) - xStar) + c • ((x (j + 1) - xStar) - (x j - xStar)) := by
    rw [apmcExtrap_succ]
    ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsplit]
  calc ‖(x (j + 1) - xStar) + c • ((x (j + 1) - xStar) - (x j - xStar))‖
      ≤ ‖x (j + 1) - xStar‖ + c * ‖(x (j + 1) - xStar) - (x j - xStar)‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg hc0] using
          norm_add_le (x (j + 1) - xStar) (c • ((x (j + 1) - xStar) - (x j - xStar)))
    _ ≤ ‖x (j + 1) - xStar‖ + 1 * (‖x (j + 1) - xStar‖ + ‖x j - xStar‖) :=
        add_le_add le_rfl (mul_le_mul hc1 (norm_sub_le _ _) (norm_nonneg _) zero_le_one)
    _ = 2 * ‖x (j + 1) - xStar‖ + ‖x j - xStar‖ := by ring

private lemma apmcClosedLoop_gradStep_and_inexact_of_bounds {m n : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m}
    (hg : IsGossipWeightMatrix G W hm) {μ L β₀ C B : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (hL : 0 < L) (hβ₀ : 0 < β₀)
    (xStar₀ : EuclideanSpace ℝ (Fin n))
    {θ ϑ ε_sub : ℕ → ℝ} {T : ℕ → ℕ} (x₀ : Matrix (Fin m) (Fin n) ℝ) {K : ℕ}
    (hB_eq : B = L⁻¹ * ‖aggSmoothGrad g (consensusMat m xStar₀)‖ + 6 * Real.sqrt C)
    (hx0_le : ‖x₀ - consensusMat m xStar₀‖ ≤ Real.sqrt C)
    (hextrap_coef : ∀ j, 0 ≤ ((L * θ (j + 1) - μ) / (L - μ)) * ((1 - θ j) / θ j) ∧
      ((L * θ (j + 1) - μ) / (L - μ)) * ((1 - θ j) / θ j) ≤ 1)
    (hϑ_pos : ∀ j ≤ K, 0 < ϑ j) (hε_pos : ∀ j ≤ K, 0 < ε_sub j)
    (hT_ge : ∀ k ≤ K,
      aacInnerSteps (secondSingularValue hg.isNetworkWeightMatrix.1 hm) β₀ B (ϑ k) (ε_sub k) ≤ T k)
    (hx_dist : ∀ j, IsInexactAPMCSeq μ L β₀ g θ ϑ ε_sub
        (apmcClosedLoop μ L β₀ W (secondSingularValue hg.isNetworkWeightMatrix.1 hm) g θ ϑ T x₀) j →
      ‖apmcClosedLoop μ L β₀ W (secondSingularValue hg.isNetworkWeightMatrix.1 hm) g θ ϑ T x₀
          (j + 1) - consensusMat m xStar₀‖ ≤ Real.sqrt C) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    let x := apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀
    (∀ k ≤ K + 1, ‖Matrix.consensusProjMatrix (Fin m) * apmcGradStep L g (apmcExtrap μ L θ x k)‖ ≤
        B) ∧
      IsInexactAPMCSeq μ L β₀ g θ ϑ ε_sub x K := by
  intro σ₂ x
  set xStar := consensusMat m xStar₀
  set P := Matrix.consensusProjMatrix (Fin m)
  have hsqrtC_nn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hz0_le : ‖P * apmcGradStep L g (apmcExtrap μ L θ x 0)‖ ≤ B := by
    rw [apmcExtrap_zero, show x 0 = x₀ from apmcClosedLoop_zero _ _ _ _ _ _ _ _ _ _]
    linarith [norm_consensusProj_apmcGradStep_le hfam hL xStar₀ x₀, norm_nonneg (x₀ - xStar)]
  have hstep_inex : ∀ j ≤ K, ‖P * apmcGradStep L g (apmcExtrap μ L θ x j)‖ ≤ B →
      ∀ x', consensusProxObj L β₀ (ϑ j) (apmcGradStep L g (apmcExtrap μ L θ x j)) (x (j + 1)) ≤
        consensusProxObj L β₀ (ϑ j) (apmcGradStep L g (apmcExtrap μ L θ x j)) x' + ε_sub j := by
    intro j hjK hz_j x'
    have hsub := (consensusProx_suboptimality_aacIter hg hL hβ₀ (hϑ_pos j hjK) (hε_pos j hjK)
      hz_j (hT_ge j hjK)).2 x'
    dsimp [x] at hsub ⊢
    rwa [apmcClosedLoop_succ]
  have hind : ∀ j : ℕ, j ≤ K →
      IsInexactAPMCSeq μ L β₀ g θ ϑ ε_sub x j ∧
        ‖P * apmcGradStep L g (apmcExtrap μ L θ x (j + 1))‖ ≤ B := by
    intro j; induction j with
    | zero =>
      intro hj0
      have hinex0 : IsInexactAPMCSeq μ L β₀ g θ ϑ ε_sub x 0 :=
        isInexactAPMCSeq_iff.mpr fun k hk ↦ by
          obtain rfl : k = 0 := Nat.le_zero.mp hk; exact hstep_inex 0 hj0 hz0_le
      have hx1_le : ‖x (0 + 1) - xStar‖ ≤ Real.sqrt C := hx_dist 0 hinex0
      have hex := norm_apmcExtrap_succ_sub_le (x := x) (xStar := xStar)
        (hextrap_coef 0).1 (hextrap_coef 0).2
      rw [show x 0 = x₀ from apmcClosedLoop_zero _ _ _ _ _ _ _ _ _ _] at hex
      have hz1 := norm_consensusProj_apmcGradStep_le hfam hL xStar₀ (apmcExtrap μ L θ x 1)
      exact ⟨hinex0, by linarith⟩
    | succ j ih =>
      intro hj1
      obtain ⟨hinex_j, hz_j1⟩ := ih (Nat.le_of_succ_le hj1)
      have hinex_j1 : IsInexactAPMCSeq μ L β₀ g θ ϑ ε_sub x (j + 1) :=
        isInexactAPMCSeq_iff.mpr fun k hk ↦ by
          rcases Nat.of_le_succ hk with hle | rfl
          · exact isInexactAPMCSeq_iff.mp hinex_j k hle
          · exact hstep_inex (j + 1) hj1 hz_j1
      have hxj1_le : ‖x (j + 1) - xStar‖ ≤ Real.sqrt C := hx_dist j hinex_j
      have hxj2_le : ‖x (j + 2) - xStar‖ ≤ Real.sqrt C := hx_dist (j + 1) hinex_j1
      have hex := norm_apmcExtrap_succ_sub_le (x := x) (xStar := xStar)
        (hextrap_coef (j + 1)).1 (hextrap_coef (j + 1)).2
      have hz2 := norm_consensusProj_apmcGradStep_le hfam hL xStar₀ (apmcExtrap μ L θ x (j + 2))
      exact ⟨hinex_j1, by linarith⟩
  refine ⟨fun k hk ↦ ?_, (hind K le_rfl).1⟩
  cases k with
  | zero => exact hz0_le
  | succ j => exact (hind j (Nat.le_of_succ_le_succ hk)).2

/-- Uniform upper bound `L⁻¹ * ‖∇f(x^*)‖ + 6 * √C_4` on `‖Π * z^k‖` along the strongly convex
closed-loop trajectory. -/
def apmcSCGradStepBound {m n : ℕ} (μ L β₀ τ : ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  L⁻¹ * ‖aggSmoothGrad g xStar‖ + 6 * Real.sqrt (apmcSCConst4 μ L β₀ τ f xStar lamStar x₀)

/-- Defining equation for `apmcSCGradStepBound`. -/
theorem apmcSCGradStepBound_def {m n : ℕ} :
    @apmcSCGradStepBound m n = fun μ L β₀ τ f g xStar lamStar x₀ ↦
      L⁻¹ * ‖aggSmoothGrad g xStar‖ +
        6 * Real.sqrt (apmcSCConst4 μ L β₀ τ f xStar lamStar x₀) := by rfl

@[simp, grind =]
theorem apmcSCGradStepBound_apply {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcSCGradStepBound μ L β₀ τ f g xStar lamStar x₀ =
      L⁻¹ * ‖aggSmoothGrad g xStar‖ +
        6 * Real.sqrt (apmcSCConst4 μ L β₀ τ f xStar lamStar x₀) := by rfl

private lemma apmcSCConst4_pos_and_init_le {m n : ℕ} {μ L β₀ τ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hβ₀ : 0 < β₀) (hτ0 : 0 < τ)
    (hkkt : IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar lamStar)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    0 < apmcSCConst4 μ L β₀ τ f xStar lamStar x₀ ∧
      ‖x₀ - xStar‖ ≤ Real.sqrt (apmcSCConst4 μ L β₀ τ f xStar lamStar x₀) := by
  have hL : 0 < L := hμ.trans hμL
  have hgap0 := smoothLagGap_nonneg hkkt x₀
  have hθ_pos : 0 < Real.sqrt (μ / L) := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hterm1 : 0 < 18 / (τ ^ 2 * Real.sqrt (μ / L) ^ 2) := by positivity
  have hterm3 : 0 ≤ β₀⁻¹ * ‖β₀ • (Matrix.consensusProjMatrix (Fin m) * x₀) - lamStar‖ ^ 2 := by
    positivity
  have hC6_gt : μ * ‖x₀ - xStar‖ ^ 2 < apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ := by
    rw [apmcSCConst6_def]; linarith
  have hC6_pos : 0 < apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ :=
    lt_of_le_of_lt (by positivity) hC6_gt
  refine ⟨by rw [apmcSCConst4_def]; positivity, Real.le_sqrt_of_sq_le ?_⟩
  rw [apmcSCConst4_def, le_div_iff₀ hμ]; linarith [sq_nonneg ‖x₀ - xStar‖]

/-- Inductive verification that in the strongly convex regime (`0 < μ < L`), running at least
`aacInnerSteps σ₂ β₀ B_sc (ϑ k) (ε_sub k)` consensus steps at every outer step `k ≤ K` keeps
`‖Π * z^k‖ ≤ B_sc` for all `k ≤ K + 1` and ensures `IsInexactAPMCSeq` up to horizon `K`. -/
theorem apmcClosedLoop_stronglyConvex_gradStep_and_inexact {m n : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m}
    (hg : IsGossipWeightMatrix G W hm) {μ L β₀ τ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (hμ : 0 < μ) (hμL : μ < L) (hβ₀ : 0 < β₀)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτθ : (1 + τ) * Real.sqrt (μ / L) < 1)
    {xStar₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (distAvgObj f) Set.univ xStar₀)
    {θ ϑ ε_sub : ℕ → ℝ} {T : ℕ → ℕ} (x₀ : Matrix (Fin m) (Fin n) ℝ) {K : ℕ}
    (hθ_eq : ∀ k, θ k = Real.sqrt (μ / L))
    (hϑ_eq : ∀ k, ϑ k = (1 - Real.sqrt (μ / L)) ^ (k + 1))
    (hε_eq : ∀ k, ε_sub k = (1 - (1 + τ) * Real.sqrt (μ / L)) ^ (k + 1))
    (hT_ge : ∀ k ≤ K,
      aacInnerSteps (secondSingularValue hg.isNetworkWeightMatrix.1 hm) β₀
        (apmcSCGradStepBound μ L β₀ τ f g (consensusMat m xStar₀)
          (-aggSmoothGrad g (consensusMat m xStar₀)) x₀)
        (ϑ k) (ε_sub k) ≤ T k) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    let xStar := consensusMat m xStar₀
    let lamStar := -aggSmoothGrad g xStar
    let B := apmcSCGradStepBound μ L β₀ τ f g xStar lamStar x₀
    let x := apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀
    (∀ k ≤ K + 1, ‖Matrix.consensusProjMatrix (Fin m) * apmcGradStep L g (apmcExtrap μ L θ x k)‖ ≤
        B) ∧
      IsInexactAPMCSeq μ L β₀ g θ ϑ ε_sub x K := by
  dsimp only
  have hm0 : 0 < m := by omega
  have hL : 0 < L := hμ.trans hμL
  have hmin_sum := (isMinOn_distAvgObj_iff_isMinOn_sum hm0 f xStar₀).mp hmin
  set θ₀ := Real.sqrt (μ / L)
  have hθ₀_pos : 0 < θ₀ := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hθ₀_lt1 : θ₀ < 1 :=
    (Real.sqrt_lt_sqrt (div_pos hμ hL).le ((div_lt_one hL).mpr hμL)).trans_eq Real.sqrt_one
  have h1θ₀_pos : 0 < 1 - θ₀ := sub_pos.mpr hθ₀_lt1
  obtain ⟨hC4_pos, hx0_le⟩ := apmcSCConst4_pos_and_init_le hμ hμL hβ₀ hτ0
    (isMatrixKKTPair_neg_aggSmoothGrad_consensusProj hfam hmin_sum) x₀
  refine apmcClosedLoop_gradStep_and_inexact_of_bounds hg hfam hL hβ₀ xStar₀ x₀
    (apmcSCGradStepBound_apply _ _ _ _ _ _ _ _ _) hx0_le (fun j ↦ ?_)
    (fun j _ ↦ by rw [hϑ_eq]; exact pow_pos h1θ₀_pos (j + 1))
    (fun j _ ↦ by rw [hε_eq]; exact pow_pos (sub_pos.mpr hτθ) (j + 1)) hT_ge (fun j hinex_j ↦ ?_)
  · rw [hθ_eq (j + 1), hθ_eq j]
    have hLθ_sq : L * θ₀ ^ 2 = μ := by
      dsimp [θ₀]; rw [Real.sq_sqrt (div_pos hμ hL).le, mul_div_cancel₀ μ hL.ne']
    have h1 : L * θ₀ - μ = L * θ₀ * (1 - θ₀) := by linear_combination hLθ_sq
    have h2 : L - μ = L * (1 - θ₀) * (1 + θ₀) := by linear_combination hLθ_sq
    have heq : ((L * θ₀ - μ) / (L - μ)) * ((1 - θ₀) / θ₀) = (1 - θ₀) / (1 + θ₀) := by
      rw [h1, h2]
      field_simp [hL.ne', h1θ₀_pos.ne', hθ₀_pos.ne', (by positivity : (0 : ℝ) < 1 + θ₀).ne']
    rw [heq]; exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · have hbds := apmc_stronglyConvex_outer_bounds_of_isMinOn hfam hm0 hμ hμL hβ₀ hτ0 hτ1 hmin_sum
      hθ_eq hϑ_eq hinex_j (fun k _ ↦ by rw [hε_eq])
    dsimp only at hbds; rw [apmcClosedLoop_zero] at hbds
    exact Real.le_sqrt_of_sq_le
      (hbds.2.2.1.trans (mul_le_of_le_one_right hC4_pos.le (pow_le_one₀ h1θ₀_pos.le (by linarith))))

/-- Uniform upper bound `L⁻¹ * ‖∇f(x^*)‖ + 6 * √C_9` on `‖Π * z^k‖` along the non-strongly convex
closed-loop trajectory. -/
def apmcNSGradStepBound {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  L⁻¹ * ‖aggSmoothGrad g xStar‖ + 6 * Real.sqrt (apmcNSConst9 L β₀ g xStar x₀)

/-- Defining equation for `apmcNSGradStepBound`. -/
theorem apmcNSGradStepBound_def {m n : ℕ} :
    @apmcNSGradStepBound m n = fun L β₀ g xStar x₀ ↦
      L⁻¹ * ‖aggSmoothGrad g xStar‖ + 6 * Real.sqrt (apmcNSConst9 L β₀ g xStar x₀) := by rfl

@[simp, grind =]
theorem apmcNSGradStepBound_apply {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcNSGradStepBound L β₀ g xStar x₀ =
      L⁻¹ * ‖aggSmoothGrad g xStar‖ + 6 * Real.sqrt (apmcNSConst9 L β₀ g xStar x₀) := by rfl

/-- Inductive verification that in the non-strongly convex regime (`μ = 0 < L`), running at least
`aacInnerSteps σ₂ β₀ B_ns (ϑ k) (ε_sub k)` consensus steps at every outer step `k ≤ K` keeps
`‖Π * z^k‖ ≤ B_ns` for all `k ≤ K + 1` and ensures `IsInexactAPMCSeq` up to horizon `K`. -/
theorem apmcClosedLoop_nonStronglyConvex_gradStep_and_inexact {m n : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m}
    (hg : IsGossipWeightMatrix G W hm) {L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g) (hL : 0 < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (distAvgObj f) Set.univ xStar₀)
    {θ ϑ ε_sub : ℕ → ℝ} {T : ℕ → ℕ} (x₀ : Matrix (Fin m) (Fin n) ℝ) {K : ℕ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2)
    (hϑ_eq : ∀ k, ϑ k = θ k ^ 2) (hε_eq : ∀ k, ε_sub k = 1 / ((k : ℝ) + 1) ^ 6)
    (hT_ge : ∀ k ≤ K,
      aacInnerSteps (secondSingularValue hg.isNetworkWeightMatrix.1 hm) β₀
        (apmcNSGradStepBound L β₀ g (consensusMat m xStar₀) x₀) (ϑ k) (ε_sub k) ≤ T k) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    let xStar := consensusMat m xStar₀
    let B := apmcNSGradStepBound L β₀ g xStar x₀
    let x := apmcClosedLoop 0 L β₀ W σ₂ g θ ϑ T x₀
    (∀ k ≤ K + 1, ‖Matrix.consensusProjMatrix (Fin m) * apmcGradStep L g (apmcExtrap 0 L θ x k)‖ ≤
        B) ∧
      IsInexactAPMCSeq 0 L β₀ g θ ϑ ε_sub x K := by
  dsimp only
  have hm0 : 0 < m := by omega
  have hmin_sum := (isMinOn_distAvgObj_iff_isMinOn_sum hm0 f xStar₀).mp hmin
  set xStar := consensusMat m xStar₀
  have hx0_le : ‖x₀ - xStar‖ ≤ Real.sqrt (apmcNSConst9 L β₀ g xStar x₀) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [apmcNSConst9_def, apmcNSConst11_def, le_div_iff₀ hL]
    have : 0 ≤ ‖aggSmoothGrad g xStar‖ ^ 2 / β₀ := by positivity
    linarith [sq_nonneg ‖x₀ - xStar‖, mul_nonneg hL.le (sq_nonneg ‖x₀ - xStar‖)]
  refine apmcClosedLoop_gradStep_and_inexact_of_bounds hg hfam hL hβ₀ xStar₀ x₀
    (apmcNSGradStepBound_apply _ _ _ _ _) hx0_le (fun j ↦ ?_)
    (fun j _ ↦ by rw [hϑ_eq]; exact pow_pos (hθ_pos j) 2)
    (fun j _ ↦ by rw [hε_eq]; positivity) hT_ge (fun j hinex_j ↦ ?_)
  · have hθj_le1 : θ j ≤ 1 := apmc_theta_le_one hθ0 hθ_pos hrec j
    have hθj1_pos : 0 < θ (j + 1) := hθ_pos (j + 1)
    have hθj_pos : 0 < θ j := hθ_pos j
    have heq : ((L * θ (j + 1) - 0) / (L - 0)) * ((1 - θ j) / θ j) =
        (θ (j + 1) / θ j) * (1 - θ j) := by field_simp [hL.ne', hθj_pos.ne']; ring
    rw [heq]
    have hid : (θ (j + 1) / θ j) ^ 2 = 1 - θ (j + 1) := by
      calc (θ (j + 1) / θ j) ^ 2 = θ (j + 1) ^ 2 * (1 / θ j ^ 2) := by ring
        _ = θ (j + 1) ^ 2 * ((1 - θ (j + 1)) / θ (j + 1) ^ 2) := by rw [← hrec j]
        _ = 1 - θ (j + 1) := by field_simp [hθj1_pos.ne']
    have hrat_le1 : θ (j + 1) / θ j ≤ 1 := by nlinarith [div_nonneg hθj1_pos.le hθj_pos.le]
    exact ⟨mul_nonneg (div_nonneg hθj1_pos.le hθj_pos.le) (sub_nonneg.mpr hθj_le1),
      (mul_le_mul hrat_le1 (by linarith) (sub_nonneg.mpr hθj_le1) zero_le_one).trans_eq
        (mul_one 1)⟩
  · have hbds := apmc_nonStronglyConvex_outer_bounds hfam hm0 hL hβ₀ hmin_sum
      hθ0 hθ_pos hrec hϑ_eq hinex_j (fun k _ ↦ by rw [hε_eq])
    dsimp only at hbds; rw [apmcClosedLoop_zero] at hbds
    exact Real.le_sqrt_of_sq_le hbds.2.2.1

end UniformGradStepBounds

/-! ### 4. Strongly Convex Closed-Loop Rate and $\varepsilon$-Complexity -/

section StronglyConvexComplexity

/-- Canonical inner-tolerance slack parameter `τ = (1 - √(μ / L)) / 2`, which satisfies
`0 < τ < 1` and `(1 + τ) * √(μ / L) < 1` for all `0 < μ < L`. -/
def apmcSCTau (μ L : ℝ) : ℝ := (1 - Real.sqrt (μ / L)) / 2

/-- Defining equation for `apmcSCTau`. -/
theorem apmcSCTau_def : apmcSCTau = fun μ L ↦ (1 - Real.sqrt (μ / L)) / 2 := by rfl

@[simp, grind =]
theorem apmcSCTau_apply (μ L : ℝ) : apmcSCTau μ L = (1 - Real.sqrt (μ / L)) / 2 := by rfl

private lemma apmcSCTau_props {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    let θ₀ := Real.sqrt (μ / L)
    let τ := apmcSCTau μ L
    0 < τ ∧ τ < 1 ∧ 1 - (1 + τ) * θ₀ = (1 - θ₀) * (1 - θ₀ / 2) ∧ (1 + τ) * θ₀ < 1 := by
  intro θ₀ τ
  have hL : 0 < L := hμ.trans hμL
  have hθ₀_pos : 0 < θ₀ := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hθ₀_lt1 : θ₀ < 1 :=
    (Real.sqrt_lt_sqrt (div_pos hμ hL).le ((div_lt_one hL).mpr hμL)).trans_eq Real.sqrt_one
  have hfac : 1 - (1 + τ) * θ₀ = (1 - θ₀) * (1 - θ₀ / 2) := by dsimp [τ]; rw [apmcSCTau_apply]; ring
  have hprod_pos : 0 < (1 - θ₀) * (1 - θ₀ / 2) := mul_pos (by linarith) (by linarith)
  exact ⟨by dsimp [τ]; rw [apmcSCTau_apply]; linarith,
    by dsimp [τ]; rw [apmcSCTau_apply]; linarith, hfac, by linarith⟩

/-- Explicit outer gradient-evaluation constant for strongly convex APM-C, independent of both
target accuracy `ε` and network spectrum `σ₂`. -/
def apmcSCGradCompConst {m n : ℕ} (μ L β₀ : ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let xStar := consensusMat m xStar₀
  let lamStar := -aggSmoothGrad g xStar
  let τ := apmcSCTau μ L
  let C₃ := apmcSCConst3 μ L β₀ τ f xStar lamStar x₀
  let C₅ := apmcSCConst5 μ L β₀ τ f g xStar lamStar x₀
  Real.log (max 1 (max ((m : ℝ)⁻¹ * (C₅ + L * C₃ ^ 2 / 2)) (Real.sqrt ((m : ℝ)⁻¹) * C₃))) + 3

/-- Defining equation for `apmcSCGradCompConst`. -/
theorem apmcSCGradCompConst_def {m n : ℕ} (μ L β₀ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcSCGradCompConst μ L β₀ f g xStar₀ x₀ =
      let xStar := consensusMat m xStar₀
      let lamStar := -aggSmoothGrad g xStar
      let τ := apmcSCTau μ L
      let C₃ := apmcSCConst3 μ L β₀ τ f xStar lamStar x₀
      let C₅ := apmcSCConst5 μ L β₀ τ f g xStar lamStar x₀
      Real.log (max 1 (max ((m : ℝ)⁻¹ * (C₅ + L * C₃ ^ 2 / 2)) (Real.sqrt ((m : ℝ)⁻¹) * C₃))) +
        3 := by rfl

/-- Explicit neighbor-communication constant for strongly convex APM-C, independent of both target
accuracy `ε` and network spectrum `σ₂`. -/
def apmcSCCommConst {m n : ℕ} (μ L β₀ : ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let xStar := consensusMat m xStar₀
  let B := apmcSCGradStepBound μ L β₀ (apmcSCTau μ L) f g xStar (-aggSmoothGrad g xStar) x₀
  let L₀ := max 0 (Real.log (2 * β₀ * B ^ 2)) + 1
  let Cg := apmcSCGradCompConst μ L β₀ f g xStar₀ x₀
  L₀ * Cg + 5 * Cg ^ 2

/-- Defining equation for `apmcSCCommConst`. -/
theorem apmcSCCommConst_def {m n : ℕ} (μ L β₀ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcSCCommConst μ L β₀ f g xStar₀ x₀ =
      let xStar := consensusMat m xStar₀
      let B := apmcSCGradStepBound μ L β₀ (apmcSCTau μ L) f g xStar (-aggSmoothGrad g xStar) x₀
      let L₀ := max 0 (Real.log (2 * β₀ * B ^ 2)) + 1
      let Cg := apmcSCGradCompConst μ L β₀ f g xStar₀ x₀
      L₀ * Cg + 5 * Cg ^ 2 := by rfl

private lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have h1u_pos : 0 < 1 - u := by linarith
  rw [← Real.log_inv]
  have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by rw [inv_eq_one_div, div_le_iff₀ h1u_pos]; nlinarith
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  exact (Real.log_le_log (inv_pos.mpr h1u_pos) (hinv_le.trans hexp)).trans_eq (Real.log_exp (2 * u))

/-- Closed-loop linear convergence rate at any horizon `K` for strongly convex smooth distributed
optimization (`0 < μ < L`; Theorem 1, `APM.tex:744–752`) with `θ_k = √(μ / L)`,
`ϑ_k = (1 - √(μ / L))^{k + 1}`, and canonical inner-loop schedule
`T_k = aacInnerSteps σ₂ β₀ B_sc (ϑ k) (ε_sub k)`. -/
theorem apmc_stronglyConvex_closedLoop_rate {m n : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m}
    (hg : IsGossipWeightMatrix G W hm) {μ L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (hμ : 0 < μ) (hμL : μ < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (distAvgObj f) Set.univ xStar₀)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    let xStar := consensusMat m xStar₀
    let lamStar := -aggSmoothGrad g xStar
    let θ₀ := Real.sqrt (μ / L)
    let τ := apmcSCTau μ L
    let θ : ℕ → ℝ := fun _ ↦ θ₀
    let ϑ : ℕ → ℝ := fun k ↦ (1 - θ₀) ^ (k + 1)
    let ε_sub : ℕ → ℝ := fun k ↦ (1 - (1 + τ) * θ₀) ^ (k + 1)
    let B := apmcSCGradStepBound μ L β₀ τ f g xStar lamStar x₀
    let T : ℕ → ℕ := fun k ↦ aacInnerSteps σ₂ β₀ B (ϑ k) (ε_sub k)
    let x := apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀
    let C₃ := apmcSCConst3 μ L β₀ τ f xStar lamStar x₀
    let C₅ := apmcSCConst5 μ L β₀ τ f g xStar lamStar x₀
    distAvgObj f (rowAvg (x (K + 1))) - distAvgObj f xStar₀ ≤
        (m : ℝ)⁻¹ * (C₅ * (1 - θ₀) ^ (K + 1) + (L * C₃ ^ 2 / 2) * (1 - θ₀) ^ (2 * K + 2)) ∧
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖agentRow (x (K + 1)) i - rowAvg (x (K + 1))‖ ^ 2 ≤
        (m : ℝ)⁻¹ * (C₃ * (1 - θ₀) ^ (K + 1)) ^ 2 := by
  dsimp only
  have hm0 : 0 < m := by omega
  obtain ⟨hτ0, hτ1, _, hτθ⟩ := apmcSCTau_props hμ hμL
  have hinex := (apmcClosedLoop_stronglyConvex_gradStep_and_inexact hg hfam hμ hμL hβ₀ hτ0 hτ1 hτθ
    hmin x₀ (K := K) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ le_rfl)).2
  have hbds := apmc_stronglyConvex_outer_bounds_of_isMinOn hfam hm0 hμ hμL hβ₀ hτ0 hτ1
    ((isMinOn_distAvgObj_iff_isMinOn_sum hm0 f xStar₀).mp hmin)
    (K := K) (fun _ ↦ rfl) (fun _ ↦ rfl) hinex (fun _ _ ↦ le_rfl)
  dsimp only at hbds; rw [apmcClosedLoop_zero] at hbds
  refine ⟨?_, ?_⟩
  · rw [distAvgObj_rowAvg_sub]; exact mul_le_mul_of_nonneg_left hbds.2.2.2 (by positivity)
  · rw [inv_mul_sum_norm_agentRow_sub_rowAvg_sq hm0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbds.2.1 2) (by positivity)

/-- Explicit gradient-evaluation and neighbor-communication complexity of closed-loop APM-C under
strong convexity (`0 < μ < L`; Theorem 1, `APM.tex:744–752`): for every `0 < ε`, there exists
`N ≥ 1` achieving both `distAvgObj f (rowAvg (x N)) - distAvgObj f xStar₀ ≤ ε` and
`(1 / m) * ∑ i, ‖x_{(i)}^N - rowAvg (x N)‖² ≤ ε²` using at most
`apmcSCGradCompConst * √(L / μ) * max 1 (log (1 / ε))` gradient evaluations and
`O(log²(1 / ε) / √(1 - σ₂))` communications (sharpening to
`apmcSCCommConst * √(L / (μ * (1 - σ₂))) * (max 1 (log (1 / ε)))²` whenever `4 * μ ≤ L`). -/
theorem apmc_stronglyConvex_complexity {m n : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m}
    (hg : IsGossipWeightMatrix G W hm) {μ L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (hμ : 0 < μ) (hμL : μ < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (distAvgObj f) Set.univ xStar₀)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    let xStar := consensusMat m xStar₀
    let lamStar := -aggSmoothGrad g xStar
    let θ₀ := Real.sqrt (μ / L)
    let τ := apmcSCTau μ L
    let θ : ℕ → ℝ := fun _ ↦ θ₀
    let ϑ : ℕ → ℝ := fun k ↦ (1 - θ₀) ^ (k + 1)
    let ε_sub : ℕ → ℝ := fun k ↦ (1 - (1 + τ) * θ₀) ^ (k + 1)
    let B := apmcSCGradStepBound μ L β₀ τ f g xStar lamStar x₀
    let T : ℕ → ℕ := fun k ↦ aacInnerSteps σ₂ β₀ B (ϑ k) (ε_sub k)
    let x := apmcClosedLoop μ L β₀ W σ₂ g θ ϑ T x₀
    let Cg := apmcSCGradCompConst μ L β₀ f g xStar₀ x₀
    let Cc := apmcSCCommConst μ L β₀ f g xStar₀ x₀
    let D := -Real.log ((1 - θ₀) ^ 2 * (1 - θ₀ / 2))
    let L₀ := max 0 (Real.log (2 * β₀ * B ^ 2)) + 1
    ∃ N : ℕ, 1 ≤ N ∧
      distAvgObj f (rowAvg (x N)) - distAvgObj f xStar₀ ≤ ε ∧
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖agentRow (x N) i - rowAvg (x N)‖ ^ 2 ≤ ε ^ 2 ∧
      (N : ℝ) ≤ Cg * Real.sqrt (L / μ) * max 1 (Real.log (1 / ε)) ∧
      (apmcTotalComm T N : ℝ) ≤
        ((L₀ * Cg * Real.sqrt (L / μ) + D * Cg ^ 2 * (L / μ)) / Real.sqrt (1 - σ₂)) *
          (max 1 (Real.log (1 / ε))) ^ 2 ∧
      (4 * μ ≤ L →
        (apmcTotalComm T N : ℝ) ≤
          Cc * Real.sqrt (L / (μ * (1 - σ₂))) * (max 1 (Real.log (1 / ε))) ^ 2) := by
  intro σ₂ xStar lamStar θ₀ τ θ ϑ ε_sub B T x Cg Cc D L₀
  have hm0 : 0 < m := by omega
  have hL : 0 < L := hμ.trans hμL
  obtain ⟨hτ0, hτ1, hfac_τ, hτθ⟩ := apmcSCTau_props hμ hμL
  set C₃ := apmcSCConst3 μ L β₀ τ f xStar lamStar x₀
  set C₅ := apmcSCConst5 μ L β₀ τ f g xStar lamStar x₀
  set A := max 1 (max ((m : ℝ)⁻¹ * (C₅ + L * C₃ ^ 2 / 2)) (Real.sqrt ((m : ℝ)⁻¹) * C₃))
  set K := Nat.ceil (max 0 (Real.log (A / ε)) * Real.sqrt (L / μ))
  set N := K + 1
  have hθ₀_pos : 0 < θ₀ := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hθ₀_lt1 : θ₀ < 1 :=
    (Real.sqrt_lt_sqrt (div_pos hμ hL).le ((div_lt_one hL).mpr hμL)).trans_eq Real.sqrt_one
  have h1θ₀_pos : 0 < 1 - θ₀ := sub_pos.mpr hθ₀_lt1
  have hsqrt_Lμ_ge1 : 1 ≤ Real.sqrt (L / μ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hμ).mpr hμL.le)
  have hsqrt_prod : θ₀ * Real.sqrt (L / μ) = 1 := by
    have hmul1 : (μ / L) * (L / μ) = 1 := by field_simp [hμ.ne', hL.ne']
    dsimp [θ₀]; rw [← Real.sqrt_mul (div_pos hμ hL).le, hmul1, Real.sqrt_one]
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hpow_le_eps : A * (1 - θ₀) ^ N ≤ ε := by
    have hpow_exp : (1 - θ₀) ^ N ≤ Real.exp (-(θ₀ * (N : ℝ))) := by
      calc (1 - θ₀) ^ N ≤ (Real.exp (-θ₀)) ^ N :=
            pow_le_pow_left₀ h1θ₀_pos.le (by linarith [Real.add_one_le_exp (-θ₀)]) N
        _ = Real.exp (-(θ₀ * (N : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
    have hlog_le_N : Real.log (A / ε) ≤ θ₀ * (N : ℝ) := by
      have hceil : max 0 (Real.log (A / ε)) * Real.sqrt (L / μ) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith)
      have hmul := mul_le_mul_of_nonneg_left hceil hθ₀_pos.le
      have hlhs : θ₀ * (max 0 (Real.log (A / ε)) * Real.sqrt (L / μ)) =
          max 0 (Real.log (A / ε)) := by
        calc θ₀ * (max 0 (Real.log (A / ε)) * Real.sqrt (L / μ))
            = max 0 (Real.log (A / ε)) * (θ₀ * Real.sqrt (L / μ)) := by ring
          _ = max 0 (Real.log (A / ε)) := by rw [hsqrt_prod, mul_one]
      exact (le_max_right 0 _).trans (hlhs ▸ hmul)
    have hexp_le : Real.exp (-(θ₀ * (N : ℝ))) ≤ ε / A := by
      calc Real.exp (-(θ₀ * (N : ℝ)))
          ≤ Real.exp (-Real.log (A / ε)) := Real.exp_le_exp.mpr (neg_le_neg hlog_le_N)
        _ = ε / A := by rw [Real.exp_neg, Real.exp_log (div_pos hA_pos hε), inv_div]
    exact (mul_le_mul_of_nonneg_left (hpow_exp.trans hexp_le) hA_pos.le).trans_eq
      (mul_div_cancel₀ ε hA_pos.ne')
  obtain ⟨hrate_obj, hrate_cons⟩ :=
    apmc_stronglyConvex_closedLoop_rate hg hfam hμ hμL hβ₀ hmin x₀ K
  obtain ⟨hC4_pos, _⟩ := apmcSCConst4_pos_and_init_le hμ hμL hβ₀ hτ0
    (isMatrixKKTPair_neg_aggSmoothGrad_consensusProj hfam
      ((isMinOn_distAvgObj_iff_isMinOn_sum hm0 f xStar₀).mp hmin)) x₀
  have hC6_pos : 0 < apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ := by
    have hC4_pos' : 0 < 2 * apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ / μ := by
      rwa [← apmcSCConst4_def]
    linarith [(div_pos_iff_of_pos_right hμ).mp hC4_pos']
  have hC3_nn : 0 ≤ C₃ := by dsimp [C₃]; rw [apmcSCConst3_def]; positivity
  have hobj_eps : distAvgObj f (rowAvg (x N)) - distAvgObj f xStar₀ ≤ ε := by
    have hpow2 : (1 - θ₀) ^ (2 * K + 2) ≤ (1 - θ₀) ^ N := by
      rw [show 2 * K + 2 = N + N by dsimp [N]; omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg h1θ₀_pos.le N)
        (pow_le_one₀ h1θ₀_pos.le (by linarith))
    have hA1 : (m : ℝ)⁻¹ * (C₅ + L * C₃ ^ 2 / 2) ≤ A :=
      (le_max_left _ _).trans (le_max_right 1 _)
    have hstep : (m : ℝ)⁻¹ * (C₅ * (1 - θ₀) ^ N + (L * C₃ ^ 2 / 2) * (1 - θ₀) ^ (2 * K + 2)) ≤
        A * (1 - θ₀) ^ N := by
      calc (m : ℝ)⁻¹ * (C₅ * (1 - θ₀) ^ N + (L * C₃ ^ 2 / 2) * (1 - θ₀) ^ (2 * K + 2))
          ≤ (m : ℝ)⁻¹ * (C₅ * (1 - θ₀) ^ N + (L * C₃ ^ 2 / 2) * (1 - θ₀) ^ N) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow2 (by positivity))) (by positivity)
        _ = ((m : ℝ)⁻¹ * (C₅ + L * C₃ ^ 2 / 2)) * (1 - θ₀) ^ N := by ring
        _ ≤ A * (1 - θ₀) ^ N := mul_le_mul_of_nonneg_right hA1 (pow_nonneg h1θ₀_pos.le N)
    exact hrate_obj.trans (hstep.trans hpow_le_eps)
  have hcons_eps : (m : ℝ)⁻¹ * ∑ i : Fin m, ‖agentRow (x N) i - rowAvg (x N)‖ ^ 2 ≤ ε ^ 2 := by
    have hA2 : Real.sqrt ((m : ℝ)⁻¹) * C₃ ≤ A := (le_max_right _ _).trans (le_max_right 1 _)
    have hrt : (Real.sqrt ((m : ℝ)⁻¹) * C₃) * (1 - θ₀) ^ N ≤ ε :=
      (mul_le_mul_of_nonneg_right hA2 (pow_nonneg h1θ₀_pos.le N)).trans hpow_le_eps
    have hsq := pow_le_pow_left₀ (by positivity) hrt 2
    have hlhs : ((Real.sqrt ((m : ℝ)⁻¹) * C₃) * (1 - θ₀) ^ N) ^ 2 =
        (m : ℝ)⁻¹ * (C₃ * (1 - θ₀) ^ N) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact hrate_cons.trans (hlhs ▸ hsq)
  set M := max 1 (Real.log (1 / ε))
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  have hCg_eq : Cg = Real.log A + 3 := apmcSCGradCompConst_def _ _ _ _ _ _ _
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA_ge1
  have hCg_pos : 0 < Cg := by rw [hCg_eq]; linarith
  have hN_le : (N : ℝ) ≤ Cg * Real.sqrt (L / μ) * M := by
    have hlog_le : max 0 (Real.log (A / ε)) ≤ (Real.log A + 1) * M := by
      have h1 : Real.log (A / ε) = Real.log A + Real.log (1 / ε) := by
        rw [div_eq_mul_one_div, Real.log_mul hA_pos.ne' (by positivity)]
      have hm1 : Real.log A ≤ Real.log A * M := le_mul_of_one_le_right hlogA_nn hM_ge1
      exact max_le (by positivity) (by linarith [le_max_right 1 (Real.log (1 / ε))])
    have hceil_lt : (K : ℝ) < max 0 (Real.log (A / ε)) * Real.sqrt (L / μ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have htwo_le : (2 : ℝ) ≤ 2 * Real.sqrt (L / μ) * M := by
      linarith [one_le_mul_of_one_le_of_one_le hsqrt_Lμ_ge1 hM_ge1]
    calc (N : ℝ) = (K : ℝ) + 1 := by dsimp [N]; push_cast; rfl
      _ ≤ ((Real.log A + 1) * M) * Real.sqrt (L / μ) + 2 * Real.sqrt (L / μ) * M :=
          (by linarith : (K : ℝ) + 1 ≤ max 0 (Real.log (A / ε)) * Real.sqrt (L / μ) + 2).trans
            (add_le_add (mul_le_mul_of_nonneg_right hlog_le (Real.sqrt_nonneg _)) htwo_le)
      _ = Cg * Real.sqrt (L / μ) * M := by rw [hCg_eq]; ring
  set s := Real.sqrt (1 - σ₂)
  have hσ₀ : 0 ≤ σ₂ := secondSingularValue_nonneg hg.isNetworkWeightMatrix hm
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hg.secondSingularValue_lt_one)
  have hs_le1 : s ≤ 1 := (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  have hB_pos : 0 < B := by dsimp [B]; rw [apmcSCGradStepBound_apply]; positivity
  set r_base := (1 - θ₀) ^ 2 * (1 - θ₀ / 2)
  have hr_pos : 0 < r_base := mul_pos (pow_pos h1θ₀_pos 2) (by linarith)
  have hr_lt1 : r_base < 1 := by
    dsimp [r_base]; have : (1 - θ₀) ^ 2 < 1 := by nlinarith
    nlinarith
  have hD_pos : 0 < D := neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
  have hTk_le : ∀ k : ℕ, (T k : ℝ) ≤ (L₀ + ((k : ℝ) + 1) * D) / s := fun k ↦ by
    dsimp [T]; rw [aacInnerSteps_def]
    have hdenom : ϑ k * ε_sub k = r_base ^ (k + 1) := by
      dsimp [ϑ, ε_sub, r_base]; rw [hfac_τ, ← mul_pow]; ring
    have hq_log : Real.log (2 * β₀ * B ^ 2 / (ϑ k * ε_sub k)) =
        Real.log (2 * β₀ * B ^ 2) + ((k : ℝ) + 1) * D := by
      rw [hdenom, Real.log_div (by positivity) (pow_pos hr_pos (k + 1)).ne', Real.log_pow]
      dsimp [D, r_base]; push_cast; ring
    have hmax_le : max 0 (Real.log (2 * β₀ * B ^ 2 / (ϑ k * ε_sub k))) ≤
        max 0 (Real.log (2 * β₀ * B ^ 2)) + ((k : ℝ) + 1) * D := by
      rw [hq_log]; exact max_le (by positivity) (add_le_add (le_max_right 0 _) le_rfl)
    have hceil1 := (Nat.ceil_lt_add_one
      (div_nonneg (le_max_left 0 (Real.log (2 * β₀ * B ^ 2 / (ϑ k * ε_sub k)))) hs_pos.le)).le
    calc (Nat.ceil (max 0 (Real.log (2 * β₀ * B ^ 2 / (ϑ k * ε_sub k))) / s) : ℝ)
        ≤ (max 0 (Real.log (2 * β₀ * B ^ 2)) + ((k : ℝ) + 1) * D) / s + 1 / s :=
          hceil1.trans (add_le_add (div_le_div_of_nonneg_right hmax_le hs_pos.le)
            ((one_le_div hs_pos).mpr hs_le1))
      _ = (L₀ + ((k : ℝ) + 1) * D) / s := by dsimp [L₀]; ring
  have hcomm_N : (apmcTotalComm T N : ℝ) ≤ ((N : ℝ) * L₀ + (N : ℝ) ^ 2 * D) / s := by
    rw [apmcTotalComm_def, Nat.cast_sum]
    calc ∑ k ∈ Finset.range N, (T k : ℝ)
        ≤ ∑ _k ∈ Finset.range N, (L₀ + (N : ℝ) * D) / s := Finset.sum_le_sum fun k hk ↦
          (hTk_le k).trans (div_le_div_of_nonneg_right (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)) hD_pos.le)) hs_pos.le)
      _ = ((N : ℝ) * L₀ + (N : ℝ) ^ 2 * D) / s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hN_le_M2 : (N : ℝ) ≤ Cg * Real.sqrt (L / μ) * M ^ 2 := by
    calc (N : ℝ) ≤ Cg * Real.sqrt (L / μ) * M := hN_le
      _ ≤ Cg * Real.sqrt (L / μ) * (M * M) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hM_ge1) (by positivity)
      _ = Cg * Real.sqrt (L / μ) * M ^ 2 := by ring
  have hN2_le : (N : ℝ) ^ 2 ≤ Cg ^ 2 * (L / μ) * M ^ 2 := by
    calc (N : ℝ) ^ 2 ≤ (Cg * Real.sqrt (L / μ) * M) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
      _ = Cg ^ 2 * (L / μ) * M ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hL hμ).le]
  have hcomm_gen : (apmcTotalComm T N : ℝ) ≤
      ((L₀ * Cg * Real.sqrt (L / μ) + D * Cg ^ 2 * (L / μ)) / s) * M ^ 2 := by
    have hnum : (N : ℝ) * L₀ + (N : ℝ) ^ 2 * D ≤
        (L₀ * Cg * Real.sqrt (L / μ) + D * Cg ^ 2 * (L / μ)) * M ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hN_le_M2 (by positivity : 0 ≤ L₀),
        mul_le_mul_of_nonneg_right hN2_le hD_pos.le]
    exact (hcomm_N.trans (div_le_div_of_nonneg_right hnum hs_pos.le)).trans_eq (by ring)
  refine ⟨N, by dsimp [N]; omega, hobj_eps, hcons_eps, hN_le, hcomm_gen, fun h4μ ↦ ?_⟩
  have hθ₀_half : θ₀ ≤ 1 / 2 :=
    (Real.sqrt_le_sqrt (by rw [div_le_iff₀ hL]; linarith : μ / L ≤ (1 / 2 : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hD_le : D ≤ 5 * θ₀ := by
    dsimp [D]; rw [Real.log_mul (pow_pos h1θ₀_pos 2).ne' (by linarith), Real.log_pow]
    have h1 := neg_log_one_sub_le_two_mul hθ₀_pos.le hθ₀_half
    have h2 := neg_log_one_sub_le_two_mul (u := θ₀ / 2) (by positivity) (by linarith)
    push_cast; linarith
  have hLμ_θ : (L / μ) * θ₀ = Real.sqrt (L / μ) := by
    calc (L / μ) * θ₀ = Real.sqrt (L / μ) ^ 2 * θ₀ := by rw [Real.sq_sqrt (div_pos hL hμ).le]
      _ = Real.sqrt (L / μ) * (θ₀ * Real.sqrt (L / μ)) := by ring
      _ = Real.sqrt (L / μ) := by rw [hsqrt_prod, mul_one]
  have hsqrt_comb : Real.sqrt (L / μ) / s = Real.sqrt (L / (μ * (1 - σ₂))) := by
    dsimp [s]; rw [← Real.sqrt_div (div_pos hL hμ).le, div_div]
  have hnum_sharp : L₀ * Cg * Real.sqrt (L / μ) + D * Cg ^ 2 * (L / μ) ≤
      Cc * Real.sqrt (L / μ) := by
    have hm_D : D * Cg ^ 2 * (L / μ) ≤ 5 * Cg ^ 2 * Real.sqrt (L / μ) := by
      calc D * Cg ^ 2 * (L / μ) ≤ (5 * θ₀) * Cg ^ 2 * (L / μ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hD_le (sq_nonneg Cg)) (div_pos hL hμ).le
        _ = 5 * Cg ^ 2 * ((L / μ) * θ₀) := by ring
        _ = 5 * Cg ^ 2 * Real.sqrt (L / μ) := by rw [hLμ_θ]
    have hCc_eq : Cc = L₀ * Cg + 5 * Cg ^ 2 := apmcSCCommConst_def _ _ _ _ _ _ _
    rw [hCc_eq]; linarith
  calc (apmcTotalComm T N : ℝ)
      ≤ ((Cc * Real.sqrt (L / μ)) / s) * M ^ 2 := hcomm_gen.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_sharp hs_pos.le) (sq_nonneg M))
    _ = Cc * Real.sqrt (L / (μ * (1 - σ₂))) * M ^ 2 := by rw [← hsqrt_comb]; ring

end StronglyConvexComplexity

/-! ### 5. Non-Strongly Convex Closed-Loop Rate and $\varepsilon$-Complexity -/

section NonStronglyConvexComplexity

/-- The inverse Nesterov weight sequence `k ↦ (TauCeti.nesterovWeight k)⁻¹` satisfies all three
outer-loop momentum conditions `θ 0 = 1`, `0 < θ k`, and
`(1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2`. -/
theorem apmc_nesterovWeight_inv_recurrence :
    let θ : ℕ → ℝ := fun k ↦ (TauCeti.nesterovWeight k)⁻¹
    θ 0 = 1 ∧ (∀ k, 0 < θ k) ∧ ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2 := by
  dsimp only
  refine ⟨by simp, fun k ↦ inv_pos.mpr (TauCeti.nesterovWeight_pos k), fun k ↦ ?_⟩
  have h1 := (TauCeti.nesterovWeight_pos (k + 1)).ne'
  have h0 := (TauCeti.nesterovWeight_pos k).ne'
  have hsq := TauCeti.nesterovWeight_sq_sub k
  field_simp [h1, h0]; linarith

/-- Explicit `β₀`-bounded outer gradient-evaluation constant for non-strongly convex APM-C under
`L * ‖∇f(x^*)‖² ≤ β₀`, independent of both `ε` and `σ₂`. -/
def apmcNSGradCompConst {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let xStar := consensusMat m xStar₀
  let C11_bar := 5 + L⁻¹ + L * ‖x₀ - xStar‖ ^ 2
  let C9_bar := 2 * C11_bar / L
  let C8_bar := (4 * Real.sqrt (2 * β₀ * C11_bar) + 4 * ‖aggSmoothGrad g xStar‖) / β₀
  let C7_bar := 4 * C11_bar + ‖aggSmoothGrad g xStar‖ * C8_bar
  let C10_bar := (‖aggSmoothGrad g xStar‖ + L * Real.sqrt C9_bar) * C8_bar + C7_bar
  let A := max L (max ((m : ℝ)⁻¹ * (C10_bar + L * C8_bar ^ 2 / 2))
    (Real.sqrt ((m : ℝ)⁻¹) * C8_bar))
  Real.sqrt (A / L)

/-- Defining equation for `apmcNSGradCompConst`. -/
theorem apmcNSGradCompConst_def {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcNSGradCompConst L β₀ g xStar₀ x₀ =
      let xStar := consensusMat m xStar₀
      let C11_bar := 5 + L⁻¹ + L * ‖x₀ - xStar‖ ^ 2
      let C9_bar := 2 * C11_bar / L
      let C8_bar := (4 * Real.sqrt (2 * β₀ * C11_bar) + 4 * ‖aggSmoothGrad g xStar‖) / β₀
      let C7_bar := 4 * C11_bar + ‖aggSmoothGrad g xStar‖ * C8_bar
      let C10_bar := (‖aggSmoothGrad g xStar‖ + L * Real.sqrt C9_bar) * C8_bar + C7_bar
      let A := max L (max ((m : ℝ)⁻¹ * (C10_bar + L * C8_bar ^ 2 / 2))
        (Real.sqrt ((m : ℝ)⁻¹) * C8_bar))
      Real.sqrt (A / L) := by rfl

/-- Explicit neighbor-communication constant for non-strongly convex APM-C under
`L * ‖∇f(x^*)‖² ≤ β₀`, independent of both target accuracy `ε` and network spectrum `σ₂`. -/
def apmcNSCommConst {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let B := apmcNSGradStepBound L β₀ g (consensusMat m xStar₀) x₀
  let Cg := apmcNSGradCompConst L β₀ g xStar₀ x₀
  let L₀ := max 0 (Real.log (2 * β₀ * B ^ 2)) + 1
  (Cg + 2) * (L₀ + 8 * (Real.log (Cg + 2) + (1 / 2) * max 0 (Real.log L) + 1 / 2))

/-- Defining equation for `apmcNSCommConst`. -/
theorem apmcNSCommConst_def {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar₀ : EuclideanSpace ℝ (Fin n)) (x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcNSCommConst L β₀ g xStar₀ x₀ =
      let B := apmcNSGradStepBound L β₀ g (consensusMat m xStar₀) x₀
      let Cg := apmcNSGradCompConst L β₀ g xStar₀ x₀
      let L₀ := max 0 (Real.log (2 * β₀ * B ^ 2)) + 1
      (Cg + 2) * (L₀ + 8 * (Real.log (Cg + 2) + (1 / 2) * max 0 (Real.log L) + 1 / 2)) := by rfl

/-- Closed-loop $O(1 / (K + 2)^2)$ convergence rate and per-step logarithmic inner-loop
communication bound at any horizon `K` for non-strongly convex smooth distributed optimization
(`μ = 0 < L`; Theorem 2, `APM.tex:755–757`) under `0 < β₀` and `L * ‖∇f(x^*)‖² ≤ β₀`. -/
theorem apmc_nonStronglyConvex_closedLoop_rate {m n : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m}
    (hg : IsGossipWeightMatrix G W hm) {L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g) (hL : 0 < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (distAvgObj f) Set.univ xStar₀)
    (hβ_ge : L * ‖aggSmoothGrad g (consensusMat m xStar₀)‖ ^ 2 ≤ β₀)
    {θ ϑ : ℕ → ℝ} (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2) (hϑ_eq : ∀ k, ϑ k = θ k ^ 2)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    let xStar := consensusMat m xStar₀
    let ε_sub : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 6
    let B := apmcNSGradStepBound L β₀ g xStar x₀
    let T : ℕ → ℕ := fun k ↦ aacInnerSteps σ₂ β₀ B (ϑ k) (ε_sub k)
    let x := apmcClosedLoop 0 L β₀ W σ₂ g θ ϑ T x₀
    let C₈ := apmcNSConst8 L β₀ g xStar x₀
    let C₁₀ := apmcNSConst10 L β₀ g xStar x₀
    apmcNSConst11 L β₀ g xStar x₀ ≤ 5 + L⁻¹ + L * ‖x₀ - xStar‖ ^ 2 ∧
      (∀ k, T k ≤ Nat.ceil ((max 0 (Real.log (2 * β₀ * B ^ 2)) + 8 * Real.log ((k : ℝ) + 1)) /
        Real.sqrt (1 - σ₂))) ∧
      distAvgObj f (rowAvg (x (K + 1))) - distAvgObj f xStar₀ ≤
        (m : ℝ)⁻¹ * (C₁₀ / ((K : ℝ) + 2) ^ 2 + L * C₈ ^ 2 / (2 * ((K : ℝ) + 2) ^ 4)) ∧
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖agentRow (x (K + 1)) i - rowAvg (x (K + 1))‖ ^ 2 ≤
        (m : ℝ)⁻¹ * (C₈ / ((K : ℝ) + 2) ^ 2) ^ 2 := by
  intro σ₂ xStar ε_sub B T x C₈ C₁₀
  have hm0 : 0 < m := by omega
  have hC11_le : apmcNSConst11 L β₀ g xStar x₀ ≤ 5 + L⁻¹ + L * ‖x₀ - xStar‖ ^ 2 := by
    rw [apmcNSConst11_def]
    have hdiv : ‖aggSmoothGrad g xStar‖ ^ 2 / β₀ ≤ L⁻¹ := by
      calc ‖aggSmoothGrad g xStar‖ ^ 2 / β₀
          = (L * ‖aggSmoothGrad g xStar‖ ^ 2) / (L * β₀) := by field_simp [hL.ne']
        _ ≤ β₀ / (L * β₀) := div_le_div_of_nonneg_right hβ_ge (by positivity)
        _ = L⁻¹ := by field_simp [hβ₀.ne', hL.ne']
    linarith
  have hB_pos : 0 < B := by
    have : 0 < apmcNSConst9 L β₀ g xStar x₀ := by
      rw [apmcNSConst9_def, apmcNSConst11_def]; positivity
    dsimp [B]; rw [apmcNSGradStepBound_apply]; positivity
  have hs_pos : 0 < Real.sqrt (1 - σ₂) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hg.secondSingularValue_lt_one)
  have hTk_bound : ∀ k : ℕ, T k ≤
      Nat.ceil ((max 0 (Real.log (2 * β₀ * B ^ 2)) + 8 * Real.log ((k : ℝ) + 1)) /
        Real.sqrt (1 - σ₂)) := fun k ↦ by
    dsimp [T]; rw [aacInnerSteps_def]
    refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ hs_pos.le)
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hϑ_lb : (((k : ℝ) + 1) ^ 2)⁻¹ ≤ ϑ k := by
      rw [hϑ_eq k, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_add_one_le_apmc_theta hθ0 hθ_pos hrec k) 2
    have hprod_lb : (((k : ℝ) + 1) ^ 8)⁻¹ ≤ ϑ k * ε_sub k := by
      dsimp [ε_sub]
      calc (((k : ℝ) + 1) ^ 8)⁻¹
          = (((k : ℝ) + 1) ^ 2)⁻¹ * (1 / ((k : ℝ) + 1) ^ 6) := by field_simp [hk1_pos.ne']
        _ ≤ ϑ k * (1 / ((k : ℝ) + 1) ^ 6) := mul_le_mul_of_nonneg_right hϑ_lb (by positivity)
    have hquot_le : 2 * β₀ * B ^ 2 / (ϑ k * ε_sub k) ≤ 2 * β₀ * B ^ 2 * ((k : ℝ) + 1) ^ 8 :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_lb).trans_eq
        (div_inv_eq_mul _ _)
    have hprod_pos : 0 < ϑ k * ε_sub k := lt_of_lt_of_le (by positivity) hprod_lb
    have hlog_le : Real.log (2 * β₀ * B ^ 2 / (ϑ k * ε_sub k)) ≤
        max 0 (Real.log (2 * β₀ * B ^ 2)) + 8 * Real.log ((k : ℝ) + 1) := by
      calc Real.log (2 * β₀ * B ^ 2 / (ϑ k * ε_sub k))
          ≤ Real.log (2 * β₀ * B ^ 2 * ((k : ℝ) + 1) ^ 8) :=
            Real.log_le_log (by positivity) hquot_le
        _ = Real.log (2 * β₀ * B ^ 2) + 8 * Real.log ((k : ℝ) + 1) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
        _ ≤ max 0 (Real.log (2 * β₀ * B ^ 2)) + 8 * Real.log ((k : ℝ) + 1) :=
            add_le_add (le_max_right 0 _) le_rfl
    have : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg hk1_ge1
    exact max_le (by positivity) hlog_le
  have hinex := (apmcClosedLoop_nonStronglyConvex_gradStep_and_inexact hg hfam hL hβ₀ hmin x₀
    (K := K) hθ0 hθ_pos hrec hϑ_eq (fun _ ↦ rfl) (fun _ _ ↦ le_rfl)).2
  have hbds := apmc_nonStronglyConvex_outer_bounds hfam hm0 hL hβ₀
    ((isMinOn_distAvgObj_iff_isMinOn_sum hm0 f xStar₀).mp hmin)
    hθ0 hθ_pos hrec hϑ_eq hinex (fun _ _ ↦ le_rfl)
  dsimp only at hbds; rw [apmcClosedLoop_zero] at hbds
  refine ⟨hC11_le, hTk_bound, ?_, ?_⟩
  · rw [distAvgObj_rowAvg_sub]; exact mul_le_mul_of_nonneg_left hbds.2.2.2 (by positivity)
  · rw [inv_mul_sum_norm_agentRow_sub_rowAvg_sq hm0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbds.2.1 2) (by positivity)

/-- Explicit gradient-evaluation and neighbor-communication complexity of closed-loop APM-C in the
non-strongly convex regime (`μ = 0 < L`; Theorem 2, `APM.tex:755–757`) under `0 < β₀` and
`L * ‖∇f(x^*)‖² ≤ β₀`: for every `0 < ε`, there exists `N ≥ 1` achieving both
`distAvgObj f (rowAvg (x N)) - distAvgObj f xStar₀ ≤ ε` and
`(1 / m) * ∑ i, ‖x_{(i)}^N - rowAvg (x N)‖² ≤ ε²` using at most
`apmcNSGradCompConst * √(L / ε) + 2` gradient evaluations and
`apmcNSCommConst * (1 / √(1 - σ₂)) * max 1 √(L / ε) * max 1 (log (1 / ε))` total communications
(simplifying directly to `apmcNSCommConst * √(L / (ε * (1 - σ₂))) * max 1 (log (1 / ε))` whenever
`ε ≤ L`). -/
theorem apmc_nonStronglyConvex_complexity {m n : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m}
    (hg : IsGossipWeightMatrix G W hm) {L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g) (hL : 0 < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (distAvgObj f) Set.univ xStar₀)
    (hβ_ge : L * ‖aggSmoothGrad g (consensusMat m xStar₀)‖ ^ 2 ≤ β₀)
    {θ ϑ : ℕ → ℝ} (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2) (hϑ_eq : ∀ k, ϑ k = θ k ^ 2)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    let xStar := consensusMat m xStar₀
    let ε_sub : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 6
    let B := apmcNSGradStepBound L β₀ g xStar x₀
    let T : ℕ → ℕ := fun k ↦ aacInnerSteps σ₂ β₀ B (ϑ k) (ε_sub k)
    let x := apmcClosedLoop 0 L β₀ W σ₂ g θ ϑ T x₀
    let Cg := apmcNSGradCompConst L β₀ g xStar₀ x₀
    let Cc := apmcNSCommConst L β₀ g xStar₀ x₀
    ∃ N : ℕ, 1 ≤ N ∧
      distAvgObj f (rowAvg (x N)) - distAvgObj f xStar₀ ≤ ε ∧
      (m : ℝ)⁻¹ * ∑ i : Fin m, ‖agentRow (x N) i - rowAvg (x N)‖ ^ 2 ≤ ε ^ 2 ∧
      (N : ℝ) ≤ Cg * Real.sqrt (L / ε) + 2 ∧
      (apmcTotalComm T N : ℝ) ≤
        Cc * (1 / Real.sqrt (1 - σ₂)) * max 1 (Real.sqrt (L / ε)) * max 1 (Real.log (1 / ε)) ∧
      (ε ≤ L →
        (apmcTotalComm T N : ℝ) ≤
          Cc * Real.sqrt (L / (ε * (1 - σ₂))) * max 1 (Real.log (1 / ε))) := by
  intro σ₂ xStar ε_sub B T x Cg Cc
  set K := Nat.ceil (Cg * Real.sqrt (L / ε))
  set N := K + 1
  obtain ⟨hC11_le, hTk_ceil, hrate_obj, hrate_cons⟩ :=
    apmc_nonStronglyConvex_closedLoop_rate hg hfam hL hβ₀ hmin hβ_ge hθ0 hθ_pos hrec hϑ_eq x₀ K
  set C11_bar := 5 + L⁻¹ + L * ‖x₀ - xStar‖ ^ 2
  set C9_bar := 2 * C11_bar / L
  set C8_bar := (4 * Real.sqrt (2 * β₀ * C11_bar) + 4 * ‖aggSmoothGrad g xStar‖) / β₀
  set C7_bar := 4 * C11_bar + ‖aggSmoothGrad g xStar‖ * C8_bar
  set C10_bar := (‖aggSmoothGrad g xStar‖ + L * Real.sqrt C9_bar) * C8_bar + C7_bar
  set A := max L (max ((m : ℝ)⁻¹ * (C10_bar + L * C8_bar ^ 2 / 2))
    (Real.sqrt ((m : ℝ)⁻¹) * C8_bar))
  have hA_ge_L : L ≤ A := le_max_left _ _
  have hA_pos : 0 < A := hL.trans_le hA_ge_L
  have hCg_def : Cg = Real.sqrt (A / L) := apmcNSGradCompConst_def _ _ _ _ _
  have hCg_ge1 : 1 ≤ Cg := by
    rw [hCg_def, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hL).mpr hA_ge_L)
  have hCg_sq : Cg ^ 2 * L = A := by
    rw [hCg_def, Real.sq_sqrt (div_pos hA_pos hL).le, div_mul_cancel₀ A hL.ne']
  have hC11_pos : 0 < apmcNSConst11 L β₀ g xStar x₀ := by rw [apmcNSConst11_def]; positivity
  have hC9_le : apmcNSConst9 L β₀ g xStar x₀ ≤ C9_bar := by
    dsimp [C9_bar]; rw [apmcNSConst9_def]; exact div_le_div_of_nonneg_right (by linarith) hL.le
  have hC8_nn : 0 ≤ apmcNSConst8 L β₀ g xStar x₀ := by rw [apmcNSConst8_def]; positivity
  have hC8_le : apmcNSConst8 L β₀ g xStar x₀ ≤ C8_bar := by
    dsimp [C8_bar]; rw [apmcNSConst8_def]; refine div_le_div_of_nonneg_right ?_ hβ₀.le
    linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hC11_le (by positivity : 0 ≤ 2 * β₀))]
  have hC7_le : apmcNSConst7 L β₀ g xStar x₀ ≤ C7_bar := by
    dsimp [C7_bar]; rw [apmcNSConst7_def]
    linarith [mul_le_mul_of_nonneg_left hC8_le (norm_nonneg (aggSmoothGrad g xStar))]
  have hC10_le : apmcNSConst10 L β₀ g xStar x₀ ≤ C10_bar := by
    dsimp [C10_bar]; rw [apmcNSConst10_def]
    have hm1 := mul_le_mul
      (add_le_add (le_refl ‖aggSmoothGrad g xStar‖)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC9_le) hL.le))
      hC8_le hC8_nn (by positivity)
    linarith
  have hA_div_le : A / ((K : ℝ) + 2) ^ 2 ≤ ε := by
    have hK_ge : Cg * Real.sqrt (L / ε) ≤ (K : ℝ) + 2 := (Nat.le_ceil _).trans (by linarith)
    have hsq := pow_le_pow_left₀ (by positivity) hK_ge 2
    rw [mul_pow, Real.sq_sqrt (div_pos hL hε).le, ← mul_div_assoc, hCg_sq] at hsq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 2) ^ 2)]
    linarith [(div_le_iff₀ hε).mp hsq]
  have hobj_eps : distAvgObj f (rowAvg (x N)) - distAvgObj f xStar₀ ≤ ε := by
    have hk2 : (1 : ℝ) ≤ (K : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hK2_pow : ((K : ℝ) + 2) ^ 2 ≤ ((K : ℝ) + 2) ^ 4 :=
      pow_le_pow_right₀ hk2 (by decide : 2 ≤ 4)
    have hinv_pow : 1 / (2 * ((K : ℝ) + 2) ^ 4) ≤ 1 / (2 * ((K : ℝ) + 2) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hC8_sq : apmcNSConst8 L β₀ g xStar x₀ ^ 2 ≤ C8_bar ^ 2 :=
      pow_le_pow_left₀ hC8_nn hC8_le 2
    have hA1 : (m : ℝ)⁻¹ * (C10_bar + L * C8_bar ^ 2 / 2) ≤ A :=
      (le_max_left _ _).trans (le_max_right L _)
    have hq1 : apmcNSConst10 L β₀ g xStar x₀ / ((K : ℝ) + 2) ^ 2 ≤ C10_bar / ((K : ℝ) + 2) ^ 2 :=
      div_le_div_of_nonneg_right hC10_le (by positivity)
    have hq2 : L * apmcNSConst8 L β₀ g xStar x₀ ^ 2 / (2 * ((K : ℝ) + 2) ^ 4) ≤
        (L * C8_bar ^ 2 / 2) / ((K : ℝ) + 2) ^ 2 := by
      calc L * apmcNSConst8 L β₀ g xStar x₀ ^ 2 / (2 * ((K : ℝ) + 2) ^ 4)
          = (L * apmcNSConst8 L β₀ g xStar x₀ ^ 2) * (1 / (2 * ((K : ℝ) + 2) ^ 4)) :=
            div_eq_mul_one_div _ _
        _ ≤ (L * C8_bar ^ 2) * (1 / (2 * ((K : ℝ) + 2) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hC8_sq hL.le) hinv_pow
              (by positivity) (by positivity)
        _ = (L * C8_bar ^ 2 / 2) / ((K : ℝ) + 2) ^ 2 := by field_simp
    have hstep : (m : ℝ)⁻¹ * (apmcNSConst10 L β₀ g xStar x₀ / ((K : ℝ) + 2) ^ 2 +
          L * apmcNSConst8 L β₀ g xStar x₀ ^ 2 / (2 * ((K : ℝ) + 2) ^ 4)) ≤
        A / ((K : ℝ) + 2) ^ 2 := by
      calc (m : ℝ)⁻¹ * (apmcNSConst10 L β₀ g xStar x₀ / ((K : ℝ) + 2) ^ 2 +
              L * apmcNSConst8 L β₀ g xStar x₀ ^ 2 / (2 * ((K : ℝ) + 2) ^ 4))
          ≤ (m : ℝ)⁻¹ * (C10_bar / ((K : ℝ) + 2) ^ 2 + (L * C8_bar ^ 2 / 2) / ((K : ℝ) + 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hq1 hq2) (by positivity)
        _ = ((m : ℝ)⁻¹ * (C10_bar + L * C8_bar ^ 2 / 2)) / ((K : ℝ) + 2) ^ 2 := by ring
        _ ≤ A / ((K : ℝ) + 2) ^ 2 := div_le_div_of_nonneg_right hA1 (by positivity)
    exact hrate_obj.trans (hstep.trans hA_div_le)
  have hcons_eps : (m : ℝ)⁻¹ * ∑ i : Fin m, ‖agentRow (x N) i - rowAvg (x N)‖ ^ 2 ≤ ε ^ 2 := by
    have hA2 : Real.sqrt ((m : ℝ)⁻¹) * C8_bar ≤ A := (le_max_right _ _).trans (le_max_right L _)
    have hrt : Real.sqrt ((m : ℝ)⁻¹) * apmcNSConst8 L β₀ g xStar x₀ / ((K : ℝ) + 2) ^ 2 ≤ ε :=
      (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hC8_le (Real.sqrt_nonneg _)).trans hA2)
        (by positivity)).trans hA_div_le
    have hsq := pow_le_pow_left₀ (by positivity) hrt 2
    have hlhs : (Real.sqrt ((m : ℝ)⁻¹) * apmcNSConst8 L β₀ g xStar x₀ / ((K : ℝ) + 2) ^ 2) ^ 2 =
        (m : ℝ)⁻¹ * (apmcNSConst8 L β₀ g xStar x₀ / ((K : ℝ) + 2) ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow]; ring
    exact hrate_cons.trans (hlhs ▸ hsq)
  have hN_grad : (N : ℝ) ≤ Cg * Real.sqrt (L / ε) + 2 := by
    have hlt : (K : ℝ) < Cg * Real.sqrt (L / ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [N]; push_cast; linarith
  set R_eps := max 1 (Real.sqrt (L / ε))
  set M_log := max 1 (Real.log (1 / ε))
  have hM_ge1 : 1 ≤ M_log := le_max_left 1 _
  have hN_le_R : (N : ℝ) ≤ (Cg + 2) * R_eps := by
    have h1 : Real.sqrt (L / ε) ≤ R_eps := le_max_right 1 _
    have hR_ge1 : 1 ≤ R_eps := le_max_left 1 _
    calc (N : ℝ) ≤ Cg * R_eps + 2 * R_eps :=
          hN_grad.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (by linarith))
      _ = (Cg + 2) * R_eps := by ring
  have hlogN_le : Real.log (N : ℝ) ≤
      (Real.log (Cg + 2) + (1 / 2) * max 0 (Real.log L) + 1 / 2) * M_log := by
    have hlog1 : Real.log (N : ℝ) ≤ Real.log (Cg + 2) + Real.log R_eps :=
      (Real.log_le_log (by dsimp [N]; positivity) hN_le_R).trans_eq
        (Real.log_mul (by linarith) (by positivity))
    have hlogR : Real.log R_eps ≤ (1 / 2) * max 0 (Real.log L) + (1 / 2) * M_log := by
      rcases le_total (Real.sqrt (L / ε)) 1 with hle1 | hge1
      · rw [show R_eps = 1 from max_eq_left hle1, Real.log_one]; positivity
      · rw [show R_eps = Real.sqrt (L / ε) from max_eq_right hge1,
          Real.log_sqrt (div_pos hL hε).le, div_eq_mul_one_div L ε,
          Real.log_mul hL.ne' (by positivity)]
        linarith [le_max_right 0 (Real.log L), le_max_right 1 (Real.log (1 / ε))]
    have hc_nn : 0 ≤ Real.log (Cg + 2) + (1 / 2) * max 0 (Real.log L) :=
      add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    linarith [le_mul_of_one_le_right hc_nn hM_ge1]
  set s := Real.sqrt (1 - σ₂)
  have hσ₀ : 0 ≤ σ₂ := secondSingularValue_nonneg hg.isNetworkWeightMatrix hm
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hg.secondSingularValue_lt_one)
  have hs_le1 : s ≤ 1 := (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  set L₀ := max 0 (Real.log (2 * β₀ * B ^ 2)) + 1
  have hTk_le_N : ∀ k ∈ Finset.range N, (T k : ℝ) ≤ (L₀ + 8 * Real.log (N : ℝ)) / s := by
    intro k hk
    have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hlog_kN := Real.log_le_log (by positivity) hkN
    have h1 : (T k : ℝ) ≤
        (max 0 (Real.log (2 * β₀ * B ^ 2)) + 8 * Real.log ((k : ℝ) + 1)) / s + 1 :=
      (Nat.cast_le.mpr (hTk_ceil k)).trans
        (Nat.ceil_lt_add_one (div_nonneg (add_nonneg (le_max_left 0 _)
          (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))))
          hs_pos.le)).le
    calc (T k : ℝ)
        ≤ (max 0 (Real.log (2 * β₀ * B ^ 2)) + 8 * Real.log (N : ℝ)) / s + 1 / s :=
          h1.trans (add_le_add (div_le_div_of_nonneg_right (by linarith) hs_pos.le)
            ((one_le_div hs_pos).mpr hs_le1))
      _ = (L₀ + 8 * Real.log (N : ℝ)) / s := by dsimp [L₀]; ring
  have hcomm_gen : (apmcTotalComm T N : ℝ) ≤ Cc * (1 / s) * R_eps * M_log := by
    rw [apmcTotalComm_def, Nat.cast_sum]
    have hsum1 : ∑ k ∈ Finset.range N, (T k : ℝ) ≤ (N : ℝ) * ((L₀ + 8 * Real.log (N : ℝ)) / s) :=
      (Finset.sum_le_sum hTk_le_N).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hL0_M : L₀ + 8 * Real.log (N : ℝ) ≤
        (L₀ + 8 * (Real.log (Cg + 2) + (1 / 2) * max 0 (Real.log L) + 1 / 2)) * M_log := by
      linarith [le_mul_of_one_le_right (by positivity : 0 ≤ L₀) hM_ge1]
    have hCc_eq : Cc =
        (Cg + 2) * (L₀ + 8 * (Real.log (Cg + 2) + (1 / 2) * max 0 (Real.log L) + 1 / 2)) :=
      apmcNSCommConst_def _ _ _ _ _
    calc ∑ k ∈ Finset.range N, (T k : ℝ)
        ≤ ((Cg + 2) * R_eps) *
            (((L₀ + 8 * (Real.log (Cg + 2) + (1 / 2) * max 0 (Real.log L) + 1 / 2)) * M_log) /
              s) :=
          hsum1.trans (mul_le_mul hN_le_R (div_le_div_of_nonneg_right hL0_M hs_pos.le)
            (div_nonneg (add_nonneg (by positivity)
              (mul_nonneg (by norm_num) (Real.log_nonneg (by dsimp [N]; norm_cast; omega))))
              hs_pos.le) (by positivity))
      _ = Cc * (1 / s) * R_eps * M_log := by rw [hCc_eq]; ring
  refine ⟨N, by dsimp [N]; omega, hobj_eps, hcons_eps, hN_grad, hcomm_gen, fun hεL ↦ ?_⟩
  have hR_eq : R_eps = Real.sqrt (L / ε) :=
    max_eq_right (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hε).mpr hεL))
  have hcomb : (1 / s) * Real.sqrt (L / ε) = Real.sqrt (L / (ε * (1 - σ₂))) := by
    dsimp [s]; rw [one_div_mul_eq_div, ← Real.sqrt_div (div_pos hL hε).le, div_div]
  calc (apmcTotalComm T N : ℝ)
      ≤ Cc * ((1 / s) * Real.sqrt (L / ε)) * M_log := by
        have h := hcomm_gen; rw [hR_eq] at h; linarith
    _ = Cc * Real.sqrt (L / (ε * (1 - σ₂))) * M_log := by rw [hcomb]

end NonStronglyConvexComplexity

/-! ### 6. Concrete Three-Agent Planar ($m = 3, n = 2$) Non-Vacuity Instance -/

section IntendedDomainNonVacuity

private lemma isSmoothStronglyConvexFamily_quad_linear {m n : ℕ} {μ L : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (c : Fin m → ℝ) (b : Fin m → EuclideanSpace ℝ (Fin n))
    (hc_lo : ∀ i, μ ≤ c i) (hc_hi : ∀ i, c i ≤ L) :
    IsSmoothStronglyConvexFamily μ L
      (fun i u ↦ (c i / 2) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ)
      (fun i u ↦ c i • u + b i) := by
  have hident : ∀ i (x y : EuclideanSpace ℝ (Fin n)),
      ((c i / 2) * ‖y‖ ^ 2 + ⟪b i, y⟫_ℝ) -
        (((c i / 2) * ‖x‖ ^ 2 + ⟪b i, x⟫_ℝ) + ⟪c i • x + b i, y - x⟫_ℝ) =
        (c i / 2) * ‖y - x‖ ^ 2 := fun i x y ↦ by
    have hny : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real x (y - x)
    rw [inner_add_left, real_inner_smul_left, inner_sub_right (b i) y x, hny]; ring
  have hg : ∀ i x, HasGradientAt (fun u ↦ (c i / 2) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ)
      (c i • x + b i) x := fun i x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hci_nn : 0 ≤ c i / 2 := div_nonneg (hμ.trans (hc_lo i)) zero_le_two
    refine Metric.eventually_nhds_iff.mpr
      ⟨ε / (c i / 2 + 1), div_pos hε (by positivity), fun {y} hy ↦ ?_⟩
    rw [dist_eq_norm] at hy
    have hrem : (c i / 2 * ‖y‖ ^ 2 + ⟪b i, y⟫_ℝ) - (c i / 2 * ‖x‖ ^ 2 + ⟪b i, x⟫_ℝ) -
        (innerSL ℝ (c i • x + b i)) (y - x) = (c i / 2) * ‖y - x‖ ^ 2 := by
      rw [innerSL_apply_apply]; linarith [hident i x y]
    rw [hrem, Real.norm_of_nonneg (mul_nonneg hci_nn (sq_nonneg _)), sq, ← mul_assoc]
    have hcoef : (c i / 2) * ‖y - x‖ ≤ ε := by
      calc (c i / 2) * ‖y - x‖ ≤ (c i / 2) * (ε / (c i / 2 + 1)) :=
            mul_le_mul_of_nonneg_left hy.le hci_nn
        _ ≤ (c i / 2 + 1) * (ε / (c i / 2 + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  have hlip : ∀ i x y, ‖(c i • x + b i) - (c i • y + b i)‖ ≤ L * ‖x - y‖ := fun i x y ↦ by
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (hμ.trans (hc_lo i))]
    exact mul_le_mul_of_nonneg_right (hc_hi i) (norm_nonneg _)
  rw [isSmoothStronglyConvexFamily_iff_quadratic_bounds hμ hL hg hlip]
  exact ⟨fun i x y ↦ by
      linarith [hident i x y, mul_le_mul_of_nonneg_right (by linarith [hc_lo i] : μ / 2 ≤ c i / 2)
        (sq_nonneg ‖y - x‖)],
    fun i x y ↦ by
      linarith [hident i x y, mul_le_mul_of_nonneg_right (by linarith [hc_hi i] : c i / 2 ≤ L / 2)
        (sq_nonneg ‖y - x‖)]⟩

/-- Concrete 3-agent, 2-dimensional (`EuclideanSpace ℝ (Fin 2)`) smooth distributed optimization
example on the connected complete graph `G = ⊤` with gossip matrix
`W = (1 / 2) • 1 + (1 / 6) • 1 1ᵀ` (`σ₂(W) = 1 / 2 ∈ (0, 1)`), heterogeneous local objectives with
`aggSmoothGrad _ xStar ≠ 0`, non-optimal initial state `x₀ ≠ xStar`, and non-strongly convex agent
`0` (`¬ StrongConvexOn Set.univ μ (f_ns 0)` for every `μ > 0`), jointly inhabiting all hypotheses
of both the strongly convex (`μ = 1, L = 4`, `4 * μ ≤ L`) and non-strongly convex (`μ = 0, L = 4`,
`L * ‖∇f(x^*)‖² ≤ β₀`) complexity theorems. -/
theorem apmc_smooth_three_agent_nonvacuity :
    let G : SimpleGraph (Fin 3) := ⊤
    let W : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1 + (1 / 6 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let hm : 2 ≤ 3 := by decide
    let b : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1,
        -EuclideanSpace.single 1 1]
    let c_sc : Fin 3 → ℝ := ![1, 2, 4]
    let c_ns : Fin 3 → ℝ := ![0, 2, 4]
    let f_sc : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i u ↦ (c_sc i / 2) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ
    let g_sc : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i u ↦ c_sc i • u + b i
    let f_ns : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i u ↦ (c_ns i / 2) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ
    let g_ns : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i u ↦ c_ns i • u + b i
    let xStar₀ : EuclideanSpace ℝ (Fin 2) := 0
    let xStar : Matrix (Fin 3) (Fin 2) ℝ := consensusMat 3 xStar₀
    let x₀ : Matrix (Fin 3) (Fin 2) ℝ := ofAgentRows fun _ ↦ EuclideanSpace.single 0 1
    let β₀ : ℝ := 20
    ∃ hg : IsGossipWeightMatrix G W hm,
      secondSingularValue hg.isNetworkWeightMatrix.1 hm = 1 / 2 ∧
      IsSmoothStronglyConvexFamily 1 4 f_sc g_sc ∧
      IsSmoothStronglyConvexFamily 0 4 f_ns g_ns ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ (f_ns 0)) ∧
      IsMinOn (distAvgObj f_sc) Set.univ xStar₀ ∧
      IsMinOn (distAvgObj f_ns) Set.univ xStar₀ ∧
      aggSmoothGrad g_sc xStar ≠ 0 ∧
      aggSmoothGrad g_ns xStar ≠ 0 ∧
      x₀ ≠ xStar ∧
      4 * ‖aggSmoothGrad g_ns xStar‖ ^ 2 ≤ β₀ := by
  intro G W hm b c_sc c_ns f_sc g_sc f_ns g_ns xStar₀ xStar x₀ β₀
  have hW_symm : W.IsSymm := by ext i j; simp [W, Matrix.one_apply, eq_comm]
  have hWh : W.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hW_symm
  have hW_nonneg_entry : ∀ i j : Fin 3, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hW_supp : ∀ i j : Fin 3, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j) := fun i j ↦ by
    have hG_all : G.Adj i j ∨ i = j := if hij : i = j then Or.inr hij else Or.inl hij
    rw [iff_true_intro hG_all, iff_true]; fin_cases i <;> fin_cases j <;> norm_num [W]
  have hW_psd : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ W := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hWh fun v ↦ ?_
    rw [star_trivial]
    have hquad : v ⬝ᵥ (W *ᵥ v) =
        (1 / 2 : ℝ) * (v ⬝ᵥ v) + (1 / 6 : ℝ) * (∑ i : Fin 3, v i) ^ 2 := by
      change v ⬝ᵥ (((1 / 2 : ℝ) • 1 + (1 / 6 : ℝ) • Matrix.of (fun _ _ : Fin 3 ↦ 1)) *ᵥ v) = _
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three]; ring
    rw [hquad]
    have : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    positivity
  have hW_le_one : W ≤ 1 := by
    rw [Matrix.le_iff]
    have h1W_eq : (1 : Matrix (Fin 3) (Fin 3) ℝ) - W =
        (1 / 2 : ℝ) • Matrix.consensusProjMatrix (Fin 3) := by
      ext i j
      simp only [W, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.consensusProjMatrix_apply, Matrix.of_apply, smul_eq_mul, Fintype.card_fin]
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
    rw [h1W_eq]; exact Matrix.posSemidef_consensusProjMatrix.smul (by norm_num)
  have hW_one : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> norm_num [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnet : IsNetworkWeightMatrix G W :=
    isNetworkWeightMatrix_iff.mpr ⟨hW_symm, hW_supp, hW_psd, hW_le_one, hW_one⟩
  have hg : IsGossipWeightMatrix G W hm :=
    isGossipWeightMatrix_of_nonneg hm SimpleGraph.connected_top hnet hW_nonneg_entry
  have hσ : secondSingularValue hg.isNetworkWeightMatrix.1 hm = 1 / 2 := by
    have hmin_poly : (W - 1) * (W - (1 / 2 : ℝ) • 1) = 0 := by
      ext i k; fin_cases i <;> fin_cases k <;> norm_num [W, Matrix.mul_apply, Fin.sum_univ_three]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    set hWh' := Matrix.isHermitian_iff_isSymm.mpr hg.isNetworkWeightMatrix.1
    set idx1 : Fin (Fintype.card (Fin 3)) := ⟨1, by simp⟩
    set u : Fin 3 → ℝ := ⇑(hWh'.eigenvectorBasis (e idx1))
    set lam : ℝ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    have heig : hWh'.eigenvalues (e idx1) = lam := by
      dsimp [lam]; rw [secondSingularValue_def]; simp [Matrix.IsHermitian.eigenvalues, e, idx1]
    have hWu : W *ᵥ u = lam • u := heig ▸ hWh'.mulVec_eigenvectorBasis (e idx1)
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h1 := hWh'.eigenvectorBasis.inner_eq_one (e idx1)
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    have hpoly_u : ((lam - 1) * (lam - 1 / 2)) • u = 0 := by
      have h0 : ((W - 1) * (W - (1 / 2 : ℝ) • 1)) *ᵥ u = 0 := by
        rw [hmin_poly, Matrix.zero_mulVec]
      rw [← Matrix.mulVec_mulVec] at h0
      have hstep1 : (W - (1 / 2 : ℝ) • 1) *ᵥ u = (lam - 1 / 2) • u := by
        ext k; simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hWu]; ring
      have hstep2 : (W - 1) *ᵥ ((lam - 1 / 2) • u) = ((lam - 1) * (lam - 1 / 2)) • u := by
        ext k; simp [Matrix.mulVec_smul, Matrix.sub_mulVec, hWu]; ring
      rwa [hstep1, hstep2] at h0
    have hprod0 : (lam - 1) * (lam - 1 / 2) = 0 := by
      have hdot := congrArg (u ⬝ᵥ ·) hpoly_u
      rwa [dotProduct_smul, dotProduct_zero, smul_eq_mul, hu_norm, mul_one] at hdot
    rcases mul_eq_zero.mp hprod0 with h1 | h12 <;> linarith [hg.secondSingularValue_lt_one]
  have hfam_sc : IsSmoothStronglyConvexFamily 1 4 f_sc g_sc :=
    isSmoothStronglyConvexFamily_quad_linear (by norm_num) (by norm_num) c_sc b
      (fun i ↦ by fin_cases i <;> norm_num [c_sc]) (fun i ↦ by fin_cases i <;> norm_num [c_sc])
  have hfam_ns : IsSmoothStronglyConvexFamily 0 4 f_ns g_ns :=
    isSmoothStronglyConvexFamily_quad_linear (by norm_num) (by norm_num) c_ns b
      (fun i ↦ by fin_cases i <;> norm_num [c_ns]) (fun i ↦ by fin_cases i <;> norm_num [c_ns])
  have hnot_sc : ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ (f_ns 0) := by
    intro μ hμ hsc
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hineq := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (mem_univ e0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hf0 : ∀ u : EuclideanSpace ℝ (Fin 2), f_ns 0 u = ⟪b 0, u⟫_ℝ := fun u ↦ by
      simp [f_ns, c_ns]
    rw [hf0, hf0, hf0, inner_zero_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, zero_sub, norm_neg] at hineq
    dsimp only at hineq
    have he0_norm : ‖e0‖ ^ 2 = 1 := by simp [e0]
    simp only [inner_zero_right, smul_eq_mul, he0_norm] at hineq; linarith
  have hsum_b : ∑ i : Fin 3, b i = 0 := by rw [Fin.sum_univ_three]; dsimp [b]; abel
  have hmin_sc : IsMinOn (distAvgObj f_sc) Set.univ xStar₀ := by
    rw [isMinOn_distAvgObj_iff_isMinOn_sum (by decide)]; intro u _
    have h0 : ∑ i : Fin 3, f_sc i xStar₀ = 0 := by simp [f_sc, xStar₀]
    have hu : ∑ i : Fin 3, f_sc i u = (7 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have hlin : ∑ i : Fin 3, ⟪b i, u⟫_ℝ = 0 := by rw [← sum_inner, hsum_b, inner_zero_left]
      rw [Fin.sum_univ_three] at hlin ⊢; dsimp [f_sc, c_sc]; linarith
    change ∑ i : Fin 3, f_sc i xStar₀ ≤ ∑ i : Fin 3, f_sc i u; rw [h0, hu]; positivity
  have hmin_ns : IsMinOn (distAvgObj f_ns) Set.univ xStar₀ := by
    rw [isMinOn_distAvgObj_iff_isMinOn_sum (by decide)]; intro u _
    have h0 : ∑ i : Fin 3, f_ns i xStar₀ = 0 := by simp [f_ns, xStar₀]
    have hu : ∑ i : Fin 3, f_ns i u = 3 * ‖u‖ ^ 2 := by
      have hlin : ∑ i : Fin 3, ⟪b i, u⟫_ℝ = 0 := by rw [← sum_inner, hsum_b, inner_zero_left]
      rw [Fin.sum_univ_three] at hlin ⊢; dsimp [f_ns, c_ns]; linarith
    change ∑ i : Fin 3, f_ns i xStar₀ ≤ ∑ i : Fin 3, f_ns i u; rw [h0, hu]; positivity
  have hg_sc_ne : aggSmoothGrad g_sc xStar ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h0
    simp [aggSmoothGrad_def, g_sc, xStar, xStar₀, b, EuclideanSpace.single] at h00
  have hg_ns_ne : aggSmoothGrad g_ns xStar ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h0
    simp [aggSmoothGrad_def, g_ns, xStar, xStar₀, b, EuclideanSpace.single] at h00
  have hx0_ne : x₀ ≠ xStar := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h0
    simp [x₀, xStar, xStar₀, EuclideanSpace.single] at h00
  have hnorm_gns : ‖aggSmoothGrad g_ns xStar‖ ^ 2 = 4 := by
    rw [frobenius_norm_sq_eq_sum_agentRow, Fin.sum_univ_three]
    simp [aggSmoothGrad_apply, g_ns, xStar, xStar₀, b, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      EuclideanSpace.single]
    norm_num
  exact ⟨hg, hσ, hfam_sc, hfam_ns, hnot_sc, hmin_sc, hmin_ns, hg_sc_ne, hg_ns_ne, hx0_ne,
    by dsimp [β₀]; rw [hnorm_gns]; norm_num⟩

end IntendedDomainNonVacuity

end Papers.arxiv_1810_01053
