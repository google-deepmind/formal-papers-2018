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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import PaperLib.Analysis.Convex.MaxAffineEnvelope
import PaperLib.LinearAlgebra.Matrix.SpectralPart
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Aggregate Network Spaces, Standing Assumptions, and Counterexamples for APM / APM-C

Formalizes the aggregate multi-agent spaces, standing assumptions, and formalization-note
counterexamples for decentralized accelerated penalty methods from `APM.tex` (Huan Li, Cong Fang,
Wotao Yin, and Zhouchen Lin, *Decentralized Accelerated Gradient Methods With Increasing Penalty
Parameters*, arXiv:1810.01053).

## Main declarations

- **Aggregate matrix & vector carriers**: `agentRow`, `ofAgentRows`, `matrixPiLpEquiv`,
  `aggSmoothObj`, `aggSmoothGrad`, `aggNonsmoothObj`, `aggTotalObj`, `distAvgObj`, `consensusMat`,
  `rowAvg`, `gossipSqrt`, and projection/inner-product identities.
- **Standing assumptions & counterexamples**:
  `IsSmoothStronglyConvexFamily`, `IsConvexLipschitzFamily`, `IsAggSubgrad`,
  `abs_subgrad_lipschitz_counterexample`, `IsNetworkWeightMatrix`, `secondSingularValue`,
  `IsGossipWeightMatrix`, `gossipSqrt_isSymm`, `gossipSqrt_mul_self`,
  `isGossipWeightMatrix_of_nonneg`,
  `exists_connected_networkWeightMatrix_secondSingularValue_eq_one`.

## Source correspondence

Read against `APM.tex`:
- Problem `(1)`, row average `(2)`, operators `(3)`:
  `distAvgObj`, `rowAvg`, `consensusMat`, `gossipSqrt`.
- Assumption 1: `IsSmoothStronglyConvexFamily` and aggregate gradient/cocoercivity transfers.
- Assumption 2: `IsConvexLipschitzFamily`, `IsAggSubgrad`, sharp `2 * M` subgradient-Lipschitz
  inequality, and `abs_subgrad_lipschitz_counterexample`.
- Assumption 3: `IsNetworkWeightMatrix`, `secondSingularValue`, `IsGossipWeightMatrix`,
  `isGossipWeightMatrix_of_nonneg`, and
  `exists_connected_networkWeightMatrix_secondSingularValue_eq_one`.

## Formalization notes

1. In Assumption 2 (`APM.tex` line 672), the stated inequality
   `h_i(y) ≤ h_i(x) + ⟪\hat∇ h_i(x), y - x⟫ + M ‖y - x‖` for convex `M`-Lipschitz
   functions omits a factor of `2` (sharp bound is `2 * M * ‖y - x‖`), witnessed by
   `abs_subgrad_lipschitz_counterexample`.
2. In Assumption 3 (`APM.tex` lines 678–685), the condition `0 ⪯ W ⪯ I` without
   entrywise nonnegativity allows a symmetric positive-semidefinite matrix supported on a
   connected graph to have `σ₂(W) = 1`, witnessed by
   `exists_connected_networkWeightMatrix_secondSingularValue_eq_one`.
   Adding entrywise nonnegativity (`∀ i j, 0 ≤ W i j`) yields `σ₂(W) < 1`
   (`isGossipWeightMatrix_of_nonneg`).
-/

public section

noncomputable section

open Filter Optimization Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### 1. Canonical Aggregate Matrix and Agent Vector Carriers -/

section Carriers

/-- Row `i` of an aggregate matrix `x : Matrix (Fin m) (Fin n) ℝ` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def agentRow {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (x i)

theorem agentRow_def {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow x i = WithLp.toLp 2 (x i) := by rfl

@[simp, grind =]
theorem agentRow_apply {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    agentRow x i j = x i j := by rfl

/-- Assemble an aggregate matrix `Matrix (Fin m) (Fin n) ℝ` from agent vectors
`v : Fin m → EuclideanSpace ℝ (Fin n)`. -/
@[expose] def ofAgentRows {m n : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ v i j

theorem ofAgentRows_def {m n : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    ofAgentRows v = fun i j ↦ v i j := by rfl

@[simp, grind =]
theorem ofAgentRows_apply {m n : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    ofAgentRows v i j = v i j := by rfl

@[simp, grind =]
theorem agentRow_ofAgentRows {m n : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    agentRow (ofAgentRows v) i = v i := by
  ext j; rfl

@[simp, grind =]
theorem ofAgentRows_agentRow {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) :
    ofAgentRows (agentRow x) = x := by
  ext i j; rfl

@[simp, grind =]
theorem agentRow_zero {m n : ℕ} (i : Fin m) :
    agentRow (0 : Matrix (Fin m) (Fin n) ℝ) i = 0 := by
  ext j; rfl

@[simp, grind =]
theorem agentRow_add {m n : ℕ} (x y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow (x + y) i = agentRow x i + agentRow y i := by
  ext j; rfl

@[simp, grind =]
theorem agentRow_sub {m n : ℕ} (x y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow (x - y) i = agentRow x i - agentRow y i := by
  ext j; rfl

@[simp, grind =]
theorem agentRow_neg {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow (-x) i = -agentRow x i := by
  ext j; rfl

@[simp, grind =]
theorem agentRow_smul {m n : ℕ} (c : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow (c • x) i = c • agentRow x i := by
  ext j; rfl

@[simp]
theorem ofAgentRows_zero {m n : ℕ} :
    ofAgentRows (0 : Fin m → EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i j; rfl

theorem ofAgentRows_add {m n : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin n)) :
    ofAgentRows (u + v) = ofAgentRows u + ofAgentRows v := by
  ext i j; rfl

theorem ofAgentRows_sub {m n : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin n)) :
    ofAgentRows (u - v) = ofAgentRows u - ofAgentRows v := by
  ext i j; rfl

theorem ofAgentRows_neg {m n : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    ofAgentRows (-v) = -ofAgentRows v := by
  ext i j; rfl

theorem ofAgentRows_smul {m n : ℕ} (c : ℝ) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    ofAgentRows (c • v) = c • ofAgentRows v := by
  ext i j; rfl

theorem agentRow_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) :
    agentRow (A * x) i = ∑ j, A i j • agentRow x j := by
  ext l
  simp only [agentRow_apply, Matrix.mul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]

/-- Frobenius inner product of real matrices equals the sum of row inner products. -/
theorem frobenius_inner_eq_sum_agentRow {m n : ℕ} (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪x, y⟫_ℝ = ∑ i : Fin m, ⟪agentRow x i, agentRow y i⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, agentRow_apply, mul_comm]

/-- Squared Frobenius norm of a real matrix equals the sum of squared row Euclidean norms. -/
theorem frobenius_norm_sq_eq_sum_agentRow {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) :
    ‖x‖ ^ 2 = ∑ i : Fin m, ‖agentRow x i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_sum_agentRow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact real_inner_self_eq_norm_sq (agentRow x i)

/-- Linear isometric equivalence between `Matrix (Fin m) (Fin n) ℝ` (with the Frobenius
norm) and `PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))`. -/
@[expose] noncomputable def matrixPiLpEquiv (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (agentRow x)
  invFun v := ofAgentRows v
  left_inv x := by ext i j; rfl
  right_inv v := by ext i j; rfl
  map_add' x y := by ext i j; rfl
  map_smul' c x := by ext i j; rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      frobenius_norm_sq_eq_sum_agentRow]
    rfl

theorem matrixPiLpEquiv_def (m n : ℕ) (x : Matrix (Fin m) (Fin n) ℝ) :
    matrixPiLpEquiv m n x = WithLp.toLp 2 (agentRow x) := by rfl

@[simp, grind =]
theorem matrixPiLpEquiv_apply (m n : ℕ) (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    matrixPiLpEquiv m n x i = agentRow x i := by rfl

@[simp, grind =]
theorem matrixPiLpEquiv_symm_apply (m n : ℕ)
    (v : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    (matrixPiLpEquiv m n).symm v = ofAgentRows v := by rfl

theorem matrixPiLpEquiv_inner {m n : ℕ} (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪matrixPiLpEquiv m n x, matrixPiLpEquiv m n y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply, frobenius_inner_eq_sum_agentRow]
  rfl

/-- Left matrix multiplication intertwines with `Matrix.kronIdMap` under `matrixPiLpEquiv`. -/
theorem matrixPiLpEquiv_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : Matrix (Fin k) (Fin n) ℝ) :
    matrixPiLpEquiv m n (A * x) = Matrix.kronIdMap A (matrixPiLpEquiv k n x) := by
  ext i j
  simp only [matrixPiLpEquiv_apply, Matrix.kronIdMap_apply, agentRow_mul]

/-- Aggregate smooth objective `f(x) = ∑ i, f_i(x_{(i)})`. -/
@[expose] def aggSmoothObj {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, f i (agentRow x i)

theorem aggSmoothObj_def {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    aggSmoothObj f x = ∑ i, f i (agentRow x i) := by rfl

@[simp, grind =]
theorem aggSmoothObj_apply {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    aggSmoothObj f x = ∑ i, f i (agentRow x i) := by rfl

/-- Aggregate smooth gradient matrix `∇f(x)` with `i`-th row `(∇f_i(x_{(i)}))^T`. -/
@[expose] def aggSmoothGrad {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  ofAgentRows (fun i ↦ g i (agentRow x i))

theorem aggSmoothGrad_def {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Matrix (Fin m) (Fin n) ℝ) :
    aggSmoothGrad g x = ofAgentRows (fun i ↦ g i (agentRow x i)) := by rfl

@[simp, grind =]
theorem aggSmoothGrad_apply {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow (aggSmoothGrad g x) i = g i (agentRow x i) := by rfl

/-- Aggregate nonsmooth objective `h(x) = ∑ i, h_i(x_{(i)})`. -/
@[expose] def aggNonsmoothObj {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, h i (agentRow x i)

theorem aggNonsmoothObj_def {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    aggNonsmoothObj h x = ∑ i, h i (agentRow x i) := by rfl

@[simp, grind =]
theorem aggNonsmoothObj_apply {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    aggNonsmoothObj h x = ∑ i, h i (agentRow x i) := by rfl

/-- Aggregate composite objective `F(x) = f(x) + h(x)`. -/
@[expose] def aggTotalObj {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  aggSmoothObj f x + aggNonsmoothObj h x

theorem aggTotalObj_def {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    aggTotalObj f h x = aggSmoothObj f x + aggNonsmoothObj h x := by rfl

@[simp, grind =]
theorem aggTotalObj_apply {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    aggTotalObj f h x = aggSmoothObj f x + aggNonsmoothObj h x := by rfl

/-- Distributed average objective `(1 / m) ∑ i, F_i(u)` from the original problem. -/
@[expose] def distAvgObj {m n : ℕ} (F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, F i u

theorem distAvgObj_def {m n : ℕ} (F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    distAvgObj F u = (m : ℝ)⁻¹ * ∑ i, F i u := by rfl

@[simp, grind =]
theorem distAvgObj_apply {m n : ℕ} (F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    distAvgObj F u = (m : ℝ)⁻¹ * ∑ i, F i u := by rfl

/-- Consensus-stacked matrix `1 u^T` in `Matrix (Fin m) (Fin n) ℝ` with every row equal to `u`. -/
@[expose] def consensusMat (m : ℕ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  ofAgentRows (fun _ ↦ u)

theorem consensusMat_def (m : ℕ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    consensusMat m u = ofAgentRows (fun _ ↦ u) := by rfl

@[simp, grind =]
theorem consensusMat_apply (m : ℕ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin n) :
    consensusMat m u i j = u j := by rfl

@[simp, grind =]
theorem agentRow_consensusMat (m : ℕ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    agentRow (consensusMat m u) i = u := by
  ext j; rfl

/-- Row average `α(x) = (1 / m) ∑ i, x_{(i)}` across the rows of `x`. -/
@[expose] def rowAvg {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  (m : ℝ)⁻¹ • ∑ i, agentRow x i

theorem rowAvg_def {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) :
    rowAvg x = (m : ℝ)⁻¹ • ∑ i, agentRow x i := by rfl

@[simp, grind =]
theorem rowAvg_apply {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    rowAvg x j = (m : ℝ)⁻¹ * ∑ i, x i j := by
  simp [rowAvg, Finset.sum_apply, smul_eq_mul]

/-- Square root consensus operator `U = √(I - W)` defined via continuous functional calculus. -/
@[expose] def gossipSqrt {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  CFC.sqrt (1 - W)

theorem gossipSqrt_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    gossipSqrt W = CFC.sqrt (1 - W) := by rfl

theorem frobenius_inner_mul_matrix_left {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : Matrix (Fin k) (Fin n) ℝ) (y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A * x, y⟫_ℝ = ⟪x, Aᵀ * y⟫_ℝ :=
  frobenius_inner_mul_left A x y

theorem consensusProjMatrix_mul_consensusMat {m n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.consensusProjMatrix (Fin m) * consensusMat m u = 0 := by
  apply (matrixPiLpEquiv m n).injective
  rw [matrixPiLpEquiv_mul, map_zero]
  ext i j
  simp only [Matrix.kronIdMap_apply, matrixPiLpEquiv_apply, agentRow_consensusMat,
    PiLp.zero_apply, ← Finset.sum_smul]
  have hsum : ∑ k : Fin m, Matrix.consensusProjMatrix (Fin m) i k = 0 := by
    have h0 := congrFun (Matrix.consensusProjMatrix_mulVec_const (ι := Fin m) 1) i
    simpa [Matrix.mulVec, dotProduct] using h0
  rw [hsum, zero_smul, PiLp.zero_apply]

theorem consensusProjMatrix_mul_eq {m n : ℕ} (hm : 0 < m) (x : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.consensusProjMatrix (Fin m) * x = x - consensusMat m (rowAvg x) := by
  ext i j
  rw [Matrix.sub_apply, consensusMat_apply, rowAvg_apply, Matrix.mul_apply]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hvec := Matrix.consensusProjMatrix_mulVec_apply (fun k ↦ x k j) i
  simp only [Matrix.mulVec, dotProduct, Fintype.card_fin] at hvec
  rw [hvec, div_eq_inv_mul]

theorem frobenius_norm_sq_consensusProjMatrix_mul {m n : ℕ} (hm : 0 < m)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 = ∑ i : Fin m, ‖agentRow x i - rowAvg x‖ ^ 2 := by
  rw [consensusProjMatrix_mul_eq hm x, frobenius_norm_sq_eq_sum_agentRow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [agentRow_sub, agentRow_consensusMat]

theorem consensusProjMatrix_mul_eq_zero_iff {m n : ℕ} (hm : 0 < m)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.consensusProjMatrix (Fin m) * x = 0 ↔ ∃ u, x = consensusMat m u := by
  refine ⟨fun h ↦ ⟨rowAvg x, ?_⟩, ?_⟩
  · have hsub := consensusProjMatrix_mul_eq hm x
    rw [h] at hsub
    exact sub_eq_zero.mp hsub.symm
  · rintro ⟨u, rfl⟩
    exact consensusProjMatrix_mul_consensusMat u

theorem frobenius_norm_consensusProjMatrix_mul_le {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) :
    ‖Matrix.consensusProjMatrix (Fin m) * x‖ ≤ ‖x‖ := by
  by_cases hm : m = 0
  · subst hm
    have hx0 : x = 0 := by ext i; exact Fin.elim0 i
    simp [hx0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hproj := consensusProjMatrix_mul_eq hm_pos x
    have horth : ⟪Matrix.consensusProjMatrix (Fin m) * x, consensusMat m (rowAvg x)⟫_ℝ = 0 := by
      rw [frobenius_inner_mul_matrix_left, Matrix.transpose_consensusProjMatrix,
        consensusProjMatrix_mul_consensusMat, inner_zero_right]
    have hx_split : x = Matrix.consensusProjMatrix (Fin m) * x + consensusMat m (rowAvg x) := by
      rw [hproj]; abel
    have hsq : ‖x‖ ^ 2 =
        ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 + ‖consensusMat m (rowAvg x)‖ ^ 2 := by
      conv_lhs => rw [hx_split]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖consensusMat m (rowAvg x)‖]) (norm_nonneg x)

theorem aggSmoothObj_consensusMat {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    aggSmoothObj f (consensusMat m u) = ∑ i, f i u := by
  simp

theorem aggTotalObj_consensusMat {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    aggTotalObj f h (consensusMat m u) = ∑ i, (f i u + h i u) := by
  simp [Finset.sum_add_distrib]

theorem distAvgObj_eq_inv_mul_aggTotalObj_consensusMat {m n : ℕ}
    (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    distAvgObj (fun i z ↦ f i z + h i z) u = (m : ℝ)⁻¹ * aggTotalObj f h (consensusMat m u) := by
  rw [distAvgObj_def, aggTotalObj_consensusMat]

theorem aggSmoothObj_eq_zero_of_zero {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) :
    aggSmoothObj (fun _ _ ↦ 0) x = 0 := by
  simp

end Carriers

/-! ### 2. Standing Assumptions 1, 2, 3 and Formalization-Note Counterexamples -/

section Assumptions

/-- Characterization of `HasGradientAt` via the inner-product continuous linear functional
`innerSL ℝ g`. -/
theorem hasGradientAt_iff_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔ HasFDerivAt f (innerSL ℝ g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : InnerProductSpace.toDual ℝ E g = innerSL ℝ g := by
    ext v; simp
  rw [h]

/-- First-order tangent-paraboloid characterization of `StrongConvexOn` for differentiable
functions on a convex set `s`. -/
theorem strongConvexOn_iff_tangent_le_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hs : Convex ℝ s) (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrongConvexOn s μ f ↔
      ∀ x ∈ s, ∀ y ∈ s, f x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  constructor
  · intro hsc x hx y hy
    have hfd : HasFDerivWithinAt f (innerSL ℝ (g x)) s x :=
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x hx)).hasFDerivWithinAt
    simpa using hsc.add_add_le_of_hasFDerivWithinAt hx hy hfd
  · intro htan
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z : E := a • x + b • y
    have hz : z ∈ s := hs hx hy ha hb hab
    have hxz : x - z = b • (x - y) := by
      have h1 : x = (a + b) • x := by rw [hab, one_smul]
      calc x - z = (a + b) • x - (a • x + b • y) := by rw [← h1]
        _ = b • (x - y) := by rw [add_smul, smul_sub]; abel
    have hyz : y - z = (-a) • (x - y) := by
      have h1 : y = (a + b) • y := by rw [hab, one_smul]
      calc y - z = (a + b) • y - (a • x + b • y) := by rw [← h1]
        _ = (-a) • (x - y) := by rw [add_smul, neg_smul, smul_sub]; abel
    have h1 := htan z hz x hx
    have h2 := htan z hz y hy
    rw [hxz, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb, mul_pow] at h1
    rw [hyz, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg ha, mul_pow] at h2
    have hmul1 := mul_le_mul_of_nonneg_left h1 ha
    have hmul2 := mul_le_mul_of_nonneg_left h2 hb
    have hsum : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
    have hcoef : a * (μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) =
        a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
      have h_ab : a * b ^ 2 + b * a ^ 2 = a * b := by
        calc a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
          _ = a * b := by rw [hab, mul_one]
      calc a * (μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) + b * (μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2))
          = (a * b ^ 2 + b * a ^ 2) * (μ / 2 * ‖x - y‖ ^ 2) := by ring
        _ = a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [h_ab]
    simp only [smul_eq_mul]
    linarith

/-- First-order optimality characterization for differentiable convex functions on `Set.univ`:
`x` is a global minimizer iff `g x = 0`. -/
theorem isMinOn_iff_gradient_eq_zero_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) (x : E) :
    IsMinOn f Set.univ x ↔ g x = 0 := by
  constructor
  · intro hmin
    have hd : HasFDerivAt f (innerSL ℝ (g x)) x :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)
    have hp : HasDerivAt (fun t : ℝ ↦ x + t • g x) (g x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g x)).const_add x
    have hd0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • g x) := by
      simpa only [zero_smul, add_zero] using hd
    have hray : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • g x) ⟪g x, g x⟫_ℝ 0 := by
      have hc := hd0.comp_hasDerivAt 0 hp
      simpa only [innerSL_apply_apply] using hc
    have hloc : IsLocalMin (f ∘ fun t : ℝ ↦ x + t • g x) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        change f (x + (0 : ℝ) • g x) ≤ f (x + t • g x)
        rw [zero_smul, add_zero]
        exact hmin (Set.mem_univ (x + t • g x))
    have hzero : ⟪g x, g x⟫_ℝ = 0 := hloc.hasDerivAt_eq_zero hray
    exact inner_self_eq_zero.mp hzero
  · intro hg0 y _
    have hd : HasFDerivAt f (innerSL ℝ (g x)) x :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)
    have hle := hconv.add_inner_le_of_hasFDerivAt hd y
    rw [hg0, inner_zero_left, add_zero] at hle
    exact hle

/-- Assumption 1 (`APM.tex:661–666`): standing assumption on smooth convex
local costs (`0 ≤ μ`, `0 ≤ L`, each `f i` is `μ`-strongly convex on `Set.univ`, and each `f i` has
`L`-Lipschitz gradient `g i`). -/
@[expose] def IsSmoothStronglyConvexFamily {m n : ℕ} (μ L : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ μ ∧ 0 ≤ L ∧ (∀ i, StrongConvexOn Set.univ μ (f i)) ∧
    ∀ i, TauCeti.HasLipschitzGrad L (f i) (g i)

theorem isSmoothStronglyConvexFamily_def {m n : ℕ} (μ L : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsSmoothStronglyConvexFamily μ L f g ↔
      0 ≤ μ ∧ 0 ≤ L ∧ (∀ i, StrongConvexOn Set.univ μ (f i)) ∧
        ∀ i, TauCeti.HasLipschitzGrad L (f i) (g i) := by
  exact Iff.rfl

@[simp, grind =]
theorem isSmoothStronglyConvexFamily_iff {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsSmoothStronglyConvexFamily μ L f g ↔
      0 ≤ μ ∧ 0 ≤ L ∧ (∀ i, StrongConvexOn Set.univ μ (f i)) ∧
        ∀ i, TauCeti.HasLipschitzGrad L (f i) (g i) := by
  exact Iff.rfl

/-- Characterization of `IsSmoothStronglyConvexFamily` in terms of the first-order quadratic
lower and upper tangent inequalities when each `f i` has gradient `g i`. -/
theorem isSmoothStronglyConvexFamily_iff_quadratic_bounds {m n : ℕ} {μ L : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i x, HasGradientAt (f i) (g i x) x)
    (hlip : ∀ i x y, ‖g i x - g i y‖ ≤ L * ‖x - y‖) :
    IsSmoothStronglyConvexFamily μ L f g ↔
      (∀ i x y, f i x + ⟪g i x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f i y) ∧
        (∀ i x y, f i y ≤ f i x + ⟪g i x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) := by
  constructor
  · intro hfam
    refine ⟨fun i x y ↦ ?_, fun i x y ↦ ?_⟩
    · exact (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
        (fun z _ ↦ hg i z)).mp (hfam.2.2.1 i) x (mem_univ x) y (mem_univ y)
    · exact (hfam.2.2.2 i).apply_le_add_inner_add_div_norm_sq x y
  · rintro ⟨hlow, _⟩
    refine ⟨hμ, hL, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
        (fun z _ ↦ hg i z)).mpr fun x _ y _ ↦ hlow i x y
    · exact ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i x), hlip i⟩

theorem hasGradientAt_aggSmoothObj {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i x, HasGradientAt (f i) (g i x) x)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    HasGradientAt (aggSmoothObj f) (aggSmoothGrad g x) x := by
  let E := matrixPiLpEquiv m n
  let V := PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))
  let F : V → ℝ := fun v ↦ ∑ i : Fin m, f i (v i)
  let G : V := WithLp.toLp 2 (fun i : Fin m ↦ g i (E x i))
  have hterm : ∀ i : Fin m,
      HasFDerivAt (fun v : V ↦ f i (v i))
        ((innerSL ℝ (g i (E x i))).comp
          (PiLp.proj 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) i)) (E x) := fun i ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i (E x i))).comp (E x)
      (PiLp.proj 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) i).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun i _ ↦ hterm i
  have hF_eq : (∑ i : Fin m, fun v : V ↦ f i (v i)) = F := by
    ext v; simp [F]
  have hG_eq : (∑ i : Fin m, (innerSL ℝ (g i (E x i))).comp
      (PiLp.proj 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) i)) = innerSL ℝ G := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, PiLp.proj_apply, PiLp.inner_apply, G]
  rw [hF_eq, hG_eq] at hsum
  have hcomp : (fun y : Matrix (Fin m) (Fin n) ℝ ↦
      F (E y) - F (E x) - (innerSL ℝ G) (E y - E x)) =o[𝓝 x]
      fun y ↦ E y - E x := hsum.isLittleO.comp_tendsto E.continuous.continuousAt
  have hlim : (fun y : Matrix (Fin m) (Fin n) ℝ ↦
      aggSmoothObj f y - aggSmoothObj f x - (innerSL ℝ (aggSmoothGrad g x)) (y - x)) =o[𝓝 x]
      fun y ↦ y - x := by
    have heq1 : (fun y : Matrix (Fin m) (Fin n) ℝ ↦
        aggSmoothObj f y - aggSmoothObj f x - (innerSL ℝ (aggSmoothGrad g x)) (y - x)) =
        fun y ↦ F (E y) - F (E x) - (innerSL ℝ G) (E y - E x) := by
      ext y
      have hG_mat : G = E (aggSmoothGrad g x) := by ext i j; rfl
      simp only [innerSL_apply_apply, hG_mat, ← map_sub]
      rw [matrixPiLpEquiv_inner]
      rfl
    rw [heq1]
    exact hcomp.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun y ↦ by
      rw [one_mul, ← map_sub, E.norm_map]⟩)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _).mpr hlim

theorem strongConvexOn_aggSmoothObj {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) :
    StrongConvexOn Set.univ μ (aggSmoothObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsum : ∑ i : Fin m, f i (agentRow (a • x + b • y) i) ≤
      ∑ i : Fin m, (a * f i (agentRow x i) + b * f i (agentRow y i) -
        a * b * (μ / 2 * ‖agentRow x i - agentRow y i‖ ^ 2)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hfam.2.2.1 i).2 (mem_univ (agentRow x i)) (mem_univ (agentRow y i)) ha hb hab
    simpa [agentRow_add, agentRow_smul, smul_eq_mul] using hi
  simp only [aggSmoothObj_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum ⊢
  have hnorm : ∑ i : Fin m, ‖agentRow x i - agentRow y i‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_agentRow]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [agentRow_sub]
  rw [hnorm] at hsum
  exact hsum

theorem convexOn_aggSmoothObj {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) :
    ConvexOn ℝ Set.univ (aggSmoothObj f) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := (strongConvexOn_aggSmoothObj hfam).2 hx hy ha hb hab
  have hnn : 0 ≤ a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    have h1 := hfam.1
    positivity
  simp only [smul_eq_mul] at h ⊢
  linarith

theorem hasLipschitzGrad_aggSmoothObj {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) :
    TauCeti.HasLipschitzGrad L (aggSmoothObj f) (aggSmoothGrad g) := by
  have hg : ∀ i x, HasGradientAt (f i) (g i x) x := fun i x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hfam.2.2.2 i).hasFDerivAt x)
  refine ⟨hfam.2.1, fun x ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_aggSmoothObj hg x),
    fun x y ↦ ?_⟩
  have hsq : ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_agentRow, mul_pow, frobenius_norm_sq_eq_sum_agentRow,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [agentRow_sub, aggSmoothGrad_apply, aggSmoothGrad_apply, agentRow_sub, ← mul_pow]
    have hnn1 : 0 ≤ ‖g i (agentRow x i) - g i (agentRow y i)‖ := norm_nonneg _
    have hnn2 : 0 ≤ L * ‖agentRow x i - agentRow y i‖ :=
      mul_nonneg hfam.2.1 (norm_nonneg _)
    exact sq_le_sq' (by linarith) ((hfam.2.2.2 i).lipschitz (agentRow x i) (agentRow y i))
  exact le_of_sq_le_sq hsq (mul_nonneg hfam.2.1 (norm_nonneg _))

theorem aggSmoothObj_tangent_lower_bound {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (x y : Matrix (Fin m) (Fin n) ℝ) :
    aggSmoothObj f x + ⟪aggSmoothGrad g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ aggSmoothObj f y := by
  have hsum : ∑ i : Fin m, (f i (agentRow x i) +
        ⟪g i (agentRow x i), agentRow y i - agentRow x i⟫_ℝ +
        μ / 2 * ‖agentRow y i - agentRow x i‖ ^ 2) ≤ ∑ i : Fin m, f i (agentRow y i) :=
    Finset.sum_le_sum fun i _ ↦
      (hfam.2.2.1 i).add_inner_add_half_le_of_hasFDerivAt
        ((hfam.2.2.2 i).hasFDerivAt (agentRow x i)) (agentRow y i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hinner : ∑ i : Fin m, ⟪g i (agentRow x i), agentRow y i - agentRow x i⟫_ℝ =
      ⟪aggSmoothGrad g x, y - x⟫_ℝ := by
    rw [frobenius_inner_eq_sum_agentRow]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [aggSmoothGrad_apply, agentRow_sub]
  have hnorm : ∑ i : Fin m, ‖agentRow y i - agentRow x i‖ ^ 2 = ‖y - x‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_agentRow]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [agentRow_sub]
  rw [hinner, hnorm] at hsum
  exact hsum

theorem aggSmoothObj_tangent_upper_bound {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (x y : Matrix (Fin m) (Fin n) ℝ) :
    aggSmoothObj f y ≤ aggSmoothObj f x + ⟪aggSmoothGrad g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  (hasLipschitzGrad_aggSmoothObj hfam).apply_le_add_inner_add_div_norm_sq x y

theorem aggSmoothGrad_lipschitz {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ≤ L * ‖x - y‖ :=
  (hasLipschitzGrad_aggSmoothObj hfam).lipschitz x y

theorem aggSmoothGrad_cocoercive {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ^ 2 ≤
      L * ⟪aggSmoothGrad g x - aggSmoothGrad g y, x - y⟫_ℝ := by
  by_cases hL0 : L = 0
  · have hlip := aggSmoothGrad_lipschitz hfam x y
    rw [hL0, zero_mul] at hlip ⊢
    have hn : ‖aggSmoothGrad g x - aggSmoothGrad g y‖ = 0 :=
      le_antisymm hlip (norm_nonneg _)
    rw [hn]; norm_num
  · have hL : 0 < L := lt_of_le_of_ne hfam.2.1 (Ne.symm hL0)
    have hstep : ∀ u v : Matrix (Fin m) (Fin n) ℝ,
        aggSmoothObj f v - aggSmoothObj f u ≤
          ⟪aggSmoothGrad g v, v - u⟫_ℝ -
            (1 / (2 * L)) * ‖aggSmoothGrad g u - aggSmoothGrad g v‖ ^ 2 := fun u v ↦ by
      set dg := aggSmoothGrad g u - aggSmoothGrad g v
      set w := u - L⁻¹ • dg
      have hup := aggSmoothObj_tangent_upper_bound hfam u w
      have hlow := aggSmoothObj_tangent_lower_bound hfam v w
      have hwu : w - u = -(L⁻¹ • dg) := by dsimp [w]; abel
      have hwv : w - v = -(v - u) - L⁻¹ • dg := by dsimp [w]; abel
      have hsmul : ∀ a b : Matrix (Fin m) (Fin n) ℝ, ⟪a, L⁻¹ • b⟫_ℝ = L⁻¹ * ⟪a, b⟫_ℝ := by
        intro a b
        rw [← matrixPiLpEquiv_inner, map_smul, real_inner_smul_right, matrixPiLpEquiv_inner]
      rw [hwu, inner_neg_right, hsmul, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow] at hup
      rw [hwv, inner_sub_right, inner_neg_right, hsmul] at hlow
      have hμ_nn : 0 ≤ μ / 2 * ‖-(v - u) - L⁻¹ • dg‖ ^ 2 :=
        mul_nonneg (div_nonneg hfam.1 zero_le_two) (sq_nonneg _)
      have hdg : -L⁻¹ * ⟪aggSmoothGrad g u, dg⟫_ℝ + L⁻¹ * ⟪aggSmoothGrad g v, dg⟫_ℝ =
          -L⁻¹ * ‖dg‖ ^ 2 := by
        have h1 : ⟪aggSmoothGrad g u, dg⟫_ℝ - ⟪aggSmoothGrad g v, dg⟫_ℝ = ‖dg‖ ^ 2 := by
          rw [← inner_sub_left, show aggSmoothGrad g u - aggSmoothGrad g v = dg from rfl,
            real_inner_self_eq_norm_sq]
        linarith [congrArg (L⁻¹ * ·) h1]
      have hquad : -L⁻¹ * ‖dg‖ ^ 2 + (L / 2) * ((L⁻¹) ^ 2 * ‖dg‖ ^ 2) =
          -(1 / (2 * L)) * ‖dg‖ ^ 2 := by
        field_simp [hL.ne']; ring
      linarith
    have hxy := hstep x y
    have hyx := hstep y x
    have hnorm_sym : ‖aggSmoothGrad g y - aggSmoothGrad g x‖ =
        ‖aggSmoothGrad g x - aggSmoothGrad g y‖ := norm_sub_rev _ _
    rw [hnorm_sym] at hyx
    have hinner : ⟪aggSmoothGrad g y, y - x⟫_ℝ + ⟪aggSmoothGrad g x, x - y⟫_ℝ =
        ⟪aggSmoothGrad g x - aggSmoothGrad g y, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
    have hcomb : (1 / L) * ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ^ 2 ≤
        ⟪aggSmoothGrad g x - aggSmoothGrad g y, x - y⟫_ℝ := by
      have hdiv : (1 / (2 * L)) * ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ^ 2 +
          (1 / (2 * L)) * ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ^ 2 =
          (1 / L) * ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ^ 2 := by
        field_simp [hL.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hL.le
    have hLcancel : L * ((1 / L) * ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ^ 2) =
        ‖aggSmoothGrad g x - aggSmoothGrad g y‖ ^ 2 := by
      field_simp [hL.ne']
    linarith

/-- Assumption 2 (`APM.tex:669–674`): standing assumption on nonsmooth
local costs (`0 ≤ M`, each `h i` is globally convex, and each `h i` is `M`-Lipschitz continuous on
`EuclideanSpace ℝ (Fin n)`). -/
@[expose] def IsConvexLipschitzFamily {m n : ℕ} (M : ℝ)
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 ≤ M ∧ (∀ i, ConvexOn ℝ Set.univ (h i)) ∧ ∀ i x y, |h i y - h i x| ≤ M * ‖y - x‖

theorem isConvexLipschitzFamily_def {m n : ℕ} (M : ℝ)
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsConvexLipschitzFamily M h ↔
      0 ≤ M ∧ (∀ i, ConvexOn ℝ Set.univ (h i)) ∧ ∀ i x y, |h i y - h i x| ≤ M * ‖y - x‖ := by
  exact Iff.rfl

@[simp, grind =]
theorem isConvexLipschitzFamily_iff {m n : ℕ} {M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsConvexLipschitzFamily M h ↔
      0 ≤ M ∧ (∀ i, ConvexOn ℝ Set.univ (h i)) ∧ ∀ i x y, |h i y - h i x| ≤ M * ‖y - x‖ := by
  exact Iff.rfl

/-- Rowwise subgradient condition `gh_{(i)} ∈ ∂h_i(x_{(i)})` for all agents `i`. -/
@[expose] def IsAggSubgrad {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x gh : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i, agentRow gh i ∈ hilbertSubdiff (h i) (agentRow x i)

theorem isAggSubgrad_def {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x gh : Matrix (Fin m) (Fin n) ℝ) :
    IsAggSubgrad h x gh ↔ ∀ i, agentRow gh i ∈ hilbertSubdiff (h i) (agentRow x i) := by
  exact Iff.rfl

@[simp, grind =]
theorem isAggSubgrad_iff {m n : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x gh : Matrix (Fin m) (Fin n) ℝ} :
    IsAggSubgrad h x gh ↔ ∀ i, agentRow gh i ∈ hilbertSubdiff (h i) (agentRow x i) := by
  exact Iff.rfl

theorem IsAggSubgrad.mem_hilbertSubdiff {m n : ℕ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x gh : Matrix (Fin m) (Fin n) ℝ}
    (hgh : IsAggSubgrad h x gh) :
    gh ∈ hilbertSubdiff (aggNonsmoothObj h) x := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  rw [aggNonsmoothObj_def, aggNonsmoothObj_def, frobenius_inner_eq_sum_agentRow,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [agentRow_sub] using mem_hilbertSubdiff_iff.mp (hgh i) (agentRow y i)

theorem norm_le_of_mem_hilbertSubdiff_of_lipschitz {n : ℕ} {M : ℝ}
    {h₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : 0 ≤ M) (hlip : ∀ x y, |h₀ y - h₀ x| ≤ M * ‖y - x‖)
    {u v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ hilbertSubdiff h₀ u) :
    ‖v‖ ≤ M := by
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero]; exact hM
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hsub := mem_hilbertSubdiff_iff.mp hv (u + v)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
    have hlip_v := (abs_le.mp (hlip u (u + v))).2
    rw [add_sub_cancel_left] at hlip_v
    have hmul : ‖v‖ * ‖v‖ ≤ M * ‖v‖ := by linarith [sq ‖v‖]
    exact le_of_mul_le_mul_right hmul hv_pos

theorem IsAggSubgrad.norm_le {m n : ℕ} {M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hfam : IsConvexLipschitzFamily M h)
    {x gh : Matrix (Fin m) (Fin n) ℝ} (hgh : IsAggSubgrad h x gh) :
    ‖gh‖ ≤ Real.sqrt m * M := by
  have hsq : ‖gh‖ ^ 2 ≤ (Real.sqrt m * M) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_agentRow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖agentRow gh i‖ ^ 2
        ≤ ∑ _i : Fin m, M ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_le_of_mem_hilbertSubdiff_of_lipschitz hfam.1 (hfam.2.2 i) (hgh i)) 2
      _ = (m : ℝ) * M ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hfam.1)

theorem convexOn_aggNonsmoothObj {m n : ℕ} {M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hfam : IsConvexLipschitzFamily M h) :
    ConvexOn ℝ Set.univ (aggNonsmoothObj h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [aggNonsmoothObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [agentRow_add, agentRow_smul, smul_eq_mul] using
    (hfam.2.1 i).2 (mem_univ (agentRow x i)) (mem_univ (agentRow y i)) ha hb hab

theorem convexOn_aggTotalObj {m n : ℕ} {μ L M : ℝ}
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily μ L f g) (hh : IsConvexLipschitzFamily M h) :
    ConvexOn ℝ Set.univ (aggTotalObj f h) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_aggSmoothObj hf).2 hx hy ha hb hab
  have h2 := (convexOn_aggNonsmoothObj hh).2 hx hy ha hb hab
  simp only [aggTotalObj_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

theorem aggNonsmoothObj_lipschitz {m n : ℕ} {M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hfam : IsConvexLipschitzFamily M h)
    (x y : Matrix (Fin m) (Fin n) ℝ) :
    |aggNonsmoothObj h y - aggNonsmoothObj h x| ≤ Real.sqrt m * M * ‖y - x‖ := by
  have h1 : |aggNonsmoothObj h y - aggNonsmoothObj h x| ≤
      ∑ i : Fin m, |h i (agentRow y i) - h i (agentRow x i)| := by
    simp only [aggNonsmoothObj_def, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i : Fin m, |h i (agentRow y i) - h i (agentRow x i)| ≤
      ∑ i : Fin m, M * ‖agentRow y i - agentRow x i‖ :=
    Finset.sum_le_sum fun i _ ↦ hfam.2.2 i (agentRow x i) (agentRow y i)
  have hcs : (∑ i : Fin m, M * ‖agentRow y i - agentRow x i‖) ^ 2 ≤
      (Real.sqrt m * M * ‖y - x‖) ^ 2 := by
    calc (∑ i : Fin m, M * ‖agentRow y i - agentRow x i‖) ^ 2
        = M ^ 2 * (∑ i : Fin m, (1 : ℝ) * ‖agentRow y i - agentRow x i‖) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow]; simp
      _ ≤ M ^ 2 * ((∑ _i : Fin m, (1 : ℝ) ^ 2) *
          ∑ i : Fin m, ‖agentRow y i - agentRow x i‖ ^ 2) := by
          gcongr
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (Real.sqrt m * M * ‖y - x‖) ^ 2 := by
          have hnorm : ∑ i : Fin m, ‖agentRow y i - agentRow x i‖ ^ 2 = ‖y - x‖ ^ 2 := by
            rw [frobenius_norm_sq_eq_sum_agentRow]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [agentRow_sub]
          rw [hnorm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_pow, mul_one, mul_pow,
            mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          ring
  have hle : ∑ i : Fin m, M * ‖agentRow y i - agentRow x i‖ ≤ Real.sqrt m * M * ‖y - x‖ :=
    le_of_sq_le_sq hcs (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hfam.1) (norm_nonneg _))
  exact (h1.trans h2).trans hle

theorem nonempty_hilbertSubdiff_of_convex_lipschitz {n : ℕ} {M : ℝ}
    {h₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ h₀)
    (hlip : ∀ x y, |h₀ y - h₀ x| ≤ M * ‖y - x‖) (u : EuclideanSpace ℝ (Fin n)) :
    (hilbertSubdiff h₀ u).Nonempty := by
  have hcont : ContinuousAt h₀ u := by
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let C : ℝ := max M 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨ε / C, div_pos hε hC_pos, fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hy
    have hle := hlip u y
    have hM_le : M * ‖y - u‖ ≤ C * ‖y - u‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hC_lt : C * ‖y - u‖ < ε := by
      have := mul_lt_mul_of_pos_left hy hC_pos
      rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
    exact (hle.trans hM_le).trans_lt hC_lt
  exact TauCeti.nonempty_subdifferential_innerₗ_coe hconv hcont

/-- Sharp subgradient-Lipschitz inequality (`2 * M * ‖y - x‖`): for any `M`-Lipschitz function
with subgradient `v ∈ hilbertSubdiff h₀ x`, `h₀ y ≤ h₀ x + ⟪v, y - x⟫_ℝ + 2 * M * ‖y - x‖`. -/
theorem apply_le_add_inner_add_two_mul_lipschitz {n : ℕ} {M : ℝ}
    {h₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hM : 0 ≤ M)
    (hlip : ∀ u w, |h₀ w - h₀ u| ≤ M * ‖w - u‖)
    {x v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ hilbertSubdiff h₀ x)
    (y : EuclideanSpace ℝ (Fin n)) :
    h₀ y ≤ h₀ x + ⟪v, y - x⟫_ℝ + 2 * M * ‖y - x‖ := by
  have hlip_xy := (abs_le.mp (hlip x y)).2
  have hv_norm : ‖v‖ ≤ M := norm_le_of_mem_hilbertSubdiff_of_lipschitz hM hlip hv
  have hcs : -⟪v, y - x⟫_ℝ ≤ M * ‖y - x‖ := by
    have h1 := (abs_le.mp (abs_real_inner_le_norm v (y - x))).1
    have h2 : ‖v‖ * ‖y - x‖ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _)
    linarith
  linarith

/-- Aggregate sharp subgradient-Lipschitz inequality with constant `2 * Real.sqrt m * M`. -/
theorem aggNonsmoothObj_le_add_inner_add_two_mul {m n : ℕ} {M : ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hfam : IsConvexLipschitzFamily M h)
    {x gh : Matrix (Fin m) (Fin n) ℝ} (hgh : IsAggSubgrad h x gh)
    (y : Matrix (Fin m) (Fin n) ℝ) :
    aggNonsmoothObj h y ≤
      aggNonsmoothObj h x + ⟪gh, y - x⟫_ℝ + 2 * Real.sqrt m * M * ‖y - x‖ := by
  have hlip := (abs_le.mp (aggNonsmoothObj_lipschitz hfam x y)).2
  have hgh_norm : ‖gh‖ ≤ Real.sqrt m * M := hgh.norm_le hfam
  have hcs : -⟪gh, y - x⟫_ℝ ≤ (Real.sqrt m * M) * ‖y - x‖ := by
    have h1 := (abs_le.mp (abs_real_inner_le_norm gh (y - x))).1
    have h2 : ‖gh‖ * ‖y - x‖ ≤ (Real.sqrt m * M) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hgh_norm (norm_nonneg _)
    linarith
  linarith

/-- Counterexample showing that the un-doubled subgradient-Lipschitz inequality
`h₀ y ≤ h₀ x + ⟪gh, y - x⟫ + M * ‖y - x‖` fails for the convex 1-Lipschitz function
`h₀(z) = ‖z‖` on `EuclideanSpace ℝ (Fin 1)` at `x = 1`, `gh = 1 ∈ ∂h₀(x)`, `y = -2`. -/
theorem abs_subgrad_lipschitz_counterexample :
    let h₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
    let gh : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ConvexOn ℝ Set.univ h₀ ∧
      (∀ u w, |h₀ w - h₀ u| ≤ 1 * ‖w - u‖) ∧
      gh ∈ hilbertSubdiff h₀ x ∧
      h₀ x + ⟪gh, y - x⟫_ℝ + 1 * ‖y - x‖ < h₀ y := by
  dsimp only
  let h₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
  let gh : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  refine ⟨convexOn_norm convex_univ, fun u w ↦ ?_, ?_, ?_⟩
  · simpa [h₀] using abs_norm_sub_norm_le w u
  · rw [mem_hilbertSubdiff_iff]
    intro z
    have hnorm_x : ‖x‖ = 1 := by simp [x, PiLp.norm_eq_of_L2]
    have hinner : ⟪gh, z - x⟫_ℝ = z 0 - 1 := by
      simp [gh, x, PiLp.inner_apply]
    have hz0 : z 0 ≤ ‖z‖ := by
      have := PiLp.norm_apply_le z 0
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    linarith
  · have hnorm_x : ‖x‖ = 1 := by simp [x, PiLp.norm_eq_of_L2]
    have hnorm_y : ‖y‖ = 2 := by
      have hsq : ‖y‖ ^ 2 = 4 := by norm_num [y, PiLp.norm_sq_eq_of_L2]
      nlinarith [norm_nonneg y]
    have hnorm_yx : ‖y - x‖ = 3 := by
      have hsq : ‖y - x‖ ^ 2 = 9 := by norm_num [y, x, PiLp.norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (y - x)]
    have hinner : ⟪gh, y - x⟫_ℝ = -3 := by norm_num [gh, y, x, PiLp.inner_apply]
    linarith

/-- Assumption 3 (`APM.tex:677–682`): standing network weight matrix
predicate (`0 ⪯ W ⪯ I`, `W` symmetric, `W 1 = 1`, and `W i j ≠ 0 ↔ G.Adj i j ∨ i = j`). -/
@[expose] def IsNetworkWeightMatrix {m : ℕ} (G : SimpleGraph (Fin m))
    (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  W.IsSymm ∧
    (∀ i j, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j)) ∧
    (0 : Matrix (Fin m) (Fin m) ℝ) ≤ W ∧
    W ≤ 1 ∧
    W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1)

theorem isNetworkWeightMatrix_def {m : ℕ} (G : SimpleGraph (Fin m))
    (W : Matrix (Fin m) (Fin m) ℝ) :
    IsNetworkWeightMatrix G W ↔
      W.IsSymm ∧ (∀ i j, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j)) ∧
        (0 : Matrix (Fin m) (Fin m) ℝ) ≤ W ∧ W ≤ 1 ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
  exact Iff.rfl

@[simp, grind =]
theorem isNetworkWeightMatrix_iff {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} :
    IsNetworkWeightMatrix G W ↔
      W.IsSymm ∧ (∀ i j, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j)) ∧
        (0 : Matrix (Fin m) (Fin m) ℝ) ≤ W ∧ W ≤ 1 ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
  exact Iff.rfl

/-- Second largest eigenvalue `σ₂(W) = eigenvalues₀ 1` of a symmetric `m × m` real matrix
for `2 ≤ m`. -/
@[expose] def secondSingularValue {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsSymm)
    (hm : 2 ≤ m) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr hW).eigenvalues₀ ⟨1, by simp; omega⟩

theorem secondSingularValue_def {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsSymm)
    (hm : 2 ≤ m) :
    secondSingularValue hW hm =
      (Matrix.isHermitian_iff_isSymm.mpr hW).eigenvalues₀ ⟨1, by simp; omega⟩ := by rfl

theorem secondSingularValue_nonneg {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) (hm : 2 ≤ m) :
    0 ≤ secondSingularValue hnet.1 hm := by
  have hpsd : W.PosSemidef := Matrix.LE.le.posSemidef hnet.2.2.1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have heig : (Matrix.isHermitian_iff_isSymm.mpr hnet.1).eigenvalues₀ ⟨1, by simp; omega⟩ =
      hpsd.isHermitian.eigenvalues (e ⟨1, by simp; omega⟩) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [secondSingularValue_def, heig]
  exact hpsd.eigenvalues_nonneg _

theorem one_sub_posSemidef_of_isNetworkWeightMatrix {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) :
    (1 - W).PosSemidef :=
  Matrix.LE.le.posSemidef (sub_nonneg.mpr hnet.2.2.2.1)

theorem secondSingularValue_le_one {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) (hm : 2 ≤ m) :
    secondSingularValue hnet.1 hm ≤ 1 := by
  have h1W : (1 - W).PosSemidef := one_sub_posSemidef_of_isNetworkWeightMatrix hnet
  have hWh := Matrix.isHermitian_iff_isSymm.mpr hnet.1
  have hspec : ∀ j : Fin m, hWh.eigenvalues j ≤ 1 := fun j ↦ by
    set v : Fin m → ℝ := ⇑(hWh.eigenvectorBasis j)
    have hquad : 0 ≤ v ⬝ᵥ ((1 - W) *ᵥ v) := by
      simpa [star_trivial] using h1W.dotProduct_mulVec_nonneg v
    have hvn : v ⬝ᵥ v = 1 := by
      have h := hWh.eigenvectorBasis.inner_eq_one j
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    have hWv : W *ᵥ v = hWh.eigenvalues j • v := hWh.mulVec_eigenvectorBasis j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hWv, dotProduct_smul, smul_eq_mul,
      hvn, mul_one] at hquad
    linarith
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have heig : secondSingularValue hnet.1 hm = hWh.eigenvalues (e ⟨1, by simp; omega⟩) := by
    rw [secondSingularValue_def, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh]
  rw [heig]
  exact hspec _

/-- Full gossip weight matrix condition requiring graph connectivity, `IsNetworkWeightMatrix`,
and strict spectral gap `secondSingularValue < 1` (so `ker(I - W)` is the constant line). -/
@[expose] def IsGossipWeightMatrix {m : ℕ} (G : SimpleGraph (Fin m))
    (W : Matrix (Fin m) (Fin m) ℝ) (hm : 2 ≤ m) : Prop :=
  G.Connected ∧ ∃ hnet : IsNetworkWeightMatrix G W, secondSingularValue hnet.1 hm < 1

theorem isGossipWeightMatrix_def {m : ℕ} (G : SimpleGraph (Fin m))
    (W : Matrix (Fin m) (Fin m) ℝ) (hm : 2 ≤ m) :
    IsGossipWeightMatrix G W hm ↔
      G.Connected ∧ ∃ hnet : IsNetworkWeightMatrix G W, secondSingularValue hnet.1 hm < 1 := by
  exact Iff.rfl

@[simp, grind =]
theorem isGossipWeightMatrix_iff {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} :
    IsGossipWeightMatrix G W hm ↔
      G.Connected ∧ ∃ hnet : IsNetworkWeightMatrix G W, secondSingularValue hnet.1 hm < 1 := by
  exact Iff.rfl

theorem IsGossipWeightMatrix.connected {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm) :
    G.Connected := hg.1

theorem IsGossipWeightMatrix.isNetworkWeightMatrix {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm) :
    IsNetworkWeightMatrix G W := hg.2.choose

theorem IsGossipWeightMatrix.secondSingularValue_lt_one {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm) :
    secondSingularValue hg.isNetworkWeightMatrix.1 hm < 1 := hg.2.choose_spec

private lemma isHermitian_one_sub {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsSymm) :
    (1 - W).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_iff_isSymm.mpr hW)

private lemma eigenpair_one_sub_mulVec_const {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) :
    (1 - W) *ᵥ (fun _ ↦ 1) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hnet.2.2.2.2, sub_self]

theorem gossipSqrt_isSymm {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    (gossipSqrt W).IsSymm := by
  classical
  have hh := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (1 - W))).1
  exact Matrix.isHermitian_iff_isSymm.mp hh

theorem gossipSqrt_mul_self {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) :
    gossipSqrt W * gossipSqrt W = 1 - W := by
  classical
  exact CFC.sqrt_mul_sqrt_self (1 - W) (one_sub_posSemidef_of_isNetworkWeightMatrix hnet).nonneg

private lemma const_eigenvalue_eq_one_and_secondSingularValue_lt_one_of_nonneg {m : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hm : 2 ≤ m) (hconn : G.Connected) (hnet : IsNetworkWeightMatrix G W)
    (hnonneg : ∀ i j, 0 ≤ W i j) :
    secondSingularValue hnet.1 hm < 1 := by
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hWh := Matrix.isHermitian_iff_isSymm.mpr hnet.1
  have hker : ∀ x : Fin m → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j, x i = x j := by
    intro x hx i j
    have hwalk : ∀ (u v : Fin m), G.Reachable u v → x u = x v := by
      have hadj_eq : ∀ u v, G.Adj u v → x u = x v := by
        intro u v huv
        have hpos_uv : 0 < W u v := lt_of_le_of_ne (hnonneg u v)
          ((hnet.2.1 u v).mpr (Or.inl huv)).symm
        have hx_sq : ∑ a : Fin m, ∑ b : Fin m, W a b * (x a - x b) ^ 2 = 0 := by
          have hxW : x ⬝ᵥ ((1 - W) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
          have hsym := hnet.1
          have hrow : ∀ a, ∑ b, W a b = 1 := fun a ↦ by
            have := congrFun hnet.2.2.2.2 a
            simpa [Matrix.mulVec, dotProduct] using this
          have hcol : ∀ b, ∑ a, W a b = 1 := fun b ↦ by
            simpa [hsym.apply] using hrow b
          have hexp : ∑ a : Fin m, ∑ b : Fin m, W a b * (x a - x b) ^ 2 =
              2 * (x ⬝ᵥ ((1 - W) *ᵥ x)) := by
            have hxWx : x ⬝ᵥ ((1 - W) *ᵥ x) = ∑ a, x a ^ 2 - ∑ a, ∑ b, W a b * (x a * x b) := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
              · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
            have hs1 : ∑ a : Fin m, ∑ b : Fin m, W a b * x a ^ 2 = ∑ a : Fin m, x a ^ 2 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.sum_mul, hrow a, one_mul]
            have hs2 : ∑ a : Fin m, ∑ b : Fin m, W a b * x b ^ 2 = ∑ b : Fin m, x b ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [← Finset.sum_mul, hcol b, one_mul]
            have hs_sq : ∑ a : Fin m, ∑ b : Fin m, W a b * (x a - x b) ^ 2 =
                (∑ a, ∑ b, W a b * x a ^ 2) - 2 * (∑ a, ∑ b, W a b * (x a * x b)) +
                  (∑ a, ∑ b, W a b * x b ^ 2) := by
              have : ∀ a b : Fin m, W a b * (x a - x b) ^ 2 =
                  W a b * x a ^ 2 - 2 * (W a b * (x a * x b)) + W a b * x b ^ 2 := fun a b ↦ by ring
              simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [hs_sq, hs1, hs2, hxWx]; ring
          rw [hexp, hxW, mul_zero]
        have hterm : W u v * (x u - x v) ^ 2 = 0 :=
          ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
            mul_nonneg (hnonneg a b) (sq_nonneg _)).mp hx_sq u (Finset.mem_univ u) |>
              (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
                mul_nonneg (hnonneg u b) (sq_nonneg _)).mp) v (Finset.mem_univ v)
        have hsq0 : (x u - x v) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hpos_uv.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      intro u v huv
      obtain ⟨w⟩ := huv
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hadj_eq _ _ h).trans ih
    exact hwalk i j (hconn i j)
  have hpsd_1W := one_sub_posSemidef_of_isNetworkWeightMatrix hnet
  have hpos := Matrix.secondSmallestEigenvalue_pos hpsd_1W
    (eigenpair_one_sub_mulVec_const hnet) hker (by simpa using hm)
  have hle_eig := secondSingularValue_le_one hnet hm
  by_contra hnot
  push Not at hnot
  have hσ2_eq : secondSingularValue hnet.1 hm = 1 := le_antisymm hle_eig hnot
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have h10 : hWh.eigenvalues₀ ⟨0, by simp; omega⟩ = 1 := by
    have hmax_le : hWh.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ 1 := by
      set v : Fin m → ℝ := ⇑(hWh.eigenvectorBasis (e ⟨0, by simp; omega⟩))
      have hvn : v ⬝ᵥ v = 1 := by
        have h := hWh.eigenvectorBasis.inner_eq_one (e ⟨0, by simp; omega⟩)
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      have hquad : 0 ≤ v ⬝ᵥ ((1 - W) *ᵥ v) := by
        simpa [star_trivial] using hpsd_1W.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hWh.mulVec_eigenvectorBasis,
        Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh, dotProduct_smul, smul_eq_mul, hvn,
        mul_one] at hquad
      linarith
    have hge_anti : secondSingularValue hnet.1 hm ≤ hWh.eigenvalues₀ ⟨0, by simp; omega⟩ := by
      rw [secondSingularValue_def]
      exact hWh.eigenvalues₀_antitone (Fin.zero_le _)
    linarith
  let v₀ : Fin m → ℝ := ⇑(hWh.eigenvectorBasis (e ⟨0, by simp; omega⟩))
  let v₁ : Fin m → ℝ := ⇑(hWh.eigenvectorBasis (e ⟨1, by simp; omega⟩))
  have hv₀ : (1 - W) *ᵥ v₀ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hWh.mulVec_eigenvectorBasis,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh, h10, one_smul, sub_self]
  have hv₁ : (1 - W) *ᵥ v₁ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hWh.mulVec_eigenvectorBasis,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh]
    change v₁ - secondSingularValue hnet.1 hm • v₁ = 0
    rw [hσ2_eq, one_smul, sub_self]
  have hconst₀ := hker v₀ hv₀
  have hconst₁ := hker v₁ hv₁
  have horth : v₀ ⬝ᵥ v₁ = 0 := by
    have hne : e ⟨0, by simp; omega⟩ ≠ e ⟨1, by simp; omega⟩ :=
      e.injective.ne (by simp [Fin.ext_iff])
    have h : ⟪hWh.eigenvectorBasis (e ⟨0, by simp; omega⟩),
        hWh.eigenvectorBasis (e ⟨1, by simp; omega⟩)⟫_ℝ = 0 :=
      hWh.eigenvectorBasis.orthonormal.2 hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    simpa [v₀, v₁, dotProduct_comm] using h
  have hn0 : v₀ ⬝ᵥ v₀ = 1 := by
    have h := hWh.eigenvectorBasis.inner_eq_one (e ⟨0, by simp; omega⟩)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hn1 : v₁ ⬝ᵥ v₁ = 1 := by
    have h := hWh.eigenvectorBasis.inner_eq_one (e ⟨1, by simp; omega⟩)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  let i₀ : Fin m := ⟨0, hm0⟩
  have h01_sum : (m : ℝ) * v₀ i₀ * v₁ i₀ = 0 := by
    have hsub : (fun i ↦ v₀ i * v₁ i) = fun _ ↦ v₀ i₀ * v₁ i₀ := funext fun i ↦ by
      rw [hconst₀ i i₀, hconst₁ i i₀]
    rw [dotProduct, hsub, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at horth
    linarith
  have h0_sum : (m : ℝ) * (v₀ i₀ * v₀ i₀) = 1 := by
    have hsub : (fun i ↦ v₀ i * v₀ i) = fun _ ↦ v₀ i₀ * v₀ i₀ := funext fun i ↦ by
      rw [hconst₀ i i₀]
    simpa [dotProduct, hsub, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hn0
  have h1_sum : (m : ℝ) * (v₁ i₀ * v₁ i₀) = 1 := by
    have hsub : (fun i ↦ v₁ i * v₁ i) = fun _ ↦ v₁ i₀ * v₁ i₀ := funext fun i ↦ by
      rw [hconst₁ i i₀]
    simpa [dotProduct, hsub, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hn1
  rcases mul_eq_zero.mp h01_sum with h0a | h1a
  · rcases mul_eq_zero.mp h0a with hm_zero | hv0_zero
    · exact absurd hm_zero (Nat.cast_ne_zero.mpr hm0.ne')
    · simp [hv0_zero] at h0_sum
  · simp [h1a] at h1_sum

/-- Sufficient condition for `IsGossipWeightMatrix`: if `2 ≤ m`, `G.Connected`,
`IsNetworkWeightMatrix G W`, and `W` is entrywise nonnegative (`∀ i j, 0 ≤ W i j`), then
`secondSingularValue _ hm < 1` and `IsGossipWeightMatrix G W hm` holds. -/
theorem isGossipWeightMatrix_of_nonneg {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m) (hconn : G.Connected)
    (hnet : IsNetworkWeightMatrix G W) (hnonneg : ∀ i j, 0 ≤ W i j) :
    IsGossipWeightMatrix G W hm :=
  ⟨hconn, hnet,
    const_eigenvalue_eq_one_and_secondSingularValue_lt_one_of_nonneg hm hconn hnet hnonneg⟩

/-- Counterexample showing that `IsNetworkWeightMatrix G W` over a connected graph `G` without
entrywise nonnegativity does not imply `σ₂(W) < 1` or `ker(U) = ker(Π)`: for `m = 4` and `G = ⊤`,
`W = (1/4) 1 1^T + v v^T` with `v = (1/√14)(1, 2, -3, 0)^T` satisfies `IsNetworkWeightMatrix ⊤ W`
yet has `secondSingularValue _ = 1` and `gossipSqrt W * x = 0` for a non-consensus `x`. -/
theorem exists_connected_networkWeightMatrix_secondSingularValue_eq_one :
    let G : SimpleGraph (Fin 4) := ⊤
    let v : Fin 4 → ℝ := (1 / Real.sqrt 14) • ![1, 2, -3, 0]
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      (1 / 4 : ℝ) • Matrix.of (fun _ _ ↦ 1) + Matrix.vecMulVec v v
    let x : Matrix (Fin 4) (Fin 1) ℝ := ofAgentRows fun i ↦ v i • EuclideanSpace.single 0 1
    G.Connected ∧
      ∃ hnet : IsNetworkWeightMatrix G W,
        secondSingularValue hnet.1 (by decide) = 1 ∧
        gossipSqrt W * x = 0 ∧
        Matrix.consensusProjMatrix (Fin 4) * x ≠ 0 := by
  dsimp only
  let G : SimpleGraph (Fin 4) := ⊤
  let v : Fin 4 → ℝ := (1 / Real.sqrt 14) • ![1, 2, -3, 0]
  let W : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 / 4 : ℝ) • Matrix.of (fun _ _ ↦ 1) + Matrix.vecMulVec v v
  let x : Matrix (Fin 4) (Fin 1) ℝ := ofAgentRows fun i ↦ v i • EuclideanSpace.single 0 1
  have hG : G.Connected := SimpleGraph.connected_top
  have hsqrt14 : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hsqrt14_ne : Real.sqrt 14 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hv_sum : ∑ i : Fin 4, v i = 0 := by
    simp [v, Fin.sum_univ_four]
    ring
  have hv_norm : v ⬝ᵥ v = 1 := by
    simp only [v, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    field_simp [hsqrt14_ne]
    norm_num [hsqrt14]
  have hW_symm : W.IsSymm := by
    ext i j
    simp [W, Matrix.vecMulVec_apply, mul_comm]
  have hWh : W.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hW_symm
  have hW_supp : ∀ i j, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j) := by
    intro i j
    have hG_true : G.Adj i j ∨ i = j := by
      by_cases hij : i = j
      · exact Or.inr hij
      · exact Or.inl hij
    rw [iff_true_intro hG_true, iff_true]
    fin_cases i <;> fin_cases j <;>
      simp [W, v] <;>
      field_simp [hsqrt14_ne] <;>
      nlinarith [hsqrt14]
  have h1_quad : ∀ z : Fin 4 → ℝ,
      z ⬝ᵥ (Matrix.of (fun _ _ : Fin 4 ↦ (1 : ℝ)) *ᵥ z) = (∑ i : Fin 4, z i) ^ 2 := fun z ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hW_quad : ∀ z : Fin 4 → ℝ,
      z ⬝ᵥ (W *ᵥ z) = (1 / 4 : ℝ) * (∑ i : Fin 4, z i) ^ 2 + (v ⬝ᵥ z) ^ 2 := fun z ↦ by
    change z ⬝ᵥ (((1 / 4 : ℝ) • Matrix.of (fun _ _ : Fin 4 ↦ (1 : ℝ)) +
        Matrix.vecMulVec v v) *ᵥ z) = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Matrix.vecMulVec_mulVec, h1_quad z]
    simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm z v]
    ring
  have hW_psd : (0 : Matrix (Fin 4) (Fin 4) ℝ) ≤ W := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hWh fun z ↦ ?_
    rw [star_trivial, hW_quad z]
    positivity
  have hW_le_one : W ≤ 1 := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one_sub hW_symm) fun z ↦ ?_
    set c : ℝ := (1 / 4 : ℝ) * ∑ i : Fin 4, z i
    set d : ℝ := v ⬝ᵥ z
    have h1_z : (fun _ : Fin 4 ↦ (1 : ℝ)) ⬝ᵥ z = 4 * c := by simp [c, dotProduct]
    have h1_1 : (fun _ : Fin 4 ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 4 := by
      simp [dotProduct]
    have h1_v : (fun _ : Fin 4 ↦ (1 : ℝ)) ⬝ᵥ v = 0 := by simpa [dotProduct] using hv_sum
    have hv_1 : v ⬝ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := by
      rw [dotProduct_comm, h1_v]
    have hz_split : z ⬝ᵥ z = 4 * c ^ 2 + d ^ 2 +
        (z - c • (fun _ ↦ 1) - d • v) ⬝ᵥ (z - c • (fun _ ↦ 1) - d • v) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h1_1, h1_v, hv_1, hv_norm, dotProduct_comm z (fun _ ↦ 1), h1_z, dotProduct_comm z v]
      have hdz : d = v ⬝ᵥ z := rfl
      rw [← hdz]
      ring
    have hq : star z ⬝ᵥ ((1 - W) *ᵥ z) =
        (z - c • (fun _ ↦ 1) - d • v) ⬝ᵥ (z - c • (fun _ ↦ 1) - d • v) := by
      rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hW_quad z]
      have hc : (1 / 4 : ℝ) * (∑ i : Fin 4, z i) ^ 2 = 4 * c ^ 2 := by dsimp [c]; ring
      rw [hc]
      linarith
    rw [hq]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hW_one : W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    ext i
    change (((1 / 4 : ℝ) • Matrix.of (fun _ _ : Fin 4 ↦ (1 : ℝ)) +
        Matrix.vecMulVec v v) *ᵥ fun _ ↦ 1) i = 1
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      show v ⬝ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 by simpa [dotProduct] using hv_sum]
    simp [Matrix.mulVec, dotProduct]
  have hnet : IsNetworkWeightMatrix G W := ⟨hW_symm, hW_supp, hW_psd, hW_le_one, hW_one⟩
  have hWv : W *ᵥ v = v := by
    change ((1 / 4 : ℝ) • Matrix.of (fun _ _ : Fin 4 ↦ (1 : ℝ)) + Matrix.vecMulVec v v) *ᵥ v = v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hv_norm, op_smul_eq_smul,
      one_smul]
    have hofv : Matrix.of (fun _ _ : Fin 4 ↦ (1 : ℝ)) *ᵥ v = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct] using hv_sum
    rw [hofv, smul_zero, zero_add]
  have hσ2 : secondSingularValue hnet.1 (by decide) = 1 := by
    have hle1 := secondSingularValue_le_one hnet (by decide)
    let r : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Matrix.consensusUnitVec (Fin 4))
    let ve : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 v
    have hrv : ⟪r, ve⟫_ℝ = 0 := by
      simp only [r, ve, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.consensusUnitVec_apply]
      rw [← Finset.sum_mul, hv_sum, zero_mul]
    have hr_norm : ‖r‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
      have hself : Matrix.consensusUnitVec (Fin 4) ⬝ᵥ Matrix.consensusUnitVec (Fin 4) = 1 :=
        Matrix.consensusUnitVec_dotProduct_self
      simp only [r, Real.norm_eq_abs, sq_abs]
      simpa [dotProduct, sq] using hself
    have hve_norm : ‖ve‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
      simp only [ve, Real.norm_eq_abs, sq_abs]
      simpa [dotProduct, sq] using hv_norm
    have hWr : W *ᵥ (r : Fin 4 → ℝ) = (r : Fin 4 → ℝ) := by
      simpa [r, Matrix.consensusUnitVec_def, Matrix.mulVec_smul] using
        congrArg ((Real.sqrt (Fintype.card (Fin 4)))⁻¹ • ·) hW_one
    have hlin_r : W.toEuclideanLin r = r := by
      ext i; exact congrFun hWr i
    have hlin_ve : W.toEuclideanLin ve = ve := by
      ext i; exact congrFun hWv i
    let ker1 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
      LinearMap.ker (LinearMap.id - W.toEuclideanLin)
    have hr_ker : r ∈ ker1 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hlin_r, sub_self]
    have hve_ker : ve ∈ ker1 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hlin_ve, sub_self]
    have hfin_ge : 2 ≤ Module.finrank ℝ ker1 := by
      have hind : LinearIndependent ℝ ![r, ve] := by
        refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
        have h0 := congrArg (⟪r, ·⟫_ℝ) hc
        have h1 := congrArg (⟪ve, ·⟫_ℝ) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          inner_add_right, inner_smul_right, inner_zero_right, hrv,
          real_inner_self_eq_norm_sq, hr_norm, hve_norm, one_pow,
          mul_one, mul_zero, add_zero] at h0 h1
        have hvr : ⟪ve, r⟫_ℝ = 0 := by rw [real_inner_comm, hrv]
        rw [hvr, mul_zero, zero_add] at h1
        fin_cases i
        · exact h0
        · exact h1
      have hspan : Submodule.span ℝ (Set.range ![r, ve]) ≤ ker1 := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hr_ker
        · exact hve_ker
      calc 2 = Fintype.card (Fin 2) := by simp
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range ![r, ve])) :=
          (finrank_span_eq_card hind).symm
        _ ≤ Module.finrank ℝ ker1 := Submodule.finrank_mono hspan
    by_contra hne1
    have hlt1 : secondSingularValue hnet.1 (by decide) < 1 := lt_of_le_of_ne hle1 hne1
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 4)))
    let S3 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
      Submodule.span ℝ (Set.range fun j : Fin 3 ↦
        hWh.eigenvectorBasis (e ⟨j.val + 1, by simp; omega⟩))
    have hS3_dim : Module.finrank ℝ S3 = 3 := by
      have hind : LinearIndependent ℝ (fun j : Fin 3 ↦
          hWh.eigenvectorBasis (e ⟨j.val + 1, by simp; omega⟩)) :=
        hWh.eigenvectorBasis.orthonormal.linearIndependent.comp
          (fun j : Fin 3 ↦ e ⟨j.val + 1, by simp; omega⟩) fun a b hab ↦ by
            have hab' : (⟨a.val + 1, by simp; omega⟩ : Fin (Fintype.card (Fin 4))) =
                ⟨b.val + 1, by simp; omega⟩ := e.injective hab
            have hval : a.val + 1 = b.val + 1 := congrArg Fin.val hab'
            exact Fin.ext (by omega)
      simpa [S3] using finrank_span_eq_card hind
    have hdisj : Disjoint ker1 S3 := by
      rw [Submodule.disjoint_def]
      intro z hz1 hz3
      have hWz : W.toEuclideanLin z = z := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hz1
        exact hz1.symm
      have hcoord : ∀ j : Fin (Fintype.card (Fin 4)), 1 ≤ j.val →
          ⟪hWh.eigenvectorBasis (e j), z⟫_ℝ = 0 := by
        intro j hj
        have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hWh)
          (hWh.eigenvectorBasis (e j)) z
        rw [hWh.toEuclideanLin_eigenvectorBasis, hWz, inner_smul_left,
          conj_trivial, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh] at hsym
        have hj_lt : hWh.eigenvalues₀ j < 1 :=
          (hWh.eigenvalues₀_antitone (Fin.le_def.mpr hj)).trans_lt hlt1
        have hcoeff : (hWh.eigenvalues₀ j - 1) * ⟪hWh.eigenvectorBasis (e j), z⟫_ℝ = 0 := by
          change hWh.eigenvalues₀ j * ⟪hWh.eigenvectorBasis (e j), z⟫_ℝ =
            ⟪hWh.eigenvectorBasis (e j), z⟫_ℝ at hsym
          linarith
        exact (mul_eq_zero.mp hcoeff).resolve_left (sub_ne_zero.mpr hj_lt.ne)
      have hz_sum := (hWh.eigenvectorBasis.sum_repr' z).symm
      have h0_coord : ⟪hWh.eigenvectorBasis (e ⟨0, by simp⟩), z⟫_ℝ = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz3
        · rintro _ ⟨j, rfl⟩
          exact hWh.eigenvectorBasis.orthonormal.2
            (e.injective.ne (Fin.ne_of_lt (by simp [Fin.lt_def])))
        · simp
        · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
        · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
      rw [hz_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      obtain ⟨j, rfl⟩ := e.surjective k
      rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
      · have hj_eq : j = ⟨0, by simp⟩ := Fin.ext hj0
        rw [hj_eq, h0_coord, zero_smul]
      · rw [hcoord j hj_pos, zero_smul]
    have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq ker1 S3
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum_dim
    have hle4 : Module.finrank ℝ (ker1 ⊔ S3 : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) ≤ 4 := by
      have hle := Submodule.finrank_le (ker1 ⊔ S3 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      simpa [finrank_euclideanSpace] using hle
    omega
  have hgx : gossipSqrt W * x = 0 := by
    have h1Wx : (1 - W) * x = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have hx_eq : ∀ a : Fin 4, x a j = (if j = 0 then (1 : ℝ) else 0) * v a := fun a ↦ by
        simp only [x, ofAgentRows_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
        by_cases hj : j = 0 <;> simp [hj, mul_comm]
      have hmul : ∑ k : Fin 4, (1 - W) i k * x k j =
          ((if j = 0 then (1 : ℝ) else 0)) * ((1 - W) *ᵥ v) i := by
        simp_rw [hx_eq]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, Matrix.sub_mulVec, Matrix.one_mulVec, hWv, sub_self, Pi.zero_apply, mul_zero]
    have hnorm_sq : ‖gossipSqrt W * x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_inner_mul_matrix_left, gossipSqrt_isSymm W,
        ← Matrix.mul_assoc, gossipSqrt_mul_self hnet, h1Wx, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  have hpx : Matrix.consensusProjMatrix (Fin 4) * x ≠ 0 := by
    intro h0
    have hrow := (consensusProjMatrix_mul_eq_zero_iff (by decide) x).mp h0
    obtain ⟨u, hu⟩ := hrow
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 1) ℝ ↦ M 0 0) hu
    have h10 := congrArg (fun M : Matrix (Fin 4) (Fin 1) ℝ ↦ M 1 0) hu
    simp only [x, ofAgentRows_apply, consensusMat_apply, PiLp.smul_apply,
      EuclideanSpace.single, Fin.isValue, smul_eq_mul] at h00 h10
    have h00' : v 0 = u 0 := by simpa using h00
    have h10' : v 1 = u 0 := by simpa using h10
    have hv01 : v 0 = v 1 := h00'.trans h10'.symm
    simp only [v, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hv01
    have : (1 : ℝ) / Real.sqrt 14 ≠ 0 := div_ne_zero one_ne_zero hsqrt14_ne
    linarith [mul_left_cancel₀ this hv01]
  exact ⟨hG, hnet, hσ2, hgx, hpx⟩

end Assumptions

end Papers.arxiv_1810_01053
