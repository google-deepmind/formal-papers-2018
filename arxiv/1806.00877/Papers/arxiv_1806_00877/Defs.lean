module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Zhuoran Yang, Zhaoran Wang,
   Mingyi Hong, "Multi-Agent Reinforcement Learning via Double Averaging Primal-Dual
   Optimization", arXiv:1806.00877 (v4), https://arxiv.org/abs/1806.00877. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Probability.Control.BellmanDuality

/-!
# Problem-Formulation Definitions for Multi-Agent Policy Evaluation (`arXiv:1806.00877v4`)

Core multi-agent Markov decision process quantities, linear value-function approximation,
population and empirical mean squared projected Bellman error (`MSPBE`), convex-concave
primal-dual finite-sum saddle objectives, full-rank covariance/correlation hypotheses, step-size
ratios, and stacked primal-dual Euclidean block vectors, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1806_00877.JointAction`, `globalReward`, `localPolicyReward`,
  `globalPolicyReward`: multi-agent MDP reward aggregation over canonical
  `ProbabilityTheory.mdpPolicyCost`.
- `Papers.arxiv_1806_00877.featureMatrix`, `linearValueVec`, `weightedNormSq`, `stationaryDiag`,
  `featureProjMatrix`, `populationMSPBE`, `popMatrixA`, `popMatrixC`, `popVecB`: linear value
  approximation and population mean squared projected Bellman error.
- `Papers.arxiv_1806_00877.sampleMatrixA`, `sampleMatrixC`, `sampleLocalVecB`,
  `sampleGlobalVecB`, `sampleAvgMat`, `sampleAvgLocalVec`, `sampleAvgGlobalVec`,
  `empiricalMSPBE`, `localSampleObj`, `primalDualObj`, `localPrimalGrad`, `localDualGrad`,
  `centralPrimalGrad`, `centralDualGrad`: empirical finite-sum MSPBE and convex-concave
  primal-dual saddle-point formulation.
- `Papers.arxiv_1806_00877.HasFullRankEmpiricalMatrices`, `dualStepRatio`, `blockVec`:
  empirical full-rank assumption, primal-to-dual step-size ratio, and stacked block vectors.

## Source correspondence

- `problem.tex` (Section 2): Eq. (1) (`localPolicyReward`,
  `globalPolicyReward`), Eq. (4) (`populationMSPBE`), Eq. (5)
  (`popMatrixA`, `popMatrixC`, `popVecB`), Eq. (6) (`sampleMatrixA`,
  `sampleMatrixC`, `sampleLocalVecB`, `sampleGlobalVecB`, `sampleAvgMat`, `sampleAvgLocalVec`,
  `sampleAvgGlobalVec`), Eq. (7) (`empiricalMSPBE`), Eq. (10)
  (`localSampleObj`, `primalDualObj`).
- `algorithm_betterProof.tex`: Assumption A2 (`HasFullRankEmpiricalMatrices`),
  Theorem 1 (`dualStepRatio`).
- `append_betterProof_typo.tex`: Eq. (A.3), Eq. (A.4) (`centralPrimalGrad`,
  `centralDualGrad`), Eq. (A.5) (`blockVec`).

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) for documented statement
discrepancies in `arXiv:1806.00877v4`.
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Multi-Agent MDP & Linear Policy Evaluation Carriers -/

/-- Joint action space `∏ i, A i` of `N` agents with local action spaces `A i`. -/
abbrev JointAction {N : ℕ} (A : Fin N → Type*) : Type _ := ∀ i : Fin N, A i

/-- Global team reward `N⁻¹ * ∑ i, R i s a` averaging the `N` agents' private local rewards. -/
noncomputable def globalReward {N : ℕ} {S : Type*} {A : Fin N → Type*}
    (R : Fin N → S → JointAction A → ℝ) (s : S) (a : JointAction A) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, R i s a

theorem globalReward_def {N : ℕ} {S : Type*} {A : Fin N → Type*}
    (R : Fin N → S → JointAction A → ℝ) :
    globalReward R = fun s a ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, R i s a := by rfl

@[simp, grind =]
theorem globalReward_apply {N : ℕ} {S : Type*} {A : Fin N → Type*}
    (R : Fin N → S → JointAction A → ℝ) (s : S) (a : JointAction A) :
    globalReward R s a = (N : ℝ)⁻¹ * ∑ i : Fin N, R i s a := by rfl

/-- Expected local reward `R_i^π(s) = ∑_a π(s, a) R_i(s, a)` of agent `i` under joint policy `π`. -/
noncomputable def localPolicyReward {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [∀ i, Fintype (A i)] (R : Fin N → S → JointAction A → ℝ)
    (π : Matrix S (JointAction A) ℝ) (i : Fin N) (s : S) : ℝ :=
  mdpPolicyCost (R i) π s

theorem localPolicyReward_def {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [∀ i, Fintype (A i)] (R : Fin N → S → JointAction A → ℝ)
    (π : Matrix S (JointAction A) ℝ) (i : Fin N) :
    localPolicyReward R π i = mdpPolicyCost (R i) π := by rfl

@[simp, grind =]
theorem localPolicyReward_apply {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [∀ i, Fintype (A i)] (R : Fin N → S → JointAction A → ℝ)
    (π : Matrix S (JointAction A) ℝ) (i : Fin N) (s : S) :
    localPolicyReward R π i s = ∑ a : JointAction A, R i s a * π s a := by
  exact mdpPolicyCost_apply (R i) π s

/-- Expected team reward `R_c^π(s) = N⁻¹ * ∑ i, R_i^π(s)` under joint policy `π`. -/
noncomputable def globalPolicyReward {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [∀ i, Fintype (A i)] (R : Fin N → S → JointAction A → ℝ)
    (π : Matrix S (JointAction A) ℝ) (s : S) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, localPolicyReward R π i s

theorem globalPolicyReward_def {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [∀ i, Fintype (A i)] (R : Fin N → S → JointAction A → ℝ)
    (π : Matrix S (JointAction A) ℝ) :
    globalPolicyReward R π = fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, localPolicyReward R π i s := by rfl

@[simp, grind =]
theorem globalPolicyReward_apply {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [∀ i, Fintype (A i)] (R : Fin N → S → JointAction A → ℝ)
    (π : Matrix S (JointAction A) ℝ) (s : S) :
    globalPolicyReward R π s = (N : ℝ)⁻¹ * ∑ i : Fin N, localPolicyReward R π i s := by rfl

/-- Stacked feature matrix `Φ ∈ ℝ^{|S| × d}` whose `s`-th row is `ϕ(s)^T`. -/
def featureMatrix {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    Matrix S (Fin d) ℝ :=
  Matrix.of fun s k ↦ (ϕ s).ofLp k

theorem featureMatrix_def {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    featureMatrix ϕ = Matrix.of fun s k ↦ (ϕ s).ofLp k := by rfl

@[simp, grind =]
theorem featureMatrix_apply {S : Type*} {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d))
    (s : S) (k : Fin d) :
    featureMatrix ϕ s k = (ϕ s).ofLp k := by rfl

/-- Linearly parameterized value function `V_θ(s) = ⟪ϕ(s), θ⟫_ℝ`. -/
noncomputable def linearValueVec {S : Type*} {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (s : S) : ℝ :=
  ⟪ϕ s, θ⟫_ℝ

theorem linearValueVec_def {S : Type*} {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    linearValueVec ϕ θ = fun s ↦ ⟪ϕ s, θ⟫_ℝ := by rfl

@[simp, grind =]
theorem linearValueVec_apply {S : Type*} {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    linearValueVec ϕ θ s = ⟪ϕ s, θ⟫_ℝ := by rfl

/-- Quadratic form `‖v‖_M^2 = ⟪v, M v⟫_ℝ` induced by a square matrix `M` on `EuclideanSpace ℝ ι`. -/
noncomputable def weightedNormSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, M.toEuclideanLin v⟫_ℝ

theorem weightedNormSq_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    weightedNormSq M = fun v ↦ ⟪v, M.toEuclideanLin v⟫_ℝ := by rfl

@[simp, grind =]
theorem weightedNormSq_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq M v = ⟪v, M.toEuclideanLin v⟫_ℝ := by rfl

/-- Diagonal matrix `D = diag(μ)` of state weights `μ : S → ℝ`. -/
def stationaryDiag {S : Type*} [DecidableEq S] (μ : S → ℝ) : Matrix S S ℝ :=
  Matrix.diagonal μ

theorem stationaryDiag_def {S : Type*} [DecidableEq S] (μ : S → ℝ) :
    stationaryDiag μ = Matrix.diagonal μ := by rfl

@[simp, grind =]
theorem stationaryDiag_apply {S : Type*} [DecidableEq S] (μ : S → ℝ) (s s' : S) :
    stationaryDiag μ s s' = Matrix.diagonal μ s s' := by rfl

/-- Weighted projection matrix `Π_Φ = Φ (Φ^T D Φ)⁻¹ Φ^T D` onto the column space of `Φ`. -/
noncomputable def featureProjMatrix {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) : Matrix S S ℝ :=
  let Φ := featureMatrix ϕ
  let D := stationaryDiag μ
  Φ * (Φᵀ * D * Φ)⁻¹ * Φᵀ * D

theorem featureProjMatrix_def {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) :
    featureProjMatrix ϕ μ =
      featureMatrix ϕ * ((featureMatrix ϕ)ᵀ * stationaryDiag μ * featureMatrix ϕ)⁻¹ *
        (featureMatrix ϕ)ᵀ * stationaryDiag μ := by rfl

/-- Population mean squared projected Bellman error
`MSPBE^⋆(θ) = (1/2) ‖Π_Φ (V_θ - γ P^π V_θ - R_c^π)‖_D^2 + ρ ‖θ‖^2`. -/
noncomputable def populationMSPBE {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (Pπ : Matrix S S ℝ) (Rc : S → ℝ)
    (γ ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let bellmanRes : S → ℝ := linearValueVec ϕ θ - γ • (Pπ *ᵥ linearValueVec ϕ θ) - Rc
  let projVec : EuclideanSpace ℝ S :=
    WithLp.toLp 2 (featureProjMatrix ϕ μ *ᵥ bellmanRes)
  (1 / 2 : ℝ) * weightedNormSq (stationaryDiag μ) projVec + ρ * ‖θ‖ ^ 2

theorem populationMSPBE_def {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (Pπ : Matrix S S ℝ) (Rc : S → ℝ)
    (γ ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    populationMSPBE ϕ μ Pπ Rc γ ρ θ =
      (1 / 2 : ℝ) * weightedNormSq (stationaryDiag μ)
        (WithLp.toLp 2 (featureProjMatrix ϕ μ *ᵥ
          (linearValueVec ϕ θ - γ • (Pπ *ᵥ linearValueVec ϕ θ) - Rc))) +
        ρ * ‖θ‖ ^ 2 := by rfl

/-- Population temporal-difference matrix `A = E_{s ∼ μ, s' ∼ P^π(s,·)}[ϕ(s)(ϕ(s) - γ ϕ(s'))^T]`. -/
noncomputable def popMatrixA {S : Type*} [Fintype S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (Pπ : Matrix S S ℝ) (γ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ s : S, μ s • Matrix.vecMulVec (ϕ s).ofLp
    ((ϕ s).ofLp - γ • ∑ s' : S, Pπ s s' • (ϕ s').ofLp)

theorem popMatrixA_def {S : Type*} [Fintype S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (Pπ : Matrix S S ℝ) (γ : ℝ) :
    popMatrixA ϕ μ Pπ γ = ∑ s : S, μ s • Matrix.vecMulVec (ϕ s).ofLp
      ((ϕ s).ofLp - γ • ∑ s' : S, Pπ s s' • (ϕ s').ofLp) := by rfl

/-- Population feature covariance matrix `C = E_{s ∼ μ}[ϕ(s) ϕ(s)^T]`. -/
noncomputable def popMatrixC {S : Type*} [Fintype S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ s : S, μ s • Matrix.vecMulVec (ϕ s).ofLp (ϕ s).ofLp

theorem popMatrixC_def {S : Type*} [Fintype S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) :
    popMatrixC ϕ μ = ∑ s : S, μ s • Matrix.vecMulVec (ϕ s).ofLp (ϕ s).ofLp := by rfl

/-- Population reward-feature vector `b = E_{s ∼ μ}[R_c^π(s) ϕ(s)]`. -/
noncomputable def popVecB {S : Type*} [Fintype S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ Rc : S → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ s : S, (μ s * Rc s) • ϕ s

theorem popVecB_def {S : Type*} [Fintype S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ Rc : S → ℝ) :
    popVecB ϕ μ Rc = ∑ s : S, (μ s * Rc s) • ϕ s := by rfl

/-! ### 2. Empirical Finite-Sum MSPBE & Primal-Dual Saddle-Point Formulation -/

/-- Single-transition empirical temporal-difference matrix
`A_p = ϕ(s_p) (ϕ(s_p) - γ ϕ(s_{p+1}))^T`. -/
def sampleMatrixA {S : Type*} {M d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (sSeq : Fin (M + 1) → S) (p : Fin M) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (ϕ (sSeq p.castSucc)).ofLp
    ((ϕ (sSeq p.castSucc)).ofLp - γ • (ϕ (sSeq p.succ)).ofLp)

theorem sampleMatrixA_def {S : Type*} {M d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (sSeq : Fin (M + 1) → S) (p : Fin M) :
    sampleMatrixA ϕ γ sSeq p = Matrix.vecMulVec (ϕ (sSeq p.castSucc)).ofLp
      ((ϕ (sSeq p.castSucc)).ofLp - γ • (ϕ (sSeq p.succ)).ofLp) := by rfl

/-- Single-transition empirical feature outer-product matrix `C_p = ϕ(s_p) ϕ(s_p)^T`. -/
def sampleMatrixC {S : Type*} {M d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d))
    (sSeq : Fin (M + 1) → S) (p : Fin M) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (ϕ (sSeq p.castSucc)).ofLp (ϕ (sSeq p.castSucc)).ofLp

theorem sampleMatrixC_def {S : Type*} {M d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d))
    (sSeq : Fin (M + 1) → S) (p : Fin M) :
    sampleMatrixC ϕ sSeq p =
      Matrix.vecMulVec (ϕ (sSeq p.castSucc)).ofLp (ϕ (sSeq p.castSucc)).ofLp := by rfl

/-- Agent `i`'s private sample reward-feature vector `b_{p,i} = R_i(s_p, a_p) ϕ(s_p)`. -/
def sampleLocalVecB {N M d : ℕ} {S : Type*} {A : Fin N → Type*}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (R : Fin N → S → JointAction A → ℝ)
    (sSeq : Fin (M + 1) → S) (aSeq : Fin M → JointAction A) (p : Fin M) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  R i (sSeq p.castSucc) (aSeq p) • ϕ (sSeq p.castSucc)

theorem sampleLocalVecB_def {N M d : ℕ} {S : Type*} {A : Fin N → Type*}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (R : Fin N → S → JointAction A → ℝ)
    (sSeq : Fin (M + 1) → S) (aSeq : Fin M → JointAction A) (p : Fin M) (i : Fin N) :
    sampleLocalVecB ϕ R sSeq aSeq p i =
      R i (sSeq p.castSucc) (aSeq p) • ϕ (sSeq p.castSucc) := by rfl

/-- Global sample reward-feature vector `b_p = R_c(s_p, a_p) ϕ(s_p)`. -/
noncomputable def sampleGlobalVecB {N M d : ℕ} {S : Type*} {A : Fin N → Type*}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (R : Fin N → S → JointAction A → ℝ)
    (sSeq : Fin (M + 1) → S) (aSeq : Fin M → JointAction A) (p : Fin M) :
    EuclideanSpace ℝ (Fin d) :=
  globalReward R (sSeq p.castSucc) (aSeq p) • ϕ (sSeq p.castSucc)

theorem sampleGlobalVecB_def {N M d : ℕ} {S : Type*} {A : Fin N → Type*}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (R : Fin N → S → JointAction A → ℝ)
    (sSeq : Fin (M + 1) → S) (aSeq : Fin M → JointAction A) (p : Fin M) :
    sampleGlobalVecB ϕ R sSeq aSeq p =
      globalReward R (sSeq p.castSucc) (aSeq p) • ϕ (sSeq p.castSucc) := by rfl

/-- Sample average `M⁻¹ • ∑ p, X p` of an `M`-sample family of `d × d` matrices. -/
noncomputable def sampleAvgMat {M d : ℕ} (X : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (M : ℝ)⁻¹ • ∑ p : Fin M, X p

theorem sampleAvgMat_def {M d : ℕ} (X : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    sampleAvgMat X = (M : ℝ)⁻¹ • ∑ p : Fin M, X p := by rfl

@[simp, grind =]
theorem sampleAvgMat_apply {M d : ℕ} (X : Fin M → Matrix (Fin d) (Fin d) ℝ) (k l : Fin d) :
    sampleAvgMat X k l = (M : ℝ)⁻¹ * ∑ p : Fin M, X p k l := by
  simp [sampleAvgMat, Matrix.sum_apply]

/-- Agent `i`'s sample-averaged vector `b̂_i = M⁻¹ • ∑ p, b_{p,i}`. -/
noncomputable def sampleAvgLocalVec {N M d : ℕ}
    (b : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (M : ℝ)⁻¹ • ∑ p : Fin M, b p i

theorem sampleAvgLocalVec_def {N M d : ℕ} (b : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleAvgLocalVec b = fun i ↦ (M : ℝ)⁻¹ • ∑ p : Fin M, b p i := by rfl

@[simp, grind =]
theorem sampleAvgLocalVec_apply {N M d : ℕ}
    (b : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    sampleAvgLocalVec b i = (M : ℝ)⁻¹ • ∑ p : Fin M, b p i := by rfl

/-- Network-and-sample-averaged vector `b̂ = N⁻¹ • ∑ i, b̂_i`. -/
noncomputable def sampleAvgGlobalVec {N M d : ℕ}
    (b : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, sampleAvgLocalVec b i

theorem sampleAvgGlobalVec_def {N M d : ℕ}
    (b : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleAvgGlobalVec b = (N : ℝ)⁻¹ • ∑ i : Fin N, sampleAvgLocalVec b i := by rfl

/-- Regularized quadratic MSPBE objective
`(1/2) ‖Â θ - b̂‖_{Ĉ⁻¹}^2 + ρ ‖θ‖^2` (used for both global `b̂` and agent-local `b̂_i`). -/
noncomputable def empiricalMSPBE {d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * weightedNormSq Chat⁻¹ (Ahat.toEuclideanLin θ - bhat) + ρ * ‖θ‖ ^ 2

theorem empiricalMSPBE_def {d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    empiricalMSPBE Ahat Chat bhat ρ = fun θ ↦
      (1 / 2 : ℝ) * weightedNormSq Chat⁻¹ (Ahat.toEuclideanLin θ - bhat) + ρ * ‖θ‖ ^ 2 := by rfl

@[simp, grind =]
theorem empiricalMSPBE_apply {d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalMSPBE Ahat Chat bhat ρ θ =
      (1 / 2 : ℝ) * weightedNormSq Chat⁻¹ (Ahat.toEuclideanLin θ - bhat) + ρ * ‖θ‖ ^ 2 := by rfl

/-- Per-agent, per-sample primal-dual saddle function
`J_{i,p}(θ, w_i) = ⟪w_i, A_p θ⟫ - ⟪b_{p,i}, w_i⟫ - (1/2) ⟪w_i, C_p w_i⟫ + (ρ/2) ‖θ‖^2`. -/
noncomputable def localSampleObj {d : ℕ}
    (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (bpi : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (θ w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪w, Ap.toEuclideanLin θ⟫_ℝ - ⟪bpi, w⟫_ℝ - (1 / 2 : ℝ) * ⟪w, Cp.toEuclideanLin w⟫_ℝ +
    (ρ / 2) * ‖θ‖ ^ 2

theorem localSampleObj_def {d : ℕ}
    (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (bpi : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    localSampleObj Ap Cp bpi ρ = fun θ w ↦
      ⟪w, Ap.toEuclideanLin θ⟫_ℝ - ⟪bpi, w⟫_ℝ - (1 / 2 : ℝ) * ⟪w, Cp.toEuclideanLin w⟫_ℝ +
        (ρ / 2) * ‖θ‖ ^ 2 := by rfl

@[simp, grind =]
theorem localSampleObj_apply {d : ℕ}
    (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (bpi : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (θ w : EuclideanSpace ℝ (Fin d)) :
    localSampleObj Ap Cp bpi ρ θ w =
      ⟪w, Ap.toEuclideanLin θ⟫_ℝ - ⟪bpi, w⟫_ℝ - (1 / 2 : ℝ) * ⟪w, Cp.toEuclideanLin w⟫_ℝ +
        (ρ / 2) * ‖θ‖ ^ 2 := by rfl

/-- Global multi-agent finite-sum convex-concave saddle objective
`J(θ, w) = (N * M)⁻¹ * ∑ i, ∑ p, J_{i,p}(θ, w_i)`. -/
noncomputable def primalDualObj {N M d : ℕ}
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ p : Fin M, localSampleObj (Ap p) (Cp p) (bpi p i) ρ θ (w i)

theorem primalDualObj_def {N M d : ℕ}
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    primalDualObj Ap Cp bpi ρ = fun θ w ↦
      ((N : ℝ) * (M : ℝ))⁻¹ *
        ∑ i : Fin N, ∑ p : Fin M, localSampleObj (Ap p) (Cp p) (bpi p i) ρ θ (w i) := by rfl

@[simp, grind =]
theorem primalDualObj_apply {N M d : ℕ}
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    primalDualObj Ap Cp bpi ρ θ w =
      ((N : ℝ) * (M : ℝ))⁻¹ *
        ∑ i : Fin N, ∑ p : Fin M, localSampleObj (Ap p) (Cp p) (bpi p i) ρ θ (w i) := by rfl

/-- Gradient `∇_θ J_{i,p}(θ, w) = ρ θ + A_p^T w` of `localSampleObj` with respect to `θ`. -/
noncomputable def localPrimalGrad {d : ℕ}
    (Ap : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) (θ w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ρ • θ + (Apᵀ).toEuclideanLin w

theorem localPrimalGrad_def {d : ℕ} (Ap : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    localPrimalGrad Ap ρ = fun θ w ↦ ρ • θ + (Apᵀ).toEuclideanLin w := by rfl

@[simp, grind =]
theorem localPrimalGrad_apply {d : ℕ}
    (Ap : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) (θ w : EuclideanSpace ℝ (Fin d)) :
    localPrimalGrad Ap ρ θ w = ρ • θ + (Apᵀ).toEuclideanLin w := by rfl

/-- Gradient `∇_{w_i} J_{i,p}(θ, w) = A_p θ - C_p w - b_{p,i}` of `localSampleObj` with respect
to `w` (for symmetric `C_p`). -/
noncomputable def localDualGrad {d : ℕ}
    (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (bpi : EuclideanSpace ℝ (Fin d))
    (θ w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Ap.toEuclideanLin θ - Cp.toEuclideanLin w - bpi

theorem localDualGrad_def {d : ℕ}
    (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (bpi : EuclideanSpace ℝ (Fin d)) :
    localDualGrad Ap Cp bpi = fun θ w ↦ Ap.toEuclideanLin θ - Cp.toEuclideanLin w - bpi := by rfl

@[simp, grind =]
theorem localDualGrad_apply {d : ℕ}
    (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (bpi : EuclideanSpace ℝ (Fin d))
    (θ w : EuclideanSpace ℝ (Fin d)) :
    localDualGrad Ap Cp bpi θ w = Ap.toEuclideanLin θ - Cp.toEuclideanLin w - bpi := by rfl

/-- Centralized batch primal gradient `h_θ = ρ θ + N⁻¹ ∑ i, Â^T w_i`. -/
noncomputable def centralPrimalGrad {N d : ℕ}
    (Ahat : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ρ • θ + (N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (w i)

theorem centralPrimalGrad_def {N d : ℕ} (Ahat : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    centralPrimalGrad Ahat ρ = fun θ w ↦
      ρ • θ + (N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (w i) := by rfl

@[simp, grind =]
theorem centralPrimalGrad_apply {N d : ℕ}
    (Ahat : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    centralPrimalGrad Ahat ρ θ w =
      ρ • θ + (N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (w i) := by rfl

/-- Centralized batch dual gradient component `h_{w_i} = Â θ - Ĉ w_i - b̂_i`. -/
noncomputable def centralDualGrad {d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat_i : EuclideanSpace ℝ (Fin d))
    (θ w_i : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Ahat.toEuclideanLin θ - Chat.toEuclideanLin w_i - bhat_i

theorem centralDualGrad_def {d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat_i : EuclideanSpace ℝ (Fin d)) :
    centralDualGrad Ahat Chat bhat_i = fun θ w_i ↦
      Ahat.toEuclideanLin θ - Chat.toEuclideanLin w_i - bhat_i := by rfl

@[simp, grind =]
theorem centralDualGrad_apply {d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat_i : EuclideanSpace ℝ (Fin d))
    (θ w_i : EuclideanSpace ℝ (Fin d)) :
    centralDualGrad Ahat Chat bhat_i θ w_i =
      Ahat.toEuclideanLin θ - Chat.toEuclideanLin w_i - bhat_i := by rfl

/-! ### 3. Empirical Full-Rank Hypothesis, Step-Size Ratio & Primal-Dual Block Vectors -/

/-- Full-rank condition on the empirical correlation matrix `Â` and symmetric positive
definiteness of the empirical covariance matrix `Ĉ`. -/
def HasFullRankEmpiricalMatrices {d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsUnit Ahat ∧ Chat.PosDef

theorem hasFullRankEmpiricalMatrices_def {d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) :
    HasFullRankEmpiricalMatrices Ahat Chat ↔ IsUnit Ahat ∧ Chat.PosDef := by exact Iff.rfl

@[simp, grind =]
theorem hasFullRankEmpiricalMatrices_iff {d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) :
    HasFullRankEmpiricalMatrices Ahat Chat ↔ IsUnit Ahat ∧ Chat.PosDef := by exact Iff.rfl

/-- Primal-to-dual step-size ratio
`β = 8 * (ρ + λ_max(Â^T Ĉ⁻¹ Â)) / λ_min(Ĉ)`. -/
noncomputable def dualStepRatio {d : ℕ} [NeZero d]
    (Ahat : Matrix (Fin d) (Fin d) ℝ) {Chat : Matrix (Fin d) (Fin d) ℝ}
    (hC : Chat.PosDef) (ρ : ℝ) : ℝ :=
  let hM : (Matrix.quadOverLin Ahat Chat).PosSemidef :=
    Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
  8 * (ρ + hM.isHermitian.maxEigenvalue) / hC.isHermitian.minEigenvalue

theorem dualStepRatio_def {d : ℕ} [NeZero d]
    (Ahat : Matrix (Fin d) (Fin d) ℝ) {Chat : Matrix (Fin d) (Fin d) ℝ}
    (hC : Chat.PosDef) (ρ : ℝ) :
    dualStepRatio Ahat hC ρ =
      8 * (ρ + (Matrix.posSemidef_quadOverLin Ahat hC.posSemidef).isHermitian.maxEigenvalue) /
        hC.isHermitian.minEigenvalue := by rfl

/-- Stacked primal-dual Euclidean vector `(θ, w_1, ..., w_N)` in
`EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d))`. -/
def blockVec {N d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) :=
  WithLp.toLp 2 (Sum.elim θ.ofLp (fun ik : Fin N × Fin d ↦ (w ik.1).ofLp ik.2))

theorem blockVec_def {N d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    blockVec θ w =
      WithLp.toLp 2 (Sum.elim θ.ofLp (fun ik : Fin N × Fin d ↦ (w ik.1).ofLp ik.2)) := by rfl

@[simp, grind =]
theorem blockVec_ofLp_inl {N d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (blockVec θ w).ofLp (Sum.inl k) = θ.ofLp k := by rfl

@[simp, grind =]
theorem blockVec_ofLp_inr {N d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (ik : Fin N × Fin d) :
    (blockVec θ w).ofLp (Sum.inr ik) = (w ik.1).ofLp ik.2 := by rfl

@[simp, grind =]
theorem blockVec_zero {N d : ℕ} :
    blockVec (0 : EuclideanSpace ℝ (Fin d)) (0 : Fin N → EuclideanSpace ℝ (Fin d)) = 0 := by
  ext x; rcases x with k | ⟨i, k⟩ <;> rfl

@[simp, grind =]
theorem blockVec_add {N d : ℕ}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (w₁ w₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    blockVec (θ₁ + θ₂) (w₁ + w₂) = blockVec θ₁ w₁ + blockVec θ₂ w₂ := by
  ext x; rcases x with k | ⟨i, k⟩ <;> rfl

@[simp, grind =]
theorem blockVec_sub {N d : ℕ}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (w₁ w₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    blockVec (θ₁ - θ₂) (w₁ - w₂) = blockVec θ₁ w₁ - blockVec θ₂ w₂ := by
  ext x; rcases x with k | ⟨i, k⟩ <;> rfl

@[simp, grind =]
theorem blockVec_neg {N d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    blockVec (-θ) (-w) = -blockVec θ w := by
  ext x; rcases x with k | ⟨i, k⟩ <;> rfl

@[simp, grind =]
theorem blockVec_smul {N d : ℕ} (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    blockVec (c • θ) (c • w) = c • blockVec θ w := by
  ext x; rcases x with k | ⟨i, k⟩ <;> rfl

/-- Squared Euclidean norm identity `‖blockVec θ w‖^2 = ‖θ‖^2 + ∑ i, ‖w i‖^2`. -/
theorem norm_blockVec_sq {N d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖blockVec θ w‖ ^ 2 = ‖θ‖ ^ 2 + ∑ i : Fin N, ‖w i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    blockVec_ofLp_inl, blockVec_ofLp_inr]

end Papers.arxiv_1806_00877
