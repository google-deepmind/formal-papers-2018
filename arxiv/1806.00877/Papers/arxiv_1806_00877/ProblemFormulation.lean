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

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_1806_00877.Algorithm
public import Papers.arxiv_1806_00877.Defs

/-!
# Problem Formulation, MSPBE Duality, and Consensus Weights (`arXiv:1806.00877v4`)

Formalizes the multi-agent MDP Bellman equation, the shifted-index Bellman discrepancy, the
quadratic equivalence and unique global minimization of the population and empirical mean squared
projected Bellman error (`MSPBE`), Fenchel conjugate duality, multi-agent local-to-global
reduction, primal-dual saddle-point characterization, regularization factor discrepancy, and
doubly stochastic consensus weight witnesses, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1806_00877.globalPolicyReward_eq_mdpPolicyCost`,
  `mdpPolicyValue_globalReward_bellman`, `eq_mdpPolicyValue_globalReward_of_fixedPt`,
  `shiftedPolicyValue`, `shiftedPolicyValue_eq_gamma_smul`, `shiftedPolicyValue_bellman`,
  `exists_shiftedPolicyValue_ne_mdpPolicyValue`: multi-agent MDP policy evaluation and Bellman
  index-shift discrepancy.
- `Papers.arxiv_1806_00877.popMatrixA_eq_featureMatrix_mul`, `popMatrixC_eq_featureMatrix_mul`,
  `popVecB_eq_featureMatrix_mulVec`, `populationMSPBE_eq_quadratic`,
  `popMatrixC_posDef_of_injective`, `existsUnique_min_quadraticMSPBE`,
  `existsUnique_min_populationMSPBE`: population MSPBE matrix identities and unique quadratic
  minimizers.
- `Papers.arxiv_1806_00877.sampleAvgMat_sampleMatrixA_eq`, `sampleAvgMat_sampleMatrixC_eq`,
  `sampleAvgGlobalVec_sampleLocalVecB_eq`, `fenchel_duality_local_mspbe`,
  `primalDualObj_sup_eq_avg_empiricalMSPBE`, `avg_empiricalMSPBE_sub_global_const`,
  `isSaddlePoint_primalDualObj_iff_centralGrad_zero`, `existsUnique_saddlePoint_primalDualObj`,
  `regularization_scaling_discrepancy`: empirical finite-sum identities, Fenchel duality, and
  unique primal-dual saddle point.
- `Papers.arxiv_1806_00877.completeConsensus_mem_doublyStochastic`,
  `consensusRate_completeConsensus`, `exists_nontrivial_doublyStochastic_consensusRate`:
  doubly stochastic consensus matrix witnesses.

## Source correspondence

- `problem.tex` (Section 2): Eq. (1) (`globalPolicyReward_eq_mdpPolicyCost`),
  Eq. (2) (`shiftedPolicyValue`), Eq. (3)
  (`mdpPolicyValue_globalReward_bellman`), Eq. (4) & Eq. (5)
  (`populationMSPBE_eq_quadratic`, `existsUnique_min_populationMSPBE`),
  Eq. (6) (`sampleAvgMat_sampleMatrixA_eq`,
  `sampleAvgMat_sampleMatrixC_eq`, `sampleAvgGlobalVec_sampleLocalVecB_eq`), Eq. (7) &
  Eq. (8) (`avg_empiricalMSPBE_sub_global_const`), Eq. (9)
  (`fenchel_duality_local_mspbe`), Eq. (10)
  (`primalDualObj_sup_eq_avg_empiricalMSPBE`, `existsUnique_saddlePoint_primalDualObj`).
- `algorithm_betterProof.tex` (Section 3): doubly stochastic consensus mixing matrix
  (`completeConsensus_mem_doublyStochastic`,
  `exists_nontrivial_doublyStochastic_consensusRate`).
- `append_betterProof_typo.tex`: Eq. (A.1)
  (`isSaddlePoint_primalDualObj_iff_centralGrad_zero`).

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) for documented statement
discrepancies in `arXiv:1806.00877v4` (`shiftedPolicyValue_bellman` and
`regularization_scaling_discrepancy`).
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Multi-Agent MDP Reward & Bellman Equation -/

/-- The averaged policy reward `R_c^π` coincides with the one-step policy cost of the averaged
reward function `globalReward R`. -/
theorem globalPolicyReward_eq_mdpPolicyCost {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [∀ i, Fintype (A i)] (R : Fin N → S → JointAction A → ℝ)
    (π : Matrix S (JointAction A) ℝ) :
    globalPolicyReward R π = mdpPolicyCost (globalReward R) π := by
  ext s
  simp only [globalPolicyReward_apply, localPolicyReward_apply, mdpPolicyCost_apply,
    globalReward_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- For an MDP transition kernel `P`, row-stochastic joint policy `π`, and `0 ≤ γ < 1`, the
infinite-horizon discounted value function `V = mdpPolicyValue P (globalReward R) γ π` satisfies
the Bellman fixed-point equation `V = R_c^π + γ • (P^π *ᵥ V)`. -/
theorem mdpPolicyValue_globalReward_bellman {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [∀ i, Fintype (A i)] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : Fin N → S → JointAction A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π) :
    let V := mdpPolicyValue P (globalReward R) γ π
    V = globalPolicyReward R π + γ • (mdpPolicyTransitionMatrix P π *ᵥ V) := by
  intro V
  have hfix := congrFun (mdpPolicyBellmanOp_mdpPolicyValue hP (globalReward R) hγ₀ hγ₁ hπ)
  ext s
  have hs : V s = mdpPolicyBellmanOp P (globalReward R) γ π V s := (hfix s).symm
  rw [hs, mdpPolicyBellmanOp_apply, ← globalPolicyReward_eq_mdpPolicyCost]
  rfl

/-- Uniqueness of the multi-agent Bellman fixed point: any `V : S → ℝ` satisfying
`V = R_c^π + γ • (P^π *ᵥ V)` equals `mdpPolicyValue P (globalReward R) γ π`. -/
theorem eq_mdpPolicyValue_globalReward_of_fixedPt {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [∀ i, Fintype (A i)] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : Fin N → S → JointAction A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π)
    {V : S → ℝ} (hV : V = globalPolicyReward R π + γ • (mdpPolicyTransitionMatrix P π *ᵥ V)) :
    V = mdpPolicyValue P (globalReward R) γ π := by
  refine eq_mdpPolicyValue_of_fixedPt hP (globalReward R) hγ₀ hγ₁ hπ ?_
  ext s
  rw [mdpPolicyBellmanOp_apply, ← globalPolicyReward_eq_mdpPolicyCost]
  exact (congrFun hV s).symm

/-- Existence and uniqueness of the multi-agent Bellman fixed point for `0 ≤ γ < 1`. -/
theorem existsUnique_mdpPolicyValue_globalReward_bellman {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [∀ i, Fintype (A i)] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : Fin N → S → JointAction A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π) :
    ∃! V : S → ℝ, V = globalPolicyReward R π + γ • (mdpPolicyTransitionMatrix P π *ᵥ V) :=
  ⟨mdpPolicyValue P (globalReward R) γ π,
    mdpPolicyValue_globalReward_bellman hP R hγ₀ hγ₁ hπ,
    fun _ hV ↦ eq_mdpPolicyValue_globalReward_of_fixedPt hP R hγ₀ hγ₁ hπ hV⟩

/-- Shifted discounted value series `∑_{p=0}^∞ γ^{p+1} ((P^π)^p R_c^π)(s)` starting at power
`γ^1` (matching a `p ≥ 1` index convention starting from `s_1 = s`). -/
noncomputable def shiftedPolicyValue {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)]
    (P : S → JointAction A → S → ℝ) (R : Fin N → S → JointAction A → ℝ)
    (γ : ℝ) (π : Matrix S (JointAction A) ℝ) (s : S) : ℝ :=
  ∑' p : ℕ, γ ^ (p + 1) * (((mdpPolicyTransitionMatrix P π) ^ p) *ᵥ globalPolicyReward R π) s

theorem shiftedPolicyValue_def {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)]
    (P : S → JointAction A → S → ℝ) (R : Fin N → S → JointAction A → ℝ)
    (γ : ℝ) (π : Matrix S (JointAction A) ℝ) :
    shiftedPolicyValue P R γ π = fun s ↦
      ∑' p : ℕ, γ ^ (p + 1) *
        (((mdpPolicyTransitionMatrix P π) ^ p) *ᵥ globalPolicyReward R π) s :=
  by rfl

@[simp, grind =]
theorem shiftedPolicyValue_apply {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)]
    (P : S → JointAction A → S → ℝ) (R : Fin N → S → JointAction A → ℝ)
    (γ : ℝ) (π : Matrix S (JointAction A) ℝ) (s : S) :
    shiftedPolicyValue P R γ π s =
      ∑' p : ℕ, γ ^ (p + 1) *
        (((mdpPolicyTransitionMatrix P π) ^ p) *ᵥ globalPolicyReward R π) s :=
  by rfl

/-- The shifted value series equals `γ • mdpPolicyValue P (globalReward R) γ π`. -/
theorem shiftedPolicyValue_eq_gamma_smul {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)]
    (P : S → JointAction A → S → ℝ) (R : Fin N → S → JointAction A → ℝ)
    (γ : ℝ) (π : Matrix S (JointAction A) ℝ) :
    shiftedPolicyValue P R γ π = γ • mdpPolicyValue P (globalReward R) γ π := by
  ext s
  rw [shiftedPolicyValue_apply, Pi.smul_apply, smul_eq_mul,
    mdpPolicyValue_eq_tsum_pow_mulVec, globalPolicyReward_eq_mdpPolicyCost, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [pow_succ', mul_assoc]

/-- Because of the leading `γ^1` factor, `shiftedPolicyValue` satisfies
`V = γ • (R_c^π + P^π *ᵥ V)` rather than `V = R_c^π + γ • (P^π *ᵥ V)`. -/
theorem shiftedPolicyValue_bellman {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : Fin N → S → JointAction A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π) :
    let V := shiftedPolicyValue P R γ π
    V = γ • (globalPolicyReward R π + mdpPolicyTransitionMatrix P π *ᵥ V) := by
  intro V
  have hbell := mdpPolicyValue_globalReward_bellman hP R hγ₀ hγ₁ hπ
  have hV : V = γ • mdpPolicyValue P (globalReward R) γ π :=
    shiftedPolicyValue_eq_gamma_smul P R γ π
  calc
    V = γ • (globalPolicyReward R π +
          γ • (mdpPolicyTransitionMatrix P π *ᵥ mdpPolicyValue P (globalReward R) γ π)) := by
        simpa only [hV] using congrArg (γ • ·) hbell
    _ = γ • (globalPolicyReward R π + mdpPolicyTransitionMatrix P π *ᵥ V) := by
        rw [hV, mulVec_smul]

/-- Whenever `0 < γ < 1` and `globalPolicyReward R π ≠ 0`, `shiftedPolicyValue` differs from
`mdpPolicyValue` (hence does not satisfy the unshifted Bellman equation). -/
theorem shiftedPolicyValue_ne_mdpPolicyValue {N : ℕ} {S : Type*} {A : Fin N → Type*}
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : Fin N → S → JointAction A → ℝ)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π)
    (hR : globalPolicyReward R π ≠ 0) :
    shiftedPolicyValue P R γ π ≠ mdpPolicyValue P (globalReward R) γ π := by
  rw [shiftedPolicyValue_eq_gamma_smul]
  intro hEq
  have hbell := mdpPolicyValue_globalReward_bellman hP R hγ₀.le hγ₁ hπ
  have hV0 : mdpPolicyValue P (globalReward R) γ π = 0 := by
    ext s
    have hs := congrFun hEq s
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    have hmul : (1 - γ) * mdpPolicyValue P (globalReward R) γ π s = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hγ₁.ne')
  apply hR
  ext s
  have hs := congrFun hbell s
  rw [hV0, mulVec_zero, smul_zero, add_zero] at hs
  exact hs.symm

/-- Concrete single-state single-agent MDP witness (`γ = 1 / 2`, unit reward) showing
`shiftedPolicyValue ≠ mdpPolicyValue` and that `shiftedPolicyValue` fails the unshifted Bellman
equation. -/
theorem exists_shiftedPolicyValue_ne_mdpPolicyValue :
    ∃ (P : Fin 1 → JointAction (fun _ : Fin 1 ↦ Fin 1) → Fin 1 → ℝ)
      (R : Fin 1 → Fin 1 → JointAction (fun _ : Fin 1 ↦ Fin 1) → ℝ)
      (γ : ℝ) (π : Matrix (Fin 1) (JointAction (fun _ : Fin 1 ↦ Fin 1)) ℝ),
      IsMDPTransitionKernel P ∧ IsStochasticMatrix π ∧ 0 < γ ∧ γ < 1 ∧
      globalPolicyReward R π ≠ 0 ∧
      shiftedPolicyValue P R γ π ≠ mdpPolicyValue P (globalReward R) γ π ∧
      shiftedPolicyValue P R γ π ≠
        globalPolicyReward R π +
          γ • (mdpPolicyTransitionMatrix P π *ᵥ shiftedPolicyValue P R γ π) := by
  let P : Fin 1 → JointAction (fun _ : Fin 1 ↦ Fin 1) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let R : Fin 1 → Fin 1 → JointAction (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun _ _ _ ↦ 1
  let π : Matrix (Fin 1) (JointAction (fun _ : Fin 1 ↦ Fin 1)) ℝ := Matrix.of fun _ _ ↦ 1
  have hP : IsMDPTransitionKernel P := by
    rw [isMDPTransitionKernel_iff]
    exact fun _ ↦ ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [P]⟩
  have hπ : IsStochasticMatrix π := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [π]⟩
  have hR : globalPolicyReward R π ≠ 0 := by
    intro h0
    have hs := congrFun h0 0
    simp [globalPolicyReward_apply, localPolicyReward_apply, R, π] at hs
  have hne : shiftedPolicyValue P R (1 / 2) π ≠ mdpPolicyValue P (globalReward R) (1 / 2) π :=
    shiftedPolicyValue_ne_mdpPolicyValue hP R (by norm_num) (by norm_num) hπ hR
  refine ⟨P, R, 1 / 2, π, hP, hπ, by norm_num, by norm_num, hR, hne, fun hbell ↦ hne ?_⟩
  exact eq_mdpPolicyValue_globalReward_of_fixedPt hP R (by norm_num) (by norm_num) hπ hbell

/-! ### 2. Population MSPBE Identities & Unique Quadratic Minimizer -/

private lemma inner_toEuclideanLin_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact Matrix.inner_toEuclideanCLM M x y

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  change (A * B) *ᵥ x.ofLp = A *ᵥ (B *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp = x.ofLp
  rw [Matrix.one_mulVec]

private lemma inner_transpose_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (Mᵀ).toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ := by
  rw [inner_toEuclideanLin_eq, real_inner_comm, inner_toEuclideanLin_eq, dotProduct_mulVec,
    ← mulVec_transpose]
  exact dotProduct_comm _ _

private lemma weightedNormSq_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    weightedNormSq M v = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [weightedNormSq_apply, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact Matrix.inner_toEuclideanCLM M v v

private lemma weightedNormSq_nonneg_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightedNormSq M v := by
  rw [weightedNormSq_eq_dotProduct]
  simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg v.ofLp

private lemma weightedNormSq_pos_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < weightedNormSq M v := by
  rw [weightedNormSq_eq_dotProduct]
  have hne : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  simpa [star_trivial] using hM.dotProduct_mulVec_pos hne

private lemma weightedNormSq_add_of_isSymm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq M (u + v) =
      weightedNormSq M u + 2 * ⟪v, M.toEuclideanLin u⟫_ℝ + weightedNormSq M v := by
  have hsym : ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
    conv_lhs => rw [← hM.eq]
    rw [inner_transpose_toEuclideanLin, real_inner_comm]
  simp only [weightedNormSq_apply, map_add, inner_add_left, inner_add_right, hsym]
  ring

/-- Matrix factorization `A = Φᵀ D (Φ - γ P^π Φ)` of the population temporal-difference matrix. -/
theorem popMatrixA_eq_featureMatrix_mul {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (Pπ : Matrix S S ℝ) (γ : ℝ) :
    popMatrixA ϕ μ Pπ γ =
      (featureMatrix ϕ)ᵀ * stationaryDiag μ * (featureMatrix ϕ - γ • (Pπ * featureMatrix ϕ)) := by
  ext k l
  rw [popMatrixA_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    stationaryDiag_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, featureMatrix_apply]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Matrix factorization `C = Φᵀ D Φ` of the population feature covariance matrix. -/
theorem popMatrixC_eq_featureMatrix_mul {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) :
    popMatrixC ϕ μ = (featureMatrix ϕ)ᵀ * stationaryDiag μ * featureMatrix ϕ := by
  ext k l
  rw [popMatrixC_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, stationaryDiag_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, featureMatrix_apply]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- The population feature covariance matrix `popMatrixC ϕ μ` is symmetric for any weight
function `μ : S → ℝ`. -/
theorem isSymm_popMatrixC {S : Type*} [Fintype S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) :
    (popMatrixC ϕ μ).IsSymm := by
  ext k l
  rw [Matrix.transpose_apply, popMatrixC_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Vector factorization `b = Φᵀ D R_c^π` of the population reward-feature vector. -/
theorem popVecB_eq_featureMatrix_mulVec {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ Rc : S → ℝ) :
    (popVecB ϕ μ Rc).ofLp = (featureMatrix ϕ)ᵀ *ᵥ (stationaryDiag μ *ᵥ Rc) := by
  ext k
  rw [popVecB_def, WithLp.ofLp_sum, stationaryDiag_def]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, featureMatrix_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Stacked linear value vector `V_θ = Φ θ`. -/
theorem linearValueVec_eq_featureMatrix_mulVec {S : Type*} {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    linearValueVec ϕ θ = featureMatrix ϕ *ᵥ θ.ofLp := by
  ext s
  simp only [linearValueVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, featureMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Projection congruence `Π_Φᵀ D Π_Φ = D Φ C⁻¹ Φᵀ D` when `C = Φᵀ D Φ` is invertible. -/
private lemma featureProjMatrix_transpose_mul_stationaryDiag_mul {S : Type*} [Fintype S]
    [DecidableEq S] {d : ℕ} (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ)
    (hC : IsUnit (popMatrixC ϕ μ)) :
    (featureProjMatrix ϕ μ)ᵀ * stationaryDiag μ * featureProjMatrix ϕ μ =
      stationaryDiag μ * featureMatrix ϕ * (popMatrixC ϕ μ)⁻¹ * (featureMatrix ϕ)ᵀ *
        stationaryDiag μ := by
  let Φ := featureMatrix ϕ
  let D := stationaryDiag μ
  let C := popMatrixC ϕ μ
  have hCeq : Φᵀ * D * Φ = C := (popMatrixC_eq_featureMatrix_mul ϕ μ).symm
  have hDsymm : Dᵀ = D := by simp [D, stationaryDiag_def]
  have hCsymm : Cᵀ = C := isSymm_popMatrixC ϕ μ
  have hCinvSymm : C⁻¹ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCsymm]
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hproj : featureProjMatrix ϕ μ = Φ * C⁻¹ * Φᵀ * D := by
    rw [featureProjMatrix_def, hCeq]
  have hprojT : (featureProjMatrix ϕ μ)ᵀ = D * Φ * C⁻¹ * Φᵀ := by
    rw [hproj, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hDsymm,
      Matrix.transpose_transpose, hCinvSymm]
    simp only [Matrix.mul_assoc]
  rw [hprojT, hproj]
  calc
    (D * Φ * C⁻¹ * Φᵀ) * D * (Φ * C⁻¹ * Φᵀ * D)
        = D * Φ * C⁻¹ * ((Φᵀ * D * Φ) * C⁻¹) * Φᵀ * D := by simp only [Matrix.mul_assoc]
    _ = D * Φ * C⁻¹ * (C * C⁻¹) * Φᵀ * D := by rw [hCeq]
    _ = D * Φ * C⁻¹ * Φᵀ * D := by
        rw [Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one]

/-- Algebraic equivalence between `populationMSPBE` (weighted `D`-norm of the projected Bellman
residual) and the inverse-covariance quadratic form `(1/2) ‖A θ - b‖_{C⁻¹}^2 + ρ ‖θ‖^2`. -/
theorem populationMSPBE_eq_quadratic {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (Pπ : Matrix S S ℝ) (Rc : S → ℝ)
    (γ ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (hC : IsUnit (popMatrixC ϕ μ)) :
    populationMSPBE ϕ μ Pπ Rc γ ρ θ =
      (1 / 2 : ℝ) * weightedNormSq (popMatrixC ϕ μ)⁻¹
        ((popMatrixA ϕ μ Pπ γ).toEuclideanLin θ - popVecB ϕ μ Rc) + ρ * ‖θ‖ ^ 2 := by
  let Φ := featureMatrix ϕ
  let D := stationaryDiag μ
  let C := popMatrixC ϕ μ
  let res : S → ℝ := linearValueVec ϕ θ - γ • (Pπ *ᵥ linearValueVec ϕ θ) - Rc
  have hAres : Φᵀ *ᵥ (D *ᵥ res) =
      ((popMatrixA ϕ μ Pπ γ).toEuclideanLin θ - popVecB ϕ μ Rc).ofLp := by
    have hV : linearValueVec ϕ θ = Φ *ᵥ θ.ofLp := linearValueVec_eq_featureMatrix_mulVec ϕ θ
    have hres : res = (Φ - γ • (Pπ * Φ)) *ᵥ θ.ofLp - Rc := by
      simp only [res, hV, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    rw [hres, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← popMatrixA_eq_featureMatrix_mul, ← popVecB_eq_featureMatrix_mulVec]
    rfl
  have hnorm :
      weightedNormSq D (WithLp.toLp 2 (featureProjMatrix ϕ μ *ᵥ res)) =
        weightedNormSq C⁻¹ ((popMatrixA ϕ μ Pπ γ).toEuclideanLin θ - popVecB ϕ μ Rc) := by
    rw [weightedNormSq_eq_dotProduct, weightedNormSq_eq_dotProduct]
    change (featureProjMatrix ϕ μ *ᵥ res) ⬝ᵥ (D *ᵥ (featureProjMatrix ϕ μ *ᵥ res)) = _
    conv_lhs =>
      arg 1
      rw [← Matrix.transpose_transpose (featureProjMatrix ϕ μ), Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      featureProjMatrix_transpose_mul_stationaryDiag_mul ϕ μ hC]
    have hDΦ : (D * Φ) = (Φᵀ * D)ᵀ := by simp [Matrix.transpose_mul, D, stationaryDiag_def]
    calc
      res ⬝ᵥ ((D * Φ * C⁻¹ * Φᵀ * D) *ᵥ res)
          = res ⬝ᵥ (((Φᵀ * D)ᵀ * (C⁻¹ * (Φᵀ * D))) *ᵥ res) := by
              simp only [Matrix.mul_assoc, hDΦ]
      _ = ((Φᵀ * D) *ᵥ res) ⬝ᵥ (C⁻¹ *ᵥ ((Φᵀ * D) *ᵥ res)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = ((popMatrixA ϕ μ Pπ γ).toEuclideanLin θ - popVecB ϕ μ Rc).ofLp ⬝ᵥ
            (C⁻¹ *ᵥ ((popMatrixA ϕ μ Pπ γ).toEuclideanLin θ - popVecB ϕ μ Rc).ofLp) := by
              rw [← Matrix.mulVec_mulVec, hAres]
  rw [populationMSPBE_def, hnorm]

/-- If `μ > 0` everywhere on `S` and `Φ.mulVec` is injective (full column rank), then
`popMatrixC ϕ μ = Φᵀ D Φ` is positive definite. -/
theorem popMatrixC_posDef_of_injective {S : Type*} [Fintype S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ)
    (hμ : ∀ s, 0 < μ s) (hΦ : Function.Injective (featureMatrix ϕ).mulVec) :
    (popMatrixC ϕ μ).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_popMatrixC ϕ μ), fun x hx ↦ ?_⟩
  rw [popMatrixC_eq_featureMatrix_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  have hΦx : featureMatrix ϕ *ᵥ x ≠ 0 := by
    intro h0
    exact hx (hΦ (h0.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hΦx
  simp only [star_trivial, dotProduct, stationaryDiag_def, Matrix.mulVec_diagonal]
  refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  · rw [mul_left_comm]
    exact mul_nonneg (hμ s).le (mul_self_nonneg _)
  · rw [mul_left_comm]
    exact mul_pos (hμ s₀) (mul_self_pos.mpr hs₀)

/-- Positive definiteness of the normal matrix `Aᵀ C⁻¹ A + (2 * ρ) I` when `A` is invertible,
`C` is positive definite, and `ρ ≥ 0`. -/
theorem posDef_normalMatrix_mspbe {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (hC : C.PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hACA : (Aᵀ * C⁻¹ * A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have hCsymm : Cᵀ = C := (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).eq
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
        hCsymm, Matrix.mul_assoc]
    · have hAx : A *ᵥ x ≠ 0 := by
        intro h0
        exact hx (Matrix.mulVec_injective_iff_isUnit.mpr hA
          (h0.trans (Matrix.mulVec_zero _).symm))
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simpa [star_trivial] using hC.inv.dotProduct_mulVec_pos hAx
  exact hACA.add_posSemidef (Matrix.PosSemidef.one.smul (by linarith))

/-- Exact quadratic excess identity for `empiricalMSPBE`: whenever `θ⋆` solves the normal
equation `(Aᵀ C⁻¹ A + (2 * ρ) I) θ⋆ = Aᵀ C⁻¹ b`, the objective excess
`f θ - f θ⋆` equals `(1 / 2) * weightedNormSq (Aᵀ C⁻¹ A + (2 * ρ) I) (θ - θ⋆)`. -/
theorem empiricalMSPBE_sub_eq_half_weightedNormSq {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (b : EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    {θstar : EuclideanSpace ℝ (Fin d)}
    (hopt : (Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin θstar =
      (Aᵀ * C⁻¹).toEuclideanLin b)
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalMSPBE A C b ρ θ - empiricalMSPBE A C b ρ θstar =
      (1 / 2 : ℝ) * weightedNormSq
        (Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)) (θ - θstar) := by
  let δ := θ - θstar
  have hθ : θ = θstar + δ := (add_sub_cancel θstar θ).symm
  have hCinvSymm : C⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hC.eq]
  have hquad :
      weightedNormSq C⁻¹ (A.toEuclideanLin θ - b) -
          weightedNormSq C⁻¹ (A.toEuclideanLin θstar - b) =
        2 * ⟪δ, (Aᵀ * C⁻¹).toEuclideanLin (A.toEuclideanLin θstar - b)⟫_ℝ +
          weightedNormSq (Aᵀ * C⁻¹ * A) δ := by
    have hlin : A.toEuclideanLin θ - b = (A.toEuclideanLin θstar - b) + A.toEuclideanLin δ := by
      rw [hθ, map_add]; abel
    rw [hlin, weightedNormSq_add_of_isSymm hCinvSymm]
    have hcross :
        ⟪A.toEuclideanLin δ, C⁻¹.toEuclideanLin (A.toEuclideanLin θstar - b)⟫_ℝ =
          ⟪δ, (Aᵀ * C⁻¹).toEuclideanLin (A.toEuclideanLin θstar - b)⟫_ℝ := by
      rw [toEuclideanLin_mul_apply, ← inner_transpose_toEuclideanLin]
    have hsq : weightedNormSq C⁻¹ (A.toEuclideanLin δ) = weightedNormSq (Aᵀ * C⁻¹ * A) δ := by
      rw [weightedNormSq_apply, weightedNormSq_apply, toEuclideanLin_mul_apply,
        toEuclideanLin_mul_apply, ← inner_transpose_toEuclideanLin]
    rw [hcross, hsq]; ring
  have hreg : ‖θ‖ ^ 2 - ‖θstar‖ ^ 2 = 2 * ⟪δ, θstar⟫_ℝ + ‖δ‖ ^ 2 := by
    rw [hθ, norm_add_sq_real, real_inner_comm δ θstar]; ring
  have hHδ :
      weightedNormSq (Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)) δ =
        weightedNormSq (Aᵀ * C⁻¹ * A) δ + (2 * ρ) * ‖δ‖ ^ 2 := by
    simp only [weightedNormSq_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hlin0 :
      ⟪δ, (Aᵀ * C⁻¹).toEuclideanLin (A.toEuclideanLin θstar - b)⟫_ℝ +
          ρ * (2 * ⟪δ, θstar⟫_ℝ) = 0 := by
    have hcalc :
        (Aᵀ * C⁻¹).toEuclideanLin (A.toEuclideanLin θstar - b) + (2 * ρ) • θstar =
          (Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin θstar -
            (Aᵀ * C⁻¹).toEuclideanLin b := by
      simp only [map_sub, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        toEuclideanLin_mul_apply, toEuclideanLin_one_apply]
      abel
    have hzero :
        (Aᵀ * C⁻¹).toEuclideanLin (A.toEuclideanLin θstar - b) + (2 * ρ) • θstar = 0 := by
      rw [hcalc, hopt, sub_self]
    have hinner := congrArg (⟪δ, ·⟫_ℝ) hzero
    rw [inner_add_right, inner_smul_right, inner_zero_right] at hinner
    linarith
  have h1 : (1 / 2 : ℝ) * weightedNormSq C⁻¹ (A.toEuclideanLin θ - b) -
      (1 / 2 : ℝ) * weightedNormSq C⁻¹ (A.toEuclideanLin θstar - b) =
      ⟪δ, (Aᵀ * C⁻¹).toEuclideanLin (A.toEuclideanLin θstar - b)⟫_ℝ +
        (1 / 2 : ℝ) * weightedNormSq (Aᵀ * C⁻¹ * A) δ := by
    calc
      _ = (1 / 2 : ℝ) * (weightedNormSq C⁻¹ (A.toEuclideanLin θ - b) -
            weightedNormSq C⁻¹ (A.toEuclideanLin θstar - b)) := by ring
      _ = _ := by rw [hquad]; ring
  have h2 : ρ * ‖θ‖ ^ 2 - ρ * ‖θstar‖ ^ 2 = ρ * (2 * ⟪δ, θstar⟫_ℝ) + ρ * ‖δ‖ ^ 2 := by
    calc
      _ = ρ * (‖θ‖ ^ 2 - ‖θstar‖ ^ 2) := by ring
      _ = _ := by rw [hreg]; ring
  simp only [empiricalMSPBE_apply]
  rw [hHδ]
  linarith [h1, h2, hlin0]

/-- First-order normal-equation characterization of global minimizers of `empiricalMSPBE`. -/
theorem isMinOn_empiricalMSPBE_iff_normalEq {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (hC : C.PosDef) (b : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θstar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (empiricalMSPBE A C b ρ) Set.univ θstar ↔
      (Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin θstar =
        (Aᵀ * C⁻¹).toEuclideanLin b := by
  let H := Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hH : H.PosDef := posDef_normalMatrix_mspbe hA hC hρ
  have hCsymm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  constructor
  · intro hmin
    let θ₀ : EuclideanSpace ℝ (Fin d) := H⁻¹.toEuclideanLin ((Aᵀ * C⁻¹).toEuclideanLin b)
    have hopt₀ : H.toEuclideanLin θ₀ = (Aᵀ * C⁻¹).toEuclideanLin b := by
      rw [← toEuclideanLin_mul_apply,
        Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),
        toEuclideanLin_one_apply]
    have hex := empiricalMSPBE_sub_eq_half_weightedNormSq hCsymm b ρ hopt₀ θstar
    have hle : empiricalMSPBE A C b ρ θstar ≤ empiricalMSPBE A C b ρ θ₀ :=
      isMinOn_univ_iff.mp hmin θ₀
    have hwn : weightedNormSq H (θstar - θ₀) ≤ 0 := by linarith
    have hEq : θstar = θ₀ := by
      by_contra hne
      exact (weightedNormSq_pos_of_posDef hH (sub_ne_zero.mpr hne)).not_ge hwn
    rwa [hEq]
  · intro hopt
    rw [isMinOn_univ_iff]
    intro θ
    have hex := empiricalMSPBE_sub_eq_half_weightedNormSq hCsymm b ρ hopt θ
    have hnn := weightedNormSq_nonneg_of_posDef hH (θ - θstar)
    linarith

/-- Unique global minimizer of the regularized quadratic MSPBE `(1/2) ‖A θ - b‖_{C⁻¹}^2 + ρ ‖θ‖^2`
when `IsUnit A`, `C.PosDef`, and `0 ≤ ρ`. -/
theorem existsUnique_min_quadraticMSPBE {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (hC : C.PosDef) (b : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃! θstar : EuclideanSpace ℝ (Fin d),
      IsMinOn (empiricalMSPBE A C b ρ) Set.univ θstar ∧
      (∀ θ, θ ≠ θstar → empiricalMSPBE A C b ρ θstar < empiricalMSPBE A C b ρ θ) ∧
      (Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin θstar =
        (Aᵀ * C⁻¹).toEuclideanLin b := by
  let H := Aᵀ * C⁻¹ * A + (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hH : H.PosDef := posDef_normalMatrix_mspbe hA hC hρ
  have hCsymm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  let θstar : EuclideanSpace ℝ (Fin d) := H⁻¹.toEuclideanLin ((Aᵀ * C⁻¹).toEuclideanLin b)
  have hopt : H.toEuclideanLin θstar = (Aᵀ * C⁻¹).toEuclideanLin b := by
    rw [← toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),
      toEuclideanLin_one_apply]
  have hmin : IsMinOn (empiricalMSPBE A C b ρ) Set.univ θstar :=
    (isMinOn_empiricalMSPBE_iff_normalEq hA hC b hρ θstar).mpr hopt
  have hstrict : ∀ θ, θ ≠ θstar → empiricalMSPBE A C b ρ θstar < empiricalMSPBE A C b ρ θ := by
    intro θ hne
    have hex := empiricalMSPBE_sub_eq_half_weightedNormSq hCsymm b ρ hopt θ
    have hpos := weightedNormSq_pos_of_posDef hH (sub_ne_zero.mpr hne)
    linarith
  refine ⟨θstar, ⟨hmin, hstrict, hopt⟩, fun θ hθ ↦ ?_⟩
  by_contra hne
  have h1 := isMinOn_univ_iff.mp hθ.1 θstar
  have h2 := hstrict θ hne
  linarith

/-- Unique global minimizer of `populationMSPBE ϕ μ Pπ Rc γ ρ` when `popMatrixA` is invertible,
`popMatrixC` is positive definite, and `0 ≤ ρ`. -/
theorem existsUnique_min_populationMSPBE {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (Pπ : Matrix S S ℝ) (Rc : S → ℝ)
    (γ : ℝ) {ρ : ℝ} (hA : IsUnit (popMatrixA ϕ μ Pπ γ)) (hC : (popMatrixC ϕ μ).PosDef)
    (hρ : 0 ≤ ρ) :
    ∃! θstar : EuclideanSpace ℝ (Fin d),
      IsMinOn (populationMSPBE ϕ μ Pπ Rc γ ρ) Set.univ θstar ∧
      (∀ θ, θ ≠ θstar →
        populationMSPBE ϕ μ Pπ Rc γ ρ θstar < populationMSPBE ϕ μ Pπ Rc γ ρ θ) ∧
      ((popMatrixA ϕ μ Pπ γ)ᵀ * (popMatrixC ϕ μ)⁻¹ * (popMatrixA ϕ μ Pπ γ) +
          (2 * ρ) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin θstar =
        ((popMatrixA ϕ μ Pπ γ)ᵀ * (popMatrixC ϕ μ)⁻¹).toEuclideanLin (popVecB ϕ μ Rc) := by
  have hEq : populationMSPBE ϕ μ Pπ Rc γ ρ =
      empiricalMSPBE (popMatrixA ϕ μ Pπ γ) (popMatrixC ϕ μ) (popVecB ϕ μ Rc) ρ := by
    ext θ
    rw [populationMSPBE_eq_quadratic ϕ μ Pπ Rc γ ρ θ hC.isUnit, empiricalMSPBE_apply]
  simpa only [hEq] using existsUnique_min_quadraticMSPBE hA hC (popVecB ϕ μ Rc) hρ

/-! ### 3. Empirical Finite-Sum Identities, Fenchel Duality & Saddle Point -/

/-- Matrix factorization `Â = M⁻¹ Φ₀ᵀ (Φ₀ - γ Φ₁)` of the sample-averaged temporal-difference
matrix. -/
theorem sampleAvgMat_sampleMatrixA_eq {S : Type*} {M d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (sSeq : Fin (M + 1) → S) :
    sampleAvgMat (sampleMatrixA ϕ γ sSeq) =
      (M : ℝ)⁻¹ •
        ((featureMatrix (fun p : Fin M ↦ ϕ (sSeq p.castSucc)))ᵀ *
          (featureMatrix (fun p : Fin M ↦ ϕ (sSeq p.castSucc)) -
            γ • featureMatrix (fun p : Fin M ↦ ϕ (sSeq p.succ)))) := by
  ext k l
  rw [sampleAvgMat_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [sampleMatrixA_def, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    featureMatrix_apply]

/-- Gram matrix factorization `Ĉ = M⁻¹ Φ₀ᵀ Φ₀` of the sample-averaged feature covariance matrix.
-/
theorem sampleAvgMat_sampleMatrixC_eq {S : Type*} {M d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (sSeq : Fin (M + 1) → S) :
    sampleAvgMat (sampleMatrixC ϕ sSeq) =
      (M : ℝ)⁻¹ •
        ((featureMatrix (fun p : Fin M ↦ ϕ (sSeq p.castSucc)))ᵀ *
          featureMatrix (fun p : Fin M ↦ ϕ (sSeq p.castSucc))) := by
  ext k l
  rw [sampleAvgMat_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [sampleMatrixC_def, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    featureMatrix_apply]

/-- The empirical covariance matrix `Ĉ = M⁻¹ ∑ p, ϕ(s_p) ϕ(s_p)ᵀ` is positive semidefinite. -/
theorem posSemidef_sampleAvgMat_sampleMatrixC {S : Type*} {M d : ℕ}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (sSeq : Fin (M + 1) → S) :
    (sampleAvgMat (sampleMatrixC ϕ sSeq)).PosSemidef := by
  rw [sampleAvgMat_sampleMatrixC_eq]
  exact (Matrix.posSemidef_conjTranspose_mul_self
    (featureMatrix (fun p : Fin M ↦ ϕ (sSeq p.castSucc)))).smul
    (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- Double-average equivalence: the network-and-sample average `b̂ = N⁻¹ ∑ i, M⁻¹ ∑ p, b_{p,i}`
equals the sample average `M⁻¹ ∑ p, b_p` of the global sample reward-feature vectors. -/
theorem sampleAvgGlobalVec_sampleLocalVecB_eq {N M d : ℕ} {S : Type*} {A : Fin N → Type*}
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (R : Fin N → S → JointAction A → ℝ)
    (sSeq : Fin (M + 1) → S) (aSeq : Fin M → JointAction A) :
    sampleAvgGlobalVec (sampleLocalVecB ϕ R sSeq aSeq) =
      (M : ℝ)⁻¹ • ∑ p : Fin M, sampleGlobalVecB ϕ R sSeq aSeq p := by
  rw [sampleAvgGlobalVec_def]
  simp_rw [sampleAvgLocalVec_apply, sampleLocalVecB_def, sampleGlobalVecB_def, globalReward_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp_rw [← Finset.mul_sum]
  ring

/-- Completion-of-squares identity for the Fenchel conjugate representation of `empiricalMSPBE`.
-/
theorem fenchel_duality_local_mspbe_identity {d : ℕ}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hC : Chat.PosDef)
    (bhat_i : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (θ w : EuclideanSpace ℝ (Fin d)) :
    ⟪w, Ahat.toEuclideanLin θ - bhat_i⟫_ℝ - (1 / 2 : ℝ) * ⟪w, Chat.toEuclideanLin w⟫_ℝ +
        ρ * ‖θ‖ ^ 2 =
      empiricalMSPBE Ahat Chat bhat_i ρ θ -
        (1 / 2 : ℝ) * weightedNormSq Chat
          (w - Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θ - bhat_i)) := by
  let u := Ahat.toEuclideanLin θ - bhat_i
  let wstar := Chat⁻¹.toEuclideanLin u
  have hCw : Chat.toEuclideanLin wstar = u := by
    rw [← toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv Chat ((Matrix.isUnit_iff_isUnit_det Chat).mp hC.isUnit),
      toEuclideanLin_one_apply]
  have hCsymm : Chatᵀ = Chat := (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).eq
  have hsym : ⟪wstar, Chat.toEuclideanLin w⟫_ℝ = ⟪w, Chat.toEuclideanLin wstar⟫_ℝ := by
    conv_lhs => rw [← hCsymm]
    rw [inner_transpose_toEuclideanLin, real_inner_comm]
  have hdual : ⟪wstar, Chat.toEuclideanLin wstar⟫_ℝ = weightedNormSq Chat⁻¹ u := by
    rw [hCw, weightedNormSq_apply, real_inner_comm]
  have hquad :
      weightedNormSq Chat (w - wstar) =
        ⟪w, Chat.toEuclideanLin w⟫_ℝ - 2 * ⟪w, u⟫_ℝ + weightedNormSq Chat⁻¹ u := by
    simp only [weightedNormSq_apply, map_sub, inner_sub_left, inner_sub_right]
    rw [hsym, hdual, hCw, weightedNormSq_apply]
    ring
  rw [empiricalMSPBE_apply, hquad]
  ring

/-- Fenchel conjugate representation of the regularized local MSPBE (Eq. (9)):
for `Chat.PosDef`, `empiricalMSPBE Ahat Chat bhat_i ρ θ` is the maximum over `w` of
`⟪w, Ahat θ - bhat_i⟫ - (1/2) ⟪w, Chat w⟫ + ρ ‖θ‖^2`. -/
theorem fenchel_duality_local_mspbe {d : ℕ}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hC : Chat.PosDef)
    (bhat_i : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsGreatest
      {v : ℝ | ∃ w : EuclideanSpace ℝ (Fin d),
        v = ⟪w, Ahat.toEuclideanLin θ - bhat_i⟫_ℝ -
          (1 / 2 : ℝ) * ⟪w, Chat.toEuclideanLin w⟫_ℝ + ρ * ‖θ‖ ^ 2}
      (empiricalMSPBE Ahat Chat bhat_i ρ θ) := by
  let wstar := Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θ - bhat_i)
  refine ⟨⟨wstar, ?_⟩, ?_⟩
  · have hid := fenchel_duality_local_mspbe_identity (Ahat := Ahat) hC bhat_i ρ θ wstar
    simp only [wstar, sub_self, weightedNormSq_apply, map_zero, inner_zero_right, mul_zero,
      sub_zero] at hid
    exact hid.symm
  · rintro _ ⟨w, rfl⟩
    rw [fenchel_duality_local_mspbe_identity hC bhat_i ρ θ w]
    have hnn := weightedNormSq_nonneg_of_posDef hC
      (w - Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θ - bhat_i))
    linarith

/-- Uniqueness of the Fenchel dual maximizer at `w⋆ = Chat⁻¹ (Ahat θ - bhat_i)`. -/
theorem fenchel_duality_local_mspbe_unique {d : ℕ}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hC : Chat.PosDef)
    (bhat_i : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (θ w : EuclideanSpace ℝ (Fin d)) :
    (⟪w, Ahat.toEuclideanLin θ - bhat_i⟫_ℝ - (1 / 2 : ℝ) * ⟪w, Chat.toEuclideanLin w⟫_ℝ +
        ρ * ‖θ‖ ^ 2 = empiricalMSPBE Ahat Chat bhat_i ρ θ) ↔
      w = Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θ - bhat_i) := by
  rw [fenchel_duality_local_mspbe_identity hC bhat_i ρ θ w]
  constructor
  · intro hEq
    by_contra hne
    have hpos := weightedNormSq_pos_of_posDef hC (sub_ne_zero.mpr hne)
    linarith
  · intro hEq
    subst hEq
    simp [weightedNormSq_apply]

/-- Sample-averaged reduction of `primalDualObj` to the empirical batch quantities `Ahat`, `Chat`,
and `bhat_i`. -/
theorem primalDualObj_eq_avg_local {N M d : ℕ} [NeZero M]
    {Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ}
    {bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ}
    {bhat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    primalDualObj Ap Cp bpi ρ θ w =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (⟪w i, Ahat.toEuclideanLin θ - bhat i⟫_ℝ -
          (1 / 2 : ℝ) * ⟪w i, Chat.toEuclideanLin (w i)⟫_ℝ + (ρ / 2) * ‖θ‖ ^ 2) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [primalDualObj_apply, mul_inv, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAsum : (M : ℝ)⁻¹ * ∑ p : Fin M, ⟪w i, (Ap p).toEuclideanLin θ⟫_ℝ =
      ⟪w i, Ahat.toEuclideanLin θ⟫_ℝ := by
    rw [← hA, sampleAvgMat_def]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right,
      inner_sum]
  have hBsum : (M : ℝ)⁻¹ * ∑ p : Fin M, ⟪bpi p i, w i⟫_ℝ = ⟪w i, bhat i⟫_ℝ := by
    rw [← hb i, sampleAvgLocalVec_apply, inner_smul_right, inner_sum]
    congr 2
    ext p
    exact real_inner_comm (w i) (bpi p i)
  have hCsum : (M : ℝ)⁻¹ * ∑ p : Fin M, (1 / 2 : ℝ) * ⟪w i, (Cp p).toEuclideanLin (w i)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪w i, Chat.toEuclideanLin (w i)⟫_ℝ := by
    rw [← hC, sampleAvgMat_def]
    simp only [← Finset.mul_sum, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      inner_smul_right, inner_sum]
    ring
  have hRsum : (M : ℝ)⁻¹ * ∑ _p : Fin M, (ρ / 2) * ‖θ‖ ^ 2 = (ρ / 2) * ‖θ‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMne]
  simp only [localSampleObj_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add,
    mul_sub, hAsum, hBsum, hCsum, hRsum, inner_sub_right]

/-- Dual supremum over `w` of `primalDualObj` equals the agent average of `empiricalMSPBE`
with regularization parameter `ρ / 2`. -/
theorem primalDualObj_sup_eq_avg_empiricalMSPBE {N M d : ℕ} [NeZero M]
    {Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ}
    {bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ}
    {bhat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i) (hCpos : Chat.PosDef)
    (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsGreatest
      {v : ℝ | ∃ w : Fin N → EuclideanSpace ℝ (Fin d), v = primalDualObj Ap Cp bpi ρ θ w}
      ((N : ℝ)⁻¹ * ∑ i : Fin N, empiricalMSPBE Ahat Chat (bhat i) (ρ / 2) θ) := by
  let wstar : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θ - bhat i)
  refine ⟨⟨wstar, ?_⟩, ?_⟩
  · rw [primalDualObj_eq_avg_local hA hC hb]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ((fenchel_duality_local_mspbe_unique hCpos (bhat i) (ρ / 2) θ (wstar i)).mpr rfl).symm
  · rintro _ ⟨w, rfl⟩
    rw [primalDualObj_eq_avg_local hA hC hb]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
    exact (fenchel_duality_local_mspbe hCpos (bhat i) (ρ / 2) θ).2 ⟨w i, rfl⟩

/-- Multi-agent variance identity (Eq. (8)): the average of local `empiricalMSPBE`
objectives differs from the global `empiricalMSPBE` by a `θ`-independent constant. -/
theorem avg_empiricalMSPBE_sub_global_const {N d : ℕ} [NeZero N]
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (bhat_i : Fin N → EuclideanSpace ℝ (Fin d)) (bhat : EuclideanSpace ℝ (Fin d))
    (hb : bhat = (N : ℝ)⁻¹ • ∑ i : Fin N, bhat_i i) (r : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, empiricalMSPBE Ahat Chat (bhat_i i) r θ) -
        empiricalMSPBE Ahat Chat bhat r θ =
      (1 / 2 : ℝ) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, weightedNormSq Chat⁻¹ (bhat_i i) -
          weightedNormSq Chat⁻¹ bhat) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let u := Ahat.toEuclideanLin θ
  have havg1 : (N : ℝ)⁻¹ * ∑ _i : Fin N, ⟪u, Chat⁻¹.toEuclideanLin u⟫_ℝ =
      ⟪u, Chat⁻¹.toEuclideanLin u⟫_ℝ := by
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNne]
  have havg2 : (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪u, Chat⁻¹.toEuclideanLin (bhat_i i)⟫_ℝ =
      ⟪u, Chat⁻¹.toEuclideanLin bhat⟫_ℝ := by
    rw [hb, map_smul, map_sum, inner_smul_right, inner_sum]
  have havg3 : (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪bhat_i i, Chat⁻¹.toEuclideanLin u⟫_ℝ =
      ⟪bhat, Chat⁻¹.toEuclideanLin u⟫_ℝ := by
    rw [hb, inner_smul_left, conj_trivial, sum_inner]
  have havgR : (N : ℝ)⁻¹ * ∑ _i : Fin N, r * ‖θ‖ ^ 2 = r * ‖θ‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNne]
  simp only [empiricalMSPBE_apply, weightedNormSq_apply, map_sub, inner_sub_left, inner_sub_right]
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add]
  rw [havgR]
  simp_rw [← Finset.mul_sum, mul_left_comm (N : ℝ)⁻¹ (1 / 2 : ℝ)]
  rw [havg1, havg2, havg3]
  ring

/-- Global minimization of `empiricalMSPBE Ahat Chat bhat r` is equivalent to global minimization
of the agent average of local `empiricalMSPBE Ahat Chat (bhat_i i) r`. -/
theorem isMinOn_empiricalMSPBE_iff_isMinOn_avg {N d : ℕ} [NeZero N]
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (bhat_i : Fin N → EuclideanSpace ℝ (Fin d)) (bhat : EuclideanSpace ℝ (Fin d))
    (hb : bhat = (N : ℝ)⁻¹ • ∑ i : Fin N, bhat_i i) (r : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (empiricalMSPBE Ahat Chat bhat r) Set.univ θ ↔
      IsMinOn (fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, empiricalMSPBE Ahat Chat (bhat_i i) r x)
        Set.univ θ := by
  let c : ℝ := (1 / 2 : ℝ) *
    ((N : ℝ)⁻¹ * ∑ i : Fin N, weightedNormSq Chat⁻¹ (bhat_i i) - weightedNormSq Chat⁻¹ bhat)
  have hEq : ∀ x, (N : ℝ)⁻¹ * ∑ i : Fin N, empiricalMSPBE Ahat Chat (bhat_i i) r x =
      empiricalMSPBE Ahat Chat bhat r x + c := fun x ↦
    (sub_eq_iff_eq_add.mp
      (avg_empiricalMSPBE_sub_global_const Ahat Chat bhat_i bhat hb r x)).trans (add_comm _ _)
  simp only [isMinOn_univ_iff, hEq]
  exact ⟨fun h x ↦ add_le_add_left (h x) c, fun h x ↦ le_of_add_le_add_right (h x)⟩

private lemma primalDualObj_theta_perturbation {N M d : ℕ} [NeZero N] [NeZero M]
    {Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ}
    {bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ}
    {bhat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (ρ : ℝ) (θstar Δ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    primalDualObj Ap Cp bpi ρ (θstar + Δ) w - primalDualObj Ap Cp bpi ρ θstar w =
      ⟪Δ, centralPrimalGrad Ahat ρ θstar w⟫_ℝ + (ρ / 2) * ‖Δ‖ ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [primalDualObj_eq_avg_local hA hC hb, primalDualObj_eq_avg_local hA hC hb]
  have hlin : (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪w i, Ahat.toEuclideanLin Δ⟫_ℝ =
      ⟪Δ, (N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (w i)⟫_ℝ := by
    rw [inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, ← inner_transpose_toEuclideanLin]
  have hsq : ∀ _i : Fin N,
      (ρ / 2) * ‖θstar + Δ‖ ^ 2 - (ρ / 2) * ‖θstar‖ ^ 2 =
        ρ * ⟪Δ, θstar⟫_ℝ + (ρ / 2) * ‖Δ‖ ^ 2 :=
    fun _ ↦ by rw [norm_add_sq_real, real_inner_comm Δ θstar]; ring
  have hconst : (N : ℝ)⁻¹ * ∑ _i : Fin N, (ρ * ⟪Δ, θstar⟫_ℝ + (ρ / 2) * ‖Δ‖ ^ 2) =
      ρ * ⟪Δ, θstar⟫_ℝ + (ρ / 2) * ‖Δ‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hNne, one_mul]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∑ i : Fin N,
      ((⟪w i, Ahat.toEuclideanLin (θstar + Δ) - bhat i⟫_ℝ -
          (1 / 2 : ℝ) * ⟪w i, Chat.toEuclideanLin (w i)⟫_ℝ + (ρ / 2) * ‖θstar + Δ‖ ^ 2) -
        (⟪w i, Ahat.toEuclideanLin θstar - bhat i⟫_ℝ -
          (1 / 2 : ℝ) * ⟪w i, Chat.toEuclideanLin (w i)⟫_ℝ + (ρ / 2) * ‖θstar‖ ^ 2)) =
      (∑ i : Fin N, ⟪w i, Ahat.toEuclideanLin Δ⟫_ℝ) +
        ∑ _i : Fin N, (ρ * ⟪Δ, θstar⟫_ℝ + (ρ / 2) * ‖Δ‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        ⟪w i, Ahat.toEuclideanLin (θstar + Δ) - bhat i⟫_ℝ =
          ⟪w i, Ahat.toEuclideanLin θstar - bhat i⟫_ℝ + ⟪w i, Ahat.toEuclideanLin Δ⟫_ℝ := by
      rw [map_add, add_sub_right_comm, inner_add_right]
    rw [hinner]
    linarith [hsq i]
  rw [hterm, mul_add, hlin, hconst, centralPrimalGrad_apply, inner_add_right, inner_smul_right,
    inner_smul_right]
  ring

/-- First-order saddle-point characterization: `(θ⋆, w⋆)` is a saddle point of `primalDualObj`
iff both centralized gradients `centralPrimalGrad` and `centralDualGrad` vanish. -/
theorem isSaddlePoint_primalDualObj_iff_centralGrad_zero {N M d : ℕ} [NeZero N] [NeZero M]
    {Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ}
    {bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ}
    {bhat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i) (hCpos : Chat.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∀ θ w, primalDualObj Ap Cp bpi ρ θstar w ≤ primalDualObj Ap Cp bpi ρ θstar wstar ∧
        primalDualObj Ap Cp bpi ρ θstar wstar ≤ primalDualObj Ap Cp bpi ρ θ wstar) ↔
      centralPrimalGrad Ahat ρ θstar wstar = 0 ∧
        ∀ i : Fin N, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0 := by
  constructor
  · intro hsad
    refine ⟨?_, fun i₀ ↦ ?_⟩
    · let g := centralPrimalGrad Ahat ρ θstar wstar
      by_contra hg0
      have hgnorm : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
      let t : ℝ := -(ρ + 1)⁻¹
      have hpert := primalDualObj_theta_perturbation hA hC hb ρ θstar (t • g) wstar
      have hle : 0 ≤ primalDualObj Ap Cp bpi ρ (θstar + t • g) wstar -
          primalDualObj Ap Cp bpi ρ θstar wstar := sub_nonneg.mpr (hsad (θstar + t • g) wstar).2
      rw [hpert, inner_smul_left, conj_trivial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_self_eq_norm_sq] at hle
      have hfac : t * ‖g‖ ^ 2 + (ρ / 2) * (t ^ 2 * ‖g‖ ^ 2) =
          t * (1 + (ρ / 2) * t) * ‖g‖ ^ 2 := by ring
      have hpos : 0 < ρ + 1 := by linarith
      have ht_neg : t < 0 := neg_lt_zero.mpr (inv_pos.mpr hpos)
      have hmid_pos : 0 < 1 + (ρ / 2) * t := by
        simp only [t]
        field_simp
        linarith
      have hneg : t * (1 + (ρ / 2) * t) * ‖g‖ ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht_neg hmid_pos) hgnorm
      linarith
    · let w' : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
        if i = i₀ then Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat i₀) else wstar i
      have hle := (hsad θstar w').1
      rw [primalDualObj_eq_avg_local hA hC hb, primalDualObj_eq_avg_local hA hC hb] at hle
      have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
      have hsum : ∑ i : Fin N,
          (⟪w' i, Ahat.toEuclideanLin θstar - bhat i⟫_ℝ -
            (1 / 2 : ℝ) * ⟪w' i, Chat.toEuclideanLin (w' i)⟫_ℝ + (ρ / 2) * ‖θstar‖ ^ 2) ≤
          ∑ i : Fin N,
            (⟪wstar i, Ahat.toEuclideanLin θstar - bhat i⟫_ℝ -
              (1 / 2 : ℝ) * ⟪wstar i, Chat.toEuclideanLin (wstar i)⟫_ℝ +
                (ρ / 2) * ‖θstar‖ ^ 2) :=
        le_of_mul_le_mul_left hle hNpos
      have hsplit (f : Fin N → ℝ) :
          ∑ i : Fin N, f i = (∑ i ∈ Finset.univ.erase i₀, f i) + f i₀ := by
        rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [hsplit, hsplit] at hsum
      have herase :
          ∑ i ∈ Finset.univ.erase i₀,
            (⟪w' i, Ahat.toEuclideanLin θstar - bhat i⟫_ℝ -
              (1 / 2 : ℝ) * ⟪w' i, Chat.toEuclideanLin (w' i)⟫_ℝ + (ρ / 2) * ‖θstar‖ ^ 2) =
          ∑ i ∈ Finset.univ.erase i₀,
            (⟪wstar i, Ahat.toEuclideanLin θstar - bhat i⟫_ℝ -
              (1 / 2 : ℝ) * ⟪wstar i, Chat.toEuclideanLin (wstar i)⟫_ℝ +
                (ρ / 2) * ‖θstar‖ ^ 2) :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [w', ite_eq_right (Finset.mem_erase.mp hi).1]
      rw [herase] at hsum
      have hi₀ :
          ⟪w' i₀, Ahat.toEuclideanLin θstar - bhat i₀⟫_ℝ -
            (1 / 2 : ℝ) * ⟪w' i₀, Chat.toEuclideanLin (w' i₀)⟫_ℝ + (ρ / 2) * ‖θstar‖ ^ 2 ≤
          ⟪wstar i₀, Ahat.toEuclideanLin θstar - bhat i₀⟫_ℝ -
            (1 / 2 : ℝ) * ⟪wstar i₀, Chat.toEuclideanLin (wstar i₀)⟫_ℝ +
              (ρ / 2) * ‖θstar‖ ^ 2 := by
        linarith
      have hmax :
          ⟪w' i₀, Ahat.toEuclideanLin θstar - bhat i₀⟫_ℝ -
            (1 / 2 : ℝ) * ⟪w' i₀, Chat.toEuclideanLin (w' i₀)⟫_ℝ + (ρ / 2) * ‖θstar‖ ^ 2 =
          empiricalMSPBE Ahat Chat (bhat i₀) (ρ / 2) θstar := by
        simp only [w', ↓reduceIte]
        exact (fenchel_duality_local_mspbe_unique hCpos (bhat i₀) (ρ / 2) θstar _).mpr rfl
      have hle_mspbe :
          ⟪wstar i₀, Ahat.toEuclideanLin θstar - bhat i₀⟫_ℝ -
            (1 / 2 : ℝ) * ⟪wstar i₀, Chat.toEuclideanLin (wstar i₀)⟫_ℝ +
              (ρ / 2) * ‖θstar‖ ^ 2 ≤
          empiricalMSPBE Ahat Chat (bhat i₀) (ρ / 2) θstar :=
        (fenchel_duality_local_mspbe hCpos (bhat i₀) (ρ / 2) θstar).2 ⟨wstar i₀, rfl⟩
      have hw_eq : wstar i₀ = Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat i₀) :=
        (fenchel_duality_local_mspbe_unique hCpos (bhat i₀) (ρ / 2) θstar (wstar i₀)).mp
          (le_antisymm hle_mspbe (hmax ▸ hi₀))
      rw [centralDualGrad_apply, hw_eq, ← toEuclideanLin_mul_apply,
        Matrix.mul_nonsing_inv Chat ((Matrix.isUnit_iff_isUnit_det Chat).mp hCpos.isUnit),
        toEuclideanLin_one_apply]
      abel
  · rintro ⟨hP0, hD0⟩ θ w
    refine ⟨?_, ?_⟩
    · rw [primalDualObj_eq_avg_local hA hC hb, primalDualObj_eq_avg_local hA hC hb]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg N))
      have hwstar : wstar i = Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat i) := by
        have hDi : Chat.toEuclideanLin (wstar i) = Ahat.toEuclideanLin θstar - bhat i := by
          have h0 := hD0 i
          rw [centralDualGrad_apply] at h0
          rw [← sub_eq_zero]
          exact neg_inj.mp (by rw [neg_zero, ← h0]; abel)
        calc
          wstar i = (Chat⁻¹ * Chat).toEuclideanLin (wstar i) := by
                rw [Matrix.nonsing_inv_mul Chat
                  ((Matrix.isUnit_iff_isUnit_det Chat).mp hCpos.isUnit),
                  toEuclideanLin_one_apply]
          _ = Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat i) := by
                rw [toEuclideanLin_mul_apply, hDi]
      have hmax :=
        (fenchel_duality_local_mspbe_unique hCpos (bhat i) (ρ / 2) θstar (wstar i)).mpr hwstar
      have hle :=
        (fenchel_duality_local_mspbe (Ahat := Ahat) hCpos (bhat i) (ρ / 2) θstar).2 ⟨w i, rfl⟩
      linarith
    · have hpert := primalDualObj_theta_perturbation hA hC hb ρ θstar (θ - θstar) wstar
      rw [add_sub_cancel, hP0, inner_zero_right, zero_add] at hpert
      have hnn : 0 ≤ (ρ / 2) * ‖θ - θstar‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith

/-- Equivalence between vanishing centralized primal-dual gradients and global minimization of
`empiricalMSPBE Ahat Chat bhat (ρ / 2)` paired with optimal dual variables. -/
theorem centralGrad_zero_iff_isMinOn_empiricalMSPBE {N d : ℕ} [NeZero N]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit Ahat) (hC : Chat.PosDef)
    (bhat_i : Fin N → EuclideanSpace ℝ (Fin d)) (bhat : EuclideanSpace ℝ (Fin d))
    (hb : bhat = (N : ℝ)⁻¹ • ∑ i : Fin N, bhat_i i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d)) :
    (centralPrimalGrad Ahat ρ θstar wstar = 0 ∧
        ∀ i : Fin N, centralDualGrad Ahat Chat (bhat_i i) θstar (wstar i) = 0) ↔
      IsMinOn (empiricalMSPBE Ahat Chat bhat (ρ / 2)) Set.univ θstar ∧
        ∀ i : Fin N, wstar i = Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat_i i) := by
  have hCdet := (Matrix.isUnit_iff_isUnit_det Chat).mp hC.isUnit
  have hdual_iff : ∀ i : Fin N, centralDualGrad Ahat Chat (bhat_i i) θstar (wstar i) = 0 ↔
      wstar i = Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat_i i) := fun i ↦ by
    rw [centralDualGrad_apply]
    constructor
    · intro h0
      have hCw : Chat.toEuclideanLin (wstar i) = Ahat.toEuclideanLin θstar - bhat_i i := by
        rw [← sub_eq_zero]
        exact neg_inj.mp (by rw [neg_zero, ← h0]; abel)
      calc
        wstar i = (Chat⁻¹ * Chat).toEuclideanLin (wstar i) := by
              rw [Matrix.nonsing_inv_mul Chat hCdet, toEuclideanLin_one_apply]
        _ = Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat_i i) := by
              rw [toEuclideanLin_mul_apply, hCw]
    · intro hw
      rw [hw, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv Chat hCdet,
        toEuclideanLin_one_apply]
      abel
  constructor
  · rintro ⟨hP0, hD0⟩
    have hw : ∀ i, wstar i = Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat_i i) :=
      fun i ↦ (hdual_iff i).mp (hD0 i)
    refine ⟨(isMinOn_empiricalMSPBE_iff_normalEq hA hC bhat (by linarith) θstar).mpr ?_, hw⟩
    have hsum : (N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (wstar i) =
        (Ahatᵀ * Chat⁻¹ * Ahat).toEuclideanLin θstar - (Ahatᵀ * Chat⁻¹).toEuclideanLin bhat := by
      simp_rw [hw, ← toEuclideanLin_mul_apply, ← map_sum, ← map_smul, Finset.sum_sub_distrib,
        smul_sub, ← hb]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNne, one_smul, map_sub,
        toEuclideanLin_mul_apply]
    rw [centralPrimalGrad_apply, hsum] at hP0
    have h2ρ : 2 * (ρ / 2) = ρ := by ring
    rw [h2ρ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, ← sub_eq_zero]
    rw [← hP0]
    abel
  · rintro ⟨hmin, hw⟩
    have hnorm := (isMinOn_empiricalMSPBE_iff_normalEq hA hC bhat (by linarith) θstar).mp hmin
    refine ⟨?_, fun i ↦ (hdual_iff i).mpr (hw i)⟩
    have hsum : (N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (wstar i) =
        (Ahatᵀ * Chat⁻¹ * Ahat).toEuclideanLin θstar - (Ahatᵀ * Chat⁻¹).toEuclideanLin bhat := by
      simp_rw [hw, ← toEuclideanLin_mul_apply, ← map_sum, ← map_smul, Finset.sum_sub_distrib,
        smul_sub, ← hb]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNne, one_smul, map_sub,
        toEuclideanLin_mul_apply]
    have h2ρ : 2 * (ρ / 2) = ρ := by ring
    rw [h2ρ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply] at hnorm
    rw [centralPrimalGrad_apply, hsum, ← hnorm]
    abel

/-- Existence and uniqueness of the primal-dual saddle point `(θ⋆, w⋆)` of `primalDualObj` under
`HasFullRankEmpiricalMatrices Ahat Chat` and `0 ≤ ρ` (Eq. (10), Eq. (A.1)).
-/
theorem existsUnique_saddlePoint_primalDualObj {N M d : ℕ} [NeZero N] [NeZero M]
    {Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ}
    {bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ}
    {bhat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (hfull : HasFullRankEmpiricalMatrices Ahat Chat) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃! p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)),
      ∀ θ w, primalDualObj Ap Cp bpi ρ p.1 w ≤ primalDualObj Ap Cp bpi ρ p.1 p.2 ∧
        primalDualObj Ap Cp bpi ρ p.1 p.2 ≤ primalDualObj Ap Cp bpi ρ θ p.2 := by
  obtain ⟨hAunit, hCpos⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfull
  let bglob : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ i : Fin N, bhat i
  obtain ⟨θstar, ⟨hmin, _, _⟩, huniq⟩ :=
    existsUnique_min_quadraticMSPBE hAunit hCpos bglob (by linarith : 0 ≤ ρ / 2)
  let wstar : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ Chat⁻¹.toEuclideanLin (Ahat.toEuclideanLin θstar - bhat i)
  refine ⟨(θstar, wstar), ?_, ?_⟩
  · exact (isSaddlePoint_primalDualObj_iff_centralGrad_zero hA hC hb hCpos hρ θstar wstar).mpr
      ((centralGrad_zero_iff_isMinOn_empiricalMSPBE
          hAunit hCpos bhat bglob rfl hρ θstar wstar).mpr ⟨hmin, fun _ ↦ rfl⟩)
  · rintro ⟨θ, w⟩ hsad
    have hgrad := (isSaddlePoint_primalDualObj_iff_centralGrad_zero hA hC hb hCpos hρ θ w).mp hsad
    have hchar :=
      (centralGrad_zero_iff_isMinOn_empiricalMSPBE hAunit hCpos bhat bglob rfl hρ θ w).mp hgrad
    have hθ : θ = θstar := huniq θ ⟨hchar.1, fun θ' hne ↦ by
      have hCsymm := Matrix.isHermitian_iff_isSymm.mp hCpos.isHermitian
      have hex := empiricalMSPBE_sub_eq_half_weightedNormSq hCsymm bglob (ρ / 2)
        ((isMinOn_empiricalMSPBE_iff_normalEq hAunit hCpos bglob (by linarith) θ).mp hchar.1) θ'
      have hH := posDef_normalMatrix_mspbe hAunit hCpos (by linarith : 0 ≤ ρ / 2)
      linarith [weightedNormSq_pos_of_posDef hH (sub_ne_zero.mpr hne)],
      (isMinOn_empiricalMSPBE_iff_normalEq hAunit hCpos bglob (by linarith) θ).mp hchar.1⟩
    ext1
    · exact hθ
    · ext i
      dsimp only
      rw [hchar.2 i, hθ]

/-- Regularization-factor discrepancy witness (`d = 1`, `N = 1`, `M = 1`, `A = 1`, `C = 1`,
`b = 1`, `ρ = 1`): the unique minimizer of `empiricalMSPBE Ahat Chat bhat ρ` is `θ = 1 / 3`,
whereas the unique primal saddle component of `primalDualObj Ap Cp bpi ρ` (which minimizes
`empiricalMSPBE Ahat Chat bhat (ρ / 2)`) is `θ = 1 / 2`. -/
theorem regularization_scaling_discrepancy :
    let Ap : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Cp : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let bpi : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Chat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let bhat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 3 : ℝ))
    let θ₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let w₂ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ))
    HasFullRankEmpiricalMatrices Ahat Chat ∧
    sampleAvgMat Ap = Ahat ∧ sampleAvgMat Cp = Chat ∧ (∀ i, sampleAvgLocalVec bpi i = bhat) ∧
    IsMinOn (empiricalMSPBE Ahat Chat bhat 1) Set.univ θ₁ ∧
    (∀ θ w, primalDualObj Ap Cp bpi 1 θ₂ w ≤ primalDualObj Ap Cp bpi 1 θ₂ w₂ ∧
      primalDualObj Ap Cp bpi 1 θ₂ w₂ ≤ primalDualObj Ap Cp bpi 1 θ w₂) ∧
    θ₁ ≠ θ₂ := by
  intro Ap Cp bpi Ahat Chat bhat θ₁ θ₂ w₂
  have hAunit : IsUnit Ahat := isUnit_one
  have hCpos : Chat.PosDef := Matrix.PosDef.one
  have hfull : HasFullRankEmpiricalMatrices Ahat Chat :=
    (hasFullRankEmpiricalMatrices_iff Ahat Chat).mpr ⟨hAunit, hCpos⟩
  have hA : sampleAvgMat Ap = Ahat := by simp [Ap, Ahat, sampleAvgMat_def]
  have hC : sampleAvgMat Cp = Chat := by simp [Cp, Chat, sampleAvgMat_def]
  have hb : ∀ i, sampleAvgLocalVec bpi i = bhat := fun _ ↦ by
    simp [bpi, bhat, sampleAvgLocalVec_apply]
  have hmin₁ : IsMinOn (empiricalMSPBE Ahat Chat bhat 1) Set.univ θ₁ := by
    rw [isMinOn_empiricalMSPBE_iff_normalEq hAunit hCpos bhat zero_le_one θ₁]
    ext k
    simp [Ahat, Chat, bhat, θ₁]
    norm_num
  have hsad₂ : ∀ θ w, primalDualObj Ap Cp bpi 1 θ₂ w ≤ primalDualObj Ap Cp bpi 1 θ₂ w₂ ∧
      primalDualObj Ap Cp bpi 1 θ₂ w₂ ≤ primalDualObj Ap Cp bpi 1 θ w₂ := by
    rw [isSaddlePoint_primalDualObj_iff_centralGrad_zero hA hC hb hCpos zero_le_one θ₂ w₂]
    refine ⟨?_, fun i ↦ ?_⟩
    · ext k
      simp [Ahat, θ₂, w₂, centralPrimalGrad_apply]
      norm_num
    · ext k
      simp [Ahat, Chat, bhat, θ₂, w₂, centralDualGrad_apply]
      norm_num
  have hne : θ₁ ≠ θ₂ := fun hEq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hEq
    norm_num [θ₁, θ₂] at h0
  exact ⟨hfull, hA, hC, hb, hmin₁, hsad₂, hne⟩

/-! ### 4. Consensus Weight Matrix Witnesses -/

/-- The uniform complete-graph consensus matrix `completeConsensus (Fin N)` is doubly stochastic.
-/
theorem completeConsensus_mem_doublyStochastic {N : ℕ} :
    Matrix.completeConsensus (Fin N) ∈ doublyStochastic ℝ (Fin N) :=
  mem_doublyStochastic.mpr ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _),
    Matrix.completeConsensus_mulVec_one, Matrix.one_vecMul_completeConsensus⟩

/-- The spectral consensus contraction rate `consensusRate` of the complete consensus matrix is
`0`. -/
theorem consensusRate_completeConsensus {N : ℕ} :
    consensusRate (Matrix.completeConsensus (Fin N)) = 0 := by
  rw [consensusRate_def, sub_self, norm_zero]

/-- The spectral consensus contraction rate of `Matrix.completeConsensus (Fin N)` is strictly less
than `1`. -/
theorem consensusRate_completeConsensus_lt_one {N : ℕ} :
    consensusRate (Matrix.completeConsensus (Fin N)) < 1 := by
  rw [consensusRate_completeConsensus]
  exact zero_lt_one

/-- Nontrivial 3-agent lazy-path doubly stochastic consensus witness with `W 0 2 = 0` and exact
spectral contraction rate `consensusRate W = 1 / 2 ∈ (0, 1)`. -/
theorem exists_nontrivial_doublyStochastic_consensusRate :
    ∃ W : Matrix (Fin 3) (Fin 3) ℝ,
      W ∈ doublyStochastic ℝ (Fin 3) ∧ W.IsSymm ∧ W 0 2 = 0 ∧
      consensusRate W = 1 / 2 ∧ 0 < consensusRate W ∧ consensusRate W < 1 := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 0, 2 => 0
    | 1, 0 => 1 / 2 | 1, 1 => 0     | 1, 2 => 1 / 2
    | 2, 0 => 0     | 2, 1 => 1 / 2 | 2, 2 => 1 / 2
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic]
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [W]
    · ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · ext j; fin_cases j <;> simp [W, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hW_symm : W.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W]
  let J := Matrix.completeConsensus (Fin 3)
  let M := W - J
  have hM_symm : M.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    change (W - J) j i = (W - J) i j
    rw [Matrix.sub_apply, Matrix.sub_apply]
    have hWT : W j i = W i j := congrFun (congrFun hW_symm i) j
    have hJT : J j i = J i j := rfl
    rw [hWT, hJT]
  have hM_sq : Mᵀ * M = (1 / 4 : ℝ) • Matrix.consensusProjMatrix (Fin 3) := by
    rw [hM_symm.eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, W, J, Matrix.mul_apply, Matrix.consensusProjMatrix_apply,
        Matrix.completeConsensus_apply, Fin.sum_univ_three] <;> norm_num
  have hupper : ‖M‖ ≤ 1 / 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq_eq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) x‖ ^ 2 =
        (1 / 4 : ℝ) * (x.ofLp ⬝ᵥ (Matrix.consensusProjMatrix (Fin 3) *ᵥ x.ofLp)) := by
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      calc
        ‖M.toEuclideanLin x‖ ^ 2 = ⟪M.toEuclideanLin x, M.toEuclideanLin x⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := by
            rw [toEuclideanLin_mul_apply, inner_transpose_toEuclideanLin]
        _ = (1 / 4 : ℝ) * ⟪x, (Matrix.consensusProjMatrix (Fin 3)).toEuclideanLin x⟫_ℝ := by
            rw [hM_sq, map_smul, LinearMap.smul_apply, inner_smul_right]
        _ = (1 / 4 : ℝ) * (x.ofLp ⬝ᵥ (Matrix.consensusProjMatrix (Fin 3) *ᵥ x.ofLp)) := by
            rw [inner_toEuclideanLin_eq]
    have hle_dot : x.ofLp ⬝ᵥ (Matrix.consensusProjMatrix (Fin 3) *ᵥ x.ofLp) ≤ ‖x‖ ^ 2 := by
      rw [Matrix.dotProduct_consensusProjMatrix_mulVec_eq_sub]
      have hxx : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
        nth_rw 2 [← Matrix.one_mulVec x.ofLp]
        rw [← inner_toEuclideanLin_eq, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg (Matrix.consensusUnitVec (Fin 3) ⬝ᵥ x.ofLp)]
    have hsq_le : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      rw [hsq_eq]
      nlinarith
    nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) x),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg x)]
  have hlower : 1 / 2 ≤ ‖M‖ := by
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, -1]
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
      norm_num [x₀] at hc
    have hx₀_norm : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    have hMx₀ : (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀ = (1 / 2 : ℝ) • x₀ := by
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [M, W, J, x₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.completeConsensus_apply, Fin.sum_univ_three,
          Matrix.vecHead, Matrix.vecTail]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x₀
    rw [hMx₀, norm_smul, Real.norm_of_nonneg (by norm_num),
      Matrix.l2_opNorm_toEuclideanCLM] at hle
    exact le_of_mul_le_mul_right hle hx₀_norm
  have hrate : consensusRate W = 1 / 2 := by
    rw [consensusRate_def]
    exact le_antisymm hupper hlower
  exact ⟨W, hW_ds, hW_symm, by norm_num [W], hrate, by norm_num [hrate], by norm_num [hrate]⟩

end Papers.arxiv_1806_00877
