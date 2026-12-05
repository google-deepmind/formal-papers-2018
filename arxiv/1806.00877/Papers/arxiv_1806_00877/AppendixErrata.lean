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

public import Papers.arxiv_1806_00877.AppendixAntisymmetric

/-!
# Counterexamples for Appendix A Statement Discrepancies (`arXiv:1806.00877v4`)

Provides concrete `N = 2`, `M = 1`, `d = 1` counterexamples under standard Lean axioms
refuting the three appendix formula discrepancies in `append_betterProof_typo.tex` under
every standing hypothesis of `gradConsensusError_succ_le`, `norm_transformedErrVec_succ_le`,
and `pdLyapunovVec_succ_le`:

1. `eg_fin_inv_beta_counterexample`: refutes `1 / β` in place of `β` in `a₄` and `a₅`
   (Eq. (A.32), Eq. (A.34)) at `t = 3`.
2. `eg_fin_two_coeff_counterexample`: refutes `2 (1 + λ) / M` in place of `ρ (1 + λ) / M` in `a₆`
   (Eq. (A.32), Eq. (A.34)) at `t = 3`.
3. `defq_Unorm_vs_UinvNorm_counterexample`: refutes `‖U‖` in place of `‖U⁻¹‖` in entry `(0, 1)`
   of `Q(γ)` (Eq. (A.34)) at `t = 3`.
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

private lemma delayedWindowMax_consensus_le_inv_sqrt2
    (p c ρ γ β xθ0 xw0 : ℝ)
    (Uinv : Matrix (Fin 1 ⊕ (Fin 2 × Fin 1)) (Fin 1 ⊕ (Fin 2 × Fin 1)) ℝ)
    (h0 : |xθ0| ≤ 1)
    (h1 : |(antiStateRec p c ρ γ β xθ0 xw0 1).1| ≤ 1)
    (h2 : |(antiStateRec p c ρ γ β xθ0 xw0 2).1| ≤ 1) :
    delayedWindowMax
      (pdLyapunovVec (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ β
        (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) 0 0 Uinv)
      (2 * 1 + 1) 3 1 ≤ 1 / Real.sqrt 2 := by
  refine delayedWindowMax_le_of_forall _ (by omega) (by omega) fun q hlo hhi ↦ ?_
  have hcons : ∀ k,
      pdLyapunovVec (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ β
        (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) 0 0 Uinv (k + 1) 1 =
      |(antiStateRec p c ρ γ β xθ0 xw0 k).1| / Real.sqrt 2 := fun k ↦ by
    rw [pdLyapunovVec_one, consensusError_antiVec]
  have hq_range : q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq_range with rfl | rfl | rfl
  · rw [hcons 0, antiStateRec_zero]
    exact div_le_div_of_nonneg_right h0 (Real.sqrt_nonneg _)
  · exact (hcons 1).symm ▸ div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
  · exact (hcons 2).symm ▸ div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)

/-! ### 1. Counterexample to `1 / β` in `a₄, a₅` (Eq. (A.32), Eq. (A.34)) -/

/-- Concrete `N = 2`, `M = 1`, `d = 1` witness (`W = completeConsensus (Fin 2)`, `Â = 1`,
`Ĉ = (1/10) • 1`, `ρ = 0`, `β = 800`, `γ = 1/1000`, `t = 3`) satisfying every standing
hypothesis of `gradConsensusError_succ_le` while strictly refuting `1 / β` in place of `β` in
`a₄` and `a₅` (Eq. (A.32), Eq. (A.34)). -/
theorem eg_fin_inv_beta_counterexample :
    let W := Matrix.completeConsensus (Fin 2)
    let Ap : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Cp : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 / 10 : ℝ) • 1
    let bpi : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Chat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let bhat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let pSeq : ℕ → Fin 1 := fun _ ↦ 0
    let θInit : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let wInit : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))]
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let wstar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let γ : ℝ := 1 / 1000
    let Unorm : ℝ := 6
    let UinvNorm : ℝ := 4
    let Abar : ℝ := 1
    let Cbar : ℝ := 1 / 10
    ∃ (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
      (U Uinv : Matrix (Fin 1 ⊕ (Fin 2 × Fin 1)) (Fin 1 ⊕ (Fin 2 × Fin 1)) ℝ)
      (eig : Fin 1 ⊕ (Fin 2 × Fin 1) → ℝ),
      let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
      let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
      let β := dualStepRatio Ahat hC 0
      let α := (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue
      W ∈ doublyStochastic ℝ (Fin 2) ∧ consensusRate W < 1 ∧
      sampleAvgMat Ap = Ahat ∧ sampleAvgMat Cp = Chat ∧
      (∀ i, sampleAvgLocalVec bpi i = bhat i) ∧
      IsBoundedSampleDelay pSeq ∧
      centralPrimalGrad Ahat 0 θstar wstar = 0 ∧
      (∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0) ∧
      U * Uinv = 1 ∧ Uinv * U = 1 ∧
      Uinv * saddleMatrixG Ahat Chat 0 β * U = Matrix.diagonal eig ∧
      ‖U‖ ≤ Unorm ∧ ‖Uinv‖ ≤ UinvNorm ∧ γ * α ≤ 1 ∧
      ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ ≤ 1 - γ * α ∧
      (∀ p, ‖Ap p‖ ≤ Abar) ∧ (∀ p, ‖Cp p‖ ≤ Cbar) ∧
      let e := pdLyapunovVec W Ap Cp bpi 0 γ β pSeq θInit wInit θstar wstar Uinv
      (consensusRate W + γ * 0 / (1 : ℕ)) * delayedWindowMax e (2 * 1 + 1) 3 2 +
        (2 * (1 / β) * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ) * γ +
          0 * (1 + consensusRate W) / (1 : ℕ)) * delayedWindowMax e (2 * 1 + 1) 3 1 +
        (2 * (1 / β) * Abar * Real.sqrt ((2 : ℕ) + 1) * ((1 : ℕ) + 1) / (1 : ℕ) * Unorm *
          max Abar (Real.sqrt β * Cbar)) * γ * delayedWindowMax e (2 * 1 + 1) 3 0 <
        gradConsensusError W Ap Cp bpi 0 γ (β * γ) pSeq θInit wInit 4 := by
  intro W Ap Cp bpi Ahat Chat bhat pSeq θInit wInit θstar wstar γ Unorm UinvNorm Abar Cbar
  obtain ⟨hfr, hβ_eq, hα_eq, hdiag, hγα, heig_norm⟩ :=
    err_c_one_tenth_spectral (γ := γ) (by norm_num [γ]) (by norm_num [γ])
  obtain ⟨hsA, hsC, hsb, hbd, hcp, hcd⟩ := err_sample_hyps (1 / 10) 0
  refine ⟨hfr, errU₀, errUinv₀, _,
    completeConsensus_mem_doublyStochastic, consensusRate_completeConsensus_lt_one,
    hsA, hsC, hsb, hbd, hcp, hcd,
    errU₀_mul_errUinv₀, errUinv₀_mul_errU₀, hdiag,
    errU₀_norm_le.trans (by norm_num), errUinv₀_norm_le.trans (by norm_num),
    hγα, heig_norm,
    fun _ ↦ by simp [Ap, Abar],
    fun _ ↦ by simp [Cp, Cbar, norm_smul], ?_⟩
  dsimp only
  rw [hβ_eq]
  have hW_eq : W = errW (1 / 2) := errW_half_eq_completeConsensus.symm
  have hθ0_eq : θInit = antiVec 0 := antiVec_zero.symm
  have hw0_eq : wInit = antiVec 1 := (antiVec_eq_cons 1).symm
  have hθstar0 : θstar = 0 := rfl
  have hwstar0 : wstar = 0 := rfl
  have hbpi0 : bpi = 0 := by ext p i k; rfl
  have hAp_eq : Ap = fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  have hCp_eq : Cp = fun _ : Fin 1 ↦ (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  have hp_eq : pSeq = fun _ : ℕ ↦ (0 : Fin 1) := rfl
  set e := pdLyapunovVec W Ap Cp bpi 0 γ 800 pSeq θInit wInit θstar wstar errUinv₀
  have hconsW : consensusRate W = 0 := consensusRate_completeConsensus
  have hst1 : antiStateRec (1 / 2) (1 / 10) 0 (1 / 1000) 800 0 1 1 =
      (-(1 / 1000), 23 / 25, 1, -(1 / 10), 1, -(1 / 10)) := by
    rw [antiStateRec_succ, antiStateRec_zero]; dsimp
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hst2 : antiStateRec (1 / 2) (1 / 10) 0 (1 / 1000) 800 0 1 2 =
      (1 / 12500, 1057 / 1250, -(2 / 25), -(93 / 1000), 23 / 25, -(93 / 1000)) := by
    rw [antiStateRec_succ, hst1]; dsimp
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hst3 : antiStateRec (1 / 2) (1 / 10) 0 (1 / 1000) 800 0 1 3 =
      (93 / 1250000, 121565 / 156250, -(93 / 1250), -(1056 / 12500),
        1057 / 1250, -(1056 / 12500)) := by
    rw [antiStateRec_succ, hst2]; dsimp
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hst4 : (antiStateRec (1 / 2) (1 / 10) 0 (1 / 1000) 800 0 1 4).2.2.1 = -(2112 / 31250) := by
    rw [antiStateRec_succ, hst3]; dsimp; norm_num
  have hW₀_le : delayedWindowMax e (2 * 1 + 1) 3 0 ≤ Real.sqrt 2 / 40 := by
    refine delayedWindowMax_le_of_forall e (by omega) (by omega) fun q hlo hhi ↦ ?_
    have hq_range : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    have htrans : ∀ k, e (k + 1) 0 =
        (Real.sqrt 2 / 40) * |(antiStateRec (1 / 2) (1 / 10) 0 γ 800 0 1 k).2.1| := by
      intro k
      have he1 : errUinv₀ = (1 : ℝ) • errUinv₀ := (one_smul ℝ _).symm
      dsimp only [e]
      rw [pdLyapunovVec_zero, pdTransformedErrVec_def, hW_eq, hAp_eq, hCp_eq,
        hbpi0, hp_eq, hθ0_eq, hw0_eq, hθstar0, hwstar0, he1,
        norm_errUinv₀_pdIterErrVec_antiVec (1 / 2) (1 / 10) 0 γ 0 1 k zero_le_one, one_mul]
    rcases hq_range with rfl | rfl | rfl
    · rw [htrans 0, antiStateRec_zero]; norm_num
    · rw [htrans 1, hst1]; norm_num [abs_of_pos]
    · rw [htrans 2, hst2]; norm_num [abs_of_pos]
  have hW₁_le : delayedWindowMax e (2 * 1 + 1) 3 1 ≤ 1 / Real.sqrt 2 := by
    dsimp only [e]
    rw [hW_eq, hAp_eq, hCp_eq, hbpi0, hp_eq, hθ0_eq, hw0_eq, hθstar0, hwstar0]
    exact delayedWindowMax_consensus_le_inv_sqrt2 (1 / 2) (1 / 10) 0 γ 800 0 1 errUinv₀
      (by norm_num) (by rw [hst1]; norm_num) (by rw [hst2]; norm_num)
  have hW₀_nn : 0 ≤ delayedWindowMax e (2 * 1 + 1) 3 0 :=
    delayedWindowMax_nonneg e
      (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi 0 γ 800 pSeq θInit wInit θstar wstar
        errUinv₀ q i)
      _ _ _
  have hW₁_nn : 0 ≤ delayedWindowMax e (2 * 1 + 1) 3 1 :=
    delayedWindowMax_nonneg e
      (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi 0 γ 800 pSeq θInit wInit θstar wstar
        errUinv₀ q i)
      _ _ _
  have hsqrt2_lt : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 2 ^ 2)).trans_eq
      (Real.sqrt_sq zero_le_two)
  have hsqrt2_lt15 : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hsqrt3_lt : Real.sqrt ((2 : ℕ) + 1) < 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((2 : ℕ) : ℝ) + 1 < 2 ^ 2)).trans_eq
      (Real.sqrt_sq zero_le_two)
  have hsqrt800_lt : Real.sqrt 800 * Cbar ≤ 3 := by
    have h1 : Real.sqrt 800 * Cbar = Real.sqrt 8 := by
      dsimp only [Cbar]
      rw [show (800 : ℝ) = 8 * 10 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    rw [h1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmax_le : max Abar (Real.sqrt 800 * Cbar) ≤ 3 :=
    max_le (by norm_num [Abar]) hsqrt800_lt
  have hterm2 :
      (consensusRate W + γ * 0 / (1 : ℕ)) * delayedWindowMax e (2 * 1 + 1) 3 2 = 0 := by
    rw [hconsW]; ring
  have hterm1 :
      (2 * (1 / 800) * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ) * γ +
          0 * (1 + consensusRate W) / (1 : ℕ)) * delayedWindowMax e (2 * 1 + 1) 3 1 ≤
        1 / 1000 := by
    have hcoeff_nn :
        0 ≤ 2 * (1 / 800 : ℝ) * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ) * γ +
          0 * (1 + consensusRate W) / (1 : ℕ) := by
      positivity
    have hc_le :
        2 * (1 / 800 : ℝ) * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ) * γ +
          0 * (1 + consensusRate W) / (1 : ℕ) ≤ 1 / 100 := by
      have hs2_nn : 0 ≤ Real.sqrt (2 : ℕ) := Real.sqrt_nonneg _
      have h1 : Real.sqrt (2 : ℕ) < 2 := by simp [hsqrt2_lt]
      nlinarith [show (Abar : ℝ) = 1 from rfl, show (γ : ℝ) = 1 / 1000 from rfl]
    have hinv_s2 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [hW₁_le.trans hinv_s2]
  have hterm0 :
      (2 * (1 / 800) * Abar * Real.sqrt ((2 : ℕ) + 1) * ((1 : ℕ) + 1) / (1 : ℕ) * Unorm *
          max Abar (Real.sqrt 800 * Cbar)) * γ * delayedWindowMax e (2 * 1 + 1) 3 0 ≤
        1 / 1000 := by
    have hW0_20 : delayedWindowMax e (2 * 1 + 1) 3 0 ≤ 1 / 20 := by
      refine hW₀_le.trans ?_
      linarith [hsqrt2_lt]
    have hc_le :
        (2 * (1 / 800 : ℝ) * Abar * Real.sqrt ((2 : ℕ) + 1) * ((1 : ℕ) + 1) / (1 : ℕ) * Unorm *
          max Abar (Real.sqrt 800 * Cbar)) * γ ≤ 1 / 50 := by
      have hpos1 :
          0 ≤ (2 * (1 / 800 : ℝ) * Abar * Real.sqrt ((2 : ℕ) + 1) * ((1 : ℕ) + 1) / (1 : ℕ) *
            Unorm) := by positivity
      calc
        (2 * (1 / 800 : ℝ) * Abar * Real.sqrt ((2 : ℕ) + 1) * ((1 : ℕ) + 1) / (1 : ℕ) * Unorm *
            max Abar (Real.sqrt 800 * Cbar)) * γ
            ≤ (2 * (1 / 800 : ℝ) * Abar * 2 * ((1 : ℕ) + 1) / (1 : ℕ) * Unorm * 3) * γ := by
              gcongr
        _ ≤ 1 / 50 := by norm_num [Abar, Unorm, γ]
    have hc_nn :
        0 ≤ (2 * (1 / 800 : ℝ) * Abar * Real.sqrt ((2 : ℕ) + 1) * ((1 : ℕ) + 1) / (1 : ℕ) *
          Unorm * max Abar (Real.sqrt 800 * Cbar)) * γ := by
      have hm_nn : 0 ≤ max Abar (Real.sqrt 800 * Cbar) :=
        le_trans (by norm_num [Abar]) (le_max_left _ _)
      positivity
    nlinarith
  have hlhs : (4 : ℝ) / 100 <
      gradConsensusError W Ap Cp bpi 0 γ (800 * γ) pSeq θInit wInit 4 := by
    rw [hW_eq, hAp_eq, hCp_eq, hbpi0, hp_eq, hθ0_eq, hw0_eq, gradConsensusError_antiVec, hst4]
    rw [abs_of_neg (by norm_num), lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith only [hsqrt2_lt15]
  linarith

/-! ### 2. Counterexample to `2 (1 + λ) / M` in `a₆` (Eq. (A.32), Eq. (A.34)) -/

/-- Concrete `N = 2`, `M = 1`, `d = 1` witness (`W = errW (1 / 20)`, `λ = 9 / 10`, `Â = 1`,
`Ĉ = 1`, `ρ = 10`, `β = 88`, `t = 3`) satisfying every standing hypothesis of
`gradConsensusError_succ_le` and `pdLyapunovVec_succ_le` while strictly refuting `2 (1 + λ) / M`
in place of `ρ (1 + λ) / M` in `a₆` (Eq. (A.32), Eq. (A.34)). -/
theorem eg_fin_two_coeff_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (1 / 20 : ℝ) else 19 / 20
    let Ap : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Cp : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let bpi : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Chat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let bhat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let pSeq : ℕ → Fin 1 := fun _ ↦ 0
    let θInit : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))]
    let wInit : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let wstar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Abar : ℝ := 1
    let Cbar : ℝ := 1
    ∃ (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
      (U Uinv : Matrix (Fin 1 ⊕ (Fin 2 × Fin 1)) (Fin 1 ⊕ (Fin 2 × Fin 1)) ℝ)
      (eig : Fin 1 ⊕ (Fin 2 × Fin 1) → ℝ)
      (γ Unorm UinvNorm Gnorm Gbar : ℝ),
      let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
      let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
      let β := dualStepRatio Ahat hC 10
      let α := (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue
      0 < γ ∧ W ∈ doublyStochastic ℝ (Fin 2) ∧ consensusRate W < 1 ∧
      sampleAvgMat Ap = Ahat ∧ sampleAvgMat Cp = Chat ∧
      (∀ i, sampleAvgLocalVec bpi i = bhat i) ∧
      IsBoundedSampleDelay pSeq ∧
      centralPrimalGrad Ahat 10 θstar wstar = 0 ∧
      (∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0) ∧
      U * Uinv = 1 ∧ Uinv * U = 1 ∧
      Uinv * saddleMatrixG Ahat Chat 10 β * U = Matrix.diagonal eig ∧
      ‖U‖ ≤ Unorm ∧ ‖Uinv‖ ≤ UinvNorm ∧ γ * α ≤ 1 ∧
      ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ ≤ 1 - γ * α ∧
      ‖saddleMatrixG (N := 2) Ahat Chat 10 β‖ ≤ Gnorm ∧
      (∀ p, ‖saddleMatrixGp (N := 2) (Ap p) (Cp p) 10 β‖ ≤ Gbar) ∧
      (∀ p, ‖Ap p‖ ≤ Abar) ∧ (∀ p, ‖Cp p‖ ≤ Cbar) ∧
      let e := pdLyapunovVec W Ap Cp bpi 10 γ β pSeq θInit wInit θstar wstar Uinv
      (consensusRate W + γ * 10 / (1 : ℕ)) * delayedWindowMax e (2 * 1 + 1) 3 2 +
        (γ * delayCoeff5 Abar β 2 1 + 2 * (1 + consensusRate W) / (1 : ℕ)) *
          delayedWindowMax e (2 * 1 + 1) 3 1 +
        γ * delayCoeff4 Abar Cbar β Unorm 2 1 * delayedWindowMax e (2 * 1 + 1) 3 0 <
        gradConsensusError W Ap Cp bpi 10 γ (β * γ) pSeq θInit wInit 4 := by
  intro W Ap Cp bpi Ahat Chat bhat pSeq θInit wInit θstar wstar Abar Cbar
  have hCpos : Chat.PosDef := Matrix.PosDef.one
  have hfr : HasFullRankEmpiricalMatrices Ahat Chat :=
    (hasFullRankEmpiricalMatrices_iff Ahat Chat).mpr ⟨isUnit_one, hCpos⟩
  have hC_min : hCpos.isHermitian.minEigenvalue = 1 := Matrix.IsHermitian.minEigenvalue_one
  have hC_max : hCpos.isHermitian.maxEigenvalue = 1 := Matrix.IsHermitian.maxEigenvalue_one
  have hM_eq : Matrix.quadOverLin Ahat Chat = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [Ahat, Chat]
  have hM_max :
      (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.maxEigenvalue = 1 := by
    calc (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.maxEigenvalue
        = ‖Matrix.quadOverLin Ahat Chat‖ :=
          (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).l2_opNorm_eq_maxEigenvalue.symm
      _ = ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by rw [hM_eq]
      _ = Matrix.PosDef.one.posSemidef.isHermitian.maxEigenvalue :=
          Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue
      _ = 1 := Matrix.IsHermitian.maxEigenvalue_one
  have hM_min :
      (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.minEigenvalue = 1 := by
    rw [(Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.minEigenvalue_congr
      hM_eq Matrix.PosDef.one.isHermitian, Matrix.IsHermitian.minEigenvalue_one]
  have hβ_eq : dualStepRatio Ahat hCpos 10 = 88 := by
    rw [dualStepRatio_def, hM_max, hC_min]; norm_num
  obtain ⟨hα_pos, _, Unorm, UinvNorm, hU_pos, hUi_pos, hspec⟩ :=
    saddleMatrixG_isDiagonalizable_uniform hfr (by norm_num : (0 : ℝ) ≤ 10)
  obtain ⟨U, Uinv, eig, hUUinv, hUinvU, hdiag, hU, hUinv, heig_bd⟩ := hspec 2
  set α : ℝ :=
    (8 / 9 : ℝ) * (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.minEigenvalue
  set σmax : ℝ := 8 * (hCpos.isHermitian.maxEigenvalue / hCpos.isHermitian.minEigenvalue) *
    (10 + (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.maxEigenvalue)
  have hσmax_eq : σmax = 88 := by
    dsimp only [σmax]; rw [hC_max, hC_min, hM_max]; norm_num
  set β : ℝ := dualStepRatio Ahat hCpos 10
  set a₄ : ℝ := delayCoeff4 Abar Cbar β Unorm 2 1
  have ha₄_nn : 0 ≤ a₄ := by
    dsimp only [a₄]; rw [delayCoeff4_def]; positivity
  set γ : ℝ := min (1 / 10 ^ 6 : ℝ) (min (1 / 88) (1 / (10 * a₄ * UinvNorm + 1)))
  have hγ_pos : 0 < γ := by positivity
  have hγ_le_1e6 : γ ≤ 1 / 10 ^ 6 := min_le_left _ _
  have hγ_le_88 : γ ≤ 1 / 88 := (min_le_right _ _).trans (min_le_left _ _)
  have hγσ : γ * σmax ≤ 1 := by rw [hσmax_eq]; linarith only [hγ_le_88]
  have hγα : γ * α ≤ 1 := by
    have h1 : α = 8 / 9 := by dsimp only [α]; rw [hM_min]; norm_num
    rw [h1]; linarith only [hγ_le_88]
  have heig_norm := norm_one_sub_smul_diagonal_le heig_bd hα_pos.le hγ_pos.le hγσ
  have hW_eq : W = errW (1 / 20) := by
    rw [errW_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 2) :=
    hW_eq ▸ errW_mem_doublyStochastic (by norm_num) (by norm_num)
  have hconsW : consensusRate W = 9 / 10 := by
    rw [hW_eq, consensusRate_errW]; norm_num
  have hconsW_lt : consensusRate W < 1 := by rw [hconsW]; norm_num
  set Gnorm : ℝ := ‖saddleMatrixG (N := 2) Ahat Chat 10 β‖
  set Gbar : ℝ := ‖saddleMatrixGp (N := 2) Ahat Chat 10 β‖
  obtain ⟨hsA, hsC, hsb, hbd, hcp, hcd⟩ := err_sample_hyps 1 10
  have hsC' : sampleAvgMat Cp = Chat := by
    dsimp only [Cp, Chat]; simpa only [one_smul] using hsC
  have hcd' : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0 := by
    dsimp only [Ahat, Chat, bhat, θstar, wstar]; simpa only [one_smul] using hcd
  refine ⟨hfr, U, Uinv, eig, γ, Unorm, UinvNorm, Gnorm, Gbar,
    hγ_pos, hW_ds, hconsW_lt, hsA, hsC', hsb, hbd, hcp, hcd',
    hUUinv, hUinvU, hdiag, hU, hUinv, hγα, heig_norm, le_rfl,
    fun _ ↦ le_rfl,
    fun _ ↦ by simp [Ap, Abar],
    fun _ ↦ by simp [Cp, Cbar], ?_⟩
  dsimp only
  change (consensusRate W + γ * 10 / (1 : ℕ)) *
      delayedWindowMax (pdLyapunovVec W Ap Cp bpi 10 γ β pSeq θInit wInit θstar wstar Uinv)
        (2 * 1 + 1) 3 2 +
      (γ * delayCoeff5 Abar β 2 1 + 2 * (1 + consensusRate W) / (1 : ℕ)) *
        delayedWindowMax (pdLyapunovVec W Ap Cp bpi 10 γ β pSeq θInit wInit θstar wstar Uinv)
          (2 * 1 + 1) 3 1 +
      γ * delayCoeff4 Abar Cbar β Unorm 2 1 *
        delayedWindowMax (pdLyapunovVec W Ap Cp bpi 10 γ β pSeq θInit wInit θstar wstar Uinv)
          (2 * 1 + 1) 3 0 <
    gradConsensusError W Ap Cp bpi 10 γ (β * γ) pSeq θInit wInit 4
  rw [show β = 88 from hβ_eq]
  have hCp_eq : Cp = fun _ : Fin 1 ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    funext _; simp [Cp]
  have hAp_eq : Ap = fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  have hbpi0 : bpi = 0 := by ext p i k; rfl
  have hp_eq : pSeq = fun _ : ℕ ↦ (0 : Fin 1) := rfl
  have hθ0_eq : θInit = antiVec 1 := (antiVec_eq_cons 1).symm
  have hw0_eq : wInit = antiVec 0 := antiVec_zero.symm
  have hθstar0 : θstar = 0 := rfl
  have hwstar0 : wstar = 0 := rfl
  obtain ⟨hst1, hst2, _, hst3_s, hst4_s⟩ := antiStateRec_case2 γ
  have hγ_nonneg : 0 ≤ γ := hγ_pos.le
  have hγ_sq : γ ^ 2 ≤ γ / 10 ^ 6 := by nlinarith only [hγ_le_1e6, hγ_nonneg]
  have hγ_cu : γ ^ 3 ≤ γ / 10 ^ 12 := by nlinarith only [hγ_sq, hγ_le_1e6, hγ_nonneg]
  set e := pdLyapunovVec W Ap Cp bpi 10 γ 88 pSeq θInit wInit θstar wstar Uinv
  have hW₀_le : delayedWindowMax e (2 * 1 + 1) 3 0 ≤ UinvNorm * (10 * γ) := by
    refine delayedWindowMax_le_of_forall e (by omega) (by omega) fun q hlo hhi ↦ ?_
    have hq_range : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    have hv_le : ∀ k, e (k + 1) 0 ≤
        UinvNorm * (|(antiStateRec (1 / 20) 1 10 γ 88 1 0 k).2.1| / Real.sqrt 88) := by
      intro k
      dsimp only [e]
      rw [pdLyapunovVec_zero, pdTransformedErrVec_def, hW_eq, hAp_eq, hCp_eq,
        hbpi0, hp_eq, hθ0_eq, hw0_eq]
      have hop :=
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Uinv).le_opNorm
          (pdIterErrVec (errW (1 / 20)) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ (1 : ℝ) • 1)
            0 10 γ 88 (fun _ ↦ (0 : Fin 1)) (antiVec 1) (antiVec 0) θstar wstar (k + 1))
      rw [← Matrix.l2_opNorm_def] at hop
      change ‖Uinv.toEuclideanLin _‖ ≤ ‖Uinv‖ * ‖pdIterErrVec _ _ _ _ _ _ _ _ _ _ _ _ _‖ at hop
      rw [hθstar0, hwstar0,
        norm_pdIterErrVec_antiVec (1 / 20) 1 10 γ (by norm_num) 1 0 k] at hop
      exact hop.trans (mul_le_mul_of_nonneg_right hUinv (by positivity))
    have hsqrt88_ge : 9 ≤ Real.sqrt 88 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
      exact Real.sqrt_le_sqrt (by norm_num)
    rcases hq_range with rfl | rfl | rfl
    · refine (hv_le 0).trans ?_
      rw [antiStateRec_zero]; norm_num; positivity
    · refine (hv_le 1).trans ?_
      rw [hst1]; dsimp only
      rw [abs_of_nonneg (by positivity)]
      have hdiv : 88 * γ / Real.sqrt 88 ≤ 10 * γ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hsqrt88_ge, hγ_pos]
      exact mul_le_mul_of_nonneg_left hdiv hUi_pos.le
    · refine (hv_le 2).trans ?_
      rw [hst2]; dsimp only
      have hγ_sq_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
      have habs : |(44 / 5 : ℝ) * γ - 8624 * γ ^ 2| ≤ 10 * γ := by
        rw [abs_le]; constructor <;> linarith only [hγ_le_1e6, hγ_sq, hγ_nonneg, hγ_sq_nn]
      have hdiv : |(44 / 5 : ℝ) * γ - 8624 * γ ^ 2| / Real.sqrt 88 ≤ 10 * γ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hsqrt88_ge, habs, hγ_nonneg]
      exact mul_le_mul_of_nonneg_left hdiv hUi_pos.le
  have hW₁_le : delayedWindowMax e (2 * 1 + 1) 3 1 ≤ 1 / Real.sqrt 2 := by
    dsimp only [e]
    rw [hW_eq, hAp_eq, hCp_eq, hbpi0, hp_eq, hθ0_eq, hw0_eq, hθstar0, hwstar0]
    refine delayedWindowMax_consensus_le_inv_sqrt2 (1 / 20) 1 10 γ 88 1 0 Uinv
      (by norm_num) ?_ ?_
    · rw [hst1]; dsimp only; rw [abs_le]; constructor <;> linarith only [hγ_le_1e6, hγ_nonneg]
    · rw [hst2]; dsimp only
      have hγ_sq_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
      rw [abs_le]; constructor <;> linarith only [hγ_le_1e6, hγ_sq, hγ_nonneg, hγ_sq_nn]
  have hW₂_le : delayedWindowMax e (2 * 1 + 1) 3 2 ≤ 43 / Real.sqrt 2 := by
    refine delayedWindowMax_le_of_forall e (by omega) (by omega) fun q hlo hhi ↦ ?_
    have hq_range : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    have hgrad : ∀ k, e k 2 =
        |(antiStateRec (1 / 20) 1 10 γ 88 1 0 k).2.2.1| / Real.sqrt 2 := fun k ↦ by
      dsimp only [e]
      rw [pdLyapunovVec_two, hW_eq, hAp_eq, hCp_eq, hbpi0, hp_eq, hθ0_eq, hw0_eq,
        gradConsensusError_antiVec]
    rcases hq_range with rfl | rfl | rfl
    · rw [hgrad 1, hst1]; dsimp only
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    · rw [hgrad 2, hst2]; dsimp only
      have habs : |-28 - 12 * γ| ≤ 43 := by
        rw [abs_le]; constructor <;> linarith only [hγ_le_1e6, hγ_nonneg]
      exact div_le_div_of_nonneg_right habs (Real.sqrt_nonneg _)
    · rw [hgrad 3, hst3_s]
      have hγ_sq_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
      have habs : |(423 / 10 : ℝ) + (2008 / 5) * γ - 8504 * γ ^ 2| ≤ 43 := by
        rw [abs_le]; constructor <;> linarith only [hγ_le_1e6, hγ_sq, hγ_nonneg, hγ_sq_nn]
      exact div_le_div_of_nonneg_right habs (Real.sqrt_nonneg _)
  have hW₁_nn : 0 ≤ delayedWindowMax e (2 * 1 + 1) 3 1 :=
    delayedWindowMax_nonneg e
      (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi 10 γ 88 pSeq θInit wInit θstar wstar Uinv q i)
      _ _ _
  have hW₂_nn : 0 ≤ delayedWindowMax e (2 * 1 + 1) 3 2 :=
    delayedWindowMax_nonneg e
      (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi 10 γ 88 pSeq θInit wInit θstar wstar Uinv q i)
      _ _ _
  have hterm0 : γ * a₄ * delayedWindowMax e (2 * 1 + 1) 3 0 ≤ 1 / 10 ^ 6 := by
    have hprod : γ * (10 * a₄ * UinvNorm + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hprod1 : γ * (10 * a₄ * UinvNorm) ≤ 1 := by linarith only [hprod, hγ_nonneg]
    have hmul : γ * a₄ * (UinvNorm * (10 * γ)) ≤ γ := by
      have hid : γ * a₄ * (UinvNorm * (10 * γ)) = γ * (γ * (10 * a₄ * UinvNorm)) := by ring
      rw [hid]
      nlinarith only [hprod1, hγ_nonneg]
    calc γ * a₄ * delayedWindowMax e (2 * 1 + 1) 3 0
        ≤ γ * a₄ * (UinvNorm * (10 * γ)) := mul_le_mul_of_nonneg_left hW₀_le (by positivity)
      _ ≤ γ := hmul
      _ ≤ 1 / 10 ^ 6 := hγ_le_1e6
  have hterm1 :
      (γ * delayCoeff5 Abar 88 2 1 + 2 * (1 + consensusRate W) / (1 : ℕ)) *
          delayedWindowMax e (2 * 1 + 1) 3 1 ≤
        (19 / 5 + 1 / 100) / Real.sqrt 2 := by
    rw [hconsW, delayCoeff5_def]
    have hsqrt2_lt : Real.sqrt (2 : ℕ) < 2 :=
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((2 : ℕ) : ℝ) < 2 ^ 2)).trans_eq
        (Real.sqrt_sq zero_le_two)
    have hc_le :
        γ * (2 * 88 * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ)) +
          2 * (1 + 9 / 10) / (1 : ℕ) ≤ 19 / 5 + 1 / 100 := by
      have h1 : 2 * 88 * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ) ≤ 1000 := by
        have hAbar1 : (Abar : ℝ) = 1 := rfl
        have hrew : 2 * 88 * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ) =
            352 * Real.sqrt (2 : ℕ) := by
          rw [hAbar1]; norm_num
        rw [hrew]
        linarith only [hsqrt2_lt]
      have h1' :
          0 ≤ 2 * 88 * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ) := by
        positivity
      rw [Nat.cast_one]
      nlinarith only [h1, h1', hγ_le_1e6, hγ_nonneg]
    have h1 :
        0 ≤ γ * (2 * 88 * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ)) +
          2 * (1 + 9 / 10) / (1 : ℕ) := by positivity
    calc (γ * (2 * 88 * Abar ^ 2 * ((1 : ℕ) + 1) * Real.sqrt (2 : ℕ) / (1 : ℕ)) +
            2 * (1 + 9 / 10) / (1 : ℕ)) * delayedWindowMax e (2 * 1 + 1) 3 1
        ≤ (19 / 5 + 1 / 100) * (1 / Real.sqrt 2) := mul_le_mul hc_le hW₁_le hW₁_nn (by norm_num)
      _ = (19 / 5 + 1 / 100) / Real.sqrt 2 := by ring
  have hterm2 :
      (consensusRate W + γ * 10 / (1 : ℕ)) * delayedWindowMax e (2 * 1 + 1) 3 2 ≤
        (9 / 10 + 1 / 1000) * 43 / Real.sqrt 2 := by
    rw [hconsW]
    have hc_le : (9 / 10 : ℝ) + γ * 10 / (1 : ℕ) ≤ 9 / 10 + 1 / 1000 := by
      rw [Nat.cast_one]; linarith only [hγ_le_1e6]
    calc ((9 / 10 : ℝ) + γ * 10 / (1 : ℕ)) * delayedWindowMax e (2 * 1 + 1) 3 2
        ≤ (9 / 10 + 1 / 1000) * (43 / Real.sqrt 2) := mul_le_mul hc_le hW₂_le hW₂_nn (by norm_num)
      _ = (9 / 10 + 1 / 1000) * 43 / Real.sqrt 2 := by ring
  have hlhs : 53 / Real.sqrt 2 ≤
      gradConsensusError W Ap Cp bpi 10 γ (88 * γ) pSeq θInit wInit 4 := by
    rw [hW_eq, hAp_eq, hCp_eq, hbpi0, hp_eq, hθ0_eq, hw0_eq, gradConsensusError_antiVec, hst4_s]
    have hγ_sq_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
    have hγ_cu_nn : 0 ≤ γ ^ 3 := pow_nonneg hγ_nonneg 3
    have hneg : -(2673 / 50 : ℝ) - (35404 / 25) * γ + (29456 / 5) * γ ^ 2 +
        845008 * γ ^ 3 ≤ -53 := by
      linarith only [hγ_le_1e6, hγ_sq, hγ_cu, hγ_nonneg, hγ_sq_nn, hγ_cu_nn]
    have habs : (53 : ℝ) ≤
        |-(2673 / 50 : ℝ) - (35404 / 25) * γ + (29456 / 5) * γ ^ 2 + 845008 * γ ^ 3| :=
      le_trans (by linarith only [hneg]) (neg_le_abs _)
    exact div_le_div_of_nonneg_right habs (Real.sqrt_nonneg _)
  have hgap : (9 / 10 + 1 / 1000) * 43 / Real.sqrt 2 +
      (19 / 5 + 1 / 100) / Real.sqrt 2 + 1 / 10 ^ 6 < 53 / Real.sqrt 2 := by
    have hsqrt2_lt : Real.sqrt 2 < 2 :=
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 2 ^ 2)).trans_eq
        (Real.sqrt_sq zero_le_two)
    have h1 : (1 / 10 ^ 6 : ℝ) < 1 / Real.sqrt 2 :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) (by linarith only [hsqrt2_lt])
    have h2 : ((9 / 10 + 1 / 1000) * 43 + (19 / 5 + 1 / 100) + 1) / Real.sqrt 2 <
        53 / Real.sqrt 2 :=
      div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    linarith only [h1, h2, show ((9 / 10 + 1 / 1000) * 43 + (19 / 5 + 1 / 100) + 1 : ℝ) /
        Real.sqrt 2 =
      (9 / 10 + 1 / 1000) * 43 / Real.sqrt 2 +
        (19 / 5 + 1 / 100) / Real.sqrt 2 + 1 / Real.sqrt 2 by ring]
  have ha₄_eq : delayCoeff4 Abar Cbar 88 Unorm 2 1 = a₄ := by rw [← hβ_eq]
  rw [ha₄_eq]
  linarith only [hterm0, hterm1, hterm2, hlhs, hgap]

/-! ### 3. Counterexample to `‖U‖` vs `‖U⁻¹‖` in `Q(γ) 0 1` (Eq. (A.34)) -/

/-- Concrete `N = 2`, `M = 1`, `d = 1` witness (`W = errW (9 / 10)`, `λ = 4 / 5`, `Â = 1`,
`Ĉ = (1/10) • 1`, `ρ = 0`, `β = 800`, `γ = 1 / 10^6`, `U = (1/100) • errU₀`,
`Uinv = 100 • errUinv₀`, `t = 3`) satisfying every standing hypothesis of
`norm_transformedErrVec_succ_le` and `pdLyapunovVec_succ_le` while strictly refuting `‖U‖` in
place of `‖U⁻¹‖` in entry `(0, 1)` of `Q(γ)` (Eq. (A.34)). -/
theorem defq_Unorm_vs_UinvNorm_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (9 / 10 : ℝ) else 1 / 10
    let Ap : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Cp : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 / 10 : ℝ) • 1
    let bpi : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Chat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let bhat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let pSeq : ℕ → Fin 1 := fun _ ↦ 0
    let θInit : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))]
    let wInit : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let wstar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let γ : ℝ := 1 / 10 ^ 6
    let Unorm : ℝ := 1 / 25
    let UinvNorm : ℝ := 100
    let Gnorm : ℝ := 120
    let Gbar : ℝ := 120
    let Abar : ℝ := 1
    let Cbar : ℝ := 1 / 10
    ∃ (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
      (U Uinv : Matrix (Fin 1 ⊕ (Fin 2 × Fin 1)) (Fin 1 ⊕ (Fin 2 × Fin 1)) ℝ)
      (eig : Fin 1 ⊕ (Fin 2 × Fin 1) → ℝ),
      let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
      let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
      let β := dualStepRatio Ahat hC 0
      let α := (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue
      W ∈ doublyStochastic ℝ (Fin 2) ∧ consensusRate W < 1 ∧
      sampleAvgMat Ap = Ahat ∧ sampleAvgMat Cp = Chat ∧
      (∀ i, sampleAvgLocalVec bpi i = bhat i) ∧
      IsBoundedSampleDelay pSeq ∧
      centralPrimalGrad Ahat 0 θstar wstar = 0 ∧
      (∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0) ∧
      U * Uinv = 1 ∧ Uinv * U = 1 ∧
      Uinv * saddleMatrixG Ahat Chat 0 β * U = Matrix.diagonal eig ∧
      ‖U‖ ≤ Unorm ∧ ‖Uinv‖ ≤ UinvNorm ∧ γ * α ≤ 1 ∧
      ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ ≤ 1 - γ * α ∧
      ‖saddleMatrixG (N := 2) Ahat Chat 0 β‖ ≤ Gnorm ∧
      (∀ p, ‖saddleMatrixGp (N := 2) (Ap p) (Cp p) 0 β‖ ≤ Gbar) ∧
      (∀ p, ‖Ap p‖ ≤ Abar) ∧ (∀ p, ‖Cp p‖ ≤ Cbar) ∧
      let e := pdLyapunovVec W Ap Cp bpi 0 γ β pSeq θInit wInit θstar wstar Uinv
      ((1 - γ * α) + γ ^ 2 * delayCoeff1 Gnorm Gbar Unorm UinvNorm 1) *
          delayedWindowMax e (2 * 1 + 1) 3 0 +
        (γ * delayCoeff2 Abar β Unorm 0 2 +
          γ ^ 2 * delayCoeff3 Gbar Abar β Unorm 0 2 1) *
          delayedWindowMax e (2 * 1 + 1) 3 1 <
        ‖pdTransformedErrVec W Ap Cp bpi 0 γ β pSeq θInit wInit θstar wstar Uinv 4‖ := by
  intro W Ap Cp bpi Ahat Chat bhat pSeq θInit wInit θstar wstar γ Unorm UinvNorm
    Gnorm Gbar Abar Cbar
  obtain ⟨hfr, hβ_eq, hα_eq, hdiag₀, hγα, heig_norm⟩ :=
    err_c_one_tenth_spectral (γ := γ) (by norm_num [γ]) (by norm_num [γ])
  set U : Matrix (Fin 1 ⊕ (Fin 2 × Fin 1)) (Fin 1 ⊕ (Fin 2 × Fin 1)) ℝ :=
    (1 / 100 : ℝ) • errU₀
  set Uinv : Matrix (Fin 1 ⊕ (Fin 2 × Fin 1)) (Fin 1 ⊕ (Fin 2 × Fin 1)) ℝ :=
    (100 : ℝ) • errUinv₀
  have hUUinv : U * Uinv = 1 := by
    dsimp only [U, Uinv]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, errU₀_mul_errUinv₀]
    norm_num
  have hUinvU : Uinv * U = 1 := by
    dsimp only [U, Uinv]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, errUinv₀_mul_errU₀]
    norm_num
  let eig : Fin 1 ⊕ (Fin 2 × Fin 1) → ℝ := fun idx ↦
    match idx with
    | Sum.inl _ => (4 + 2 * Real.sqrt 2) / (1 / 10 : ℝ)
    | Sum.inr (0, _) => (4 - 2 * Real.sqrt 2) / (1 / 10 : ℝ)
    | Sum.inr (1, _) => 8 / (1 / 10 : ℝ)
  have hdiag :
      Uinv * saddleMatrixG (N := 2) Ahat Chat 0
          (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 0) * U =
        Matrix.diagonal eig := by
    dsimp only [U, Uinv]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (100 : ℝ) * (1 / 100) = 1 by norm_num, one_smul]
    exact hdiag₀
  have hU_norm : ‖U‖ ≤ Unorm := by
    dsimp only [U, Unorm]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left errU₀_norm_le (by norm_num)).trans (by norm_num)
  have hUinv_norm : ‖Uinv‖ ≤ UinvNorm := by
    dsimp only [Uinv, UinvNorm]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left errUinv₀_norm_le (by norm_num)).trans (by norm_num)
  have hG_norm : ‖saddleMatrixG (N := 2) Ahat Chat 0
      (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 0)‖ ≤
      Gnorm := by
    rw [hβ_eq]
    have h := err_Gnorm_le_twelve (c := 1 / 10) (by norm_num)
    rw [show (8 / (1 / 10 : ℝ) ^ 2) = 800 by norm_num,
      show (12 / (1 / 10 : ℝ)) = Gnorm by norm_num [Gnorm]] at h
    simpa [Ahat, Chat] using h
  have hGp_norm : ∀ p : Fin 1, ‖saddleMatrixGp (N := 2) (Ap p) (Cp p) 0
      (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 0)‖ ≤
      Gbar := by
    intro p
    have heq : saddleMatrixGp (N := 2) (Ap p) (Cp p) 0
          (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 0) =
        saddleMatrixG (N := 2) Ahat Chat 0
          (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 0) := by
      ext i j
      rcases i with k | ⟨i, k⟩ <;> rcases j with l | ⟨j, l⟩ <;>
        simp [Ap, Cp, Ahat, Chat]
    rw [heq]; exact hG_norm
  have hW_eq : W = errW (9 / 10) := by
    rw [errW_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 2) :=
    hW_eq ▸ errW_mem_doublyStochastic (by norm_num) (by norm_num)
  have hconsW_lt : consensusRate W < 1 := by
    rw [hW_eq, consensusRate_errW]; norm_num
  obtain ⟨hsA, hsC, hsb, hbd, hcp, hcd⟩ := err_sample_hyps (1 / 10) 0
  refine ⟨hfr, U, Uinv, eig, hW_ds, hconsW_lt, hsA, hsC, hsb, hbd, hcp, hcd,
    hUUinv, hUinvU, hdiag, hU_norm, hUinv_norm, hγα, heig_norm, hG_norm, hGp_norm,
    fun _ ↦ by simp [Ap, Abar],
    fun _ ↦ by simp [Cp, Cbar, norm_smul], ?_⟩
  dsimp only
  rw [hβ_eq, hα_eq]
  have hAp_eq : Ap = fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  have hCp_eq : Cp = fun _ : Fin 1 ↦ (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  have hbpi0 : bpi = 0 := by ext p i k; rfl
  have hp_eq : pSeq = fun _ : ℕ ↦ (0 : Fin 1) := rfl
  have hθ0_eq : θInit = antiVec 1 := (antiVec_eq_cons 1).symm
  have hw0_eq : wInit = antiVec 0 := antiVec_zero.symm
  have hθstar0 : θstar = 0 := rfl
  have hwstar0 : wstar = 0 := rfl
  obtain ⟨hst1_1, hst1_2, hst2_1, hst2_2, hst3_2⟩ := antiStateRec_case3
  set e := pdLyapunovVec W Ap Cp bpi 0 γ 800 pSeq θInit wInit θstar wstar Uinv
  have htrans_eq : ∀ k,
      ‖pdTransformedErrVec W Ap Cp bpi 0 γ 800 pSeq θInit wInit θstar wstar Uinv (k + 1)‖ =
        (5 / 2 : ℝ) * Real.sqrt 2 * |(antiStateRec (9 / 10) (1 / 10) 0 γ 800 1 0 k).2.1| := by
    intro k
    rw [pdTransformedErrVec_def, hW_eq, hAp_eq, hCp_eq, hbpi0, hp_eq, hθ0_eq, hw0_eq,
      hθstar0, hwstar0]
    dsimp only [Uinv]
    rw [norm_errUinv₀_pdIterErrVec_antiVec (9 / 10) (1 / 10) 0 γ 1 0 k (by norm_num)]
    ring
  have hW₀_le : delayedWindowMax e (2 * 1 + 1) 3 0 ≤
      (5 / 2 : ℝ) * Real.sqrt 2 * (144 / 10 ^ 5) := by
    refine delayedWindowMax_le_of_forall e (by omega) (by omega) fun q hlo hhi ↦ ?_
    have hq_range : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    have he0 : ∀ k, e (k + 1) 0 =
        (5 / 2 : ℝ) * Real.sqrt 2 * |(antiStateRec (9 / 10) (1 / 10) 0 γ 800 1 0 k).2.1| := by
      intro k
      dsimp only [e]
      rw [pdLyapunovVec_zero, htrans_eq k]
    rcases hq_range with rfl | rfl | rfl
    · rw [he0 0, antiStateRec_zero]; dsimp only; norm_num
    · rw [he0 1, hst1_2, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    · rw [he0 2, hst2_2, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hW₁_le : delayedWindowMax e (2 * 1 + 1) 3 1 ≤ 1 / Real.sqrt 2 := by
    dsimp only [e]
    rw [hW_eq, hAp_eq, hCp_eq, hbpi0, hp_eq, hθ0_eq, hw0_eq, hθstar0, hwstar0]
    exact delayedWindowMax_consensus_le_inv_sqrt2 (9 / 10) (1 / 10) 0 γ 800 1 0 Uinv
      (by norm_num) (by rw [hst1_1]; norm_num)
      (by rw [hst2_1, abs_of_pos (by norm_num)]; norm_num)
  have hW₀_nn : 0 ≤ delayedWindowMax e (2 * 1 + 1) 3 0 :=
    delayedWindowMax_nonneg e
      (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi 0 γ 800 pSeq θInit wInit θstar wstar Uinv q i)
      _ _ _
  have hq00_le : (1 - γ * (80 / 9 : ℝ)) + γ ^ 2 * delayCoeff1 Gnorm Gbar Unorm UinvNorm 1 ≤ 1 := by
    rw [delayCoeff1_def]
    norm_num [γ, Gnorm, Gbar, Unorm, UinvNorm]
  have hterm0 :
      ((1 - γ * (80 / 9 : ℝ)) + γ ^ 2 * delayCoeff1 Gnorm Gbar Unorm UinvNorm 1) *
          delayedWindowMax e (2 * 1 + 1) 3 0 ≤
        (5 / 2 : ℝ) * Real.sqrt 2 * (144 / 10 ^ 5) :=
    (mul_le_mul hq00_le hW₀_le hW₀_nn zero_le_one).trans (by rw [one_mul])
  have hq01_eq :
      γ * delayCoeff2 Abar 800 Unorm 0 2 +
        γ ^ 2 * delayCoeff3 Gbar Abar 800 Unorm 0 2 1 =
      γ * Unorm * (1 + γ * Gbar) * 40 * Real.sqrt 2 := by
    rw [delayCoeff2_def, delayCoeff3_def]
    have hsqrt1600 : Real.sqrt (800 * ((2 : ℕ) : ℝ)) = 40 := by
      rw [Nat.cast_two, show (800 * 2 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt1600, Nat.cast_one, Nat.cast_two]
    ring
  have hq01_nn :
      0 ≤ γ * delayCoeff2 Abar 800 Unorm 0 2 +
        γ ^ 2 * delayCoeff3 Gbar Abar 800 Unorm 0 2 1 := by
    rw [hq01_eq]; positivity
  have hterm1 :
      (γ * delayCoeff2 Abar 800 Unorm 0 2 +
          γ ^ 2 * delayCoeff3 Gbar Abar 800 Unorm 0 2 1) *
          delayedWindowMax e (2 * 1 + 1) 3 1 ≤
        3 / 10 ^ 6 := by
    calc (γ * delayCoeff2 Abar 800 Unorm 0 2 +
            γ ^ 2 * delayCoeff3 Gbar Abar 800 Unorm 0 2 1) *
            delayedWindowMax e (2 * 1 + 1) 3 1
        ≤ (γ * Unorm * (1 + γ * Gbar) * 40 * Real.sqrt 2) * (1 / Real.sqrt 2) := by
            rw [← hq01_eq]
            exact mul_le_mul_of_nonneg_left hW₁_le hq01_nn
      _ = γ * Unorm * (1 + γ * Gbar) * 40 := by
            have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hs]
      _ ≤ 3 / 10 ^ 6 := by norm_num [γ, Unorm, Gbar]
  have hlhs : (5 / 2 : ℝ) * Real.sqrt 2 * (195 / 10 ^ 5) ≤
      ‖pdTransformedErrVec W Ap Cp bpi 0 γ 800 pSeq θInit wInit θstar wstar Uinv 4‖ := by
    rw [htrans_eq 3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hst3_2.trans (le_abs_self _)
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith [hterm0, hterm1, hlhs, hsqrt2_gt1]

end Papers.arxiv_1806_00877
