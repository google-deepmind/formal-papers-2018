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

public import Papers.arxiv_1806_00877.Algorithm
public import Papers.arxiv_1806_00877.DelayedSystem
public import Papers.arxiv_1806_00877.SaddleMatrix

/-!
# Primal-Dual Error Recursion and Coupled Lyapunov Delay Bounds (`arXiv:1806.00877v4`)

Formalizes the main Lyapunov inequality system for `PD-DistIAG` in Appendix A of
`arXiv:1806.00877v4`, proved under standard Lean axioms and parameterized over an arbitrary
spectral diagonalization `(U, Uinv, eig)` of the saddle matrix `G`:

1. **Error and gradient vectors**: `pdErrVec`, `pdIterErrVec` (`\underline{v}(t)`),
   `pdCentralGradVec` (`\underline{h}(t)`), `pdAlgoGradVec` (`\underline{g}(t)`),
   `pdTransformedErrVec` (`\hat{\underline{v}}(t)`), and `pdLyapunovVec`.
2. **Error recursion and gradient-difference telescoping**: `pdIterErrVec_succ_eq`
   (Eq. (A.12)) and `gradDiff_eq_sum_saddleMatrixGp_add_residual`
   (Eq. (A.15), Eq. (A.21)).
3. **Coupled `3 × 3` delayed Lyapunov bounds (first two components)**:
   `norm_transformedErrVec_succ_le` (Eq. (A.22)) and `consensusError_succ_le`
   (Eq. (A.24)). See `Papers/arxiv_1806_00877/LyapunovSystem.lean` for
   `gradConsensusError_succ_le` (Eq. (A.32)) and `pdLyapunovVec_succ_le`
   (Eq. (A.33)).

## Main declarations

- `Papers.arxiv_1806_00877.pdErrVec`, `pdIterErrVec`, `pdCentralGradVec`, `pdAlgoGradVec`,
  `pdTransformedErrVec`, `pdLyapunovVec`, `norm_pdErrVec_sq`, `norm_kronIdMap_le`.
- `Papers.arxiv_1806_00877.pdIterErrVec_succ_eq`,
  `Papers.arxiv_1806_00877.gradDiff_eq_sum_saddleMatrixGp_add_residual`.
- `Papers.arxiv_1806_00877.norm_transformedErrVec_succ_le`,
  `Papers.arxiv_1806_00877.consensusError_succ_le`.

## Source correspondence

- `append_betterProof_typo.tex`: Eq. (A.5) (`pdIterErrVec`,
  `pdCentralGradVec`, `pdAlgoGradVec`), Eq. (A.10) (`pdLyapunovVec`),
  Eq. (A.12) (`pdIterErrVec_succ_eq`), Eq. (A.15) and
  Eq. (A.21) (`gradDiff_eq_sum_saddleMatrixGp_add_residual`), Eq. (A.22)
  (`norm_transformedErrVec_succ_le`), Eq. (A.24) (`consensusError_succ_le`).

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) for documented statement
discrepancies in `arXiv:1806.00877v4` (specifically the dual step-size scaling `β` vs `1 / β`,
`‖U⁻¹‖` vs `‖U‖` in entry `(0, 1)`, and `ρ (1 + λ) / M` vs `2 (1 + λ) / M` in entry `(2, 1)` of
`Q(γ)`).
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Primal-Dual Error Vectors, Gradient Surrogates & Lyapunov Vector -/

/-- Stacked primal-dual error vector `(θ - θ⋆, (β N)^{-1/2} (w_i - w_i⋆))` in
`EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d))`. -/
noncomputable def pdErrVec {N d : ℕ}
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) :=
  blockVec (θ - θstar) (fun i ↦ (Real.sqrt (β * N))⁻¹ • (w i - wstar i))

theorem pdErrVec_def {N d : ℕ}
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    pdErrVec θstar wstar β θ w =
      blockVec (θ - θstar) (fun i ↦ (Real.sqrt (β * N))⁻¹ • (w i - wstar i)) := by rfl

@[simp, grind =]
theorem pdErrVec_ofLp_inl {N d : ℕ}
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    (pdErrVec θstar wstar β θ w).ofLp (Sum.inl k) = θ.ofLp k - θstar.ofLp k := by
  simp [pdErrVec_def]

@[simp, grind =]
theorem pdErrVec_ofLp_inr {N d : ℕ}
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (k : Fin d) :
    (pdErrVec θstar wstar β θ w).ofLp (Sum.inr (i, k)) =
      (Real.sqrt (β * N))⁻¹ * ((w i).ofLp k - (wstar i).ofLp k) := by
  simp [pdErrVec_def]

/-- Exact squared Euclidean norm identity
`‖pdErrVec θstar wstar β θ w‖ ^ 2 = ‖θ - θstar‖ ^ 2 + (β * N)⁻¹ * ∑ i, ‖w i - wstar i‖ ^ 2`. -/
theorem norm_pdErrVec_sq {N d : ℕ} [NeZero N]
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    {β : ℝ} (hβ : 0 < β) (θ : EuclideanSpace ℝ (Fin d))
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖pdErrVec θstar wstar β θ w‖ ^ 2 =
      ‖θ - θstar‖ ^ 2 + (β * N)⁻¹ * ∑ i : Fin N, ‖w i - wstar i‖ ^ 2 := by
  have hβN : 0 ≤ β * (N : ℝ) := (mul_pos hβ (Nat.cast_pos.mpr (NeZero.pos N))).le
  rw [pdErrVec_def, norm_blockVec_sq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hβN]

/-- Primal-dual optimality error vector `\underline{v}(t)` at iteration `t` with step sizes
`γ₁ = γ` and `γ₂ = β * γ`. -/
noncomputable def pdIterErrVec {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) : EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) :=
  pdErrVec θstar wstar β
    (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
    (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)

theorem pdIterErrVec_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t =
      pdErrVec θstar wstar β
        (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
        (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t) := by rfl

@[simp, grind =]
theorem pdIterErrVec_ofLp_inl {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t).ofLp (Sum.inl k) =
      (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t).ofLp k -
        θstar.ofLp k := by
  simp [pdIterErrVec_def]

@[simp, grind =]
theorem pdIterErrVec_ofLp_inr {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (k : Fin d) :
    (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t).ofLp (Sum.inr (i, k)) =
      (Real.sqrt (β * N))⁻¹ *
        ((pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i).ofLp k -
          (wstar i).ofLp k) := by
  simp [pdIterErrVec_def]

/-- Centralized batch primal-dual gradient vector `\underline{h}(t)` evaluated at
`(θ̄(t), w^t)`. -/
noncomputable def pdCentralGradVec {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (pSeq : ℕ → Fin M) (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) : EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) :=
  let θbar := avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t
  let wt := pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t
  blockVec (centralPrimalGrad Ahat ρ θbar wt)
    (fun i ↦ (-Real.sqrt (β / N)) • centralDualGrad Ahat Chat (bhat i) θbar (wt i))

theorem pdCentralGradVec_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (pSeq : ℕ → Fin M) (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t =
      blockVec
        (centralPrimalGrad Ahat ρ
          (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
          (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t))
        (fun i ↦ (-Real.sqrt (β / N)) •
          centralDualGrad Ahat Chat (bhat i)
            (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
            (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i)) := by rfl

@[simp, grind =]
theorem pdCentralGradVec_ofLp_inl {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (pSeq : ℕ → Fin M) (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    (pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t).ofLp (Sum.inl k) =
      (centralPrimalGrad Ahat ρ
        (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
        (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)).ofLp k := by
  simp [pdCentralGradVec_def]

@[simp, grind =]
theorem pdCentralGradVec_ofLp_inr {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (pSeq : ℕ → Fin M) (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (k : Fin d) :
    (pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t).ofLp
        (Sum.inr (i, k)) =
      -Real.sqrt (β / N) *
        (centralDualGrad Ahat Chat (bhat i)
          (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
          (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i)).ofLp k := by
  simp [pdCentralGradVec_def]

/-- Decentralized aggregated primal-dual gradient vector `\underline{g}(t)`. -/
noncomputable def pdAlgoGradVec {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) :=
  blockVec (avgPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
    (fun i ↦ (-Real.sqrt (β / N)) •
      aggDualGrad W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i)

theorem pdAlgoGradVec_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t =
      blockVec (avgPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t)
        (fun i ↦ (-Real.sqrt (β / N)) •
          aggDualGrad W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i) := by rfl

@[simp, grind =]
theorem pdAlgoGradVec_ofLp_inl {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    (pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t).ofLp (Sum.inl k) =
      (avgPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t).ofLp k := by
  simp [pdAlgoGradVec_def]

@[simp, grind =]
theorem pdAlgoGradVec_ofLp_inr {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) (k : Fin d) :
    (pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t).ofLp (Sum.inr (i, k)) =
      -Real.sqrt (β / N) *
        (aggDualGrad W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i).ofLp k := by
  simp [pdAlgoGradVec_def]

/-- Spectral-coordinate error vector `\hat{\underline{v}}(t) = U⁻¹ \underline{v}(t)`. -/
noncomputable def pdTransformedErrVec {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (t : ℕ) : EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) :=
  Uinv.toEuclideanLin (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t)

theorem pdTransformedErrVec_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (t : ℕ) :
    pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t =
      Uinv.toEuclideanLin
        (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t) := by rfl

/-- Three-component coupled Lyapunov vector `(‖\hat{\underline{v}}(t)‖, E_c(t), E_g(t))` at
iteration `t`. -/
noncomputable def pdLyapunovVec {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (t : ℕ) : Fin 3 → ℝ
  | 0 => ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t‖
  | 1 => consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t
  | 2 => gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t

theorem pdLyapunovVec_def {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (t : ℕ) :
    pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t =
      fun i : Fin 3 ↦ match i with
        | 0 => ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t‖
        | 1 => consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t
        | 2 => gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem pdLyapunovVec_zero {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (t : ℕ) :
    pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t 0 =
      ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t‖ := by rfl

@[simp, grind =]
theorem pdLyapunovVec_one {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (t : ℕ) :
    pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t 1 =
      consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t := by rfl

@[simp, grind =]
theorem pdLyapunovVec_two {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (t : ℕ) :
    pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t 2 =
      gradConsensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t := by rfl

/-- Every entry of `pdLyapunovVec` is nonnegative. -/
theorem pdLyapunovVec_nonneg {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (t : ℕ) (i : Fin 3) :
    0 ≤ pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t i := by
  fin_cases i <;> dsimp
  · exact norm_nonneg _
  · rw [pdLyapunovVec_one, consensusError_def, rmsConsensusDispersion_def]
    positivity
  · rw [pdLyapunovVec_two, gradConsensusError_def, rmsConsensusDispersion_def]
    positivity

/-! ### 2. Primal-Dual Error Recursion & Gradient-Difference Telescoping -/

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm x
  rw [← Matrix.l2_opNorm_def] at h
  exact h

private lemma toEuclideanLin_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  change (A * B) *ᵥ x.ofLp = A *ᵥ (B *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix n n ℝ) *ᵥ x.ofLp = x.ofLp
  rw [Matrix.one_mulVec]

private lemma inv_sqrt_mul_mul_eq_sqrt_div {β : ℝ} (N : ℕ) (hβ : 0 < β) :
    (Real.sqrt (β * N))⁻¹ * β = Real.sqrt (β / N) := by
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  rw [Real.sqrt_mul hβ.le, Real.sqrt_div hβ.le, mul_inv, div_eq_mul_inv]
  calc (Real.sqrt β)⁻¹ * (Real.sqrt N)⁻¹ * β
      = (Real.sqrt β)⁻¹ * (Real.sqrt N)⁻¹ * (Real.sqrt β * Real.sqrt β) := by
          rw [Real.mul_self_sqrt hβ.le]
    _ = ((Real.sqrt β)⁻¹ * Real.sqrt β) * Real.sqrt β * (Real.sqrt N)⁻¹ := by ring
    _ = Real.sqrt β * (Real.sqrt N)⁻¹ := by rw [inv_mul_cancel₀ hsβ, one_mul]

private lemma sqrt_div_mul_eq_sqrt_mul_div {β : ℝ} {N : ℕ} (hN : 0 < N) (hβ : 0 < β) :
    Real.sqrt (β / N) * (N : ℝ) = Real.sqrt (β * N) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNr).ne'
  rw [Real.sqrt_div hβ.le, Real.sqrt_mul hβ.le, div_eq_mul_inv]
  calc Real.sqrt β * (Real.sqrt N)⁻¹ * (N : ℝ)
      = Real.sqrt β * (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by
          rw [Real.mul_self_sqrt hNr.le]
    _ = Real.sqrt β * Real.sqrt N * ((Real.sqrt N)⁻¹ * Real.sqrt N) := by ring
    _ = Real.sqrt β * Real.sqrt N := by rw [inv_mul_cancel₀ hsN, mul_one]

private lemma sum_Ico_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    abel

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
    linarith [ih hs0, mul_nonneg (mul_nonneg zero_le_two hx0) hsum0]

private lemma norm_blockVec_le {N d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖blockVec x y‖ ≤ ‖x‖ + ∑ i : Fin N, ‖y i‖ := by
  have hsum_sq : ∑ i : Fin N, ‖y i‖ ^ 2 ≤ (∑ i : Fin N, ‖y i‖) ^ 2 :=
    sum_sq_le_sq_sum Finset.univ fun i _ ↦ norm_nonneg (y i)
  have hsq : ‖blockVec x y‖ ^ 2 ≤ (‖x‖ + ∑ i : Fin N, ‖y i‖) ^ 2 := by
    rw [norm_blockVec_sq, add_sq]
    have hcross : 0 ≤ 2 * ‖x‖ * ∑ i : Fin N, ‖y i‖ :=
      mul_nonneg (mul_nonneg zero_le_two (norm_nonneg x))
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg (y i))
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg x)
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (y i)))

private lemma sum_le_sqrt_card_mul_sqrt_sum_sq {N : ℕ} (a : Fin N → ℝ) :
    ∑ i : Fin N, a i ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, a i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ i : Fin N, a i) ^ 2 ≤
      (Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, a i ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Error-vector recursion (Eq. (A.12))**: for all `t ≥ M + 1`,
`v(t + 1) = (I - γ G) v(t) + γ (h(t) - g(t))`. -/
theorem pdIterErrVec_succ_eq {N M d : ℕ} [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ : ℝ) {β : ℝ} (hβ : 0 < β) {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hp : centralPrimalGrad Ahat ρ θstar wstar = 0)
    (hd : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0)
    {t : ℕ} (ht : M + 1 ≤ t) :
    pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (t + 1) =
      (1 - γ • saddleMatrixG Ahat Chat ρ β).toEuclideanLin
          (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t) +
        γ • (pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t -
          pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t) := by
  have hM1 : 1 ≤ M := NeZero.one_le
  have ht1 : 1 ≤ t := by omega
  have hθ : avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (t + 1) =
      avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t -
        γ • avgPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t :=
    avgPrimalParam_succ hW Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit ht1
  have hw : ∀ i : Fin N,
      pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (t + 1) i =
        pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i +
          (β * γ) • aggDualGrad W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i := by
    intro i
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [show t + 1 = s + 2 by omega, pdDual_succ_succ, show s + 1 = t by omega,
      pdDualTracker_eq_aggDualGrad_of_ge W Ap Cp bpi ρ γ (β * γ) hbd θInit wInit ht i]
  have hstep : pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (t + 1) =
      pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t -
        γ • pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t := by
    have hmul : (Real.sqrt (β * N))⁻¹ * β = Real.sqrt (β / N) :=
      inv_sqrt_mul_mul_eq_sqrt_div N hβ
    ext x
    rcases x with k | ⟨i, k⟩
    · simp only [pdIterErrVec_ofLp_inl, hθ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        pdAlgoGradVec_ofLp_inl]
      ring
    · simp only [pdIterErrVec_ofLp_inr, hw i, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, pdAlgoGradVec_ofLp_inr]
      calc (Real.sqrt (β * N))⁻¹ *
            (((pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i).ofLp k +
              β * γ * (aggDualGrad W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i).ofLp k) -
              (wstar i).ofLp k)
          = (Real.sqrt (β * N))⁻¹ *
              ((pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i).ofLp k -
                (wstar i).ofLp k) +
            γ * ((Real.sqrt (β * N))⁻¹ * β) *
              (aggDualGrad W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i).ofLp k := by ring
        _ = (Real.sqrt (β * N))⁻¹ *
              ((pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i).ofLp k -
                (wstar i).ofLp k) -
            γ * (-Real.sqrt (β / N) *
              (aggDualGrad W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t i).ofLp k) := by
          rw [hmul]; ring
  have hcen : pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t =
      (saddleMatrixG Ahat Chat ρ β).toEuclideanLin
        (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t) := by
    rw [pdCentralGradVec_def, pdIterErrVec_def, pdErrVec_def]
    exact centralGrad_blockVec_eq_saddleMatrixG_mulVec (NeZero.pos N) hβ Ahat Chat bhat ρ
      (avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t) θstar
      (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t) wstar hp hd
  rw [hstep]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, ← hcen]
  module

private noncomputable def gradDiffRes {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) :=
  let θSeq := pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  let θbarSeq := avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  (M : ℝ)⁻¹ • ∑ p : Fin M,
    blockVec
      (ρ • (N : ℝ)⁻¹ • ∑ i : Fin N,
        (θbarSeq (visitCounter pSeq t p) - θSeq (visitCounter pSeq t p) i))
      (fun i ↦ (-Real.sqrt (β / N)) •
        (Ap p).toEuclideanLin
          (θbarSeq (visitCounter pSeq t p) - θSeq (visitCounter pSeq t p) i))

private lemma saddleMatrixG_toEuclideanLin_blockVec_diff {N d : ℕ} [NeZero N]
    {β : ℝ} (hβ : 0 < β) (A C : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    (saddleMatrixG A C ρ β).toEuclideanLin
        (blockVec θ (fun i ↦ (Real.sqrt (β * N))⁻¹ • w i)) =
      blockVec (centralPrimalGrad A ρ θ w)
        (fun i ↦ (-Real.sqrt (β / N)) • (A.toEuclideanLin θ - C.toEuclideanLin (w i))) := by
  have hp0 : centralPrimalGrad A ρ (0 : EuclideanSpace ℝ (Fin d))
      (0 : Fin N → EuclideanSpace ℝ (Fin d)) = 0 := by
    simp [centralPrimalGrad_apply]
  have hd0 : ∀ i : Fin N, centralDualGrad A C (0 : EuclideanSpace ℝ (Fin d)) 0 0 = 0 := by
    intro i; simp [centralDualGrad_apply]
  simpa [centralDualGrad_apply] using
    (centralGrad_blockVec_eq_saddleMatrixG_mulVec (NeZero.pos N) hβ A C 0 ρ θ 0 w 0 hp0 hd0).symm

private lemma gradDiff_primal_part {N M d : ℕ} [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    {Ahat : Matrix (Fin d) (Fin d) ℝ} (hA : sampleAvgMat Ap = Ahat)
    (ρ γ β : ℝ) (pSeq : ℕ → Fin M) (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    let θSeq := pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
    let wSeq := pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
    let θbarSeq := avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
    centralPrimalGrad Ahat ρ (θbarSeq t) (wSeq t) -
        avgPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t =
      (M : ℝ)⁻¹ • ∑ p : Fin M,
          centralPrimalGrad (Ap p) ρ (θbarSeq t - θbarSeq (visitCounter pSeq t p))
            (fun i ↦ wSeq t i - wSeq (visitCounter pSeq t p) i) +
        (M : ℝ)⁻¹ • ∑ p : Fin M,
          ρ • (N : ℝ)⁻¹ • ∑ i : Fin N,
            (θbarSeq (visitCounter pSeq t p) - θSeq (visitCounter pSeq t p) i) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  dsimp only
  set θSeq := pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  set wSeq := pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  set θbarSeq := avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  have hg := avgPrimalTracker_eq_sum_localPrimalGrad hW Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit t
  have hAT : ∀ x : EuclideanSpace ℝ (Fin d),
      (Ahatᵀ).toEuclideanLin x = (M : ℝ)⁻¹ • ∑ p : Fin M, ((Ap p)ᵀ).toEuclideanLin x := by
    intro x
    rw [← hA, sampleAvgMat_def, Matrix.transpose_smul, Matrix.transpose_sum,
      map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  have havg_N : ∀ v : EuclideanSpace ℝ (Fin d),
      (N : ℝ)⁻¹ • ∑ _i : Fin N, v = v := fun v ↦ by
    simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNne]
  have havg_M : ∀ v : EuclideanSpace ℝ (Fin d),
      (M : ℝ)⁻¹ • ∑ _p : Fin M, v = v := fun v ↦ by
    simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hMne]
  rw [centralPrimalGrad_apply, hg]
  simp_rw [localPrimalGrad_apply, Finset.sum_add_distrib, smul_add]
  have hρ_part : ρ • θbarSeq t -
      ((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M, ρ • θSeq (visitCounter pSeq t p) i =
      (M : ℝ)⁻¹ • ∑ p : Fin M, ρ • (θbarSeq t - θbarSeq (visitCounter pSeq t p)) +
      (M : ℝ)⁻¹ • ∑ p : Fin M, ρ • (N : ℝ)⁻¹ • ∑ i : Fin N,
        (θbarSeq (visitCounter pSeq t p) - θSeq (visitCounter pSeq t p) i) := by
    have h1 : (M : ℝ)⁻¹ • ∑ p : Fin M, ρ • (θbarSeq t - θbarSeq (visitCounter pSeq t p)) =
        ρ • θbarSeq t - (M : ℝ)⁻¹ • ∑ p : Fin M, ρ • θbarSeq (visitCounter pSeq t p) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, smul_sub]
      rw [← Finset.smul_sum, smul_comm (M : ℝ)⁻¹ ρ, havg_M]
    have h2 : (M : ℝ)⁻¹ • ∑ p : Fin M, ρ • (N : ℝ)⁻¹ • ∑ i : Fin N,
          (θbarSeq (visitCounter pSeq t p) - θSeq (visitCounter pSeq t p) i) =
        (M : ℝ)⁻¹ • ∑ p : Fin M, ρ • θbarSeq (visitCounter pSeq t p) -
        ((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M, ρ • θSeq (visitCounter pSeq t p) i := by
      have h1p : ∀ p : Fin M, ρ • (N : ℝ)⁻¹ • ∑ i : Fin N,
          (θbarSeq (visitCounter pSeq t p) - θSeq (visitCounter pSeq t p) i) =
          ρ • θbarSeq (visitCounter pSeq t p) -
            (N : ℝ)⁻¹ • ∑ i : Fin N, ρ • θSeq (visitCounter pSeq t p) i := by
        intro p
        rw [Finset.sum_sub_distrib, smul_sub, smul_sub, havg_N, smul_comm ρ (N : ℝ)⁻¹,
          Finset.smul_sum]
      simp_rw [h1p, Finset.sum_sub_distrib, smul_sub]
      congr 1
      have hswap : ∑ i : Fin N, ∑ p : Fin M, ρ • θSeq (visitCounter pSeq t p) i =
          ∑ p : Fin M, ∑ i : Fin N, ρ • θSeq (visitCounter pSeq t p) i := Finset.sum_comm
      rw [hswap, mul_inv, mul_comm (N : ℝ)⁻¹ (M : ℝ)⁻¹, ← smul_smul, Finset.smul_sum]
      simp_rw [← Finset.smul_sum]
    rw [h1, h2]
    abel
  have hA_part : (N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (wSeq t i) -
      ((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M,
        ((Ap p)ᵀ).toEuclideanLin (wSeq (visitCounter pSeq t p) i) =
      (M : ℝ)⁻¹ • ∑ p : Fin M, (N : ℝ)⁻¹ • ∑ i : Fin N,
        ((Ap p)ᵀ).toEuclideanLin (wSeq t i - wSeq (visitCounter pSeq t p) i) := by
    simp_rw [hAT, ← Finset.smul_sum, smul_smul, mul_inv, mul_comm (N : ℝ)⁻¹ (M : ℝ)⁻¹]
    have hswap : ∑ i : Fin N, ∑ p : Fin M, ((Ap p)ᵀ).toEuclideanLin (wSeq t i) =
        ∑ p : Fin M, ∑ i : Fin N, ((Ap p)ᵀ).toEuclideanLin (wSeq t i) := Finset.sum_comm
    have hswap2 : ∑ i : Fin N, ∑ p : Fin M,
          ((Ap p)ᵀ).toEuclideanLin (wSeq (visitCounter pSeq t p) i) =
        ∑ p : Fin M, ∑ i : Fin N,
          ((Ap p)ᵀ).toEuclideanLin (wSeq (visitCounter pSeq t p) i) := Finset.sum_comm
    rw [hswap, hswap2]
    simp_rw [map_sub, Finset.sum_sub_distrib, smul_sub]
  have hrhs : (M : ℝ)⁻¹ • ∑ p : Fin M,
        centralPrimalGrad (Ap p) ρ (θbarSeq t - θbarSeq (visitCounter pSeq t p))
          (fun i ↦ wSeq t i - wSeq (visitCounter pSeq t p) i) =
      (M : ℝ)⁻¹ • ∑ p : Fin M, ρ • (θbarSeq t - θbarSeq (visitCounter pSeq t p)) +
      (M : ℝ)⁻¹ • ∑ p : Fin M, (N : ℝ)⁻¹ • ∑ i : Fin N,
        ((Ap p)ᵀ).toEuclideanLin (wSeq t i - wSeq (visitCounter pSeq t p) i) := by
    simp_rw [centralPrimalGrad_apply, Finset.sum_add_distrib, smul_add]
  rw [hrhs]
  have hcomb : (ρ • θbarSeq t + (N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (wSeq t i)) -
      (((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M, ρ • θSeq (visitCounter pSeq t p) i +
        ((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M,
          ((Ap p)ᵀ).toEuclideanLin (wSeq (visitCounter pSeq t p) i)) =
      (ρ • θbarSeq t - ((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M,
        ρ • θSeq (visitCounter pSeq t p) i) +
      ((N : ℝ)⁻¹ • ∑ i : Fin N, (Ahatᵀ).toEuclideanLin (wSeq t i) -
        ((N : ℝ) * (M : ℝ))⁻¹ • ∑ i : Fin N, ∑ p : Fin M,
          ((Ap p)ᵀ).toEuclideanLin (wSeq (visitCounter pSeq t p) i)) := by abel
  rw [hcomb, hρ_part, hA_part]
  abel

private lemma gradDiff_dual_part {N M d : ℕ}
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} {bhat : Fin N → EuclideanSpace ℝ (Fin d)}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (c : ℝ) (θbar : EuclideanSpace ℝ (Fin d)) (θbar_τ θ_τ : Fin M → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (w_τ : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    c • centralDualGrad Ahat Chat (bhat i) θbar w -
        c • (M : ℝ)⁻¹ • ∑ p : Fin M, localDualGrad (Ap p) (Cp p) (bpi p i) (θ_τ p) (w_τ p) =
      (M : ℝ)⁻¹ • ∑ p : Fin M, c •
          ((Ap p).toEuclideanLin (θbar - θbar_τ p) - (Cp p).toEuclideanLin (w - w_τ p)) +
        (M : ℝ)⁻¹ • ∑ p : Fin M, c • (Ap p).toEuclideanLin (θbar_τ p - θ_τ p) := by
  have hA_eq : Ahat.toEuclideanLin θbar = (M : ℝ)⁻¹ • ∑ p : Fin M, (Ap p).toEuclideanLin θbar := by
    rw [← hA, sampleAvgMat_def, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  have hC_eq : Chat.toEuclideanLin w =
      (M : ℝ)⁻¹ • ∑ p : Fin M, (Cp p).toEuclideanLin w := by
    rw [← hC, sampleAvgMat_def, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [centralDualGrad_apply, hA_eq, hC_eq, ← hb i, sampleAvgLocalVec_apply]
  simp only [localDualGrad_apply, map_sub, Finset.sum_sub_distrib, smul_sub, ← Finset.smul_sum,
    smul_comm c (M : ℝ)⁻¹]
  abel

private lemma gradDiff_eq_sum_saddleMatrixGp_add_gradDiffRes {N M d : ℕ}
    [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ : ℝ) {β : ℝ} (hβ : 0 < β) (pSeq : ℕ → Fin M)
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t -
        pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t =
      (M : ℝ)⁻¹ • ∑ p : Fin M,
          (saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β).toEuclideanLin
            (∑ j ∈ Finset.Ico (visitCounter pSeq t p) t,
              (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
                pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)) +
        gradDiffRes W Ap Cp bpi ρ γ β pSeq θInit wInit t := by
  let θSeq := pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  let wSeq := pdDual W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  let θbarSeq := avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
  have hGmul : ∀ p : Fin M,
      (saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β).toEuclideanLin
          (∑ j ∈ Finset.Ico (visitCounter pSeq t p) t,
            (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
              pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)) =
        blockVec
          (centralPrimalGrad (Ap p) ρ (θbarSeq t - θbarSeq (visitCounter pSeq t p))
            (fun i ↦ wSeq t i - wSeq (visitCounter pSeq t p) i))
          (fun i ↦ (-Real.sqrt (β / N)) •
            ((Ap p).toEuclideanLin (θbarSeq t - θbarSeq (visitCounter pSeq t p)) -
              (Cp p).toEuclideanLin (wSeq t i - wSeq (visitCounter pSeq t p) i))) := by
    intro p
    rw [sum_Ico_sub _ (visitCounter_le pSeq t p), saddleMatrixGp_eq]
    have hdiff : pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t -
          pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (visitCounter pSeq t p) =
        blockVec (θbarSeq t - θbarSeq (visitCounter pSeq t p))
          (fun i ↦ (Real.sqrt (β * N))⁻¹ • (wSeq t i - wSeq (visitCounter pSeq t p) i)) := by
      ext x
      rcases x with k | ⟨i, k⟩
      · simp [θbarSeq]
      · simp [wSeq]; ring
    rw [hdiff]
    exact saddleMatrixG_toEuclideanLin_blockVec_diff hβ (Ap p) (Cp p) ρ
      (θbarSeq t - θbarSeq (visitCounter pSeq t p))
      (fun i ↦ wSeq t i - wSeq (visitCounter pSeq t p) i)
  have hP := gradDiff_primal_part hW Ap Cp bpi hA ρ γ β pSeq θInit wInit t
  simp_rw [hGmul]
  ext x
  rcases x with k | ⟨i, k⟩
  · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp k) hP
    simpa [pdCentralGradVec_ofLp_inl, pdAlgoGradVec_ofLp_inl, gradDiffRes,
      blockVec_ofLp_inl, θSeq, wSeq, θbarSeq] using hk
  · have hD := gradDiff_dual_part Ap Cp bpi hA hC hb (-Real.sqrt (β / N)) (θbarSeq t)
      (fun p ↦ θbarSeq (visitCounter pSeq t p))
      (fun p ↦ θSeq (visitCounter pSeq t p) i)
      (wSeq t i)
      (fun p ↦ wSeq (visitCounter pSeq t p) i) i
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp k) hD
    simpa [pdCentralGradVec_ofLp_inr, pdAlgoGradVec_ofLp_inr, aggDualGrad_def,
      gradDiffRes, blockVec_ofLp_inr, θSeq, wSeq, θbarSeq] using hk

private lemma norm_gradDiffRes_le_sum {N M d : ℕ} [NeZero N] [NeZero M]
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (γ : ℝ) {β : ℝ} (hβ : 0 < β) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    {Abar : ℝ} (hAbar : ∀ p, ‖Ap p‖ ≤ Abar) (t : ℕ) :
    ‖gradDiffRes W Ap Cp bpi ρ γ β pSeq θInit wInit t‖ ≤
      (M : ℝ)⁻¹ * ∑ p : Fin M,
        Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
          consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
            (visitCounter pSeq t p) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrt_rel : Real.sqrt (β / (N : ℝ)) * (N : ℝ) = Real.sqrt (β * (N : ℝ)) :=
    sqrt_div_mul_eq_sqrt_mul_div (NeZero.pos N) hβ
  have hAbar_nn : 0 ≤ Abar := (norm_nonneg (Ap 0)).trans (hAbar 0)
  rw [gradDiffRes]
  calc ‖(M : ℝ)⁻¹ • ∑ p : Fin M, _‖
      = (M : ℝ)⁻¹ * ‖∑ p : Fin M, _‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
    _ ≤ (M : ℝ)⁻¹ * ∑ p : Fin M, _ := by
        gcongr
        exact norm_sum_le Finset.univ _
    _ ≤ (M : ℝ)⁻¹ * ∑ p : Fin M,
        Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
          consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
            (visitCounter pSeq t p) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
          (inv_nonneg.mpr hMpos.le)
        set q := visitCounter pSeq t p
        let θq := pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q
        let θbarq := avgPrimalParam W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q
        have hblock := norm_blockVec_le
          (ρ • (N : ℝ)⁻¹ • ∑ i : Fin N, (θbarq - θq i))
          (fun i ↦ (-Real.sqrt (β / N)) • (Ap p).toEuclideanLin (θbarq - θq i))
        have h1 : ‖ρ • (N : ℝ)⁻¹ • ∑ i : Fin N, (θbarq - θq i)‖ ≤
            ρ * (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θq i - θbarq‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), ← mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hρ (inv_nonneg.mpr hNpos.le))
          calc ‖∑ i : Fin N, (θbarq - θq i)‖
              ≤ ∑ i : Fin N, ‖θbarq - θq i‖ := norm_sum_le Finset.univ _
            _ = ∑ i : Fin N, ‖θq i - θbarq‖ :=
                Finset.sum_congr rfl fun i _ ↦ norm_sub_rev _ _
        have h2 : ∑ i : Fin N, ‖(-Real.sqrt (β / N)) • (Ap p).toEuclideanLin (θbarq - θq i)‖ ≤
            Real.sqrt (β / N) * Abar * ∑ i : Fin N, ‖θq i - θbarq‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          calc ‖(Ap p).toEuclideanLin (θbarq - θq i)‖
              ≤ ‖Ap p‖ * ‖θbarq - θq i‖ := norm_toEuclideanLin_le (Ap p) _
            _ ≤ Abar * ‖θq i - θbarq‖ := by
                rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (hAbar p) (norm_nonneg _)
        have hsum_eq :
            ρ * (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θq i - θbarq‖ +
              Real.sqrt (β / N) * Abar * ∑ i : Fin N, ‖θq i - θbarq‖ =
            (ρ + Abar * Real.sqrt (β * (N : ℝ))) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖θq i - θbarq‖) := by
          have hid : Real.sqrt (β / N) = Real.sqrt (β * (N : ℝ)) * (N : ℝ)⁻¹ := by
            rw [← hsqrt_rel, mul_assoc, mul_inv_cancel₀ hNpos.ne', mul_one]
          rw [hid]
          ring
        have hcs := sum_le_sqrt_card_mul_sqrt_sum_sq (fun i : Fin N ↦ ‖θq i - θbarq‖)
        have hcons : consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q =
            (N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, ‖θq i - θbarq‖ ^ 2) := by
          rw [consensusError_def, rmsConsensusDispersion_def]
          dsimp only [θq, θbarq]
          rw [avgPrimalParam_def, networkAvg_def]
        have havg_le : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θq i - θbarq‖ ≤
            Real.sqrt (N : ℝ) *
              consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q := by
          rw [hcons]
          calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θq i - θbarq‖
              ≤ (N : ℝ)⁻¹ * (Real.sqrt (N : ℝ) * Real.sqrt (∑ i : Fin N, ‖θq i - θbarq‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hNpos.le)
            _ = Real.sqrt (N : ℝ) *
                ((N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, ‖θq i - θbarq‖ ^ 2)) := by ring
        have hcoeff_nn : 0 ≤ ρ + Abar * Real.sqrt (β * (N : ℝ)) :=
          add_nonneg hρ (mul_nonneg hAbar_nn (Real.sqrt_nonneg _))
        calc ‖blockVec _ _‖
            ≤ ρ * (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θq i - θbarq‖ +
                Real.sqrt (β / N) * Abar * ∑ i : Fin N, ‖θq i - θbarq‖ :=
              hblock.trans (add_le_add h1 h2)
          _ = (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
                ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖θq i - θbarq‖) := hsum_eq
          _ ≤ (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
                (Real.sqrt (N : ℝ) *
                  consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q) :=
              mul_le_mul_of_nonneg_left havg_le hcoeff_nn
          _ = Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
                consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q := by ring

/-- **Telescoping gradient-difference expansion and residual bound
(Eq. (A.15), Eq. (A.21))**: for all `t ≥ M + 1`,
`h(t) - g(t) = M⁻¹ ∑ p, G_p (∑_{j=τ_p^t}^{t-1} (v(j+1) - v(j))) + res` with
`‖res‖ ≤ √N (ρ + Ā √(β N)) * delayedWindowMax (pdLyapunovVec ...) (2 * M + 1) t 1`. -/
theorem gradDiff_eq_sum_saddleMatrixGp_add_residual {N M d : ℕ}
    [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (γ : ℝ) {β : ℝ} (hβ : 0 < β)
    {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    {Abar : ℝ} (hAbar : ∀ p, ‖Ap p‖ ≤ Abar) {t : ℕ} (ht : M + 1 ≤ t) :
    ∃ res : EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)),
      pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t -
          pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t =
        (M : ℝ)⁻¹ • ∑ p : Fin M,
            (saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β).toEuclideanLin
              (∑ j ∈ Finset.Ico (visitCounter pSeq t p) t,
                (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
                  pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)) +
          res ∧
      ‖res‖ ≤ Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
        delayedWindowMax
          (pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv)
          (2 * M + 1) t 1 := by
  refine ⟨gradDiffRes W Ap Cp bpi ρ γ β pSeq θInit wInit t,
    gradDiff_eq_sum_saddleMatrixGp_add_gradDiffRes hW Ap Cp bpi Ahat Chat bhat ρ γ hβ pSeq
      hA hC hb θInit wInit θstar wstar t, ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hAbar_nn : 0 ≤ Abar := (norm_nonneg (Ap 0)).trans (hAbar 0)
  have hcoeff_nn : 0 ≤ Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hρ (mul_nonneg hAbar_nn (Real.sqrt_nonneg _)))
  have hres := norm_gradDiffRes_le_sum W Ap Cp bpi hρ γ hβ pSeq θInit wInit hAbar t
  have ht1 : 1 ≤ t := by omega
  have hle_win : ∀ p : Fin M,
      consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit (visitCounter pSeq t p) ≤
        delayedWindowMax
          (pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv)
          (2 * M + 1) t 1 := by
    intro p
    obtain ⟨hq_lo, _⟩ := le_visitCounter_of_isBoundedSampleDelay hbd ht p
    have hq_hi : visitCounter pSeq t p ≤ t := visitCounter_le pSeq t p
    have hlo : max (t + 1 - (2 * M + 1)) 1 ≤ visitCounter pSeq t p := by omega
    simpa [pdLyapunovVec_one] using le_delayedWindowMax
      (pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv)
      ht1 (by omega : 1 ≤ 2 * M + 1) hlo hq_hi 1
  calc ‖gradDiffRes W Ap Cp bpi ρ γ β pSeq θInit wInit t‖
      ≤ (M : ℝ)⁻¹ * ∑ p : Fin M,
          Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
            consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
              (visitCounter pSeq t p) := hres
    _ ≤ (M : ℝ)⁻¹ * ∑ _p : Fin M,
          Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
            delayedWindowMax
              (pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv)
              (2 * M + 1) t 1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (hle_win p) hcoeff_nn) (inv_nonneg.mpr hMpos.le)
    _ = Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
          delayedWindowMax
            (pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv)
            (2 * M + 1) t 1 := by
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMpos.ne']

/-! ### 3. Consensus Contraction & Coupled Lyapunov Delay Bounds -/

/-- Spectral-norm bound `‖Matrix.kronIdMap M u‖ ≤ ‖M‖ * ‖u‖` on
`PiLp 2 (Fin N → EuclideanSpace ℝ (Fin d))`. -/
theorem norm_kronIdMap_le {N d : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.kronIdMap M u‖ ≤ ‖M‖ * ‖u‖ := by
  have hsq : ‖Matrix.kronIdMap M u‖ ^ 2 ≤ (‖M‖ * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord : ∀ i : Fin N, ‖Matrix.kronIdMap M u i‖ ^ 2 =
        ∑ k : Fin d, (∑ j : Fin N, M i j * (u j).ofLp k) ^ 2 := by
      intro i
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.kronIdMap_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    calc ∑ k : Fin d, ∑ i : Fin N, (∑ j : Fin N, M i j * (u j).ofLp k) ^ 2
        = ∑ k : Fin d, ‖M.toEuclideanLin (WithLp.toLp 2 fun j ↦ (u j).ofLp k)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      _ ≤ ∑ k : Fin d, (‖M‖ * ‖WithLp.toLp 2 (fun j ↦ (u j).ofLp k)‖) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              (norm_toEuclideanLin_le M _) 2
      _ = ‖M‖ ^ 2 * ∑ k : Fin d, ∑ j : Fin N, ‖(u j).ofLp k‖ ^ 2 := by
            simp_rw [mul_pow, EuclideanSpace.norm_sq_eq, ← Finset.mul_sum]
      _ = (‖M‖ * ‖u‖) ^ 2 := by
            rw [Finset.sum_comm, mul_pow]
            simp_rw [← EuclideanSpace.norm_sq_eq]
            change ‖M‖ ^ 2 * ∑ j : Fin N, ‖u j‖ ^ 2 = ‖M‖ ^ 2 * ‖u‖ ^ 2
            rw [← PiLp.norm_sq_eq_of_L2]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg M) (norm_nonneg u))

private lemma rmsConsensusDispersion_kronIdMap_le {N d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (N : ℝ)⁻¹ * Real.sqrt (∑ i : Fin N, ‖(∑ j : Fin N, W i j • x j) - networkAvg x‖ ^ 2) ≤
      consensusRate W * rmsConsensusDispersion x := by
  by_cases hN : N = 0
  · subst hN
    simp [rmsConsensusDispersion_def]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hN_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hrow : ∀ i : Fin N, ∑ j : Fin N, W i j = 1 := by
    intro i
    have h1 := congrFun (mem_doublyStochastic.mp hW).2.1 i
    simpa [Matrix.mulVec, dotProduct] using h1
  let u : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ x i - networkAvg x
  have hu_norm : ‖u‖ = Real.sqrt (∑ i : Fin N, ‖x i - networkAvg x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u), PiLp.norm_sq_eq_of_L2]
  have hkron : Matrix.kronIdMap (W - Matrix.completeConsensus (Fin N)) u =
      WithLp.toLp 2 fun i ↦ (∑ j : Fin N, W i j • x j) - networkAvg x := by
    apply WithLp.ofLp_injective 2
    funext i
    have hsum_u : ∑ j : Fin N, (N : ℝ)⁻¹ • u j = 0 := by
      rw [← Finset.smul_sum]
      simp only [u, Finset.sum_sub_distrib, smul_sub, ← networkAvg_def,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hNne, one_smul, sub_self]
    change ∑ j : Fin N, (W i j - (Matrix.completeConsensus (Fin N) i j)) • u j =
      (∑ j : Fin N, W i j • x j) - networkAvg x
    simp only [Matrix.completeConsensus_apply, Fintype.card_fin, sub_smul,
      Finset.sum_sub_distrib, hsum_u, sub_zero]
    simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow i, one_smul]
  have hlhs_norm :
      Real.sqrt (∑ i : Fin N, ‖(∑ j : Fin N, W i j • x j) - networkAvg x‖ ^ 2) =
        ‖Matrix.kronIdMap (W - Matrix.completeConsensus (Fin N)) u‖ := by
    rw [hkron, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  rw [hlhs_norm, rmsConsensusDispersion_def, consensusRate_def, ← hu_norm]
  calc (N : ℝ)⁻¹ * ‖Matrix.kronIdMap (W - Matrix.completeConsensus (Fin N)) u‖
      ≤ (N : ℝ)⁻¹ * (‖W - Matrix.completeConsensus (Fin N)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_kronIdMap_le _ u) hN_nn
    _ = ‖W - Matrix.completeConsensus (Fin N)‖ * ((N : ℝ)⁻¹ * ‖u‖) := by ring

/-- **Primal consensus error recursion (Eq. (A.24))**: for all `t ≥ 1`,
`E_c(t + 1) ≤ consensusRate W * E_c(t) + γ₁ * E_g(t)`. -/
theorem consensusError_succ_le {N M d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (γ₂ : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    consensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (t + 1) ≤
      consensusRate W * consensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t +
        γ₁ * gradConsensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit t := by
  have hN_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  let θk := pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1)
  let sk := pdPrimalTracker W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1)
  let a : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ (∑ j : Fin N, W i j • θk j) - networkAvg θk
  let b : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ sk i - networkAvg sk
  have hdiff : (WithLp.toLp 2 fun i ↦
      pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1 + 1) i -
        networkAvg (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1 + 1))) =
      a - γ₁ • b := by
    have havg : networkAvg (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1 + 1)) =
        networkAvg θk - γ₁ • networkAvg sk := by
      have hp := avgPrimalParam_succ hW Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit ht
      simpa only [avgPrimalParam_def, avgPrimalTracker_def, ← networkAvg_def] using hp
    apply WithLp.ofLp_injective 2
    funext i
    change pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 2) i -
        networkAvg (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1 + 1)) =
      ((∑ j : Fin N, W i j • θk j) - networkAvg θk) - γ₁ • (sk i - networkAvg sk)
    rw [pdPrimal_succ_succ, havg]
    dsimp only [θk, sk]
    rw [smul_sub]
    abel
  have hnorm_lhs :
      Real.sqrt (∑ i : Fin N, ‖pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1 + 1) i -
          networkAvg (pdPrimal W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1 + 1))‖ ^ 2) =
        ‖a - γ₁ • b‖ := by
    rw [← hdiff, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  have ha_le : (N : ℝ)⁻¹ * ‖a‖ ≤
      consensusRate W * consensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1) := by
    have ha_norm :
        ‖a‖ = Real.sqrt (∑ i : Fin N, ‖(∑ j : Fin N, W i j • θk j) - networkAvg θk‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg a), PiLp.norm_sq_eq_of_L2]
    rw [ha_norm, consensusError_def]
    exact rmsConsensusDispersion_kronIdMap_le hW θk
  have hb_eq : (N : ℝ)⁻¹ * ‖b‖ =
      gradConsensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1) := by
    have hb_norm : ‖b‖ = Real.sqrt (∑ i : Fin N, ‖sk i - networkAvg sk‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg b), PiLp.norm_sq_eq_of_L2]
    rw [hb_norm, gradConsensusError_def, rmsConsensusDispersion_def]
  rw [consensusError_def, rmsConsensusDispersion_def, hnorm_lhs]
  calc (N : ℝ)⁻¹ * ‖a - γ₁ • b‖
      ≤ (N : ℝ)⁻¹ * (‖a‖ + ‖γ₁ • b‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le a (γ₁ • b)) hN_nn
    _ = (N : ℝ)⁻¹ * ‖a‖ + γ₁ * ((N : ℝ)⁻¹ * ‖b‖) := by
          rw [norm_smul, Real.norm_of_nonneg hγ₁]; ring
    _ ≤ consensusRate W * consensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1) +
          γ₁ * gradConsensusError W Ap Cp bpi ρ γ₁ γ₂ pSeq θInit wInit (k + 1) := by
          rw [hb_eq]
          gcongr

private lemma one_sub_smul_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (γ : ℝ) (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (1 - γ • A).toEuclideanLin x = x - γ • A.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  change (1 - γ • A) *ᵥ x.ofLp = x.ofLp - γ • (A *ᵥ x.ofLp)
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma norm_pdIterErrVec_le_of_mul {N M d : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d)) (ρ γ β : ℝ) (pSeq : ℕ → Fin M)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    {U Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ}
    (hUUinv : U * Uinv = 1) {Unorm : ℝ} (hU : ‖U‖ ≤ Unorm) (t : ℕ) :
    ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t‖ ≤
      Unorm *
        ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t‖ := by
  have hv : pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t =
      U.toEuclideanLin
        (pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t) := by
    rw [pdTransformedErrVec_def, ← toEuclideanLin_mul_apply, hUUinv, toEuclideanLin_one_apply]
  rw [hv]
  exact (norm_toEuclideanLin_le U _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))

private lemma norm_gradDiff_le_of_bound {N M d : ℕ} [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (γ : ℝ) {β : ℝ} (hβ : 0 < β)
    {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    {Gbar Abar B w1 : ℝ}
    (hGbar : ∀ p, ‖saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β‖ ≤ Gbar)
    (hAbar : ∀ p, ‖Ap p‖ ≤ Abar) (hB0 : 0 ≤ B)
    {t : ℕ} (ht : M + 1 ≤ t)
    (hstep_bd : ∀ p : Fin M, ∀ j ∈ Finset.Ico (visitCounter pSeq t p) t,
      ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
        pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j‖ ≤ B)
    (hcons_bd : ∀ p : Fin M,
      consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
        (visitCounter pSeq t p) ≤ w1) :
    ‖pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t -
        pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t‖ ≤
      Gbar * (M : ℝ) * B +
        Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * w1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hGbar_nn : 0 ≤ Gbar := (norm_nonneg _).trans (hGbar 0)
  have hAbar_nn : 0 ≤ Abar := (norm_nonneg _).trans (hAbar 0)
  have hcoeff_nn : 0 ≤ Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hρ (mul_nonneg hAbar_nn (Real.sqrt_nonneg _)))
  rw [gradDiff_eq_sum_saddleMatrixGp_add_gradDiffRes hW Ap Cp bpi Ahat Chat bhat ρ γ hβ pSeq
    hA hC hb θInit wInit θstar wstar t]
  have hsum_le :
      ‖(M : ℝ)⁻¹ • ∑ p : Fin M,
          (saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β).toEuclideanLin
            (∑ j ∈ Finset.Ico (visitCounter pSeq t p) t,
              (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
                pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j))‖ ≤
        Gbar * (M : ℝ) * B := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
    calc (M : ℝ)⁻¹ * ‖∑ p : Fin M, _‖
        ≤ (M : ℝ)⁻¹ * ∑ p : Fin M,
            ‖(saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β).toEuclideanLin
              (∑ j ∈ Finset.Ico (visitCounter pSeq t p) t,
                (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
                  pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j))‖ := by
            gcongr; exact norm_sum_le Finset.univ _
      _ ≤ (M : ℝ)⁻¹ * ∑ _p : Fin M, Gbar * (M : ℝ) * B := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
              (inv_nonneg.mpr hMpos.le)
            obtain ⟨htau_lo, _⟩ := le_visitCounter_of_isBoundedSampleDelay hbd ht p
            have hcard : ((Finset.Ico (visitCounter pSeq t p) t).card : ℝ) ≤ (M : ℝ) := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : t - visitCounter pSeq t p ≤ M)
            calc ‖(saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β).toEuclideanLin _‖
                ≤ ‖saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β‖ *
                    ‖∑ j ∈ Finset.Ico (visitCounter pSeq t p) t,
                      (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
                        pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)‖ :=
                  norm_toEuclideanLin_le _ _
              _ ≤ Gbar * ∑ j ∈ Finset.Ico (visitCounter pSeq t p) t,
                    ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
                      pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j‖ := by
                  exact mul_le_mul (hGbar p) (norm_sum_le _ _) (norm_nonneg _) hGbar_nn
              _ ≤ Gbar * ∑ _j ∈ Finset.Ico (visitCounter pSeq t p) t, B := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
                    hstep_bd p j hj) hGbar_nn
              _ = Gbar * ((Finset.Ico (visitCounter pSeq t p) t).card : ℝ) * B := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
              _ ≤ Gbar * (M : ℝ) * B := by
                  gcongr
      _ = Gbar * (M : ℝ) * B := by
            simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMpos.ne']
  have hres_le : ‖gradDiffRes W Ap Cp bpi ρ γ β pSeq θInit wInit t‖ ≤
      Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * w1 := by
    calc ‖gradDiffRes W Ap Cp bpi ρ γ β pSeq θInit wInit t‖
        ≤ (M : ℝ)⁻¹ * ∑ p : Fin M,
            Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) *
              consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit
                (visitCounter pSeq t p) :=
          norm_gradDiffRes_le_sum W Ap Cp bpi hρ γ hβ pSeq θInit wInit hAbar t
      _ ≤ (M : ℝ)⁻¹ * ∑ _p : Fin M,
            Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * w1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (hcons_bd p) hcoeff_nn) (inv_nonneg.mpr hMpos.le)
      _ = Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * w1 := by
          simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMpos.ne']
  exact (norm_add_le _ _).trans (add_le_add hsum_le hres_le)

/-- **Transformed optimality-error Lyapunov bound (Eq. (A.22))**: for all `t ≥ 2 * M + 1`,
`‖\hat{\underline{v}}(t + 1)‖` satisfies the first row of `Q(γ) * delayedWindowMax`. -/
theorem norm_transformedErrVec_succ_le {N M d : ℕ} [NeZero N] [NeZero M]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (bpi : Fin M → Fin N → EuclideanSpace ℝ (Fin d))
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ : 0 < β)
    {pSeq : ℕ → Fin M} (hbd : IsBoundedSampleDelay pSeq)
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat)
    (hb : ∀ i, sampleAvgLocalVec bpi i = bhat i)
    (θInit wInit : Fin N → EuclideanSpace ℝ (Fin d))
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hp : centralPrimalGrad Ahat ρ θstar wstar = 0)
    (hd : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0)
    (U Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
    (eig : Fin d ⊕ (Fin N × Fin d) → ℝ)
    (hUUinv : U * Uinv = 1)
    (hdiag : Uinv * saddleMatrixG Ahat Chat ρ β * U = Matrix.diagonal eig)
    {α Gnorm Gbar Abar Cbar Unorm UinvNorm : ℝ}
    (hγα : γ * α ≤ 1)
    (heig_norm : ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ ≤ 1 - γ * α)
    (hU : ‖U‖ ≤ Unorm) (hUinv : ‖Uinv‖ ≤ UinvNorm)
    (hG : ‖saddleMatrixG (N := N) Ahat Chat ρ β‖ ≤ Gnorm)
    (hGbar : ∀ p, ‖saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β‖ ≤ Gbar)
    (hAbar : ∀ p, ‖Ap p‖ ≤ Abar)
    {t : ℕ} (ht : 2 * M + 1 ≤ t) :
    pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv (t + 1) 0 ≤
      ∑ j : Fin 3,
        lyapunovDelayMatrix α Gnorm Gbar Abar Cbar β Unorm UinvNorm
          (consensusRate W) ρ N M γ 0 j *
          delayedWindowMax
            (pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv)
            (2 * M + 1) t j := by
  let e := pdLyapunovVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv
  let W₀ : ℝ := delayedWindowMax e (2 * M + 1) t 0
  let W₁ : ℝ := delayedWindowMax e (2 * M + 1) t 1
  have ht1 : 1 ≤ t := by omega
  have hM21 : 1 ≤ 2 * M + 1 := by omega
  have htM1 : M + 1 ≤ t := by omega
  have hW₀_nn : 0 ≤ W₀ :=
    delayedWindowMax_nonneg e
      (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv q i)
      (2 * M + 1) t 0
  have hW₁_nn : 0 ≤ W₁ :=
    delayedWindowMax_nonneg e
      (fun q _ i ↦ pdLyapunovVec_nonneg W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv q i)
      (2 * M + 1) t 1
  have hUnorm_nn : 0 ≤ Unorm := (norm_nonneg _).trans hU
  have hUinv_nn : 0 ≤ UinvNorm := (norm_nonneg _).trans hUinv
  have hGnorm_nn : 0 ≤ Gnorm := (norm_nonneg _).trans hG
  have hGbar_nn : 0 ≤ Gbar := (norm_nonneg _).trans (hGbar 0)
  have hAbar_nn : 0 ≤ Abar := (norm_nonneg _).trans (hAbar 0)
  have h1γα_nn : 0 ≤ 1 - γ * α := sub_nonneg.mpr hγα
  have hwin0 : ∀ q, max (t + 1 - (2 * M + 1)) 1 ≤ q → q ≤ t →
      ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv q‖ ≤ W₀ := by
    intro q hlo hhi
    simpa [e, W₀, pdLyapunovVec_zero] using le_delayedWindowMax e ht1 hM21 hlo hhi 0
  have hwin1 : ∀ q, max (t + 1 - (2 * M + 1)) 1 ≤ q → q ≤ t →
      consensusError W Ap Cp bpi ρ γ (β * γ) pSeq θInit wInit q ≤ W₁ := by
    intro q hlo hhi
    simpa [e, W₁, pdLyapunovVec_one] using le_delayedWindowMax e ht1 hM21 hlo hhi 1
  have hv_le : ∀ q, max (t + 1 - (2 * M + 1)) 1 ≤ q → q ≤ t →
      ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar q‖ ≤ Unorm * W₀ := by
    intro q hlo hhi
    exact (norm_pdIterErrVec_le_of_mul W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar
      hUUinv hU q).trans (mul_le_mul_of_nonneg_left (hwin0 q hlo hhi) hUnorm_nn)
  let B : ℝ := γ * (Unorm * (Gnorm + 2 * Gbar * (M : ℝ)) * W₀ +
    Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * W₁)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hc : 0 ≤ Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hρ (mul_nonneg hAbar_nn (Real.sqrt_nonneg _)))
    positivity
  have hstep_j : ∀ p : Fin M, ∀ j ∈ Finset.Ico (visitCounter pSeq t p) t,
      ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
        pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j‖ ≤ B := by
    intro p j hj
    obtain ⟨htau_lo, _⟩ := le_visitCounter_of_isBoundedSampleDelay hbd htM1 p
    have hj_lo : visitCounter pSeq t p ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_hi : j < t := (Finset.mem_Ico.mp hj).2
    have hjM1 : M + 1 ≤ j := by omega
    have hgrad_j :
        ‖pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit j -
          pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit j‖ ≤
        Gbar * (M : ℝ) * (2 * Unorm * W₀) +
          Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * W₁ := by
      refine norm_gradDiff_le_of_bound hW Ap Cp bpi Ahat Chat bhat hρ γ hβ hbd hA hC hb
        θInit wInit θstar wstar hGbar hAbar (by positivity) hjM1 ?_ ?_
      · intro p' ℓ hℓ
        obtain ⟨hℓ_lo_tau, _⟩ := le_visitCounter_of_isBoundedSampleDelay hbd hjM1 p'
        have hℓ_lo : visitCounter pSeq j p' ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
        have hℓ_hi : ℓ < j := (Finset.mem_Ico.mp hℓ).2
        have hℓ1 : ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (ℓ + 1)‖ ≤
            Unorm * W₀ := hv_le (ℓ + 1) (by omega) (by omega)
        have hℓ0 : ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar ℓ‖ ≤
            Unorm * W₀ := hv_le ℓ (by omega) (by omega)
        calc ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (ℓ + 1) -
              pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar ℓ‖
            ≤ ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (ℓ + 1)‖ +
              ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar ℓ‖ :=
              norm_sub_le _ _
          _ ≤ Unorm * W₀ + Unorm * W₀ := add_le_add hℓ1 hℓ0
          _ = 2 * Unorm * W₀ := by ring
      · intro p'
        obtain ⟨hτ'_lo, _⟩ := le_visitCounter_of_isBoundedSampleDelay hbd hjM1 p'
        have hτ'_hi := visitCounter_le pSeq j p'
        exact hwin1 (visitCounter pSeq j p') (by omega) (by omega)
    have hrec_j := pdIterErrVec_succ_eq hW Ap Cp bpi Ahat Chat bhat ρ γ hβ hbd θInit wInit
      θstar wstar hp hd hjM1
    have hdiff_j :
        pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar (j + 1) -
          pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j =
        γ • ((pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit j -
          pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit j) -
          (saddleMatrixG Ahat Chat ρ β).toEuclideanLin
            (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)) := by
      rw [hrec_j, one_sub_smul_toEuclideanLin]
      module
    have hGv_j :
        ‖(saddleMatrixG Ahat Chat ρ β).toEuclideanLin
            (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)‖ ≤
          Gnorm * (Unorm * W₀) := by
      calc ‖(saddleMatrixG Ahat Chat ρ β).toEuclideanLin
              (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)‖
          ≤ ‖saddleMatrixG (N := N) Ahat Chat ρ β‖ *
              ‖pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j‖ :=
            norm_toEuclideanLin_le _ _
        _ ≤ Gnorm * (Unorm * W₀) :=
            mul_le_mul hG (hv_le j (by omega) (by omega)) (norm_nonneg _) hGnorm_nn
    rw [hdiff_j, norm_smul, Real.norm_of_nonneg hγ]
    refine mul_le_mul_of_nonneg_left ?_ hγ
    calc ‖(pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit j -
            pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit j) -
          (saddleMatrixG Ahat Chat ρ β).toEuclideanLin
            (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)‖
        ≤ ‖pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit j -
              pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit j‖ +
            ‖(saddleMatrixG Ahat Chat ρ β).toEuclideanLin
              (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar j)‖ :=
          norm_sub_le _ _
      _ ≤ (Gbar * (M : ℝ) * (2 * Unorm * W₀) +
            Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * W₁) +
            Gnorm * (Unorm * W₀) :=
          add_le_add hgrad_j hGv_j
      _ = Unorm * (Gnorm + 2 * Gbar * (M : ℝ)) * W₀ +
            Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * W₁ := by ring
  have hgrad_t :
      ‖pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t -
          pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t‖ ≤
        Gbar * (M : ℝ) * B +
          Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * W₁ := by
    refine norm_gradDiff_le_of_bound hW Ap Cp bpi Ahat Chat bhat hρ γ hβ hbd hA hC hb
      θInit wInit θstar wstar hGbar hAbar hB_nn htM1 hstep_j ?_
    intro p
    obtain ⟨hτ_lo, _⟩ := le_visitCounter_of_isBoundedSampleDelay hbd htM1 p
    have hτ_hi := visitCounter_le pSeq t p
    exact hwin1 (visitCounter pSeq t p) (by omega) hτ_hi
  have hrec_t := pdIterErrVec_succ_eq hW Ap Cp bpi Ahat Chat bhat ρ γ hβ hbd θInit wInit
    θstar wstar hp hd htM1
  have hconj :
      Uinv.toEuclideanLin ((1 - γ • saddleMatrixG Ahat Chat ρ β).toEuclideanLin
          (pdIterErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar t)) =
        (1 - γ • Matrix.diagonal eig).toEuclideanLin
          (pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t) := by
    have hmat : Uinv * (1 - γ • saddleMatrixG Ahat Chat ρ β) * U =
        1 - γ • Matrix.diagonal eig := by
      have hdet_mul : U.det * Uinv.det = 1 := by rw [← Matrix.det_mul, hUUinv, Matrix.det_one]
      have hdetU : IsUnit U.det :=
        ⟨⟨U.det, Uinv.det, hdet_mul, by rw [mul_comm, hdet_mul]⟩, rfl⟩
      have hUinv_eq : U⁻¹ = Uinv := Matrix.inv_eq_right_inv hUUinv
      have hUinvU : Uinv * U = 1 := by rw [← hUinv_eq]; exact Matrix.nonsing_inv_mul U hdetU
      calc Uinv * (1 - γ • saddleMatrixG Ahat Chat ρ β) * U
          = Uinv * U - γ • (Uinv * saddleMatrixG Ahat Chat ρ β * U) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_assoc]
        _ = 1 - γ • Matrix.diagonal eig := by rw [hUinvU, hdiag]
    have hmat2 :
        Uinv * (1 - γ • saddleMatrixG Ahat Chat ρ β) = (1 - γ • Matrix.diagonal eig) * Uinv := by
      calc Uinv * (1 - γ • saddleMatrixG Ahat Chat ρ β)
          = (Uinv * (1 - γ • saddleMatrixG Ahat Chat ρ β) * U) * Uinv := by
            rw [Matrix.mul_assoc, hUUinv, Matrix.mul_one]
        _ = (1 - γ • Matrix.diagonal eig) * Uinv := by rw [hmat]
    rw [pdTransformedErrVec_def, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hmat2]
  have hvhat_eq :
      pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv (t + 1) =
        (1 - γ • Matrix.diagonal eig).toEuclideanLin
            (pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t) +
          γ • Uinv.toEuclideanLin
            (pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t -
              pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t) := by
    rw [pdTransformedErrVec_def, hrec_t, map_add, map_smul, hconj]
  have hmain :
      ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv (t + 1)‖ ≤
        (1 - γ * α) * W₀ +
          γ * UinvNorm * (Gbar * (M : ℝ) * B +
            Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * W₁) := by
    rw [hvhat_eq]
    have h1 :
        ‖(1 - γ • Matrix.diagonal eig).toEuclideanLin
            (pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t)‖ ≤
          (1 - γ * α) * W₀ := by
      calc ‖(1 - γ • Matrix.diagonal eig).toEuclideanLin _‖
          ≤ ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ *
              ‖pdTransformedErrVec W Ap Cp bpi ρ γ β pSeq θInit wInit θstar wstar Uinv t‖ :=
            norm_toEuclideanLin_le _ _
        _ ≤ (1 - γ * α) * W₀ :=
            mul_le_mul heig_norm (hwin0 t (by omega) le_rfl) (norm_nonneg _) h1γα_nn
    have h2 :
        ‖γ • Uinv.toEuclideanLin
            (pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t -
              pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t)‖ ≤
          γ * UinvNorm * (Gbar * (M : ℝ) * B +
            Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * W₁) := by
      rw [norm_smul, Real.norm_of_nonneg hγ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hγ
      calc ‖Uinv.toEuclideanLin _‖
          ≤ ‖Uinv‖ * ‖pdCentralGradVec W Ap Cp bpi Ahat Chat bhat ρ γ β pSeq θInit wInit t -
              pdAlgoGradVec W Ap Cp bpi ρ γ β pSeq θInit wInit t‖ :=
            norm_toEuclideanLin_le Uinv _
        _ ≤ UinvNorm * (Gbar * (M : ℝ) * B +
              Real.sqrt (N : ℝ) * (ρ + Abar * Real.sqrt (β * (N : ℝ))) * W₁) :=
            mul_le_mul hUinv hgrad_t (norm_nonneg _) hUinv_nn
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [pdLyapunovVec_zero, Fin.sum_univ_three]
  simp only [lyapunovDelayMatrix_zero_zero, lyapunovDelayMatrix_zero_one,
    lyapunovDelayMatrix_zero_two, delayCoeff1_def, delayCoeff2_def, delayCoeff3_def,
    zero_mul, add_zero]
  refine hmain.trans_eq ?_
  dsimp only [e, W₀, W₁, B]
  ring

end Papers.arxiv_1806_00877
