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

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_1806_00877.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Primal-Dual Saddle Matrix `G`, Consensus Decomposition & Real Eigenbounds (`arXiv:1806.00877v4`)

Formalizes the block saddle matrix setup of Appendix A and Appendix A.2
of `arXiv:1806.00877v4`:
1. The `(d + Nd) × (d + Nd)` primal-dual saddle block matrix `G`, sample matrices `G_p`,
   right-hand side `saddleRHS`, optimality condition (Eq. (A.1)), sample averaging
   `G = M⁻¹ ∑ p, G_p`, and centralized batch gradient relation (Eq. (A.6)).
2. Orthogonal consensus/disagreement decomposition via `Matrix.exists_isDisagreementBasis_fin`
   reducing `G` to `reducedSaddleMatrixG0` (`2d × 2d`) plus `(N - 1)` copies of `β • Ĉ`, yielding
   `N`-independent spectral norm bounds on `G` and `G_p`.
3. `J`-orthogonality exclusion lemma `reducedSaddleMatrixG0_norm_eq_contradiction` and sharp
   bounds `reducedSaddleMatrixG0_eigenvalue_bounds` on all real eigenvalues of `G₀` (including the
   factor-of-8 upper bound relative to Eq. (A.7)).

## Main declarations

- `Papers.arxiv_1806_00877.saddleMatrixG`, `saddleMatrixGp`, `saddleRHS`,
  `sampleAvgMat_saddleMatrixGp_eq`, `saddleMatrixG_mulVec_sol_eq`,
  `centralGrad_blockVec_eq_saddleMatrixG_mulVec`: saddle system and gradient identity.
- `Papers.arxiv_1806_00877.reducedSaddleMatrixG0`, `saddleOrth`, `blockDiagProd`,
  `saddleOrth_transpose_mul_saddleMatrixG_mul_saddleOrth`, `saddleMatrixG_orth_norm`,
  `saddleMatrixG_norm_fin_one`, `saddleMatrixGp_orth_norm_le`: consensus reduction and
  `N`-independent norm bounds.
- `Papers.arxiv_1806_00877.reducedSaddleMatrixG0_norm_eq_contradiction`,
  `Papers.arxiv_1806_00877.reducedSaddleMatrixG0_eigenvalue_bounds`: `J`-orthogonality exclusion
  and sharp real eigenvalue bounds for `G₀`.

## Source correspondence

- `append_betterProof_typo.tex`: Eq. (A.1) (`saddleMatrixG`, `saddleRHS`,
  `saddleMatrixG_mulVec_sol_eq`), Eq. (A.2) (`saddleMatrixGp`,
  `sampleAvgMat_saddleMatrixGp_eq`), Eq. (A.6) (Appendix A.2,
  `centralGrad_blockVec_eq_saddleMatrixG_mulVec`), Eq. (A.7)
  (`reducedSaddleMatrixG0_eigenvalue_bounds`), Eq. (A.9)
  (`saddleMatrixG_orth_norm`, `saddleMatrixGp_orth_norm_le`).

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) for documented statement
discrepancies in `arXiv:1806.00877v4` (specifically the omitted factor of `8` in
Eq. (A.7)).
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Block Saddle Matrices `G` and `G_p` & Gradient Identities -/

/-- Full `(d + Nd) × (d + Nd)` primal-dual saddle block matrix `G` from Eq. (A.1). -/
noncomputable def saddleMatrixG {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ :=
  Matrix.fromBlocks
    (ρ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Matrix.of fun k (jl : Fin N × Fin d) ↦ Real.sqrt (β / N) * Ahat jl.2 k)
    (Matrix.of fun (ik : Fin N × Fin d) l ↦ -Real.sqrt (β / N) * Ahat ik.2 l)
    (Matrix.of fun (ik jl : Fin N × Fin d) ↦ if ik.1 = jl.1 then β * Chat ik.2 jl.2 else 0)

theorem saddleMatrixG_def {N d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    saddleMatrixG (N := N) Ahat Chat ρ β =
      Matrix.fromBlocks
        (ρ • (1 : Matrix (Fin d) (Fin d) ℝ))
        (Matrix.of fun k (jl : Fin N × Fin d) ↦ Real.sqrt (β / N) * Ahat jl.2 k)
        (Matrix.of fun (ik : Fin N × Fin d) l ↦ -Real.sqrt (β / N) * Ahat ik.2 l)
        (Matrix.of fun (ik jl : Fin N × Fin d) ↦
          if ik.1 = jl.1 then β * Chat ik.2 jl.2 else 0) := by
  rfl

@[simp, grind =]
theorem saddleMatrixG_inl_inl {N d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (ρ β : ℝ) (k l : Fin d) :
    saddleMatrixG (N := N) Ahat Chat ρ β (Sum.inl k) (Sum.inl l) =
      ρ * (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
  rfl

@[simp, grind =]
theorem saddleMatrixG_inl_inr {N d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (ρ β : ℝ) (k : Fin d) (i : Fin N) (l : Fin d) :
    saddleMatrixG (N := N) Ahat Chat ρ β (Sum.inl k) (Sum.inr (i, l)) =
      Real.sqrt (β / N) * Ahat l k := by
  rfl

@[simp, grind =]
theorem saddleMatrixG_inr_inl {N d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (ρ β : ℝ) (i : Fin N) (k l : Fin d) :
    saddleMatrixG (N := N) Ahat Chat ρ β (Sum.inr (i, k)) (Sum.inl l) =
      -Real.sqrt (β / N) * Ahat k l := by
  rfl

@[simp, grind =]
theorem saddleMatrixG_inr_inr {N d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (ρ β : ℝ) (i j : Fin N) (k l : Fin d) :
    saddleMatrixG (N := N) Ahat Chat ρ β (Sum.inr (i, k)) (Sum.inr (j, l)) =
      if i = j then β * Chat k l else 0 := by
  rfl

/-- Single-sample primal-dual saddle block matrix `G_p` (Eq. (A.2)). -/
noncomputable def saddleMatrixGp {N d : ℕ}
    (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ :=
  saddleMatrixG Ap Cp ρ β

theorem saddleMatrixGp_def {N d : ℕ} (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    saddleMatrixGp (N := N) Ap Cp ρ β = saddleMatrixG Ap Cp ρ β := by
  rfl

@[simp, grind =]
theorem saddleMatrixGp_eq {N d : ℕ} (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    saddleMatrixGp (N := N) Ap Cp ρ β = saddleMatrixG Ap Cp ρ β := by
  rfl

/-- Stacked right-hand side vector `(0, -√(β / N) b̂_1, ..., -√(β / N) b̂_N)` of
Eq. (A.1). -/
noncomputable def saddleRHS {N d : ℕ} (bhat : Fin N → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) :=
  blockVec 0 (fun i ↦ (-Real.sqrt (β / N)) • bhat i)

theorem saddleRHS_def {N d : ℕ} (bhat : Fin N → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    saddleRHS bhat β = blockVec 0 (fun i ↦ (-Real.sqrt (β / N)) • bhat i) := by
  rfl

@[simp, grind =]
theorem saddleRHS_ofLp_inl {N d : ℕ} (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (k : Fin d) :
    (saddleRHS bhat β).ofLp (Sum.inl k) = 0 := by
  simp [saddleRHS_def]

@[simp, grind =]
theorem saddleRHS_ofLp_inr {N d : ℕ} (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (i : Fin N) (k : Fin d) :
    (saddleRHS bhat β).ofLp (Sum.inr (i, k)) = -Real.sqrt (β / N) * (bhat i).ofLp k := by
  simp [saddleRHS_def]

/-- Sample average identity `(M : ℝ)⁻¹ • ∑ p, G_p = G`. -/
theorem sampleAvgMat_saddleMatrixGp_eq {N M d : ℕ} (hM : 1 ≤ M)
    {Ap Cp : Fin M → Matrix (Fin d) (Fin d) ℝ} {Ahat Chat : Matrix (Fin d) (Fin d) ℝ}
    (hA : sampleAvgMat Ap = Ahat) (hC : sampleAvgMat Cp = Chat) (ρ β : ℝ) :
    (M : ℝ)⁻¹ • ∑ p : Fin M, saddleMatrixGp (N := N) (Ap p) (Cp p) ρ β =
      saddleMatrixG Ahat Chat ρ β := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, saddleMatrixGp_eq]
  rcases x with k | ⟨i, k⟩ <;> rcases y with l | ⟨j, l⟩
  · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hM0]
  · have hkl := congrFun (congrFun hA l) k
    simp only [sampleAvgMat_apply] at hkl
    simp only [saddleMatrixG_inl_inr, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (M : ℝ)⁻¹ _, mul_assoc, hkl]
  · have hkl := congrFun (congrFun hA k) l
    simp only [sampleAvgMat_apply] at hkl
    simp only [saddleMatrixG_inr_inl, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (M : ℝ)⁻¹ _, mul_assoc, hkl]
  · by_cases hij : i = j
    · subst hij
      have hkl := congrFun (congrFun hC k) l
      simp only [sampleAvgMat_apply] at hkl
      simp only [saddleMatrixG_inr_inr, ↓reduceIte, ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (M : ℝ)⁻¹ _, mul_assoc, hkl]
    · simp [hij]

private lemma sqrt_div_mul_inv_sqrt_mul {β : ℝ} {N : ℕ} (hN : 0 < N) (hβ : 0 < β) :
    Real.sqrt (β / N) * (Real.sqrt (β * N))⁻¹ = (N : ℝ)⁻¹ := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.sqrt_div hβ.le, Real.sqrt_mul hβ.le, mul_inv, div_eq_mul_inv]
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  calc Real.sqrt β * (Real.sqrt N)⁻¹ * ((Real.sqrt β)⁻¹ * (Real.sqrt N)⁻¹)
      = (Real.sqrt β * (Real.sqrt β)⁻¹) * ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹) := by ring
    _ = 1 * (Real.sqrt N * Real.sqrt N)⁻¹ := by rw [mul_inv_cancel₀ hsβ, ← mul_inv]
    _ = (N : ℝ)⁻¹ := by rw [one_mul, Real.mul_self_sqrt hNr.le]

private lemma mul_inv_sqrt_mul {β : ℝ} {N : ℕ} (hN : 0 < N) (hβ : 0 < β) :
    β * (Real.sqrt (β * N))⁻¹ = Real.sqrt (β / N) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.sqrt_mul hβ.le, Real.sqrt_div hβ.le, mul_inv, div_eq_mul_inv]
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  calc β * ((Real.sqrt β)⁻¹ * (Real.sqrt N)⁻¹)
      = (Real.sqrt β * Real.sqrt β) * ((Real.sqrt β)⁻¹ * (Real.sqrt N)⁻¹) := by
          rw [Real.mul_self_sqrt hβ.le]
    _ = Real.sqrt β * (Real.sqrt β * (Real.sqrt β)⁻¹) * (Real.sqrt N)⁻¹ := by ring
    _ = Real.sqrt β * (Real.sqrt N)⁻¹ := by rw [mul_inv_cancel₀ hsβ, mul_one]

private lemma saddleMatrixG_toEuclideanLin_blockVec {N d : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    (saddleMatrixG Ahat Chat ρ β).toEuclideanLin
        (blockVec θ (fun i ↦ (Real.sqrt (β * N))⁻¹ • w i)) =
      blockVec (centralPrimalGrad Ahat ρ θ w)
        (fun i ↦ (-Real.sqrt (β / N)) •
          (Ahat.toEuclideanLin θ - Chat.toEuclideanLin (w i))) := by
  have h1 := sqrt_div_mul_inv_sqrt_mul hN hβ
  have h2 := mul_inv_sqrt_mul hN hβ
  ext x
  change ((saddleMatrixG Ahat Chat ρ β) *ᵥ
    (blockVec θ (fun i ↦ (Real.sqrt (β * N))⁻¹ • w i)).ofLp) x = _
  rcases x with k | ⟨i, k⟩
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      saddleMatrixG_inl_inl, saddleMatrixG_inl_inr, blockVec_ofLp_inl, blockVec_ofLp_inr,
      PiLp.smul_apply, smul_eq_mul, centralPrimalGrad_apply, PiLp.add_apply,
      toLpLin_apply]
    have hdiag : ∑ l : Fin d, ρ * (1 : Matrix (Fin d) (Fin d) ℝ) k l * θ.ofLp l =
        ρ * θ.ofLp k := by
      simp [Matrix.one_apply]
    have hcross :
        ∑ j : Fin N, ∑ l : Fin d, Real.sqrt (β / N) * Ahat l k *
          ((Real.sqrt (β * N))⁻¹ * (w j).ofLp l) =
        (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ l : Fin d, Ahat l k * (w j).ofLp l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      calc Real.sqrt (β / N) * Ahat l k * ((Real.sqrt (β * N))⁻¹ * (w j).ofLp l)
          = (Real.sqrt (β / N) * (Real.sqrt (β * N))⁻¹) * (Ahat l k * (w j).ofLp l) := by ring
        _ = (N : ℝ)⁻¹ * (Ahat l k * (w j).ofLp l) := by rw [h1]
    rw [hdiag, hcross]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, mulVec, dotProduct,
      Matrix.transpose_apply]
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      saddleMatrixG_inr_inl, saddleMatrixG_inr_inr, blockVec_ofLp_inl, blockVec_ofLp_inr,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, toLpLin_apply]
    have hleft : ∑ l : Fin d, -Real.sqrt (β / N) * Ahat k l * θ.ofLp l =
        -Real.sqrt (β / N) * ∑ l : Fin d, Ahat k l * θ.ofLp l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hright :
        ∑ j : Fin N, ∑ l : Fin d, (if i = j then β * Chat k l else 0) *
          ((Real.sqrt (β * N))⁻¹ * (w j).ofLp l) =
        Real.sqrt (β / N) * ∑ l : Fin d, Chat k l * (w i).ofLp l := by
      have hsub : ∀ j : Fin N, (∑ l : Fin d, (if i = j then β * Chat k l else 0) *
            ((Real.sqrt (β * N))⁻¹ * (w j).ofLp l)) =
          if i = j then ∑ l : Fin d, β * Chat k l * ((Real.sqrt (β * N))⁻¹ * (w j).ofLp l)
          else 0 := fun j ↦ by split_ifs <;> simp
      simp only [hsub, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      calc β * Chat k l * ((Real.sqrt (β * N))⁻¹ * (w i).ofLp l)
          = (β * (Real.sqrt (β * N))⁻¹) * (Chat k l * (w i).ofLp l) := by ring
        _ = Real.sqrt (β / N) * (Chat k l * (w i).ofLp l) := by rw [h2]
    rw [hleft, hright]; ring

/-- Primal-dual first-order optimality equivalence `G x⋆ = rhs` (Eq. (A.1)). -/
theorem saddleMatrixG_mulVec_sol_eq {N d : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (wstar : Fin N → EuclideanSpace ℝ (Fin d)) :
    let xstar := blockVec θstar (fun i ↦ (Real.sqrt (β * N))⁻¹ • wstar i)
    (saddleMatrixG Ahat Chat ρ β).toEuclideanLin xstar = saddleRHS bhat β ↔
      centralPrimalGrad Ahat ρ θstar wstar = 0 ∧
        ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0 := by
  dsimp only
  rw [saddleMatrixG_toEuclideanLin_blockVec hN hβ, saddleRHS_def]
  have hs_ne : -Real.sqrt (β / N) ≠ 0 := by
    have hpos : 0 < Real.sqrt (β / N) := Real.sqrt_pos.mpr (div_pos hβ (Nat.cast_pos.mpr hN))
    linarith
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_⟩
    · ext k
      have hk := congrArg (fun v ↦ v.ofLp (Sum.inl k)) h
      simpa using hk
    · rw [centralDualGrad_apply, sub_eq_zero]
      ext k
      have hk := congrArg (fun v ↦ v.ofLp (Sum.inr (i, k))) h
      simp only [blockVec_ofLp_inr, PiLp.smul_apply, smul_eq_mul] at hk
      exact mul_left_cancel₀ hs_ne hk
  · rintro ⟨hp, hd⟩
    ext x
    rcases x with k | ⟨i, k⟩
    · have hk := congrArg (fun v ↦ v.ofLp k) hp
      simpa [centralPrimalGrad_apply, WithLp.ofLp_sum, Finset.sum_apply] using hk
    · have hi : Ahat.toEuclideanLin θstar - Chat.toEuclideanLin (wstar i) = bhat i := by
        have h0 := hd i
        rw [centralDualGrad_apply, sub_eq_zero] at h0
        exact h0
      simp [hi]

/-- Exact centralized gradient identity `h = G v` (Eq. (A.6), Appendix A.2). -/
theorem centralGrad_blockVec_eq_saddleMatrixG_mulVec {N d : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (θ θstar : EuclideanSpace ℝ (Fin d)) (w wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hp : centralPrimalGrad Ahat ρ θstar wstar = 0)
    (hd : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0) :
    let hVec := blockVec (centralPrimalGrad Ahat ρ θ w)
      (fun i ↦ (-Real.sqrt (β / N)) • centralDualGrad Ahat Chat (bhat i) θ (w i))
    let vVec := blockVec (θ - θstar) (fun i ↦ (Real.sqrt (β * N))⁻¹ • (w i - wstar i))
    hVec = (saddleMatrixG Ahat Chat ρ β).toEuclideanLin vVec := by
  dsimp only
  have hv : blockVec (θ - θstar) (fun i ↦ (Real.sqrt (β * N))⁻¹ • (w i - wstar i)) =
      blockVec θ (fun i ↦ (Real.sqrt (β * N))⁻¹ • w i) -
        blockVec θstar (fun i ↦ (Real.sqrt (β * N))⁻¹ • wstar i) := by
    ext x; rcases x with k | ⟨i, k⟩ <;> simp [smul_sub]
  rw [hv, map_sub, saddleMatrixG_toEuclideanLin_blockVec hN hβ,
    (saddleMatrixG_mulVec_sol_eq hN hβ Ahat Chat bhat ρ θstar wstar).mpr ⟨hp, hd⟩]
  ext x
  rcases x with k | ⟨i, k⟩
  · simp
  · simp [centralDualGrad_apply]; ring

/-! ### 2. Orthogonal Consensus/Disagreement Decomposition & `N`-Independent Norm Bounds -/

/-- Reduced `2d × 2d` (`N = 1`) saddle block matrix `G₀`. -/
noncomputable def reducedSaddleMatrixG0 {d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (ρ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Real.sqrt β • Ahatᵀ)
    ((-Real.sqrt β) • Ahat)
    (β • Chat)

theorem reducedSaddleMatrixG0_def {d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    reducedSaddleMatrixG0 Ahat Chat ρ β =
      Matrix.fromBlocks (ρ • (1 : Matrix (Fin d) (Fin d) ℝ))
        (Real.sqrt β • Ahatᵀ) ((-Real.sqrt β) • Ahat) (β • Chat) := by
  rfl

@[simp, grind =]
theorem reducedSaddleMatrixG0_inl_inl {d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (ρ β : ℝ) (k l : Fin d) :
    reducedSaddleMatrixG0 Ahat Chat ρ β (Sum.inl k) (Sum.inl l) =
      ρ * (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
  rfl

@[simp, grind =]
theorem reducedSaddleMatrixG0_inl_inr {d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (ρ β : ℝ) (k l : Fin d) :
    reducedSaddleMatrixG0 Ahat Chat ρ β (Sum.inl k) (Sum.inr l) = Real.sqrt β * Ahat l k := by
  rfl

@[simp, grind =]
theorem reducedSaddleMatrixG0_inr_inl {d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (ρ β : ℝ) (k l : Fin d) :
    reducedSaddleMatrixG0 Ahat Chat ρ β (Sum.inr k) (Sum.inl l) = -Real.sqrt β * Ahat k l := by
  rfl

@[simp, grind =]
theorem reducedSaddleMatrixG0_inr_inr {d : ℕ} (Ahat Chat : Matrix (Fin d) (Fin d) ℝ)
    (ρ β : ℝ) (k l : Fin d) :
    reducedSaddleMatrixG0 Ahat Chat ρ β (Sum.inr k) (Sum.inr l) = β * Chat k l := by
  rfl

private noncomputable def dualOrthBasis {N d : ℕ} (R : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    Matrix (Fin N × Fin d) (Fin d ⊕ (Fin (N - 1) × Fin d)) ℝ :=
  Matrix.of fun (ik : Fin N × Fin d) jl ↦ match jl with
    | Sum.inl l => if ik.2 = l then Matrix.consensusUnitVec (Fin N) ik.1 else 0
    | Sum.inr jl' => if ik.2 = jl'.2 then R ik.1 jl'.1 else 0

/-- Orthogonal consensus/disagreement change-of-basis matrix decomposing `saddleMatrixG` into
`reducedSaddleMatrixG0` and `N - 1` identical disagreement blocks. -/
noncomputable def saddleOrth {N d : ℕ} (R : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    Matrix (Fin d ⊕ (Fin N × Fin d)) ((Fin d ⊕ Fin d) ⊕ (Fin (N - 1) × Fin d)) ℝ :=
  (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (dualOrthBasis R)).submatrix
    id (Equiv.sumAssoc (Fin d) (Fin d) (Fin (N - 1) × Fin d))

/-- Block-diagonal matrix repeating `K` copies of a `d × d` matrix `M` along `Fin K × Fin d`. -/
def blockDiagProd (K : ℕ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ :=
  Matrix.of fun ik jl ↦ if ik.1 = jl.1 then M ik.2 jl.2 else 0

/-- `blockDiagProd K 1 = 1`. -/
theorem blockDiagProd_one (K d : ℕ) :
    blockDiagProd K (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> simp [blockDiagProd, Matrix.one_apply, hij, Prod.ext_iff]

/-- `(blockDiagProd K M)ᵀ = blockDiagProd K Mᵀ`. -/
theorem blockDiagProd_transpose {K d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagProd K M)ᵀ = blockDiagProd K Mᵀ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [blockDiagProd, eq_comm]

/-- `blockDiagProd K M₁ * blockDiagProd K M₂ = blockDiagProd K (M₁ * M₂)`. -/
theorem blockDiagProd_mul {K d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) :
    blockDiagProd K M₁ * blockDiagProd K M₂ = blockDiagProd K (M₁ * M₂) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagProd, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i
      (fun a _ ha ↦ Finset.sum_eq_zero fun x _ ↦ by simp [ha])
      (by simp)]
    simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases ha : i = a
    · subst ha; simp [hij]
    · simp [ha]

/-- `blockDiagProd K (diagonal f)` is the diagonal matrix repeating `f` across `Fin K`. -/
theorem blockDiagProd_diagonal {K d : ℕ} (f : Fin d → ℝ) :
    blockDiagProd K (Matrix.diagonal f) = Matrix.diagonal (fun ik : Fin K × Fin d ↦ f ik.2) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [blockDiagProd, Matrix.diagonal_apply, hij, hkl, Prod.ext_iff]

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm x
  rw [← Matrix.l2_opNorm_def] at h
  exact h

/-- Spectral norm bound `‖blockDiagProd K M‖ ≤ ‖M‖`. -/
theorem l2_opNorm_blockDiagProd_le (K : ℕ) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖blockDiagProd K M‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let xs : Fin K → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun k ↦ x.ofLp (i, k))
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : Fin K, ‖xs i‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl
  have hnorm_Mx : ‖((blockDiagProd K M).toEuclideanLin x)‖ ^ 2 =
      ∑ i : Fin K, ‖M.toEuclideanLin (xs i)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : ((blockDiagProd K M).toEuclideanLin x).ofLp (i, k) =
        (M.toEuclideanLin (xs i)).ofLp k := by
      simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagProd, xs]
    rw [hcoord]
  have hsq : ‖((blockDiagProd K M).toEuclideanLin x)‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    rw [hnorm_Mx, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : ‖M.toEuclideanLin (xs i)‖ ≤ ‖M‖ * ‖xs i‖ := norm_toEuclideanLin_le M (xs i)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg M) (norm_nonneg x))

private lemma dualOrthBasis_orth {N d : ℕ} [NeZero N] {R : Matrix (Fin N) (Fin (N - 1)) ℝ}
    (hR : Matrix.IsDisagreementBasis R) :
    (dualOrthBasis (d := d) R)ᵀ * dualOrthBasis (d := d) R = 1 ∧
      dualOrthBasis (d := d) R * (dualOrthBasis (d := d) R)ᵀ = 1 := by
  have hrr := Matrix.consensusUnitVec_dotProduct_self (ι := Fin N)
  constructor
  · ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Matrix.one_apply]
    rcases x with k | ⟨j₁, k⟩ <;> rcases y with l | ⟨j₂, l⟩
    · by_cases hkl : k = l
      · subst hkl
        simpa [dualOrthBasis, dotProduct] using hrr
      · simp [dualOrthBasis, hkl, Ne.symm hkl]
    · by_cases hkl : k = l
      · subst hkl
        simpa [dualOrthBasis, dotProduct] using hR.dotProduct_consensusUnitVec_col j₂
      · simp [dualOrthBasis, Ne.symm hkl]
    · by_cases hkl : k = l
      · subst hkl
        simpa [dualOrthBasis, dotProduct, mul_comm] using hR.dotProduct_consensusUnitVec_col j₁
      · simp [dualOrthBasis, Ne.symm hkl]
    · by_cases hkl : k = l
      · subst hkl
        have h1 := congrFun (congrFun hR.transpose_mul_self j₁) j₂
        simpa [dualOrthBasis, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff] using h1
      · simp [dualOrthBasis, hkl, Ne.symm hkl, Prod.ext_iff]
  · ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      have hRR := congrFun (congrFun hR.mul_transpose i₁) i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusProjMatrix_eq_one_sub_vecMulVec,
        Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply] at hRR
      have h1 : ∑ l : Fin d, (if k₁ = l then consensusUnitVec (Fin N) i₁ else 0) *
          (if k₁ = l then consensusUnitVec (Fin N) i₂ else 0) =
          consensusUnitVec (Fin N) i₁ * consensusUnitVec (Fin N) i₂ := by
        simp
      have h2 : ∑ j : Fin (N - 1), ∑ l : Fin d,
          (if k₁ = l then R i₁ j else 0) * (if k₁ = l then R i₂ j else 0) =
          ∑ j : Fin (N - 1), R i₁ j * R i₂ j := by
        refine Finset.sum_congr rfl fun j _ ↦ by simp
      simp only [dualOrthBasis, Matrix.of_apply, Prod.ext_iff, and_true]
      rw [h1, h2, hRR]; ring
    · have h1 : ∑ l : Fin d, (if k₁ = l then consensusUnitVec (Fin N) i₁ else 0) *
          (if k₂ = l then consensusUnitVec (Fin N) i₂ else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          by_cases h : k₁ = l
          · subst h; simp [Ne.symm hk]
          · simp [h]
      have h2 : ∑ j : Fin (N - 1), ∑ l : Fin d,
          (if k₁ = l then R i₁ j else 0) * (if k₂ = l then R i₂ j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ by
          by_cases h : k₁ = l
          · subst h; simp [Ne.symm hk]
          · simp [h]
      simp only [dualOrthBasis, Matrix.of_apply, Prod.ext_iff, hk, and_false, ↓reduceIte]
      rw [h1, h2, add_zero]

/-- Orthogonality of `saddleOrth R` (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`) for any disagreement basis
`R`. -/
theorem saddleOrth_orth {N d : ℕ} [NeZero N] {R : Matrix (Fin N) (Fin (N - 1)) ℝ}
    (hR : Matrix.IsDisagreementBasis R) :
    (saddleOrth (d := d) R)ᵀ * saddleOrth (d := d) R = 1 ∧
      saddleOrth (d := d) R * (saddleOrth (d := d) R)ᵀ = 1 := by
  obtain ⟨h1, h2⟩ := dualOrthBasis_orth (d := d) hR
  set Q := Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (dualOrthBasis (d := d) R)
  have hQtQ : Qᵀ * Q = 1 := by
    simp only [Q, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, h1, Matrix.fromBlocks_one]
  have hQQt : Q * Qᵀ = 1 := by
    simp only [Q, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, h2, Matrix.fromBlocks_one]
  set e := Equiv.sumAssoc (Fin d) (Fin d) (Fin (N - 1) × Fin d)
  constructor
  · ext a b
    have hab := congrFun (congrFun hQtQ (e a)) (e b)
    simpa [saddleOrth, Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using hab
  · ext a b
    have hab := congrFun (congrFun hQQt a) b
    simp only [saddleOrth, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq] at hab ⊢
    change (∑ j, Q a (e j) * Q b (e j)) = (1 : Matrix _ _ ℝ) a b
    rw [e.sum_comp (fun x ↦ Q a x * Q b x)]
    exact hab

private lemma l2_opNorm_le_one_of_transpose_mul_self {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq γ] {Q : Matrix α γ ℝ} (hQ : Qᵀ * Q = 1) : ‖Q‖ ≤ 1 := by
  classical
  have h1 : ‖(1 : Matrix γ γ ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hsq : ‖Q‖ * ‖Q‖ ≤ 1 * 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
      hQ, mul_one]
    exact h1
  nlinarith [norm_nonneg Q]

private lemma l2_opNorm_eq_of_orth_conj {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {Q : Matrix α γ ℝ}
    (h1 : Qᵀ * Q = 1) (h2 : Q * Qᵀ = 1) (M : Matrix α α ℝ) :
    ‖M‖ = ‖Qᵀ * M * Q‖ := by
  have hQn : ‖Q‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self h1
  have hQtn : ‖Qᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]; exact hQn
  have hle : ‖Qᵀ * M * Q‖ ≤ ‖M‖ := by
    calc ‖Qᵀ * M * Q‖ ≤ ‖Qᵀ * M‖ * ‖Q‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Qᵀ‖ * ‖M‖) * ‖Q‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg Q)
      _ ≤ (1 * ‖M‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hQtn (norm_nonneg M)) hQn
          (norm_nonneg Q) (mul_nonneg zero_le_one (norm_nonneg M))
      _ = ‖M‖ := by ring
  have hge : ‖M‖ ≤ ‖Qᵀ * M * Q‖ := by
    have hM : M = Q * (Qᵀ * M * Q) * Qᵀ := by
      calc M = (Q * Qᵀ) * M * (Q * Qᵀ) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * M * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    calc ‖M‖ = ‖Q * (Qᵀ * M * Q) * Qᵀ‖ := by conv_lhs => rw [hM]
      _ ≤ ‖Q * (Qᵀ * M * Q)‖ * ‖Qᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Q‖ * ‖Qᵀ * M * Q‖) * ‖Qᵀ‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg Qᵀ)
      _ ≤ (1 * ‖Qᵀ * M * Q‖) * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_right hQn (norm_nonneg _)) hQtn (norm_nonneg Qᵀ)
          (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖Qᵀ * M * Q‖ := by ring
  exact le_antisymm hge hle

private lemma l2_opNorm_fromBlocks_zero_le {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (A : Matrix α α ℝ) (B : Matrix γ γ ℝ) :
    ‖Matrix.fromBlocks A 0 0 B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  have hmax : 0 ≤ max ‖A‖ ‖B‖ := le_max_of_le_left (norm_nonneg A)
  refine ContinuousLinearMap.opNorm_le_bound _ hmax fun x ↦ ?_
  let x₁ : EuclideanSpace ℝ α := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
  let x₂ : EuclideanSpace ℝ γ := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
  have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl
  have hMx : ‖(Matrix.fromBlocks A 0 0 B).toEuclideanLin x‖ ^ 2 =
      ‖A.toEuclideanLin x₁‖ ^ 2 + ‖B.toEuclideanLin x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : ((Matrix.fromBlocks A 0 0 B).toEuclideanLin x).ofLp (Sum.inl i) =
          (A.toEuclideanLin x₁).ofLp i := by
        simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, x₁]
      rw [hc]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : ((Matrix.fromBlocks A 0 0 B).toEuclideanLin x).ofLp (Sum.inr j) =
          (B.toEuclideanLin x₂).ofLp j := by
        simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, x₂]
      rw [hc]
  have hA : ‖A.toEuclideanLin x₁‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖x₁‖ ^ 2 := by
    have h1 : ‖A.toEuclideanLin x₁‖ ≤ ‖A‖ * ‖x₁‖ := norm_toEuclideanLin_le A x₁
    calc ‖A.toEuclideanLin x₁‖ ^ 2 ≤ (‖A‖ * ‖x₁‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖A‖ ^ 2 * ‖x₁‖ ^ 2 := mul_pow _ _ _
      _ ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖x₁‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg A) (le_max_left _ _) 2)
            (sq_nonneg _)
  have hB : ‖B.toEuclideanLin x₂‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖x₂‖ ^ 2 := by
    have h1 : ‖B.toEuclideanLin x₂‖ ≤ ‖B‖ * ‖x₂‖ := norm_toEuclideanLin_le B x₂
    calc ‖B.toEuclideanLin x₂‖ ^ 2 ≤ (‖B‖ * ‖x₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖B‖ ^ 2 * ‖x₂‖ ^ 2 := mul_pow _ _ _
      _ ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖x₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg B) (le_max_right _ _) 2)
            (sq_nonneg _)
  have hsq : ‖(Matrix.fromBlocks A 0 0 B).toEuclideanLin x‖ ^ 2 ≤ (max ‖A‖ ‖B‖ * ‖x‖) ^ 2 := by
    rw [hMx, mul_pow, hx, mul_add]
    exact add_le_add hA hB
  exact le_of_sq_le_sq hsq (mul_nonneg hmax (norm_nonneg x))

/-- Spectral norm bound `‖saddleOrth R * fromBlocks A 0 0 (blockDiagProd (N-1) B)‖ ≤ max ‖A‖ ‖B‖`
for any disagreement basis `R`. -/
theorem saddleOrth_mul_fromBlocks_opNorm_le {N d : ℕ} [NeZero N]
    {R : Matrix (Fin N) (Fin (N - 1)) ℝ} (hR : Matrix.IsDisagreementBasis R)
    (A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    ‖saddleOrth (d := d) R * Matrix.fromBlocks A 0 0 (blockDiagProd (N - 1) B)‖ ≤
      max ‖A‖ ‖B‖ := by
  have hQ : ‖saddleOrth (d := d) R‖ ≤ 1 :=
    l2_opNorm_le_one_of_transpose_mul_self (saddleOrth_orth (d := d) hR).1
  have hM : ‖Matrix.fromBlocks A 0 0 (blockDiagProd (N - 1) B)‖ ≤ max ‖A‖ ‖B‖ :=
    (l2_opNorm_fromBlocks_zero_le _ _).trans (max_le_max_left _ (l2_opNorm_blockDiagProd_le _ _))
  calc ‖saddleOrth (d := d) R * Matrix.fromBlocks A 0 0 (blockDiagProd (N - 1) B)‖
      ≤ ‖saddleOrth (d := d) R‖ * ‖Matrix.fromBlocks A 0 0 (blockDiagProd (N - 1) B)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * max ‖A‖ ‖B‖ := mul_le_mul hQ hM (norm_nonneg _) zero_le_one
    _ = max ‖A‖ ‖B‖ := one_mul _

/-- Spectral norm bound `‖fromBlocks A 0 0 (blockDiagProd (N-1) B) * (saddleOrth R)ᵀ‖ ≤ max ‖A‖ ‖B‖`
for any disagreement basis `R`. -/
theorem fromBlocks_mul_saddleOrth_transpose_opNorm_le {N d : ℕ} [NeZero N]
    {R : Matrix (Fin N) (Fin (N - 1)) ℝ} (hR : Matrix.IsDisagreementBasis R)
    (A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.fromBlocks A 0 0 (blockDiagProd (N - 1) B) * (saddleOrth (d := d) R)ᵀ‖ ≤
      max ‖A‖ ‖B‖ := by
  have hQt : ‖(saddleOrth (d := d) R)ᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact l2_opNorm_le_one_of_transpose_mul_self (saddleOrth_orth (d := d) hR).1
  have hM : ‖Matrix.fromBlocks A 0 0 (blockDiagProd (N - 1) B)‖ ≤ max ‖A‖ ‖B‖ :=
    (l2_opNorm_fromBlocks_zero_le _ _).trans (max_le_max_left _ (l2_opNorm_blockDiagProd_le _ _))
  calc ‖Matrix.fromBlocks A 0 0 (blockDiagProd (N - 1) B) * (saddleOrth (d := d) R)ᵀ‖
      ≤ ‖Matrix.fromBlocks A 0 0 (blockDiagProd (N - 1) B)‖ * ‖(saddleOrth (d := d) R)ᵀ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ max ‖A‖ ‖B‖ * 1 := mul_le_mul hM hQt (norm_nonneg _) (le_max_of_le_left (norm_nonneg A))
    _ = max ‖A‖ ‖B‖ := mul_one _

/-- Orthogonal conjugation identity reducing `saddleMatrixG Ahat Chat ρ β` to
`fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0 (blockDiagProd (N - 1) (β • Chat))`. -/
theorem saddleOrth_transpose_mul_saddleMatrixG_mul_saddleOrth {N d : ℕ} [NeZero N]
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) {R : Matrix (Fin N) (Fin (N - 1)) ℝ}
    (hR : Matrix.IsDisagreementBasis R) :
    (saddleOrth (d := d) R)ᵀ * saddleMatrixG Ahat Chat ρ β * saddleOrth (d := d) R =
      Matrix.fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0
        (blockDiagProd (N - 1) (β • Chat)) := by
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrtN_cancel : (N : ℝ) * ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hNr, mul_inv_cancel₀ hN_ne]
  have hrr := Matrix.consensusUnitVec_dotProduct_self (ι := Fin N)
  have hQ_col : ∀ j : Fin (N - 1), ∑ i : Fin N, R i j = 0 := hR.col_sum_eq_zero
  have hQ_orth : ∀ j : Fin (N - 1),
      Matrix.consensusUnitVec (Fin N) ⬝ᵥ (fun i ↦ R i j) = 0 := hR.dotProduct_consensusUnitVec_col
  have hD_sum : ∀ (i : Fin N) (k l : Fin d),
      (∑ j : Fin N, ∑ m : Fin d,
        (if i = j then β * Chat k m else 0) *
          (if m = l then Matrix.consensusUnitVec (Fin N) j else 0)) =
      Matrix.consensusUnitVec (Fin N) i * (β * Chat k l) := by
    intro i k l
    rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hj.symm])
      (by simp)]
    rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [hm]) (by simp)]
    simp [mul_comm]
  have hDR_sum : ∀ (i : Fin N) (k : Fin d) (p : Fin (N - 1)) (l : Fin d),
      (∑ j : Fin N, ∑ m : Fin d,
        (if i = j then β * Chat k m else 0) * (if m = l then R j p else 0)) =
      R i p * (β * Chat k l) := by
    intro i k p l
    rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hj.symm])
      (by simp)]
    rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [hm]) (by simp)]
    simp [mul_comm]
  ext a b
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, saddleOrth, Matrix.submatrix_apply, id_eq]
  rcases a with (k | k) | ⟨q, k⟩ <;> rcases b with (l | l) | ⟨p, l⟩
  · simp [Fintype.sum_sum_type, Matrix.one_apply]
    by_cases h : k = l <;> simp [h, eq_comm]
  · suffices (N : ℝ) * (Real.sqrt β / Real.sqrt N * Ahat l k * (Real.sqrt N)⁻¹) =
        Real.sqrt β * Ahat l k by
      simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, dualOrthBasis, Matrix.one_apply] using
        this
    calc (N : ℝ) * (Real.sqrt β / Real.sqrt N * Ahat l k * (Real.sqrt N)⁻¹)
        = (Real.sqrt β * Ahat l k) * ((N : ℝ) * ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹)) := by
            rw [div_eq_mul_inv]; ring
      _ = Real.sqrt β * Ahat l k := by rw [hsqrtN_cancel, mul_one]
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, dualOrthBasis, ← Finset.mul_sum,
      hQ_col p]
  · suffices (N : ℝ) * ((Real.sqrt N)⁻¹ * (Real.sqrt β / Real.sqrt N * Ahat k l)) =
        Real.sqrt β * Ahat k l by
      simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, dualOrthBasis, Matrix.one_apply] using
        this
    calc (N : ℝ) * ((Real.sqrt N)⁻¹ * (Real.sqrt β / Real.sqrt N * Ahat k l))
        = (Real.sqrt β * Ahat k l) * ((N : ℝ) * ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹)) := by
            rw [div_eq_mul_inv]; ring
      _ = Real.sqrt β * Ahat k l := by rw [hsqrtN_cancel, mul_one]
  · simp only [Equiv.sumAssoc_apply_inl_inr, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.fromBlocks_apply₂₂, dualOrthBasis, Matrix.of_apply, saddleMatrixG_inr_inr, hD_sum]
    have hcons : ∑ i : Fin N, ∑ m : Fin d,
        (if m = k then Matrix.consensusUnitVec (Fin N) i else 0) *
          (Matrix.consensusUnitVec (Fin N) i * (β * Chat m l)) = β * Chat k l := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hrr' : ∑ i : Fin N,
          Matrix.consensusUnitVec (Fin N) i *
            (Matrix.consensusUnitVec (Fin N) i * (β * Chat k l)) =
          (Matrix.consensusUnitVec (Fin N) ⬝ᵥ Matrix.consensusUnitVec (Fin N)) *
            (β * Chat k l) := by
        simp [dotProduct, mul_assoc]
      rw [hrr', hrr, one_mul]
    simpa [Matrix.fromBlocks_apply₂₂] using hcons
  · simp only [Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_apply_inl_inr, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Matrix.fromBlocks_apply₂₂, dualOrthBasis, Matrix.of_apply,
      saddleMatrixG_inr_inr, hDR_sum]
    have h0 : ∑ i : Fin N, ∑ m : Fin d,
        (if m = k then Matrix.consensusUnitVec (Fin N) i else 0) *
          (R i p * (β * Chat m l)) = 0 := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hz : ∑ i : Fin N, Matrix.consensusUnitVec (Fin N) i * (R i p * (β * Chat k l)) =
          (Matrix.consensusUnitVec (Fin N) ⬝ᵥ fun i ↦ R i p) * (β * Chat k l) := by
        simp [dotProduct, Finset.sum_mul, mul_assoc]
      rw [hz, hQ_orth p, zero_mul]
    simpa [mul_comm (R _ p) (β * Chat k l)] using h0
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, dualOrthBasis, ← Finset.sum_mul,
      hQ_col q]
  · simp only [Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_apply_inl_inr, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Matrix.fromBlocks_apply₂₂, dualOrthBasis, Matrix.of_apply,
      saddleMatrixG_inr_inr, hD_sum]
    have h0 : ∑ i : Fin N, ∑ m : Fin d, (if m = k then R i q else 0) *
        (Matrix.consensusUnitVec (Fin N) i * (β * Chat m l)) = 0 := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hz : ∑ i : Fin N, R i q * (Matrix.consensusUnitVec (Fin N) i * (β * Chat k l)) =
          (Matrix.consensusUnitVec (Fin N) ⬝ᵥ fun i ↦ R i q) * (β * Chat k l) := by
        simp only [dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hz, hQ_orth q, zero_mul]
    simpa using h0
  · simp only [Equiv.sumAssoc_apply_inr, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.fromBlocks_apply₂₂, dualOrthBasis, Matrix.of_apply, saddleMatrixG_inr_inr, hDR_sum]
    have hblk : ∑ i : Fin N, ∑ m : Fin d,
        (if m = k then R i q else 0) * (R i p * (β * Chat m l)) =
        if q = p then β * Chat k l else 0 := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hqp := congrFun (congrFun hR.transpose_mul_self q) p
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hqp
      calc ∑ i : Fin N, R i q * (R i p * (β * Chat k l))
          = (∑ i : Fin N, R i q * R i p) * (β * Chat k l) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (if q = p then 1 else 0) * (β * Chat k l) := by rw [hqp]
        _ = if q = p then β * Chat k l else 0 := by by_cases h : q = p <;> simp [h]
    simpa [blockDiagProd] using hblk

/-- `N`-independent spectral norm bound for `G` via orthogonal consensus/disagreement splitting. -/
theorem saddleMatrixG_orth_norm {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    ‖saddleMatrixG (N := N) Ahat Chat ρ β‖ ≤
      max ‖reducedSaddleMatrixG0 Ahat Chat ρ β‖ (|β| * ‖Chat‖) := by
  by_cases hN : N = 0
  · subst hN
    have h0 : ‖saddleMatrixG (N := 0) Ahat Chat ρ β‖ ≤ ‖reducedSaddleMatrixG0 Ahat Chat ρ β‖ := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      let x0 : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
        WithLp.toLp 2 (Sum.elim (fun k ↦ x.ofLp (Sum.inl k)) 0)
      have hnx : ‖x0‖ = ‖x‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        simp [Fintype.sum_sum_type, x0]
      have hle : ‖(saddleMatrixG (N := 0) Ahat Chat ρ β).toEuclideanLin x‖ ^ 2 ≤
          ‖(reducedSaddleMatrixG0 Ahat Chat ρ β).toEuclideanLin x0‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (le_add_of_nonneg_right (Finset.sum_nonneg
          fun _ _ ↦ sq_nonneg _))
        have heq : ((saddleMatrixG (N := 0) Ahat Chat ρ β).toEuclideanLin x).ofLp (Sum.inl k) =
            ((reducedSaddleMatrixG0 Ahat Chat ρ β).toEuclideanLin x0).ofLp (Sum.inl k) := by
          simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, x0]
        rw [heq]
      have hbd : ‖(reducedSaddleMatrixG0 Ahat Chat ρ β).toEuclideanLin x0‖ ≤
          ‖reducedSaddleMatrixG0 Ahat Chat ρ β‖ * ‖x0‖ :=
        norm_toEuclideanLin_le (reducedSaddleMatrixG0 Ahat Chat ρ β) x0
      have hle2 := (le_of_sq_le_sq hle (norm_nonneg _)).trans hbd
      simpa [hnx] using hle2
    exact h0.trans (le_max_left _ _)
  · have : NeZero N := ⟨hN⟩
    obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin N
    obtain ⟨h1, h2⟩ := saddleOrth_orth (d := d) hR
    rw [l2_opNorm_eq_of_orth_conj h1 h2 (saddleMatrixG Ahat Chat ρ β),
      saddleOrth_transpose_mul_saddleMatrixG_mul_saddleOrth Ahat Chat ρ β hR]
    refine (l2_opNorm_fromBlocks_zero_le _ _).trans (max_le (le_max_left _ _) ?_)
    calc ‖blockDiagProd (N - 1) (β • Chat)‖ ≤ ‖β • Chat‖ := l2_opNorm_blockDiagProd_le _ _
      _ = |β| * ‖Chat‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ max ‖reducedSaddleMatrixG0 Ahat Chat ρ β‖ (|β| * ‖Chat‖) := le_max_right _ _

/-- When `N = 1`, `‖G‖ = ‖reducedSaddleMatrixG0‖`. -/
theorem saddleMatrixG_norm_fin_one {d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    ‖saddleMatrixG (N := 1) Ahat Chat ρ β‖ = ‖reducedSaddleMatrixG0 Ahat Chat ρ β‖ := by
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin 1
  obtain ⟨h1, h2⟩ := saddleOrth_orth (d := d) hR
  have : IsEmpty (Fin (1 - 1)) := by rw [Nat.sub_self]; infer_instance
  rw [l2_opNorm_eq_of_orth_conj h1 h2 (saddleMatrixG Ahat Chat ρ β),
    saddleOrth_transpose_mul_saddleMatrixG_mul_saddleOrth Ahat Chat ρ β hR]
  rw [Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let x0 : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
      WithLp.toLp 2 (fun k ↦ x.ofLp (Sum.inl k))
    have hnx : ‖x0‖ ≤ ‖x‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x0]
    have hMx : ‖(Matrix.fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0
          (blockDiagProd (1 - 1) (β • Chat))).toEuclideanLin x‖ =
        ‖(reducedSaddleMatrixG0 Ahat Chat ρ β).toEuclideanLin x0‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      conv_lhs =>
        rw [Fintype.sum_sum_type]
        arg 2
        rw [Fintype.sum_empty]
      rw [add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc : ((Matrix.fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0
          (blockDiagProd (1 - 1) (β • Chat))).toEuclideanLin x).ofLp (Sum.inl k) =
          ((reducedSaddleMatrixG0 Ahat Chat ρ β).toEuclideanLin x0).ofLp k := by
        simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, x0]
      rw [hc]
    change ‖(Matrix.fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0
        (blockDiagProd (1 - 1) (β • Chat))).toEuclideanLin x‖ ≤
      ‖reducedSaddleMatrixG0 Ahat Chat ρ β‖ * ‖x‖
    rw [hMx]
    exact (norm_toEuclideanLin_le (reducedSaddleMatrixG0 Ahat Chat ρ β) x0).trans
      (mul_le_mul_of_nonneg_left hnx (norm_nonneg _))
  · rw [← Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x0 ↦ ?_
    let x : EuclideanSpace ℝ ((Fin d ⊕ Fin d) ⊕ (Fin (1 - 1) × Fin d)) :=
      WithLp.toLp 2 (Sum.elim x0.ofLp 0)
    have hnx : ‖x‖ = ‖x0‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp [Fintype.sum_sum_type, x]
    have hMx : ‖(reducedSaddleMatrixG0 Ahat Chat ρ β).toEuclideanLin x0‖ =
        ‖(Matrix.fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0
          (blockDiagProd (1 - 1) (β • Chat))).toEuclideanLin x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      conv_rhs =>
        rw [Fintype.sum_sum_type]
        arg 2
        rw [Fintype.sum_empty]
      rw [add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc : ((Matrix.fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0
          (blockDiagProd (1 - 1) (β • Chat))).toEuclideanLin x).ofLp (Sum.inl k) =
          ((reducedSaddleMatrixG0 Ahat Chat ρ β).toEuclideanLin x0).ofLp k := by
        simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, x]
      rw [hc]
    change ‖(reducedSaddleMatrixG0 Ahat Chat ρ β).toEuclideanLin x0‖ ≤
      ‖Matrix.fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0
        (blockDiagProd (1 - 1) (β • Chat))‖ * ‖x0‖
    rw [hMx, ← hnx]
    exact norm_toEuclideanLin_le
      (Matrix.fromBlocks (reducedSaddleMatrixG0 Ahat Chat ρ β) 0 0
        (blockDiagProd (1 - 1) (β • Chat))) x

/-- `N`-independent spectral norm bound for every sample saddle matrix `G_p`. -/
theorem saddleMatrixGp_orth_norm_le {N d : ℕ}
    (Ap Cp : Matrix (Fin d) (Fin d) ℝ) (ρ β : ℝ) :
    ‖saddleMatrixGp (N := N) Ap Cp ρ β‖ ≤ |ρ| + Real.sqrt |β| * ‖Ap‖ + |β| * ‖Cp‖ := by
  have hG0 : ‖reducedSaddleMatrixG0 Ap Cp ρ β‖ ≤ |ρ| + Real.sqrt |β| * ‖Ap‖ + |β| * ‖Cp‖ := by
    have hsplit : reducedSaddleMatrixG0 Ap Cp ρ β =
        Matrix.fromBlocks (ρ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 (β • Cp) +
          Real.sqrt β • Matrix.fromBlocks 0 Apᵀ (-Ap) 0 := by
      ext x y; rcases x with k | k <;> rcases y with l | l <;> simp
    have hdiag : ‖Matrix.fromBlocks (ρ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 (β • Cp)‖ ≤
        max |ρ| (|β| * ‖Cp‖) := by
      refine (l2_opNorm_fromBlocks_zero_le _ _).trans (max_le_max ?_ ?_)
      · calc ‖ρ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ = |ρ| * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left
              (l2_opNorm_le_one_of_transpose_mul_self (by simp)) (abs_nonneg ρ)
          _ = |ρ| := mul_one _
      · rw [norm_smul, Real.norm_eq_abs]
    have hoff : ‖Matrix.fromBlocks 0 Apᵀ (-Ap) 0‖ ≤ ‖Ap‖ := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Ap) fun x ↦ ?_
      let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
      let x₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
      have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl
      have hMx : ‖(Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) Apᵀ (-Ap) 0).toEuclideanLin
            x‖ ^ 2 = ‖Apᵀ.toEuclideanLin x₂‖ ^ 2 + ‖(-Ap).toEuclideanLin x₁‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hc : ((Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) Apᵀ (-Ap) 0).toEuclideanLin
              x).ofLp (Sum.inl k) = (Apᵀ.toEuclideanLin x₂).ofLp k := by
            simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, x₂]
          rw [hc]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hc : ((Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) Apᵀ (-Ap) 0).toEuclideanLin
              x).ofLp (Sum.inr k) = ((-Ap).toEuclideanLin x₁).ofLp k := by
            simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, x₁]
          rw [hc]
      have hAt : ‖Apᵀ‖ = ‖Ap‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      have h1 : ‖Apᵀ.toEuclideanLin x₂‖ ≤ ‖Ap‖ * ‖x₂‖ := by
        simpa [hAt] using norm_toEuclideanLin_le Apᵀ x₂
      have h2 : ‖(-Ap).toEuclideanLin x₁‖ ≤ ‖Ap‖ * ‖x₁‖ := by
        simpa [norm_neg] using norm_toEuclideanLin_le (-Ap) x₁
      have hsq : ‖(Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) Apᵀ (-Ap) 0).toEuclideanLin
            x‖ ^ 2 ≤ (‖Ap‖ * ‖x‖) ^ 2 := by
        rw [hMx, mul_pow, hx, mul_add, add_comm (‖Ap‖ ^ 2 * ‖x₁‖ ^ 2)]
        exact add_le_add
          (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
          (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2)
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg Ap) (norm_nonneg x))
    calc ‖reducedSaddleMatrixG0 Ap Cp ρ β‖
        ≤ ‖Matrix.fromBlocks (ρ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 (β • Cp)‖ +
            ‖Real.sqrt β • Matrix.fromBlocks 0 Apᵀ (-Ap) 0‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ max |ρ| (|β| * ‖Cp‖) + Real.sqrt β * ‖Ap‖ := by
          refine add_le_add hdiag ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg β)]
          exact mul_le_mul_of_nonneg_left hoff (Real.sqrt_nonneg β)
      _ ≤ (|ρ| + |β| * ‖Cp‖) + Real.sqrt |β| * ‖Ap‖ := by
          refine add_le_add
            (max_le (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
              (le_add_of_nonneg_left (abs_nonneg _)))
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_abs_self β)) (norm_nonneg _))
      _ = |ρ| + Real.sqrt |β| * ‖Ap‖ + |β| * ‖Cp‖ := by ring
  rw [saddleMatrixGp_eq]
  refine (saddleMatrixG_orth_norm Ap Cp ρ β).trans (max_le hG0 ?_)
  linarith [abs_nonneg ρ, mul_nonneg (Real.sqrt_nonneg |β|) (norm_nonneg Ap)]

/-! ### 3. Real Diagonalizability & Spectral Bounds of `G₀` and `G` -/

/-- Positive definiteness of `Âᵀ Ĉ⁻¹ Â` (`Matrix.quadOverLin Ahat Chat`) when `Ahat` is
invertible and `Chat` is positive definite. -/
theorem posDef_quadOverLin_of_isUnit {d : ℕ} {Ahat Chat : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit Ahat) (hC : Chat.PosDef) : (Matrix.quadOverLin Ahat Chat).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_quadOverLin Ahat hC.isHermitian) fun x hx ↦ ?_
  have hAx : Ahat *ᵥ x ≠ 0 := fun h0 ↦ hx ((Matrix.mulVec_injective_iff_isUnit.mpr hA) (by simpa))
  have hpos := hC.inv.dotProduct_mulVec_pos hAx
  have heq : x ⬝ᵥ (Matrix.quadOverLin Ahat Chat *ᵥ x) =
      (Ahat *ᵥ x) ⬝ᵥ (Chat⁻¹ *ᵥ (Ahat *ᵥ x)) := by
    rw [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  simpa [star_trivial, heq] using hpos

/-- Positivity of the dual-to-primal step-size ratio `dualStepRatio Ahat hC ρ` for `ρ ≥ 0`
when `Ahat` is invertible and `Chat` is positive definite. -/
theorem dualStepRatio_pos {d : ℕ} [NeZero d]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit Ahat) (hC : Chat.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < dualStepRatio Ahat hC ρ := by
  have hM : (Matrix.quadOverLin Ahat Chat).PosDef := posDef_quadOverLin_of_isUnit hA hC
  have hM_max : 0 < hM.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hM.minEigenvalue_pos hM.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [dualStepRatio_def]
  exact div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hρ hM_max)) hC.minEigenvalue_pos

private lemma re_star_dotProduct_map_mulVec {m : Type*} [Fintype m]
    (S : Matrix m m ℝ) (z : m → ℂ) :
    (star z ⬝ᵥ (S.map (algebraMap ℝ ℂ) *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
    Pi.star_apply, Complex.star_def, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma star_dotProduct_self_eq {m : Type*} [Fintype m] (z : m → ℂ) :
    star z ⬝ᵥ z = ((((fun i ↦ (z i).re) ⬝ᵥ fun i ↦ (z i).re) +
      ((fun i ↦ (z i).im) ⬝ᵥ fun i ↦ (z i).im) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib,
      Complex.ofReal_re]
  · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, neg_mul, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun _ _ ↦ by ring

private lemma star_dotProduct_self_re_pos {m : Type*} [Fintype m] {z : m → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ z).re := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have hsum : ∀ u : m → ℝ, 0 ≤ u ⬝ᵥ u := fun u ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  by_cases hre : (z i₀).re ≠ 0
  · refine add_pos_of_pos_of_nonneg ?_ (hsum _)
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hre⟩
  · push Not at hre
    have him : (z i₀).im ≠ 0 := fun h0 ↦ hi₀ (Complex.ext hre h0)
    refine add_pos_of_nonneg_of_pos (hsum _) ?_
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr him⟩

/-- Key `J`-orthogonality exclusion lemma: under `HasFullRankEmpiricalMatrices Ahat Chat` and
`0 ≤ ρ`, no nonzero complex eigenvector `Sum.elim x y` of `reducedSaddleMatrixG0` can have equal
primal and dual `ℓ²` norms `(star x ⬝ᵥ x).re = (star y ⬝ᵥ y).re`. -/
theorem reducedSaddleMatrixG0_norm_eq_contradiction {d : ℕ} [NeZero d]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {μ : ℂ} {x y : Fin d → ℂ}
    (hne : Sum.elim x y ≠ 0)
    (heig : (reducedSaddleMatrixG0 Ahat Chat ρ
      (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 ρ)).map
      (algebraMap ℝ ℂ) *ᵥ Sum.elim x y = μ • Sum.elim x y)
    (hnorm : (star x ⬝ᵥ x).re = (star y ⬝ᵥ y).re) : False := by
  obtain ⟨hA, hC⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set β := dualStepRatio Ahat hC ρ
  have hβ : 0 < β := dualStepRatio_pos hA hC hρ
  have hM : (Matrix.quadOverLin Ahat Chat).PosDef := posDef_quadOverLin_of_isUnit hA hC
  set ι := algebraMap ℝ ℂ
  have htop : (ρ : ℂ) • x + (Real.sqrt β : ℂ) • ((Ahatᵀ).map ι *ᵥ y) = μ • x := by
    ext k
    have hk := congrFun heig (Sum.inl k)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.map_apply, reducedSaddleMatrixG0_inl_inl, reducedSaddleMatrixG0_inl_inr,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ι, Complex.coe_algebraMap,
      Matrix.transpose_apply, Finset.mul_sum] at hk ⊢
    rw [Finset.sum_eq_single k
      (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)] at hk
    simpa [Matrix.one_apply, mul_assoc] using hk
  have hbot : (-Real.sqrt β : ℂ) • (Ahat.map ι *ᵥ x) + (β : ℂ) • (Chat.map ι *ᵥ y) = μ • y := by
    ext k
    have hk := congrFun heig (Sum.inr k)
    simpa [mulVec, dotProduct, Fintype.sum_sum_type, ι, Complex.coe_algebraMap,
      Finset.mul_sum, mul_assoc] using hk
  have hdot1 : (ρ : ℂ) * (star x ⬝ᵥ x) +
      (Real.sqrt β : ℂ) * (star x ⬝ᵥ ((Ahatᵀ).map ι *ᵥ y)) = μ * (star x ⬝ᵥ x) := by
    have h := congrArg (star x ⬝ᵥ ·) htop
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using h
  have hdot2 : -(Real.sqrt β : ℂ) * (star y ⬝ᵥ (Ahat.map ι *ᵥ x)) +
      (β : ℂ) * (star y ⬝ᵥ (Chat.map ι *ᵥ y)) = μ * (star y ⬝ᵥ y) := by
    have h := congrArg (star y ⬝ᵥ ·) hbot
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, neg_mul] using h
  have hcross1 : star x ⬝ᵥ ((Ahatᵀ).map ι *ᵥ y) = star (Ahat.map ι *ᵥ x) ⬝ᵥ y := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.transpose_apply, ι,
      Complex.coe_algebraMap, Pi.star_apply, Complex.star_def, Finset.mul_sum,
      Finset.sum_mul, map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hcross2 : (star y ⬝ᵥ (Ahat.map ι *ᵥ x)).re = (star (Ahat.map ι *ᵥ x) ⬝ᵥ y).re := by
    have hs : star y ⬝ᵥ (Ahat.map ι *ᵥ x) = star (star (Ahat.map ι *ᵥ x) ⬝ᵥ y) := by
      simp [dotProduct, mul_comm]
    rw [hs, Complex.star_def, Complex.conj_re]
  set r : ℝ := (star (Ahat.map ι *ᵥ x) ⬝ᵥ y).re
  have himx : (star x ⬝ᵥ x).im = 0 := by rw [star_dotProduct_self_eq, Complex.ofReal_im]
  have himy : (star y ⬝ᵥ y).im = 0 := by rw [star_dotProduct_self_eq, Complex.ofReal_im]
  have hre1 : ρ * (star x ⬝ᵥ x).re + Real.sqrt β * r = μ.re * (star x ⬝ᵥ x).re := by
    have h := congrArg Complex.re hdot1
    rw [hcross1] at h
    simpa [r, himx] using h
  have hre2 : -Real.sqrt β * r + β * (star y ⬝ᵥ (Chat.map ι *ᵥ y)).re =
      μ.re * (star y ⬝ᵥ y).re := by
    have h := congrArg Complex.re hdot2
    simpa [hcross2, r, himy] using h
  have hdiff : β * (star y ⬝ᵥ (Chat.map ι *ᵥ y)).re - ρ * (star x ⬝ᵥ x).re =
      2 * Real.sqrt β * r := by
    rw [← hnorm] at hre2
    linarith [hre1, hre2]
  let z : Fin d → ℂ := Ahat.map ι *ᵥ x - ((Real.sqrt β / 2 : ℝ) : ℂ) • (Chat.map ι *ᵥ y)
  have hCinv_z : Chat⁻¹.map ι *ᵥ z = Chat⁻¹.map ι *ᵥ (Ahat.map ι *ᵥ x) -
      ((Real.sqrt β / 2 : ℝ) : ℂ) • y := by
    have hCinvC : Chat⁻¹.map ι *ᵥ (Chat.map ι *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := ι),
        Matrix.nonsing_inv_mul Chat ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit),
        Matrix.map_one ι (map_zero _) (map_one _), Matrix.one_mulVec]
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hCinvC]
  have hz_nonneg : 0 ≤ (star z ⬝ᵥ (Chat⁻¹.map ι *ᵥ z)).re := by
    rw [re_star_dotProduct_map_mulVec]
    exact add_nonneg (by simpa [star_trivial] using hC.inv.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa [star_trivial] using hC.inv.posSemidef.dotProduct_mulVec_nonneg _)
  have hA_conjT : (Ahat.map ι)ᴴ = Ahatᵀ.map ι := by
    ext a b; simp [Matrix.conjTranspose_apply, ι, Complex.coe_algebraMap]
  have hC_conjT : (Chat.map ι)ᴴ = Chat.map ι := by
    ext a b
    have hs := congrFun (congrFun hC.isHermitian.eq a) b
    simp only [Matrix.conjTranspose_apply, star_trivial] at hs
    simp [Matrix.conjTranspose_apply, ι, Complex.coe_algebraMap, hs]
  have hMz : (star (Ahat.map ι *ᵥ x) ⬝ᵥ (Chat⁻¹.map ι *ᵥ (Ahat.map ι *ᵥ x))).re =
      (star x ⬝ᵥ ((Matrix.quadOverLin Ahat Chat).map ι *ᵥ x)).re := by
    have heq : star (Ahat.map ι *ᵥ x) ⬝ᵥ (Chat⁻¹.map ι *ᵥ (Ahat.map ι *ᵥ x)) =
        star x ⬝ᵥ ((Matrix.quadOverLin Ahat Chat).map ι *ᵥ x) := by
      rw [Matrix.star_mulVec, hA_conjT, ← Matrix.dotProduct_mulVec,
        Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [heq]
  have hCyz : (star (Chat.map ι *ᵥ y) ⬝ᵥ (Chat⁻¹.map ι *ᵥ (Ahat.map ι *ᵥ x))).re = r := by
    have hCCinv : Chat.map ι * Chat⁻¹.map ι = 1 := by
      rw [← Matrix.map_mul (f := ι),
        Matrix.mul_nonsing_inv Chat ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit),
        Matrix.map_one ι (map_zero _) (map_one _)]
    have heq : star (Chat.map ι *ᵥ y) ⬝ᵥ (Chat⁻¹.map ι *ᵥ (Ahat.map ι *ᵥ x)) =
        star y ⬝ᵥ (Ahat.map ι *ᵥ x) := by
      rw [Matrix.star_mulVec, hC_conjT, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hCCinv, Matrix.one_mulVec]
    rw [heq, hcross2]
  have hCyy : (star (Chat.map ι *ᵥ y) ⬝ᵥ y).re = (star y ⬝ᵥ (Chat.map ι *ᵥ y)).re := by
    rw [Matrix.star_mulVec, hC_conjT, ← Matrix.dotProduct_mulVec]
  have hexp : (star z ⬝ᵥ (Chat⁻¹.map ι *ᵥ z)).re =
      (star x ⬝ᵥ ((Matrix.quadOverLin Ahat Chat).map ι *ᵥ x)).re -
        Real.sqrt β * r + (β / 4) * (star y ⬝ᵥ (Chat.map ι *ᵥ y)).re := by
    rw [hCinv_z]
    dsimp only [z]
    rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hMz, hCyz, hCyy]
    have hr : (star (Ahat.map ι *ᵥ x) ⬝ᵥ y).re = r := rfl
    rw [hr]
    have hsq : (Real.sqrt β / 2) * (Real.sqrt β / 2) = β / 4 := by
      calc (Real.sqrt β / 2) * (Real.sqrt β / 2) = (Real.sqrt β * Real.sqrt β) / 4 := by ring
        _ = β / 4 := by rw [Real.mul_self_sqrt hβ.le]
    calc
      _ = (star x ⬝ᵥ ((Matrix.quadOverLin Ahat Chat).map ι *ᵥ x)).re -
            (Real.sqrt β / 2 + Real.sqrt β / 2) * r +
            ((Real.sqrt β / 2) * (Real.sqrt β / 2)) * (star y ⬝ᵥ (Chat.map ι *ᵥ y)).re := by ring
      _ = _ := by rw [hsq]; ring
  have hM_up : (star x ⬝ᵥ ((Matrix.quadOverLin Ahat Chat).map ι *ᵥ x)).re ≤
      hM.isHermitian.maxEigenvalue * (star x ⬝ᵥ x).re := by
    rw [re_star_dotProduct_map_mulVec, star_dotProduct_self_eq, Complex.ofReal_re, mul_add]
    exact add_le_add (hM.isHermitian.dotProduct_le_maxEigenvalue_mul _)
      (hM.isHermitian.dotProduct_le_maxEigenvalue_mul _)
  have hC_lo : hC.isHermitian.minEigenvalue * (star y ⬝ᵥ y).re ≤
      (star y ⬝ᵥ (Chat.map ι *ᵥ y)).re := by
    rw [re_star_dotProduct_map_mulVec, star_dotProduct_self_eq, Complex.ofReal_re, mul_add]
    exact add_le_add (hC.isHermitian.minEigenvalue_mul_dotProduct_le _)
      (hC.isHermitian.minEigenvalue_mul_dotProduct_le _)
  have h2r : 2 * Real.sqrt β * r ≤
      2 * hM.isHermitian.maxEigenvalue * (star x ⬝ᵥ x).re +
        (β / 2) * (star y ⬝ᵥ (Chat.map ι *ᵥ y)).re := by
    linarith [hz_nonneg, hexp, hM_up]
  have hβ_min : (β / 2) * hC.isHermitian.minEigenvalue =
      4 * (ρ + hM.isHermitian.maxEigenvalue) := by
    have hmin_ne : hC.isHermitian.minEigenvalue ≠ 0 := hC.minEigenvalue_pos.ne'
    have hβ_eq : β = 8 * (ρ + hM.isHermitian.maxEigenvalue) / hC.isHermitian.minEigenvalue := by
      dsimp only [β]
      rw [dualStepRatio_def]
    rw [hβ_eq]
    field_simp [hmin_ne]
    ring
  have hx_pos : 0 < (star x ⬝ᵥ x).re := by
    apply star_dotProduct_self_re_pos
    intro hx0
    have hy0 : (star y ⬝ᵥ y).re = 0 := by rw [← hnorm, hx0]; simp
    have hyz : y = 0 := by
      by_contra hyn
      exact (star_dotProduct_self_re_pos hyn).ne' hy0
    apply hne
    ext k; rcases k with i | i <;> simp [hx0, hyz]
  have hM_pos : 0 < hM.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hM.minEigenvalue_pos hM.isHermitian.minEigenvalue_le_maxEigenvalue
  have hcontr : 4 * (ρ + hM.isHermitian.maxEigenvalue) * (star x ⬝ᵥ x).re ≤
      (ρ + 2 * hM.isHermitian.maxEigenvalue) * (star x ⬝ᵥ x).re := by
    calc 4 * (ρ + hM.isHermitian.maxEigenvalue) * (star x ⬝ᵥ x).re
        = (β / 2) * (hC.isHermitian.minEigenvalue * (star y ⬝ᵥ y).re) := by
            rw [← hnorm, ← mul_assoc, hβ_min]
      _ ≤ (β / 2) * (star y ⬝ᵥ (Chat.map ι *ᵥ y)).re :=
            mul_le_mul_of_nonneg_left hC_lo (by positivity)
      _ ≤ (ρ + 2 * hM.isHermitian.maxEigenvalue) * (star x ⬝ᵥ x).re := by linarith [hdiff, h2r]
  have hlt : ρ + 2 * hM.isHermitian.maxEigenvalue < 4 * (ρ + hM.isHermitian.maxEigenvalue) := by
    linarith [hρ, hM_pos]
  nlinarith [hx_pos]

open scoped MatrixOrder in
private lemma dotProduct_inv_le_of_sub_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hle : (B - A).PosSemidef) (z : Fin d → ℝ) :
    z ⬝ᵥ B⁻¹ *ᵥ z ≤ z ⬝ᵥ A⁻¹ *ᵥ z := by
  have hAB : A ≤ B := Matrix.le_iff.mpr hle
  have hinv : B⁻¹ ≤ A⁻¹ := Matrix.PosDef.inv_le_inv hA hAB
  have hpsd : (A⁻¹ - B⁻¹).PosSemidef := Matrix.le_iff.mp hinv
  have hnonneg : 0 ≤ z ⬝ᵥ (A⁻¹ - B⁻¹) *ᵥ z := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg z
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg
  linarith

private lemma dotProduct_self_pos_iff {m : Type*} [Fintype m] {z : m → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Every real eigenpair `(σ, v)` of `G₀` satisfies `ρ + λ_min(Âᵀ Ĉ⁻¹ Â) ≤ σ` (hence
`(8/9) λ_min ≤ σ` and `0 < σ`) and `σ ≤ 8 (λ_max(Ĉ)/λ_min(Ĉ)) (ρ + λ_max(Âᵀ Ĉ⁻¹ Â))`. -/
theorem reducedSaddleMatrixG0_eigenvalue_bounds {d : ℕ} [NeZero d]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {σ : ℝ} {v : Fin d ⊕ Fin d → ℝ} (hv : v ≠ 0)
    (heig : reducedSaddleMatrixG0 Ahat Chat ρ
      (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 ρ) *ᵥ v =
        σ • v) :
    let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
    let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
    ρ + hM.isHermitian.minEigenvalue ≤ σ ∧
      (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue ≤ σ ∧
      0 < σ ∧
      σ ≤ 8 * (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
        (ρ + hM.isHermitian.maxEigenvalue) := by
  obtain ⟨hA, hC⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set β := dualStepRatio Ahat hC ρ
  have hβ : 0 < β := dualStepRatio_pos hA hC hρ
  have hM : (Matrix.quadOverLin Ahat Chat).PosDef := posDef_quadOverLin_of_isUnit hA hC
  set hM_psd := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
  have hM_min_pos : 0 < hM_psd.isHermitian.minEigenvalue := hM.minEigenvalue_pos
  have hM_min_le_max : hM_psd.isHermitian.minEigenvalue ≤ hM_psd.isHermitian.maxEigenvalue :=
    hM_psd.isHermitian.minEigenvalue_le_maxEigenvalue
  have hC_min_pos : 0 < hC.isHermitian.minEigenvalue := hC.minEigenvalue_pos
  have hC_min_le_max : hC.isHermitian.minEigenvalue ≤ hC.isHermitian.maxEigenvalue :=
    hC.isHermitian.minEigenvalue_le_maxEigenvalue
  have hβ_min : β * hC.isHermitian.minEigenvalue = 8 * (ρ + hM_psd.isHermitian.maxEigenvalue) := by
    have hmin_ne : hC.isHermitian.minEigenvalue ≠ 0 := hC_min_pos.ne'
    have hβ_eq :
        β = 8 * (ρ + hM_psd.isHermitian.maxEigenvalue) / hC.isHermitian.minEigenvalue := by
      dsimp only [β]
      rw [dualStepRatio_def]
    rw [hβ_eq, div_mul_cancel₀ _ hmin_ne]
  let x : Fin d → ℝ := v ∘ Sum.inl
  let y : Fin d → ℝ := v ∘ Sum.inr
  have htop : ρ • x + Real.sqrt β • (Ahatᵀ *ᵥ y) = σ • x := by
    ext k
    have hk := congrFun heig (Sum.inl k)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, reducedSaddleMatrixG0_inl_inl,
      reducedSaddleMatrixG0_inl_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Finset.mul_sum, mul_assoc] at hk ⊢
    rw [Finset.sum_eq_single k
      (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)] at hk
    simpa [x, y, Matrix.one_apply] using hk
  have hbot : (-Real.sqrt β) • (Ahat *ᵥ x) + β • (Chat *ᵥ y) = σ • y := by
    ext k
    have hk := congrFun heig (Sum.inr k)
    simpa [x, y, mulVec, dotProduct, Fintype.sum_sum_type, Finset.mul_sum, mul_assoc] using hk
  have hlow : ρ + hM_psd.isHermitian.minEigenvalue ≤ σ := by
    by_cases hcase : β * hC.isHermitian.minEigenvalue ≤ σ
    · linarith
    · push Not at hcase
      set B : Matrix (Fin d) (Fin d) ℝ := β • Chat - σ • (1 : Matrix (Fin d) (Fin d) ℝ)
      have hB_herm : B.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j
        have hs := congrFun (congrFun hC.isHermitian.eq i) j
        simp only [Matrix.conjTranspose_apply, star_trivial] at hs
        simp [B, Matrix.one_apply, hs, eq_comm]
      have hB_pd : B.PosDef := by
        refine Matrix.PosDef.of_dotProduct_mulVec_pos hB_herm fun z hz ↦ ?_
        have hzz : 0 < z ⬝ᵥ z := dotProduct_self_pos_iff hz
        have hCz := hC.isHermitian.minEigenvalue_mul_dotProduct_le z
        have hB_dot : z ⬝ᵥ B *ᵥ z = β * (z ⬝ᵥ Chat *ᵥ z) - σ * (z ⬝ᵥ z) := by
          simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
            smul_eq_mul]
        simp only [star_trivial]
        rw [hB_dot]
        have hβC : β * (hC.isHermitian.minEigenvalue * (z ⬝ᵥ z)) ≤ β * (z ⬝ᵥ Chat *ᵥ z) :=
          mul_le_mul_of_nonneg_left hCz hβ.le
        nlinarith [hcase, hzz]
      have hBy : B *ᵥ y = Real.sqrt β • (Ahat *ᵥ x) := by
        have h1 : B *ᵥ y = β • (Chat *ᵥ y) - σ • y := by
          simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec]
        rw [h1, ← sub_eq_zero]
        have h3 : (β • (Chat *ᵥ y) - σ • y) - Real.sqrt β • (Ahat *ᵥ x) =
            (-Real.sqrt β) • (Ahat *ᵥ x) + β • (Chat *ᵥ y) - σ • y := by
          ext k; simp; ring
        rw [h3, hbot, sub_self]
      have hx0 : x ≠ 0 := by
        intro hx
        have hBy0 : B *ᵥ y = 0 := by rw [hBy, hx, Matrix.mulVec_zero, smul_zero]
        have hy0 : y = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hB_pd.isUnit) (by simpa)
        apply hv
        ext i; rcases i with k | k
        · exact congrFun hx k
        · exact congrFun hy0 k
      have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos_iff hx0
      have hAx : Ahat *ᵥ x ≠ 0 :=
        fun h0 ↦ hx0 ((Matrix.mulVec_injective_iff_isUnit.mpr hA) (by simpa))
      have hy_sol : y = Real.sqrt β • (B⁻¹ *ᵥ (Ahat *ᵥ x)) := by
        calc y = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ y := (Matrix.one_mulVec y).symm
          _ = (B⁻¹ * B) *ᵥ y := by
              rw [Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB_pd.isUnit)]
          _ = B⁻¹ *ᵥ (B *ᵥ y) := (Matrix.mulVec_mulVec y B⁻¹ B).symm
          _ = B⁻¹ *ᵥ (Real.sqrt β • (Ahat *ᵥ x)) := by rw [hBy]
          _ = Real.sqrt β • (B⁻¹ *ᵥ (Ahat *ᵥ x)) := Matrix.mulVec_smul _ _ _
      have hquad : (σ - ρ) * (x ⬝ᵥ x) = β * ((Ahat *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ (Ahat *ᵥ x))) := by
        have hdiff_x : (σ - ρ) • x = Real.sqrt β • (Ahatᵀ *ᵥ y) := by
          ext k
          have hk := congrFun htop k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          linarith
        rw [hy_sol, Matrix.mulVec_smul, smul_smul, Real.mul_self_sqrt hβ.le] at hdiff_x
        have hdot := congrArg (x ⬝ᵥ ·) hdiff_x
        simp only [dotProduct_smul, smul_eq_mul] at hdot
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
        exact hdot
      have hBinv_pos : 0 < (Ahat *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ (Ahat *ᵥ x)) := by
        simpa [star_trivial] using hB_pd.inv.dotProduct_mulVec_pos hAx
      have hσ_pos : 0 < σ := by
        have hlt : 0 < (σ - ρ) * (x ⬝ᵥ x) := by rw [hquad]; exact mul_pos hβ hBinv_pos
        have hσρ : 0 < σ - ρ := pos_of_mul_pos_left hlt hxx.le
        linarith
      have hpsd_sub : (β • Chat - B).PosSemidef := by
        have heq : β • Chat - B = σ • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [B]
        rw [heq]
        exact Matrix.PosSemidef.one.smul hσ_pos.le
      have hle_B := dotProduct_inv_le_of_sub_posSemidef hB_pd hpsd_sub (Ahat *ᵥ x)
      have hinv_smul : (β • Chat)⁻¹ = β⁻¹ • Chat⁻¹ := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul,
          Matrix.mul_nonsing_inv Chat ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)]
      rw [hinv_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hle_B
      have hC_inv_le : (Ahat *ᵥ x) ⬝ᵥ (Chat⁻¹ *ᵥ (Ahat *ᵥ x)) ≤
          β * ((Ahat *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ (Ahat *ᵥ x))) := by
        calc (Ahat *ᵥ x) ⬝ᵥ (Chat⁻¹ *ᵥ (Ahat *ᵥ x))
            = β * (β⁻¹ * ((Ahat *ᵥ x) ⬝ᵥ (Chat⁻¹ *ᵥ (Ahat *ᵥ x)))) := by
                rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
          _ ≤ β * ((Ahat *ᵥ x) ⬝ᵥ (B⁻¹ *ᵥ (Ahat *ᵥ x))) :=
                mul_le_mul_of_nonneg_left hle_B hβ.le
      have hM_quad : x ⬝ᵥ (Matrix.quadOverLin Ahat Chat *ᵥ x) =
          (Ahat *ᵥ x) ⬝ᵥ (Chat⁻¹ *ᵥ (Ahat *ᵥ x)) := by
        rw [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
      have hM_lo := hM_psd.isHermitian.minEigenvalue_mul_dotProduct_le x
      have h_ineq : hM_psd.isHermitian.minEigenvalue * (x ⬝ᵥ x) ≤ (σ - ρ) * (x ⬝ᵥ x) := by
        linarith [hM_lo, hM_quad, hC_inv_le, hquad]
      have h_sub : hM_psd.isHermitian.minEigenvalue ≤ σ - ρ :=
        le_of_mul_le_mul_right h_ineq hxx
      linarith
  have hlow89 : (8 / 9 : ℝ) * hM_psd.isHermitian.minEigenvalue ≤ σ := by linarith
  have hσ_pos : 0 < σ := by linarith
  have hhigh : σ ≤ 8 * (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
      (ρ + hM_psd.isHermitian.maxEigenvalue) := by
    have hRHS_eq : 8 * (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
        (ρ + hM_psd.isHermitian.maxEigenvalue) = β * hC.isHermitian.maxEigenvalue := by
      have hβ_eq :
          β = 8 * (ρ + hM_psd.isHermitian.maxEigenvalue) / hC.isHermitian.minEigenvalue := by
        dsimp only [β]
        rw [dualStepRatio_def]
      rw [hβ_eq]
      ring
    rw [hRHS_eq]
    by_cases hle : σ ≤ ρ
    · have h1_le : 1 ≤ hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue :=
        (one_le_div hC_min_pos).mpr hC_min_le_max
      have hM_max_pos : 0 < hM_psd.isHermitian.maxEigenvalue :=
        lt_of_lt_of_le hM_min_pos hM_min_le_max
      have h_est : ρ ≤ 8 * (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
          (ρ + hM_psd.isHermitian.maxEigenvalue) := by
        nlinarith [hρ, hM_max_pos, h1_le]
      linarith [hRHS_eq]
    · push Not at hle
      have hy0 : y ≠ 0 := by
        intro hy
        have h0 : (σ - ρ) • x = 0 := by
          ext k
          have hk := congrFun htop k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy, Matrix.mulVec_zero,
            Pi.zero_apply, mul_zero, add_zero] at hk
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linarith
        have hx0 : x = 0 := by
          ext k
          have hk := congrFun h0 k
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hk
          exact hk.resolve_left (sub_ne_zero.mpr hle.ne')
        apply hv
        ext i; rcases i with k | k
        · exact congrFun hx0 k
        · exact congrFun hy k
      have hyy : 0 < y ⬝ᵥ y := dotProduct_self_pos_iff hy0
      have hdot_y := congrArg (y ⬝ᵥ ·) hbot
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot_y
      have hx_sol : x = (Real.sqrt β / (σ - ρ)) • (Ahatᵀ *ᵥ y) := by
        ext k
        have hk := congrFun htop k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        have hsr : σ - ρ ≠ 0 := sub_ne_zero.mpr hle.ne'
        field_simp [hsr]
        linarith
      have hcross_nonneg : 0 ≤ Real.sqrt β * (y ⬝ᵥ (Ahat *ᵥ x)) := by
        rw [hx_sol, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hself : 0 ≤ (Ahatᵀ *ᵥ y) ⬝ᵥ (Ahatᵀ *ᵥ y) :=
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hσρ : 0 < σ - ρ := sub_pos.mpr hle
        exact mul_nonneg (Real.sqrt_nonneg β)
          (mul_nonneg (div_nonneg (Real.sqrt_nonneg β) hσρ.le) hself)
      have hC_up : y ⬝ᵥ (Chat *ᵥ y) ≤ hC.isHermitian.maxEigenvalue * (y ⬝ᵥ y) :=
        hC.isHermitian.dotProduct_le_maxEigenvalue_mul y
      have h_ineq : σ * (y ⬝ᵥ y) ≤ β * hC.isHermitian.maxEigenvalue * (y ⬝ᵥ y) := by
        have h1 : σ * (y ⬝ᵥ y) ≤ β * (y ⬝ᵥ (Chat *ᵥ y)) := by
          linarith [hdot_y, hcross_nonneg]
        have h2 : β * (y ⬝ᵥ (Chat *ᵥ y)) ≤ β * (hC.isHermitian.maxEigenvalue * (y ⬝ᵥ y)) :=
          mul_le_mul_of_nonneg_left hC_up hβ.le
        linarith
      exact le_of_mul_le_mul_right h_ineq hyy
  exact ⟨hlow, hlow89, hσ_pos, hhigh⟩

end Papers.arxiv_1806_00877
