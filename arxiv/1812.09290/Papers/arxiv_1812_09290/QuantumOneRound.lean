module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Harry Buhrman, Debbie Leung,
   Teresa Piovesan, Florian Speelman, "Round elimination in exact communication complexity",
   arXiv:1812.09290, https://arxiv.org/abs/1812.09290, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2015.206. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_09290.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Orthogonality Lemma and One-Round Exact Quantum Communication Complexity

This module proves the orthogonality lemma (`lem:orth`) and the exact one-round quantum
communication complexity characterizations of promise equality (`thm:1roundquantum`) and the
`L`-list problem (`lem:list-1-quantum`).

## Main results

* `Papers.arxiv_1812_09290.orthogonality_lemma` (`lem:orth`): PSD matrices are pairwise
  orthogonal (`ρ_i ρ_j = 0`) iff they are perfectly distinguishable by a quantum measurement.
* `Papers.arxiv_1812_09290.orthogonality_lemma_pure`: pure-state specialization of `lem:orth`.
* `Papers.arxiv_1812_09290.oneRoundQuantumCC_promiseEq` (`thm:1roundquantum`): the one-round
  exact quantum communication complexity of promise equality on `G` equals `⌈log₂ ξ(G)⌉`.
* `Papers.arxiv_1812_09290.oneRoundQuantumCC_list` (`lem:list-1-quantum`): the one-round
  exact quantum communication complexity of the `L`-list problem equals `⌈log₂ ξ(G_L)⌉`.
-/

public section

namespace Papers.arxiv_1812_09290

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Orthogonality Lemma (`lem:orth`) -/

section OrthogonalityLemma

variable {ι κ : Type*} [Fintype κ]

/-- If `A` and `B` are positive semidefinite and `Tr(A B) = 0`, then `A * B = 0`. -/
theorem mul_eq_zero_of_posSemidef_trace_mul_eq_zero {A B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) : A * B = 0 := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose] at hX hY
  let M : Matrix κ κ ℂ := X * Yᴴ
  have hMtr : (Mᴴ * M).trace = 0 := by
    have h1 : (Mᴴ * M).trace = (Y * (Xᴴ * X * Yᴴ)).trace := by
      simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm Y (Xᴴ * X * Yᴴ)]
    have h2 : Xᴴ * X * Yᴴ * Y = A * B := by
      rw [hX, hY]; simp only [Matrix.mul_assoc]
    rw [← h2] at htr
    simpa only [Matrix.mul_assoc] using htr
  have hMsum : ∑ j : κ, ∑ i : κ, ‖M i j‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hMtr
    rw [Matrix.trace, Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hM0 : M = 0 := by
    ext i j
    have hj : ∑ i' : κ, ‖M i' j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun r _ ↦ sq_nonneg _).mp hMsum j (Finset.mem_univ j)
    have hij : ‖M i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hj i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  calc
    A * B = Xᴴ * (X * Yᴴ) * Y := by rw [hX, hY]; simp only [Matrix.mul_assoc]
    _ = Xᴴ * M * Y := rfl
    _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]

/-- The linear map on `EuclideanSpace ℂ κ` induced by matrix multiplication `v ↦ A *ᵥ v`. -/
private def matToEuclidLin (A : Matrix κ κ ℂ) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ where
  toFun v := WithLp.toLp 2 (A *ᵥ v.ofLp)
  map_add' v w := by ext i; simp [Matrix.mulVec_add]
  map_smul' c v := by ext i; simp [Matrix.mulVec_smul]

/-- The matrix representing the orthogonal projection onto a submodule `S` of `ℂ^κ`. -/
private noncomputable def projMatrix [DecidableEq κ] (S : Submodule ℂ (EuclideanSpace ℂ κ)) :
    Matrix κ κ ℂ :=
  Matrix.of fun r c ↦ (S.starProjection (EuclideanSpace.single c 1)).ofLp r

private theorem projMatrix_mulVec [DecidableEq κ] (S : Submodule ℂ (EuclideanSpace ℂ κ))
    (v : EuclideanSpace ℂ κ) :
    projMatrix S *ᵥ v.ofLp = (S.starProjection v).ofLp := by
  have hv : v = ∑ c : κ, v.ofLp c • EuclideanSpace.single c (1 : ℂ) := by
    ext r
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply]
  ext r
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [WithLp.ofLp_sum, map_smul, WithLp.ofLp_smul, projMatrix, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

private theorem projMatrix_posSemidef [DecidableEq κ] (S : Submodule ℂ (EuclideanSpace ℂ κ)) :
    (projMatrix S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext r c
    simp only [Matrix.conjTranspose_apply, projMatrix, Matrix.of_apply]
    have h1 : (S.starProjection (EuclideanSpace.single c 1)).ofLp r =
        inner ℂ (EuclideanSpace.single r 1) (S.starProjection (EuclideanSpace.single c 1)) := by
      rw [EuclideanSpace.inner_single_left]; simp
    have h2 : (S.starProjection (EuclideanSpace.single r 1)).ofLp c =
        inner ℂ (EuclideanSpace.single c 1) (S.starProjection (EuclideanSpace.single r 1)) := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [h1, h2, ← inner_conj_symm]
    simp only [Complex.star_def, starRingEnd_self_apply]
    exact S.starProjection_isSymmetric _ _
  · intro x
    let v : EuclideanSpace ℂ κ := WithLp.toLp 2 x
    have hmul : projMatrix S *ᵥ x = (S.starProjection v).ofLp := projMatrix_mulVec S v
    rw [hmul]
    have hinner : star x ⬝ᵥ (S.starProjection v).ofLp = inner ℂ v (S.starProjection v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner]
    have hidem : inner ℂ v (S.starProjection v) =
        inner ℂ (S.starProjection v) (S.starProjection v) := by
      have hsq : S.starProjection (S.starProjection v) = S.starProjection v :=
        Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)
      conv_lhs => rw [← hsq]
      exact (S.starProjection_isSymmetric _ _).symm
    rw [hidem, inner_self_eq_norm_sq_to_K]
    change (0 : ℂ) ≤ (‖S.starProjection v‖ : ℂ) ^ 2
    rw [← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg ‖S.starProjection v‖)

/-- **Orthogonality Lemma** (`lem:orth`): a finite collection of positive semidefinite matrices
`ρ_i ∈ ℂ^{κ × κ}` satisfies `ρ_i ρ_j = 0` for all `i ≠ j` if and only if there exists a POVM
`{P_i} ∪ {P_⊥}` distinguishing them with certainty. -/
theorem orthogonality_lemma [Fintype ι] [DecidableEq ι] [DecidableEq κ] (ρ : ι → Matrix κ κ ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef) :
    (∀ i j, i ≠ j → ρ i * ρ j = 0) ↔
      ∃ (P : ι → Matrix κ κ ℂ) (Pperp : Matrix κ κ ℂ),
        (∀ i, (P i).PosSemidef) ∧ Pperp.PosSemidef ∧
        (∑ i, P i) + Pperp = 1 ∧
        (∀ i j, (P i * ρ j).trace = if i = j then (ρ j).trace else 0) ∧
        (∀ j, (Pperp * ρ j).trace = 0) := by
  constructor
  · intro horth
    let S : ι → Submodule ℂ (EuclideanSpace ℂ κ) :=
      fun i ↦ LinearMap.range (matToEuclidLin (ρ i))
    let P : ι → Matrix κ κ ℂ := fun i ↦ projMatrix (S i)
    let Pperp : Matrix κ κ ℂ := 1 - ∑ i, P i
    have hSorth : ∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, inner ℂ u v = 0 := by
      rintro i j hij _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      have h1 : inner ℂ (matToEuclidLin (ρ i) a) (matToEuclidLin (ρ j) b) =
          inner ℂ a (matToEuclidLin (ρ i * ρ j) b) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        have hHi : (ρ i)ᴴ = ρ i := (hρ i).isHermitian.eq
        change (ρ j *ᵥ b.ofLp) ⬝ᵥ star (ρ i *ᵥ a.ofLp) =
          ((ρ i * ρ j) *ᵥ b.ofLp) ⬝ᵥ star a.ofLp
        rw [dotProduct_comm, Matrix.star_mulVec, hHi, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      have h0 : matToEuclidLin (ρ i * ρ j) b = 0 := by
        ext k; simp [matToEuclidLin, horth i j hij]
      rw [h1, h0, inner_zero_right]
    have hPmul : ∀ i j, (P i * ρ j) = if i = j then ρ j else 0 := by
      intro i j
      ext r c
      have hcol_mem : WithLp.toLp 2 (fun k ↦ ρ j k c) ∈ S j := by
        refine ⟨EuclideanSpace.single c 1, ?_⟩
        ext k
        simp [matToEuclidLin, PiLp.ofLp_single]
      have hent : (P i * ρ j) r c = (P i *ᵥ fun k ↦ ρ j k c) r := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hent, projMatrix_mulVec (S i) (WithLp.toLp 2 fun k ↦ ρ j k c)]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Submodule.starProjection_eq_self_iff.mpr hcol_mem]
      · simp only [hij, ↓reduceIte, Matrix.zero_apply]
        have hmem_perp : WithLp.toLp 2 (fun k ↦ ρ j k c) ∈ (S i)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          exact hSorth i j hij u hu _ hcol_mem
        rw [(S i).starProjection_apply_eq_zero_iff.mpr hmem_perp]; rfl
    have hPperp_psd : Pperp.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · have hH : (∑ i, P i)ᴴ = ∑ i, P i := by
          rw [Matrix.conjTranspose_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (projMatrix_posSemidef (S i)).isHermitian.eq
        dsimp only [Pperp]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
      · intro x
        let v : EuclideanSpace ℂ κ := WithLp.toLp 2 x
        let w : EuclideanSpace ℂ κ := v - ∑ i, (S i).starProjection v
        have horth_sum : ∀ i j, i ≠ j →
            inner ℂ ((S i).starProjection v) ((S j).starProjection v) = 0 := fun i j hij ↦
          hSorth i j hij _ ((S i).starProjection_apply_mem v) _ ((S j).starProjection_apply_mem v)
        have hw_orth : ∀ i, inner ℂ w ((S i).starProjection v) = 0 := fun i ↦ by
          rw [inner_sub_left, sum_inner]
          rw [Finset.sum_eq_single i (fun j _ hj ↦ horth_sum j i hj) (by simp)]
          have hself : inner ℂ v ((S i).starProjection v) =
              inner ℂ ((S i).starProjection v) ((S i).starProjection v) := by
            have hsq : (S i).starProjection ((S i).starProjection v) = (S i).starProjection v :=
              Submodule.starProjection_eq_self_iff.mpr ((S i).starProjection_apply_mem v)
            conv_lhs => rw [← hsq]
            exact ((S i).starProjection_isSymmetric _ _).symm
          rw [hself, sub_self]
        have hnorm_eq : inner ℂ v w = inner ℂ w w := by
          have hv : v = w + ∑ i, (S i).starProjection v := by simp [w]
          conv_lhs => rw [hv]
          rw [inner_add_left, sum_inner]
          have h0 : ∑ i, inner ℂ ((S i).starProjection v) w = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [← inner_conj_symm, hw_orth i, map_zero]
          rw [h0, add_zero]
        have hmul : Pperp *ᵥ x = w.ofLp := by
          ext r
          simp only [Pperp, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Pi.sub_apply,
            Finset.sum_apply, w, WithLp.ofLp_sub, WithLp.ofLp_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ congrFun (projMatrix_mulVec (S i) v) r
        rw [hmul]
        have hdot : star x ⬝ᵥ w.ofLp = inner ℂ v w := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hdot, hnorm_eq, inner_self_eq_norm_sq_to_K]
        change (0 : ℂ) ≤ (‖w‖ : ℂ) ^ 2
        rw [← Complex.ofReal_pow]
        exact Complex.zero_le_real.mpr (sq_nonneg ‖w‖)
    refine ⟨P, Pperp, fun i ↦ projMatrix_posSemidef (S i), hPperp_psd, by simp [Pperp],
      fun i j ↦ ?_, fun j ↦ ?_⟩
    · rw [hPmul i j]; split_ifs <;> simp
    · have hmul0 : Pperp * ρ j = 0 := by
        simp only [Pperp, Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul]
        simp_rw [hPmul]
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
        simp
      rw [hmul0, Matrix.trace_zero]
  · rintro ⟨P, Pperp, hP, hPperp, hsum, htr, htrp⟩ i j hij
    have hPij0 : P i * ρ j = 0 := by
      refine mul_eq_zero_of_posSemidef_trace_mul_eq_zero (hP i) (hρ j) ?_
      rw [htr i j]; simp [hij]
    let Q : Matrix κ κ ℂ := 1 - P i
    have hQeq : Q = (∑ k ∈ Finset.univ.erase i, P k) + Pperp := by
      have hsplit : ∑ k, P k = P i + ∑ k ∈ Finset.univ.erase i, P k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [hsplit] at hsum
      simp only [Q]
      rw [← hsum]; abel
    have hQpsd : Q.PosSemidef := by
      rw [hQeq]
      exact (Matrix.posSemidef_sum _ fun k _ ↦ hP k).add hPperp
    have hQtr : (Q * ρ i).trace = 0 := by
      rw [show Q * ρ i = ρ i - P i * ρ i by simp [Q, Matrix.sub_mul], Matrix.trace_sub,
        htr i i]; simp
    have hPiρi : P i * ρ i = ρ i := by
      have h0 := mul_eq_zero_of_posSemidef_trace_mul_eq_zero hQpsd (hρ i) hQtr
      rw [show Q * ρ i = ρ i - P i * ρ i by simp [Q, Matrix.sub_mul]] at h0
      exact (sub_eq_zero.mp h0).symm
    calc
      ρ i * ρ j = (P i * ρ i)ᴴ * ρ j := by rw [hPiρi, (hρ i).isHermitian.eq]
      _ = (ρ i)ᴴ * (P i)ᴴ * ρ j := by rw [Matrix.conjTranspose_mul]
      _ = ρ i * (P i * ρ j) := by
        rw [(hρ i).isHermitian.eq, (hP i).isHermitian.eq, Matrix.mul_assoc]
      _ = 0 := by rw [hPij0, Matrix.mul_zero]

/-- Pure-state product orthogonality characterization. -/
theorem pureState_mul_eq_zero_iff (φ ψ : EuclideanSpace ℂ κ) :
    pureState φ * pureState ψ = 0 ↔ inner ℂ φ ψ = 0 := by
  have hmul : pureState φ * pureState ψ =
      (inner ℂ φ ψ) • Matrix.vecMulVec φ.ofLp (star ψ.ofLp) := by
    ext r c
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [pureState_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.star_apply]; ring
  constructor
  · intro h
    by_cases hφ : φ = 0
    · rw [hφ, inner_zero_left]
    by_cases hψ : ψ = 0
    · rw [hψ, inner_zero_right]
    have hφ' : ∃ r, φ.ofLp r ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (WithLp.ofLp_injective 2 (funext hall))
    have hψ' : ∃ c, ψ.ofLp c ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (WithLp.ofLp_injective 2 (funext hall))
    obtain ⟨r, hr⟩ := hφ'
    obtain ⟨c, hc⟩ := hψ'
    have hent := congrFun (congrFun (hmul.symm.trans h) r) c
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Matrix.zero_apply, mul_eq_zero] at hent
    rcases hent with h0 | h0 | h0
    · exact h0
    · exact absurd h0 hr
    · exact absurd (star_eq_zero.mp h0) hc
  · intro h
    rw [hmul, h, zero_smul]

/-- **Pure-state Orthogonality Lemma** (`lem:orth`, pure-state part): unit pure states are
perfectly distinguishable by a quantum measurement iff they are pairwise orthogonal. -/
theorem orthogonality_lemma_pure [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (φ : ι → EuclideanSpace ℂ κ) (hφ : ∀ i, ‖φ i‖ = 1) :
    (∀ i j, i ≠ j → inner ℂ (φ i) (φ j) = 0) ↔
      ∃ (P : ι → Matrix κ κ ℂ) (Pperp : Matrix κ κ ℂ),
        (∀ i, (P i).PosSemidef) ∧ Pperp.PosSemidef ∧
        (∑ i, P i) + Pperp = 1 ∧
        (∀ i j, (P i * pureState (φ j)).trace = if i = j then 1 else 0) ∧
        (∀ j, (Pperp * pureState (φ j)).trace = 0) := by
  have htr : ∀ j, (pureState (φ j)).trace = 1 := fun j ↦ by
    rw [trace_pureState, hφ j]; norm_num
  have hiff := orthogonality_lemma (fun i ↦ pureState (φ i)) (fun i ↦ posSemidef_pureState _)
  simp_rw [pureState_mul_eq_zero_iff, htr] at hiff
  exact hiff

end OrthogonalityLemma

/-! ### 2. One-Round Exact Quantum CC (`thm:1roundquantum`, `lem:list-1-quantum`) -/

section OneRoundQuantum

/-- A positive semidefinite trace-one matrix admits a unit eigenvector with a strictly positive
eigenvalue. -/
private theorem exists_pos_eigenvector_of_posSemidef_trace_one {κ : Type*} [Fintype κ]
    {ρ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (v : EuclideanSpace ℂ κ) (μ : ℝ),
      ‖v‖ = 1 ∧ 0 < μ ∧ ρ *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
  classical
  have hH := hρ.posSemidef.isHermitian
  have hsum : ∑ i : κ, hH.eigenvalues i = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at ht
    have ht' : ((∑ i : κ, hH.eigenvalues i : ℝ) : ℂ) = (1 : ℂ) := by
      simpa [Complex.ofReal_sum] using ht.symm
    exact Complex.ofReal_injective ht'
  have hex : ∃ i : κ, 0 < hH.eigenvalues i := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : κ, hH.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨hH.eigenvectorBasis i, hH.eigenvalues i, hH.eigenvectorBasis.orthonormal.1 i, hi, ?_⟩
  have heig := hH.mulVec_eigenvectorBasis i
  ext k
  simpa [Complex.real_smul] using congrFun heig k

/-- Any unit vector in `ℂ^d` can be realized as the `0`-th column of a unitary matrix on
`Fin 1 × Fin d`. -/
theorem exists_unitary_first_col {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℂ (Fin d))
    (hv : ‖v‖ = 1) :
    ∃ U : Matrix (Fin 1 × Fin d) (Fin 1 × Fin d) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 1 × Fin d) ℂ ∧
      ∀ k : Fin d, U (0, k) (0, ⟨0, hd⟩) = v.ofLp k := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ {v}
  have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
  have hdimW : Module.finrank ℂ W = 1 := finrank_span_singleton hv_ne
  have hdimP : Module.finrank ℂ Wᗮ = d - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [hdimW, finrank_euclideanSpace_fin] at hadd
    omega
  let bPerp := stdOrthonormalBasis ℂ Wᗮ
  let cols : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦
    if hj : j.val = 0 then v
    else (bPerp ⟨j.val - 1, by omega⟩ : EuclideanSpace ℂ (Fin d))
  have hcols_orth : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst hij
      simp [cols, hi, inner_self_eq_norm_sq_to_K, hv]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [cols, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (bPerp ⟨j.val - 1, by omega⟩ : EuclideanSpace ℂ (Fin d)) ∈ Wᗮ :=
        (bPerp ⟨j.val - 1, by omega⟩).2
      exact (Submodule.mem_orthogonal W _).mp hmem v (Submodule.subset_span rfl)
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [cols, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (bPerp ⟨i.val - 1, by omega⟩ : EuclideanSpace ℂ (Fin d)) ∈ Wᗮ :=
        (bPerp ⟨i.val - 1, by omega⟩).2
      rw [← inner_conj_symm, (Submodule.mem_orthogonal W _).mp hmem v (Submodule.subset_span rfl),
        map_zero]
    · simp only [cols, hi, hj, ↓reduceDIte]
      have hidx : (⟨i.val - 1, by omega⟩ : Fin (Module.finrank ℂ Wᗮ)) =
          ⟨j.val - 1, by omega⟩ ↔ i = j := by
        constructor
        · intro h
          have hv' : i.val - 1 = j.val - 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro h; subst h; rfl
      have horth := orthonormal_iff_ite.mp bPerp.orthonormal
        ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
      simpa [hidx] using horth
  let U : Matrix (Fin 1 × Fin d) (Fin 1 × Fin d) ℂ :=
    Matrix.of fun p q ↦ (cols q.2).ofLp p.2
  have hU : U ∈ Matrix.unitaryGroup (Fin 1 × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
    subst ha
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, U, Matrix.of_apply,
      Prod.mk.injEq, true_and]
    have hinner : ∑ j : Fin d, star ((cols k₁).ofLp j) * (cols k₂).ofLp j =
        inner ℂ (cols k₁) (cols k₂) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hcols_orth k₁ k₂]
  exact ⟨U, hU, fun k ↦ by simp [U, cols]⟩

/-- In a one-round Alice-to-Bob protocol `.alice l U hU (.finish meas)`, Bob's reduced state on
`Fin (2 ^ l) × Fin dB` factors as `σ x ⊗ₖ pureState (ket ⟨0, hdB⟩)` where `σ x` is a density
matrix on `Fin (2 ^ l)`. -/
private theorem oneRoundAlice_reducedState {X Y R : Type*} [Fintype R]
    {dA dB l : ℕ} (hdA : 0 < dA) (hdB : 0 < dB)
    (U : X → Matrix (Fin dA × Fin (2 ^ l)) (Fin dA × Fin (2 ^ l)) ℂ)
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Fin dA × Fin (2 ^ l)) ℂ)
    (meas : Y → POVM R (Fin (2 ^ l) × Fin dB)) :
    ∃ σ : X → Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ,
      (∀ x, IsDensityMatrix (σ x)) ∧
      ∀ x y r,
        (QuantumProtocol.alice l U hU (.finish meas)).outProb x y
          (ket (⟨0, hdA⟩, ⟨0, hdB⟩)) r =
        (meas y).densityProb (σ x ⊗ₖ pureState (ket (⟨0, hdB⟩ : Fin dB))) r := by
  let φ : X → EuclideanSpace ℂ (Fin dA × Fin (2 ^ l)) := fun x ↦
    WithLp.toLp 2 fun p ↦ U x p (⟨0, hdA⟩, ⟨0, Nat.two_pow_pos l⟩)
  have hφ_norm : ∀ x, ‖φ x‖ = 1 := fun x ↦ by
    have hUU : (U x)ᴴ * U x = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU x)
    have hent := congrFun (congrFun hUU (⟨0, hdA⟩, ⟨0, Nat.two_pow_pos l⟩))
      (⟨0, hdA⟩, ⟨0, Nat.two_pow_pos l⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hent
    have hsq_c : inner ℂ (φ x) (φ x) = (1 : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      convert hent using 1
      refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [inner_self_eq_norm_sq_to_K] at hsq_c
    change (‖φ x‖ : ℂ) ^ 2 = 1 at hsq_c
    rw [← Complex.ofReal_pow] at hsq_c
    have hsq : ‖φ x‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsq_c)
    nlinarith [norm_nonneg (φ x)]
  refine ⟨fun x ↦ partialTraceLeft (pureState (φ x)),
    fun x ↦ (isDensityMatrix_pureState (hφ_norm x)).partialTraceLeft, fun x y r ↦ ?_⟩
  simp only [QuantumProtocol.outProb_alice, QuantumProtocol.outProb_finish]
  congr 1
  ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
  simp only [partialTraceLeft_apply, pureState_apply, aliceStep_apply, kroneckerMap_apply,
    ket_apply, φ, Prod.mk.injEq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (∑ a' : Fin dA, U x (a, m₁) (a', ⟨0, Nat.two_pow_pos l⟩) *
      if a' = ⟨0, hdA⟩ ∧ b₁ = ⟨0, hdB⟩ then (1 : ℂ) else 0) =
      U x (a, m₁) (⟨0, hdA⟩, ⟨0, Nat.two_pow_pos l⟩) * if b₁ = ⟨0, hdB⟩ then 1 else 0 := by
    rw [Finset.sum_eq_single ⟨0, hdA⟩ (fun a' _ ha' ↦ by simp [ha']) (by simp)]
    simp
  have h2 : (∑ a' : Fin dA, U x (a, m₂) (a', ⟨0, Nat.two_pow_pos l⟩) *
      if a' = ⟨0, hdA⟩ ∧ b₂ = ⟨0, hdB⟩ then (1 : ℂ) else 0) =
      U x (a, m₂) (⟨0, hdA⟩, ⟨0, Nat.two_pow_pos l⟩) * if b₂ = ⟨0, hdB⟩ then 1 else 0 := by
    rw [Finset.sum_eq_single ⟨0, hdA⟩ (fun a' _ ha' ↦ by simp [ha']) (by simp)]
    simp
  rw [h1, h2, star_mul']
  by_cases hb1 : b₁ = ⟨0, hdB⟩ <;> by_cases hb2 : b₂ = ⟨0, hdB⟩ <;> simp [hb1, hb2]

/-- If `(σ₁ ⊗ₖ |b₀⟩⟨b₀|) * (σ₂ ⊗ₖ |b₀⟩⟨b₀|) = 0`, then `σ₁ * σ₂ = 0`. -/
private theorem mul_eq_zero_of_kronecker_pureState_ket_mul_eq_zero {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {σ₁ σ₂ : Matrix ι ι ℂ} {b₀ : κ}
    (h : (σ₁ ⊗ₖ pureState (ket b₀)) * (σ₂ ⊗ₖ pureState (ket b₀)) = 0) : σ₁ * σ₂ = 0 := by
  rw [← Matrix.mul_kronecker_mul, pureState_mul_self_of_norm_eq_one (ket b₀) (norm_ket b₀)] at h
  ext i j
  have hent := congrFun (congrFun h (i, b₀)) (j, b₀)
  simpa [kroneckerMap_apply, pureState_apply, ket_apply] using hent

/-- Extracting a `d`-dimensional complex orthonormal representation from a family of density
matrices `σ : V → Matrix (Fin d) (Fin d) ℂ` that are pairwise orthogonal along edges of `G`. -/
private theorem hasOrthogonalRep_of_densityMatrices {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (σ : V → Matrix (Fin d) (Fin d) ℂ) (hσ : ∀ v, IsDensityMatrix (σ v))
    (horth : ∀ u v, G.Adj u v → σ u * σ v = 0) : HasOrthogonalRep G d := by
  choose φ μ hnorm hμ heig using fun v ↦ exists_pos_eigenvector_of_posSemidef_trace_one (hσ v)
  refine ⟨φ, hnorm, fun u v huv ↦ ?_⟩
  have hprod : ((μ u : ℂ) * (μ v : ℂ)) * inner ℂ (φ u) (φ v) = 0 := by
    have h1 : inner ℂ (WithLp.toLp 2 (σ u *ᵥ (φ u).ofLp))
        (WithLp.toLp 2 (σ v *ᵥ (φ v).ofLp)) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, WithLp.ofLp_toLp,
        WithLp.ofLp_toLp, Matrix.star_mulVec, (hσ u).posSemidef.isHermitian.eq,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, horth u v huv, Matrix.vecMul_zero,
        zero_dotProduct]
    have h2 : WithLp.toLp 2 (σ u *ᵥ (φ u).ofLp) = (μ u : ℂ) • φ u :=
      WithLp.ofLp_injective 2 (heig u)
    have h3 : WithLp.toLp 2 (σ v *ᵥ (φ v).ofLp) = (μ v : ℂ) • φ v :=
      WithLp.ofLp_injective 2 (heig v)
    rw [h2, h3, inner_smul_left, inner_smul_right] at h1
    simpa [Complex.conj_ofReal, mul_assoc] using h1
  have hne : (μ u : ℂ) * (μ v : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hμ u).ne') (Complex.ofReal_ne_zero.mpr (hμ v).ne')
  exact (mul_eq_zero.mp hprod).resolve_left hne

/-- **Theorem (`thm:1roundquantum`, de Wolf)**: for any finite simple graph `G`, the exact
one-round quantum communication complexity of the promise equality problem for `G` equals
`⌈log₂ ξ(G)⌉`. -/
theorem oneRoundQuantumCC_promiseEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    oneRoundQuantumCC (promiseEqDomain G) promiseEqFun = (Nat.clog 2 (orthogonalRank G) : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · set l := Nat.clog 2 (orthogonalRank G)
    have hle : orthogonalRank G ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) _
    obtain ⟨φ, hnorm, horth⟩ := (hasOrthogonalRep_orthogonalRank G).mono hle
    choose U hU hUcol using fun x ↦ exists_unitary_first_col (Nat.two_pow_pos l) (φ x) (hnorm x)
    let meas : V → POVM Bool (Fin (2 ^ l) × Fin 1) := fun y ↦
      let ψy : EuclideanSpace ℂ (Fin (2 ^ l) × Fin 1) :=
        WithLp.toLp 2 fun p ↦ (φ y).ofLp p.1
      let Etrue : Matrix (Fin (2 ^ l) × Fin 1) (Fin (2 ^ l) × Fin 1) ℂ := pureState ψy
      have hψy_norm : ‖ψy‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ψy]
        have hn := congrArg (· ^ 2) (hnorm y)
        rw [EuclideanSpace.norm_sq_eq, one_pow] at hn
        exact hn
      have hEfalse : (1 - Etrue).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
            (posSemidef_pureState ψy).isHermitian.eq]
        · intro x
          let v : EuclideanSpace ℂ (Fin (2 ^ l) × Fin 1) := WithLp.toLp 2 x
          have h1 : star x ⬝ᵥ ((1 - Etrue) *ᵥ x) =
              ((‖v‖ ^ 2 - ‖inner ℂ ψy v‖ ^ 2 : ℝ) : ℂ) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
            have hA : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
              have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
              simpa [v, Complex.ofReal_pow] using h
            have hB : star x ⬝ᵥ (Etrue *ᵥ x) = ((‖inner ℂ ψy v‖ ^ 2 : ℝ) : ℂ) := by
              have hEv : Etrue *ᵥ x = (inner ℂ ψy v) • ψy.ofLp := by
                ext p
                rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
                  EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                simp only [Etrue, pureState_apply, Pi.star_apply, v]; ring
              rw [hEv, dotProduct_smul, smul_eq_mul]
              have hdot : star x ⬝ᵥ ψy.ofLp = inner ℂ v ψy := by
                rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
                exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
              rw [hdot, ← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.norm_conj]
            rw [hA, hB, Complex.ofReal_sub]
          rw [h1]
          have hcs := norm_inner_le_norm (𝕜 := ℂ) ψy v
          rw [hψy_norm, one_mul] at hcs
          have hnn : 0 ≤ ‖v‖ ^ 2 - ‖inner ℂ ψy v‖ ^ 2 := by nlinarith [norm_nonneg (inner ℂ ψy v)]
          exact_mod_cast hnn
      { effect := fun b ↦ if b then Etrue else 1 - Etrue
        posSemidef := fun b ↦ by cases b <;> [exact hEfalse; exact posSemidef_pureState ψy]
        sum_effect := by simp }
    let S : QuantumProtocol.Scheme V V Bool :=
      ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one, QuantumProtocol.alice l U hU (.finish meas)⟩
    have hsol : S.SolvesExact (promiseEqDomain G) promiseEqFun := by
      intro x y hxy
      have hstate : aliceStep l (U x) S.initState =
          WithLp.toLp 2 fun p : Fin 1 × (Fin (2 ^ l) × Fin 1) ↦ (φ x).ofLp p.2.1 := by
        ext ⟨a, m, b⟩
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha; subst hb
        simpa [aliceStep_apply, QuantumProtocol.Scheme.initState_eq_ket, ket_apply] using hUcol x m
      have hred : partialTraceLeft (pureState (aliceStep l (U x) S.initState)) =
          pureState (WithLp.toLp 2 fun p : Fin (2 ^ l) × Fin 1 ↦ (φ x).ofLp p.1) := by
        ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
        simp [partialTraceLeft_apply, pureState_apply, hstate]
      have hprob_true :
          (meas y).densityProb (partialTraceLeft (pureState (aliceStep l (U x) S.initState)))
            true = ‖inner ℂ (φ y) (φ x)‖ ^ 2 := by
        rw [hred]
        simp only [meas, POVM.densityProb, ↓reduceIte]
        have htr :
            (pureState (WithLp.toLp 2 fun p : Fin (2 ^ l) × Fin 1 ↦ (φ y).ofLp p.1) *
              pureState (WithLp.toLp 2 fun p : Fin (2 ^ l) × Fin 1 ↦ (φ x).ofLp p.1)).trace =
            ((‖inner ℂ (φ y) (φ x)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Matrix.trace, Fintype.sum_prod_type]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, pureState_apply]
          have h1 : (∑ m₁ : Fin (2 ^ l), ∑ m₂ : Fin (2 ^ l),
              (φ y).ofLp m₁ * star ((φ y).ofLp m₂) * ((φ x).ofLp m₂ * star ((φ x).ofLp m₁))) =
              (∑ m₂ : Fin (2 ^ l), star ((φ y).ofLp m₂) * (φ x).ofLp m₂) *
              (∑ m₁ : Fin (2 ^ l), (φ y).ofLp m₁ * star ((φ x).ofLp m₁)) := by
            rw [Finset.sum_mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring
          rw [h1]
          have ha : (∑ m₂ : Fin (2 ^ l), star ((φ y).ofLp m₂) * (φ x).ofLp m₂) =
              inner ℂ (φ y) (φ x) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
          have hb : (∑ m₁ : Fin (2 ^ l), (φ y).ofLp m₁ * star ((φ x).ofLp m₁)) =
              star (inner ℂ (φ y) (φ x)) := by
            rw [← ha, star_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by simp [mul_comm]
          rw [ha, hb, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [htr, Complex.ofReal_re]
      rcases hxy with heq | hadj
      · dsimp at heq; subst heq
        simp only [promiseEqFun_apply, decide_true, QuantumProtocol.Scheme.prob_eq_outProb, S,
          QuantumProtocol.outProb_alice, QuantumProtocol.outProb_finish]
        rw [hprob_true, inner_self_eq_norm_sq_to_K, hnorm x]
        norm_num
      · have hne : x ≠ y := hadj.ne
        simp only [promiseEqFun_apply, decide_eq_false hne,
          QuantumProtocol.Scheme.prob_eq_outProb, S, QuantumProtocol.outProb_alice,
          QuantumProtocol.outProb_finish]
        have hsum := (meas y).sum_densityProb
          (partialTraceLeft (pureState (aliceStep l (U x) S.initState)))
        rw [Fintype.sum_bool, trace_partialTraceLeft, trace_pureState, norm_aliceStep l (hU x),
          S.norm_initState] at hsum
        have h0 : inner ℂ (φ y) (φ x) = 0 := horth y x hadj.symm
        rw [hprob_true, h0, norm_zero, zero_pow two_ne_zero] at hsum
        norm_num at hsum
        linarith
    exact (oneRoundQuantumCC_le_of_scheme S trivial hsol).trans_eq (by simp [S,
      QuantumProtocol.Scheme.numQubits_eq, QuantumProtocol.numQubits_alice,
      QuantumProtocol.numQubits_finish])
  · refine le_iInf fun ⟨S, h1, hsol⟩ ↦ ?_
    rcases hproto : S.proto with meas | ⟨l, U, hU, next⟩ | ⟨l, U, hU, next⟩
    · -- 0 qubits: Bob outputs without receiving any message from Alice.
      have hGbot : ∀ u v, ¬ G.Adj u v := fun u v huv ↦ by
        have hx := hsol u u (Or.inl rfl)
        have hxy := hsol u v (Or.inr huv)
        have hsame : S.prob u v true = S.prob v v true := by
          simp [QuantumProtocol.Scheme.prob_eq_outProb, hproto, QuantumProtocol.outProb_finish]
        have hv := hsol v v (Or.inl rfl)
        have hsum := S.proto.sum_outProb u v S.initState
        rw [Fintype.sum_bool, S.norm_initState] at hsum
        simp only [QuantumProtocol.Scheme.prob_eq_outProb, promiseEqFun_apply, decide_true,
          decide_eq_false huv.ne] at hx hxy hv hsame
        rw [hxy] at hsum
        rw [hv] at hsame
        linarith
      have hle1 : orthogonalRank G ≤ 1 := by
        rcases isEmpty_or_nonempty V with hV | hV
        · rw [orthogonalRank_le_iff]; exact (hasOrthogonalRep_zero_iff G).mpr hV |>.mono (by omega)
        · exact orthogonalRank_le_of_hasOrthogonalRep
            ⟨fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ by simp, fun u v huv ↦ (hGbot u v huv).elim⟩
      have hclog : Nat.clog 2 (orthogonalRank G) = 0 := by
        have hle := Nat.clog_mono_right 2 hle1
        simp at hle
        omega
      simp [hclog]
    · cases next with
      | finish meas =>
        obtain ⟨σ, hσ, hprob⟩ := oneRoundAlice_reducedState S.hdA S.hdB U hU meas
        have horth : ∀ u v, G.Adj u v → σ u * σ v = 0 := fun u v huv ↦ by
          let ρ : Fin 2 → Matrix (Fin (2 ^ l) × Fin S.dB) (Fin (2 ^ l) × Fin S.dB) ℂ :=
            fun i ↦ if i = 0 then σ v ⊗ₖ pureState (ket ⟨0, S.hdB⟩)
              else σ u ⊗ₖ pureState (ket ⟨0, S.hdB⟩)
          have hρ : ∀ i, (ρ i).PosSemidef := fun i ↦ by
            fin_cases i
            · exact (hσ v).posSemidef.kronecker (posSemidef_pureState _)
            · exact (hσ u).posSemidef.kronecker (posSemidef_pureState _)
          have hρtr : ∀ i, (ρ i).trace = 1 := fun i ↦ by
            fin_cases i <;>
              simp [ρ, Matrix.trace_kronecker, (hσ _).trace_eq_one, trace_pureState, norm_ket]
          have hvv : (meas v).densityProb (ρ 0) true = 1 := by
            have := hsol v v (Or.inl rfl)
            simp only [QuantumProtocol.Scheme.prob_eq_outProb,
              QuantumProtocol.Scheme.initState_eq_ket, hproto, promiseEqFun_apply,
              decide_true] at this
            rw [hprob] at this
            exact this
          have huv_f : (meas v).densityProb (ρ 1) false = 1 := by
            have := hsol u v (Or.inr huv)
            simp only [QuantumProtocol.Scheme.prob_eq_outProb,
              QuantumProtocol.Scheme.initState_eq_ket, hproto, promiseEqFun_apply,
              decide_eq_false huv.ne] at this
            rw [hprob] at this
            exact this
          have h0f : (meas v).densityProb (ρ 0) false = 0 := by
            have hs := (meas v).sum_densityProb (ρ 0)
            rw [Fintype.sum_bool, hvv, hρtr 0, Complex.one_re] at hs
            linarith
          have h1t : (meas v).densityProb (ρ 1) true = 0 := by
            have hs := (meas v).sum_densityProb (ρ 1)
            rw [Fintype.sum_bool, huv_f, hρtr 1, Complex.one_re] at hs
            linarith
          have htr_eq : ∀ b (i : Fin 2),
              ((meas v).effect b * ρ i).trace = (((meas v).densityProb (ρ i) b : ℝ) : ℂ) :=
            fun b i ↦ by
              have hnn := Matrix.PosSemidef.trace_mul_nonneg ((meas v).posSemidef b) (hρ i)
              exact Complex.ext rfl (Complex.nonneg_iff.mp hnn).2.symm
          have hmeas : ∀ i j : Fin 2, i ≠ j → ρ i * ρ j = 0 := (orthogonality_lemma ρ hρ).mpr
            ⟨fun i ↦ (meas v).effect (i = 0), 0, fun i ↦ (meas v).posSemidef _,
              Matrix.PosSemidef.zero, by
                have hs := (meas v).sum_effect
                rw [Fintype.sum_bool] at hs
                simp [Fin.sum_univ_two, hs],
              fun i j ↦ by
                fin_cases i <;> fin_cases j <;>
                  simp [htr_eq, hvv, huv_f, h0f, h1t, hρtr],
              fun _ ↦ by simp⟩
          exact mul_eq_zero_of_kronecker_pureState_ket_mul_eq_zero (hmeas 1 0 (by decide))
        have hrep : HasOrthogonalRep G (2 ^ l) := hasOrthogonalRep_of_densityMatrices σ hσ horth
        have hle : orthogonalRank G ≤ 2 ^ l := orthogonalRank_le_of_hasOrthogonalRep hrep
        have hclog : Nat.clog 2 (orthogonalRank G) ≤ l :=
          (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
        exact_mod_cast by
          simpa [QuantumProtocol.Scheme.numQubits_eq, hproto, QuantumProtocol.numQubits_alice,
            QuantumProtocol.numQubits_finish] using hclog
      | alice _ _ _ _ => simp [QuantumProtocol.Scheme.isOneRoundAlice_iff, hproto,
          QuantumProtocol.isOneRoundAlice_alice_alice] at h1
      | bob _ _ _ _ => simp [QuantumProtocol.Scheme.isOneRoundAlice_iff, hproto,
          QuantumProtocol.isOneRoundAlice_alice_bob] at h1
    · simp [QuantumProtocol.Scheme.isOneRoundAlice_iff, hproto,
        QuantumProtocol.isOneRoundAlice_bob] at h1

/-- **Lemma (`lem:list-1-quantum`)**: for every family `L` of subsets of a finite nonempty type `X`,
the one-round exact quantum communication complexity of the `L`-list problem equals
`⌈log₂ ξ(G_L)⌉`. -/
theorem oneRoundQuantumCC_list {X : Type*} [Fintype X] [Nonempty X]
    (L : Finset (Finset X)) :
    oneRoundQuantumCC (listDomain L) listFun =
      (Nat.clog 2 (orthogonalRank (listGraph L)) : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · set l := Nat.clog 2 (orthogonalRank (listGraph L))
    have hle : orthogonalRank (listGraph L) ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) _
    obtain ⟨φ, hnorm, horth⟩ := (hasOrthogonalRep_orthogonalRank (listGraph L)).mono hle
    choose U hU hUcol using fun x ↦ exists_unitary_first_col (Nat.two_pow_pos l) (φ x) (hnorm x)
    let x₀ : X := Classical.arbitrary X
    have hmeas_ex : ∀ T : Finset X, ∃ M : POVM X (Fin (2 ^ l) × Fin 1),
        T ∈ L → ∀ x ∈ T,
          M.densityProb (pureState (WithLp.toLp 2 fun p : Fin (2 ^ l) × Fin 1 ↦ (φ x).ofLp p.1))
            x = 1 := fun T ↦ by
      by_cases hT : T ∈ L
      · let ψT : T → EuclideanSpace ℂ (Fin (2 ^ l) × Fin 1) :=
          fun x ↦ WithLp.toLp 2 fun p ↦ (φ x.1).ofLp p.1
        have hψ_norm : ∀ x : T, ‖ψT x‖ = 1 := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
            Fintype.sum_prod_type]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ψT]
          have hn := congrArg (· ^ 2) (hnorm x.1)
          rw [EuclideanSpace.norm_sq_eq, one_pow] at hn
          exact hn
        have hψ_orth : ∀ a b : T, a ≠ b → inner ℂ (ψT a) (ψT b) = 0 := fun a b hab ↦ by
          have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
          have h1 : inner ℂ (ψT a) (ψT b) = inner ℂ (φ a.1) (φ b.1) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, dotProduct, Fintype.sum_prod_type]
            simp [ψT]
          rw [h1]
          exact horth a.1 b.1 ⟨hne, T, hT, a.2, b.2⟩
        obtain ⟨P, Pperp, hP, hPperp, hsum, htr, htrp⟩ :=
          (orthogonality_lemma_pure ψT hψ_norm).mp hψ_orth
        let E : X → Matrix (Fin (2 ^ l) × Fin 1) (Fin (2 ^ l) × Fin 1) ℂ := fun x ↦
          (if hx : x ∈ T then P ⟨x, hx⟩ else 0) + (if x = x₀ then Pperp else 0)
        have hEpsd : ∀ x, (E x).PosSemidef := fun x ↦ by
          dsimp [E]
          split_ifs with hx hx0
          · exact (hP ⟨x, hx⟩).add hPperp
          · exact (hP ⟨x, hx⟩).add Matrix.PosSemidef.zero
          · exact Matrix.PosSemidef.zero.add hPperp
          · exact Matrix.PosSemidef.zero.add Matrix.PosSemidef.zero
        have hEsum : ∑ x : X, E x = 1 := by
          simp only [E, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hsumP : (∑ x : X, if hx : x ∈ T then P ⟨x, hx⟩ else 0) = ∑ x : T, P x := by
            rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx ↦ by simp [hx])]
            symm
            refine Finset.sum_bij (fun (x : T) _ ↦ x.1) (fun x _ ↦ x.2)
              (fun a _ b _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
              (fun x _ ↦ by simp [x.2])
          rw [hsumP, hsum]
        refine ⟨⟨E, hEpsd, hEsum⟩, fun _ x hx ↦ ?_⟩
        have h1 : ((if hx' : x ∈ T then P ⟨x, hx'⟩ else 0) * pureState (ψT ⟨x, hx⟩)).trace = 1 := by
          simp only [hx, ↓reduceDIte, htr ⟨x, hx⟩ ⟨x, hx⟩, ↓reduceIte]
        have h2 : ((if x = x₀ then Pperp else 0) * pureState (ψT ⟨x, hx⟩)).trace = 0 := by
          split_ifs
          · exact htrp ⟨x, hx⟩
          · simp
        simp only [POVM.densityProb, E, Matrix.add_mul, Matrix.trace_add]
        change (((if hx' : x ∈ T then P ⟨x, hx'⟩ else 0) * pureState (ψT ⟨x, hx⟩)).trace +
          ((if x = x₀ then Pperp else 0) * pureState (ψT ⟨x, hx⟩)).trace).re = 1
        rw [h1, h2, add_zero, Complex.one_re]
      · exact ⟨POVM.const x₀, fun h ↦ absurd h hT⟩
    choose meas hmeas using hmeas_ex
    let S : QuantumProtocol.Scheme X (Finset X) X :=
      ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one, QuantumProtocol.alice l U hU (.finish meas)⟩
    have hsol : S.SolvesExact (listDomain L) listFun := by
      intro x T ⟨hT, hx⟩
      have hstate : aliceStep l (U x) S.initState =
          WithLp.toLp 2 fun p : Fin 1 × (Fin (2 ^ l) × Fin 1) ↦ (φ x).ofLp p.2.1 := by
        ext ⟨a, m, b⟩
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha; subst hb
        simpa [aliceStep_apply, QuantumProtocol.Scheme.initState_eq_ket, ket_apply] using hUcol x m
      have hred : partialTraceLeft (pureState (aliceStep l (U x) S.initState)) =
          pureState (WithLp.toLp 2 fun p : Fin (2 ^ l) × Fin 1 ↦ (φ x).ofLp p.1) := by
        ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
        simp [partialTraceLeft_apply, pureState_apply, hstate]
      simp only [QuantumProtocol.Scheme.prob_eq_outProb, S, QuantumProtocol.outProb_alice,
        QuantumProtocol.outProb_finish, listFun_apply, hred]
      exact hmeas T hT x hx
    exact (oneRoundQuantumCC_le_of_scheme S trivial hsol).trans_eq (by simp [S,
      QuantumProtocol.Scheme.numQubits_eq, QuantumProtocol.numQubits_alice,
      QuantumProtocol.numQubits_finish])
  · refine le_iInf fun ⟨S, h1, hsol⟩ ↦ ?_
    rcases hproto : S.proto with meas | ⟨l, U, hU, next⟩ | ⟨l, U, hU, next⟩
    · have hGbot : ∀ u v, ¬ (listGraph L).Adj u v := fun u v ⟨huv, T, hT, hu, hv⟩ ↦ by
        have h1u := hsol u T ⟨hT, hu⟩
        have h1v := hsol v T ⟨hT, hv⟩
        simp only [QuantumProtocol.Scheme.prob_eq_outProb, hproto, QuantumProtocol.outProb_finish,
          listFun_apply] at h1u h1v
        have hsum := (meas T).sum_densityProb (partialTraceLeft (pureState S.initState))
        rw [trace_partialTraceLeft, trace_pureState, S.norm_initState] at hsum
        have hle : (meas T).densityProb (partialTraceLeft (pureState S.initState)) u +
            (meas T).densityProb (partialTraceLeft (pureState S.initState)) v ≤
            ∑ r : X, (meas T).densityProb (partialTraceLeft (pureState S.initState)) r := by
          have hpair : ({u, v} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hpair fun r _ _ ↦
            (meas T).densityProb_nonneg
              (posSemidef_partialTraceLeft (posSemidef_pureState S.initState)) r
          rwa [Finset.sum_pair huv] at hs
        norm_num at hsum
        linarith
      have hle1 : orthogonalRank (listGraph L) ≤ 1 :=
        orthogonalRank_le_of_hasOrthogonalRep
          ⟨fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ by simp, fun u v huv ↦ (hGbot u v huv).elim⟩
      have hclog : Nat.clog 2 (orthogonalRank (listGraph L)) = 0 := by
        have hle := Nat.clog_mono_right 2 hle1
        simp at hle; omega
      simp [hclog]
    · cases next with
      | finish meas =>
        obtain ⟨σ, hσ, hprob⟩ := oneRoundAlice_reducedState S.hdA S.hdB U hU meas
        have horth : ∀ u v, (listGraph L).Adj u v → σ u * σ v = 0 :=
          fun u v ⟨huv, T, hT, hu, hv⟩ ↦ by
          let ρ : Fin 2 → Matrix (Fin (2 ^ l) × Fin S.dB) (Fin (2 ^ l) × Fin S.dB) ℂ :=
            fun i ↦ if i = 0 then σ u ⊗ₖ pureState (ket ⟨0, S.hdB⟩)
              else σ v ⊗ₖ pureState (ket ⟨0, S.hdB⟩)
          have hρ : ∀ i, (ρ i).PosSemidef := fun i ↦ by
            fin_cases i
            · exact (hσ u).posSemidef.kronecker (posSemidef_pureState _)
            · exact (hσ v).posSemidef.kronecker (posSemidef_pureState _)
          have hρtr : ∀ i, (ρ i).trace = 1 := fun i ↦ by
            fin_cases i <;>
              simp [ρ, Matrix.trace_kronecker, (hσ _).trace_eq_one, trace_pureState, norm_ket]
          have hprob_u : (meas T).densityProb (ρ 0) u = 1 := by
            have := hsol u T ⟨hT, hu⟩
            simp only [QuantumProtocol.Scheme.prob_eq_outProb,
              QuantumProtocol.Scheme.initState_eq_ket, hproto, listFun_apply] at this
            rwa [hprob] at this
          have hprob_v : (meas T).densityProb (ρ 1) v = 1 := by
            have := hsol v T ⟨hT, hv⟩
            simp only [QuantumProtocol.Scheme.prob_eq_outProb,
              QuantumProtocol.Scheme.initState_eq_ket, hproto, listFun_apply] at this
            rwa [hprob] at this
          let P0 : Matrix (Fin (2 ^ l) × Fin S.dB) (Fin (2 ^ l) × Fin S.dB) ℂ := (meas T).effect u
          let P1 : Matrix (Fin (2 ^ l) × Fin S.dB) (Fin (2 ^ l) × Fin S.dB) ℂ := (meas T).effect v
          let Pperp : Matrix (Fin (2 ^ l) × Fin S.dB) (Fin (2 ^ l) × Fin S.dB) ℂ :=
            ∑ r ∈ Finset.univ \ ({u, v} : Finset X), (meas T).effect r
          have hsumP : P0 + P1 + Pperp = 1 := by
            have hdisj : Disjoint ({u, v} : Finset X) (Finset.univ \ {u, v}) :=
              Finset.disjoint_sdiff
            have hunion : ({u, v} : Finset X) ∪ (Finset.univ \ {u, v}) = Finset.univ :=
              Finset.union_sdiff_of_subset (Finset.subset_univ _)
            rw [← (meas T).sum_effect, ← hunion, Finset.sum_union hdisj, Finset.sum_pair huv]
          have hPperp_psd : Pperp.PosSemidef :=
            Matrix.posSemidef_sum _ fun r _ ↦ (meas T).posSemidef r
          have hzero_other : ∀ (i : Fin 2) (r : X),
              (if i = 0 then r ≠ u else r ≠ v) → (meas T).densityProb (ρ i) r = 0 := by
            intro i r hr
            rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
            · simp only [↓reduceIte] at hr
              have hsum := (meas T).sum_densityProb (ρ 0)
              rw [hρtr 0, Complex.one_re] at hsum
              have hnn : ∀ s, 0 ≤ (meas T).densityProb (ρ 0) s := fun s ↦
                (meas T).densityProb_nonneg (hρ 0) s
              have hle : (meas T).densityProb (ρ 0) u + (meas T).densityProb (ρ 0) r ≤
                  ∑ s : X, (meas T).densityProb (ρ 0) s := by
                have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {u, r})
                  fun s _ _ ↦ hnn s
                rwa [Finset.sum_pair hr.symm] at hs
              linarith [hnn r]
            · simp only [one_ne_zero, ↓reduceIte] at hr
              have hsum := (meas T).sum_densityProb (ρ 1)
              rw [hρtr 1, Complex.one_re] at hsum
              have hnn : ∀ s, 0 ≤ (meas T).densityProb (ρ 1) s := fun s ↦
                (meas T).densityProb_nonneg (hρ 1) s
              have hle : (meas T).densityProb (ρ 1) v + (meas T).densityProb (ρ 1) r ≤
                  ∑ s : X, (meas T).densityProb (ρ 1) s := by
                have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {v, r})
                  fun s _ _ ↦ hnn s
                rwa [Finset.sum_pair hr.symm] at hs
              linarith [hnn r]
          have htr_eq : ∀ r (i : Fin 2),
              ((meas T).effect r * ρ i).trace = (((meas T).densityProb (ρ i) r : ℝ) : ℂ) :=
            fun r i ↦ Complex.ext rfl (Complex.nonneg_iff.mp
              (Matrix.PosSemidef.trace_mul_nonneg ((meas T).posSemidef r) (hρ i))).2.symm
          have hmeas := (orthogonality_lemma ρ hρ).mpr
            ⟨fun i ↦ if i = 0 then P0 else P1, Pperp,
              fun i ↦ by fin_cases i <;> exact (meas T).posSemidef _, hPperp_psd,
              by simpa [Fin.sum_univ_two] using hsumP,
              fun i j ↦ by
                fin_cases i <;> fin_cases j
                · simp [P0, htr_eq, hprob_u, hρtr]
                · simp [P0, htr_eq, hzero_other 1 u huv]
                · simp [P1, htr_eq, hzero_other 0 v huv.symm]
                · simp [P1, htr_eq, hprob_v, hρtr],
              fun j ↦ by
                rw [show Pperp * ρ j = ∑ r ∈ Finset.univ \ {u, v}, (meas T).effect r * ρ j from
                  Finset.sum_mul .., Matrix.trace_sum]
                refine Finset.sum_eq_zero fun r hr ↦ ?_
                have hr' := (Finset.mem_sdiff.mp hr).2
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
                rw [htr_eq]
                fin_cases j
                · simp [hzero_other 0 r hr'.1]
                · simp [hzero_other 1 r hr'.2]⟩
          exact mul_eq_zero_of_kronecker_pureState_ket_mul_eq_zero (hmeas 0 1 (by decide))
        have hrep : HasOrthogonalRep (listGraph L) (2 ^ l) :=
          hasOrthogonalRep_of_densityMatrices σ hσ horth
        have hclog : Nat.clog 2 (orthogonalRank (listGraph L)) ≤ l :=
          (Nat.clog_le_iff_le_pow (by norm_num)).mpr (orthogonalRank_le_of_hasOrthogonalRep hrep)
        exact_mod_cast by
          simpa [QuantumProtocol.Scheme.numQubits_eq, hproto, QuantumProtocol.numQubits_alice,
            QuantumProtocol.numQubits_finish] using hclog
      | alice _ _ _ _ => simp [QuantumProtocol.Scheme.isOneRoundAlice_iff, hproto,
          QuantumProtocol.isOneRoundAlice_alice_alice] at h1
      | bob _ _ _ _ => simp [QuantumProtocol.Scheme.isOneRoundAlice_iff, hproto,
          QuantumProtocol.isOneRoundAlice_alice_bob] at h1
    · simp [QuantumProtocol.Scheme.isOneRoundAlice_iff, hproto,
        QuantumProtocol.isOneRoundAlice_bob] at h1

end OneRoundQuantum

end Papers.arxiv_1812_09290
