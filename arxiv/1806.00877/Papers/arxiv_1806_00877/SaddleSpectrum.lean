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
public import Papers.arxiv_1806_00877.SaddleMatrix

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Spectral Decomposition of `G` & Centralized Linear Convergence (`arXiv:1806.00877v4`)

Formalizes the real diagonalizability, uniform (`N`-independent) eigen-decomposition bounds,
contraction estimate, Eq. (A.7) factor-of-8 counterexample, and centralized batch
primal-dual linear convergence (Eq. (11)) from `arXiv:1806.00877v4`, proved under standard
Lean axioms:

1. **Complex eigenvalue reality for `G₀`**: using the `J`-symmetry of `J G₀` with
   `J = diag(I_d, -I_d)` and `reducedSaddleMatrixG0_norm_eq_contradiction`, every complex
   eigenvalue of `reducedSaddleMatrixG0` is real (`reducedSaddleMatrixG0_no_nonreal_eigenvalue`).
2. **Real diagonalizability of `G₀`**: shows that `G₀` has no size-`2` Jordan blocks over `ℂ`,
   hence every generalized eigenspace over `ℂ` equals the corresponding eigenspace, and passes to
   `ℝ` (`reducedSaddleMatrixG0_isDiagonalizable`).
3. **Uniform `N`-independent eigen-decomposition of `G`**: combines the real eigen-decomposition
   of `G₀`, spectral diagonalization of `Ĉ`, and the orthogonal consensus/disagreement splitting
   `saddleOrth` to prove `N`-independent bounds `‖U‖ ≤ Unorm`, `‖Uinv‖ ≤ UinvNorm`, and
   `eig idx ∈ [α, σmax]` (`saddleMatrixG_isDiagonalizable_uniform`).
4. **Spectral contraction and factor-of-`8` counterexample**: proves
   `‖I - γ diag(eig)‖ ≤ 1 - γ α` (`norm_one_sub_smul_diagonal_le`) and exhibits the `d = 1`,
   `N = 1` witness `Â = Ĉ = 1`, `ρ = 0`, `β = 8`, `σ = 4 + 2 √2 > 1` refuting the upper bound
   without the factor of `8` in Eq. (A.7) (`eigen_G_factor_eight_counterexample`).
5. **Centralized batch primal-dual gradient method (Eq. (11))**: defines the coupled
   centralized iterates `centralizedPrimalIter` and `centralizedDualIter` and proves geometric
   decay at rate `(1 - γ α)^2` (`centralized_batch_linear_convergence`).

## Main declarations

- `Papers.arxiv_1806_00877.reducedSaddleMatrixG0_no_nonreal_eigenvalue`,
  `Papers.arxiv_1806_00877.reducedSaddleMatrixG0_isDiagonalizable`: reality of complex eigenvalues
  and real diagonalizability of `reducedSaddleMatrixG0`.
- `Papers.arxiv_1806_00877.saddleMatrixG_isDiagonalizable_uniform`,
  `Papers.arxiv_1806_00877.norm_one_sub_smul_diagonal_le`: uniform `N`-independent
  diagonalization of `saddleMatrixG` and diagonal contraction bound.
- `Papers.arxiv_1806_00877.eigen_G_factor_eight_counterexample`: `d = 1`, `N = 1` witness
  refuting Eq. (A.7) without the factor of `8`.
- `Papers.arxiv_1806_00877.centralizedPrimalDualIter`,
  `Papers.arxiv_1806_00877.centralizedPrimalIter`,
  `Papers.arxiv_1806_00877.centralizedDualIter`,
  `Papers.arxiv_1806_00877.centralized_batch_contraction_rate`,
  `Papers.arxiv_1806_00877.centralized_batch_linear_convergence`: centralized batch primal-dual
  recursion and linear convergence.

## Source correspondence

- `algorithm_betterProof.tex` (Section 3): Eq. (11) (`centralizedPrimalDualIter`,
  `centralizedPrimalIter`, `centralizedDualIter`, `centralized_batch_linear_convergence`).
- `append_betterProof_typo.tex`: Eq. (A.7) (`saddleMatrixG_isDiagonalizable_uniform`,
  `eigen_G_factor_eight_counterexample`), Eq. (A.8) and Eq. (A.18)
  (`saddleMatrixG_isDiagonalizable_uniform`, `norm_one_sub_smul_diagonal_le`).

## Formalization notes

See `Papers/arxiv_1806_00877/README.md` (`## Formalization Notes`) for documented statement
discrepancies in `arXiv:1806.00877v4` (specifically the omitted factor of `8` in
Eq. (A.7), witnessed by `eigen_G_factor_eight_counterexample`).
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. `J`-Symmetry & Reality of Complex Eigenvalues of `G₀` -/

private def saddleJ (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (-1)

private lemma isSymm_saddleJ (d : ℕ) : (saddleJ d).IsSymm := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [saddleJ, Matrix.one_apply, eq_comm]

private lemma isSymm_saddleJ_mul_reducedSaddleMatrixG0 {d : ℕ}
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hC : Chat.IsSymm) (ρ β : ℝ) :
    (saddleJ d * reducedSaddleMatrixG0 Ahat Chat ρ β).IsSymm := by
  have hmul : saddleJ d * reducedSaddleMatrixG0 Ahat Chat ρ β =
      Matrix.fromBlocks (ρ • (1 : Matrix (Fin d) (Fin d) ℝ)) (Real.sqrt β • Ahatᵀ)
        (Real.sqrt β • Ahat) (-(β • Chat)) := by
    rw [saddleJ, reducedSaddleMatrixG0_def, Matrix.fromBlocks_multiply]
    simp [add_zero, zero_add]
  rw [hmul, Matrix.IsSymm, Matrix.fromBlocks_transpose]
  congr 1
  · ext i j; simp [Matrix.one_apply, eq_comm]
  · simp [Matrix.transpose_smul, hC.eq]

private lemma isHermitian_map_ofReal_of_isSymm {m : Type*}
    {S : Matrix m m ℝ} (hS : S.IsSymm) :
    (S.map (algebraMap ℝ ℂ)).IsHermitian := by
  ext i j
  have hs := congrFun (congrFun hS.eq i) j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.coe_algebraMap,
    Complex.star_def, Complex.conj_ofReal]
  exact congrArg (fun r : ℝ ↦ (r : ℂ)) hs

private lemma im_star_dotProduct_mulVec_eq_zero {m : Type*} [Fintype m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (v : m → ℂ) :
    (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
  have hstar : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    calc
      star (star v ⬝ᵥ (H *ᵥ v)) = star (H *ᵥ v) ⬝ᵥ v := by
        simp [dotProduct, mul_comm]
      _ = (star v ᵥ* Hᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Hᴴ *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ (H *ᵥ v) := by rw [hH.eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma star_dotProduct_saddleJ_map_mulVec {d : ℕ} (v : Fin d ⊕ Fin d → ℂ) :
    star v ⬝ᵥ ((saddleJ d).map (algebraMap ℝ ℂ) *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) - star (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) := by
  have hinl : ∀ k : Fin d,
      ((saddleJ d).map (algebraMap ℝ ℂ) *ᵥ v) (Sum.inl k) = v (Sum.inl k) := by
    intro k
    simp [saddleJ, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, apply_ite]
  have hinr : ∀ k : Fin d,
      ((saddleJ d).map (algebraMap ℝ ℂ) *ᵥ v) (Sum.inr k) = -v (Sum.inr k) := by
    intro k
    simp [saddleJ, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, apply_ite]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Function.comp_apply,
    hinl, hinr, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Under `HasFullRankEmpiricalMatrices Ahat Chat` and `0 ≤ ρ`, every complex eigenvalue `μ` of
`reducedSaddleMatrixG0` is real (`μ.im = 0`). -/
theorem reducedSaddleMatrixG0_no_nonreal_eigenvalue {d : ℕ} [NeZero d]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {μ : ℂ} {v : Fin d ⊕ Fin d → ℂ} (hv : v ≠ 0)
    (heig : (reducedSaddleMatrixG0 Ahat Chat ρ
      (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 ρ)).map
      (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    μ.im = 0 := by
  obtain ⟨_, hC⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set ι := algebraMap ℝ ℂ
  set G₀ := reducedSaddleMatrixG0 Ahat Chat ρ (dualStepRatio Ahat hC ρ)
  have hCsymm : Chat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  have hJG_herm : ((saddleJ d * G₀).map ι).IsHermitian :=
    isHermitian_map_ofReal_of_isSymm (isSymm_saddleJ_mul_reducedSaddleMatrixG0 hCsymm ρ _)
  have hJ_herm : ((saddleJ d).map ι).IsHermitian :=
    isHermitian_map_ofReal_of_isSymm (isSymm_saddleJ d)
  have hmul : (saddleJ d * G₀).map ι *ᵥ v = μ • ((saddleJ d).map ι *ᵥ v) := by
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  have hdot : star v ⬝ᵥ ((saddleJ d * G₀).map ι *ᵥ v) =
      μ * (star v ⬝ᵥ ((saddleJ d).map ι *ᵥ v)) := by
    rw [hmul, dotProduct_smul, smul_eq_mul]
  have him_lhs : (star v ⬝ᵥ ((saddleJ d * G₀).map ι *ᵥ v)).im = 0 :=
    im_star_dotProduct_mulVec_eq_zero hJG_herm v
  have him_J : (star v ⬝ᵥ ((saddleJ d).map ι *ᵥ v)).im = 0 :=
    im_star_dotProduct_mulVec_eq_zero hJ_herm v
  have him_prod : μ.im * (star v ⬝ᵥ ((saddleJ d).map ι *ᵥ v)).re = 0 := by
    have him := congrArg Complex.im hdot
    rw [him_lhs, Complex.mul_im, him_J, mul_zero, zero_add] at him
    exact him.symm
  by_contra him_ne
  have hre_J : (star v ⬝ᵥ ((saddleJ d).map ι *ᵥ v)).re = 0 :=
    (mul_eq_zero.mp him_prod).resolve_left him_ne
  rw [star_dotProduct_saddleJ_map_mulVec, Complex.sub_re] at hre_J
  have hnorm : (star (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl)).re =
      (star (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)).re := sub_eq_zero.mp hre_J
  have helim : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
    ext x; rcases x with k | k <;> rfl
  have hne : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) ≠ 0 := helim.symm ▸ hv
  have heig' : G₀.map ι *ᵥ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) =
      μ • Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    rw [helim]; exact heig
  exact reducedSaddleMatrixG0_norm_eq_contradiction hfr hρ hne heig' hnorm

/-! ### 2. Real Diagonalizability of `G₀` -/

private lemma reducedSaddleMatrixG0_map_sq_sub_eq_zero {d : ℕ} [NeZero d]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μ : ℂ) (u : Fin d ⊕ Fin d → ℂ)
    (hu : ((((reducedSaddleMatrixG0 Ahat Chat ρ
      (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 ρ)).map
      (algebraMap ℝ ℂ)).mulVecLin - μ • 1 : Module.End ℂ (Fin d ⊕ Fin d → ℂ)) ^ 2) u = 0) :
    ((((reducedSaddleMatrixG0 Ahat Chat ρ
      (dualStepRatio Ahat ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 ρ)).map
      (algebraMap ℝ ℂ)).mulVecLin - μ • 1 : Module.End ℂ (Fin d ⊕ Fin d → ℂ)) u) = 0 := by
  obtain ⟨_, hC⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set ι := algebraMap ℝ ℂ
  set G₀ := reducedSaddleMatrixG0 Ahat Chat ρ (dualStepRatio Ahat hC ρ)
  set T : Module.End ℂ (Fin d ⊕ Fin d → ℂ) := (G₀.map ι).mulVecLin
  set w : Fin d ⊕ Fin d → ℂ := (T - μ • 1) u
  have hu' : ((T - μ • (1 : Module.End ℂ (Fin d ⊕ Fin d → ℂ))) ^ 2) u = 0 := hu
  change w = 0
  by_contra hw
  have hw_ker : (T - μ • 1) w = 0 := by
    change (T - μ • 1) ((T - μ • 1) u) = 0
    rw [← mul_apply_eq_comp, ← sq]
    exact hu'
  have heig_w : G₀.map ι *ᵥ w = μ • w := by
    change T w = μ • w
    exact sub_eq_zero.mp hw_ker
  have him : μ.im = 0 := reducedSaddleMatrixG0_no_nonreal_eigenvalue hfr hρ hw heig_w
  set σ : ℝ := μ.re
  have hμ : μ = (σ : ℂ) := Complex.ext rfl (by simp [him])
  have hCsymm : Chat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  set B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := saddleJ d * (G₀ - σ • 1)
  have hB_symm : B.IsSymm := by
    have hJG := isSymm_saddleJ_mul_reducedSaddleMatrixG0 (Ahat := Ahat) hCsymm ρ
      (dualStepRatio Ahat hC ρ)
    have hJ := isSymm_saddleJ d
    have hB_eq : B = saddleJ d * G₀ - σ • saddleJ d := by
      simp [B, Matrix.mul_sub]
    rw [hB_eq, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hJG.eq, hJ.eq]
  have hB_herm : (B.map ι).IsHermitian := isHermitian_map_ofReal_of_isSymm hB_symm
  have hB_map : B.map ι = (saddleJ d).map ι * (G₀.map ι - μ • 1) := by
    have hsub : (G₀ - σ • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).map ι =
        G₀.map ι - μ • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [ι, hμ, hij]
    rw [show B = saddleJ d * (G₀ - σ • 1) from rfl, Matrix.map_mul, hsub]
  have hBu : B.map ι *ᵥ u = (saddleJ d).map ι *ᵥ w := by
    rw [hB_map, ← Matrix.mulVec_mulVec]
    have hGu : (G₀.map ι - μ • 1) *ᵥ u = w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hGu]
  have hBw : B.map ι *ᵥ w = 0 := by
    rw [hB_map, ← Matrix.mulVec_mulVec]
    have hGw : (G₀.map ι - μ • 1) *ᵥ w = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig_w, sub_self]
    rw [hGw, Matrix.mulVec_zero]
  have hJww : star w ⬝ᵥ ((saddleJ d).map ι *ᵥ w) = 0 := by
    calc
      star w ⬝ᵥ ((saddleJ d).map ι *ᵥ w) = star w ⬝ᵥ (B.map ι *ᵥ u) := by rw [hBu]
      _ = (star w ᵥ* B.map ι) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
      _ = (star w ᵥ* (B.map ι)ᴴ) ⬝ᵥ u := by rw [hB_herm.eq]
      _ = star (B.map ι *ᵥ w) ⬝ᵥ u := by rw [← Matrix.star_mulVec]
      _ = 0 := by rw [hBw, star_zero, zero_dotProduct]
  have hre_J : (star w ⬝ᵥ ((saddleJ d).map ι *ᵥ w)).re = 0 := by rw [hJww, Complex.zero_re]
  rw [star_dotProduct_saddleJ_map_mulVec, Complex.sub_re] at hre_J
  have hnorm : (star (w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl)).re =
      (star (w ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inr)).re := sub_eq_zero.mp hre_J
  have helim : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
    ext x; rcases x with k | k <;> rfl
  have hne : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ≠ 0 := helim.symm ▸ hw
  have heig' : G₀.map ι *ᵥ Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) =
      μ • Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    rw [helim]; exact heig_w
  exact reducedSaddleMatrixG0_norm_eq_contradiction hfr hρ hne heig' hnorm

/-- Under `HasFullRankEmpiricalMatrices Ahat Chat` and `0 ≤ ρ`, the reduced `2d × 2d` saddle
matrix `reducedSaddleMatrixG0` is diagonalizable over `ℝ`. -/
theorem reducedSaddleMatrixG0_isDiagonalizable {d : ℕ} [NeZero d]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    PaperLib.Matrix.IsDiagonalizable (reducedSaddleMatrixG0 Ahat Chat ρ
      (dualStepRatio Ahat
        ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2 ρ)) := by
  set ι := algebraMap ℝ ℂ
  set hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
  set G₀ := reducedSaddleMatrixG0 Ahat Chat ρ (dualStepRatio Ahat hC ρ)
  set T : Module.End ℂ (Fin d ⊕ Fin d → ℂ) := (G₀.map ι).mulVecLin
  have hpow : ∀ (μ : ℂ) (k : ℕ) (u : Fin d ⊕ Fin d → ℂ),
      ((T - μ • 1) ^ k) u = 0 → (T - μ • 1) u = 0 := by
    intro μ k
    induction k with
    | zero =>
      intro u hu
      have hu0 : u = 0 := by simpa using hu
      rw [hu0, map_zero]
    | succ k ih =>
      intro u hu
      rw [pow_succ, mul_apply_eq_comp] at hu
      have h1 := ih ((T - μ • 1) u) hu
      rw [← mul_apply_eq_comp, ← sq] at h1
      exact reducedSaddleMatrixG0_map_sq_sub_eq_zero hfr hρ μ u h1
  have hgen : ∀ μ : ℂ, T.maxGenEigenspace μ ≤ T.eigenspace μ := by
    intro μ u hu
    rw [Module.End.mem_maxGenEigenspace] at hu
    obtain ⟨k, hk⟩ := hu
    rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
    exact hpow μ k u hk
  have hsupC : (⨆ μ : ℂ, T.eigenspace μ) = ⊤ :=
    top_le_iff.mp ((Module.End.iSup_maxGenEigenspace_eq_top T).symm.le.trans (iSup_mono hgen))
  have hsupR_C : (⨆ σ : ℝ, T.eigenspace (σ : ℂ)) = ⊤ := by
    refine top_le_iff.mp (hsupC.symm.le.trans (iSup_le fun μ ↦ ?_))
    by_cases hbot : T.eigenspace μ = ⊥
    · rw [hbot]; exact bot_le
    · have hex : ∃ v ∈ T.eigenspace μ, v ≠ 0 := by
        by_contra h
        push Not at h
        exact hbot ((Submodule.eq_bot_iff _).mpr h)
      obtain ⟨v, hv_mem, hv_ne⟩ := hex
      have heig_v : G₀.map ι *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
      have him : μ.im = 0 := reducedSaddleMatrixG0_no_nonreal_eigenvalue hfr hρ hv_ne heig_v
      have hμ : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hμ]
      exact le_iSup (fun σ : ℝ ↦ T.eigenspace (σ : ℂ)) μ.re
  have hsupR : (⨆ σ : ℝ, Module.End.eigenspace G₀.mulVecLin σ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let z : Fin d ⊕ Fin d → ℂ := fun i ↦ (x i : ℂ)
    have hz : z ∈ ⨆ σ : ℝ, T.eigenspace (σ : ℂ) := by
      rw [hsupR_C]; exact Submodule.mem_top
    have hre : (fun i ↦ (z i).re) ∈ ⨆ σ : ℝ, Module.End.eigenspace G₀.mulVecLin σ := by
      refine Submodule.iSup_induction (R := ℂ) (p := fun σ : ℝ ↦ T.eigenspace (σ : ℂ))
        (motive := fun w ↦ (fun i ↦ (w i).re) ∈
          ⨆ σ : ℝ, Module.End.eigenspace G₀.mulVecLin σ)
        hz ?_ ?_ ?_
      · intro σ w hw
        rw [Module.End.mem_eigenspace_iff] at hw
        refine Submodule.mem_iSup_of_mem σ (Module.End.mem_eigenspace_iff.mpr ?_)
        ext i
        have hi := congrArg Complex.re (congrFun hw i)
        simpa [T, ι, mulVec, dotProduct, Complex.coe_algebraMap] using hi
      · exact Submodule.zero_mem (⨆ σ : ℝ, Module.End.eigenspace G₀.mulVecLin σ)
      · intro w₁ w₂ hw₁ hw₂
        exact Submodule.add_mem _ hw₁ hw₂
    simpa [z] using hre
  exact (PaperLib.Matrix.isDiagonalizable_iff_iSup_eigenspace_eq_top G₀).mpr hsupR

/-! ### 3. Uniform Eigen-Decomposition & Spectral Contraction of `G` -/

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

private lemma l2_opNorm_submatrix_id_equiv {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (M : Matrix α β ℝ) (e : γ ≃ β) :
    ‖M.submatrix id e‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let y : EuclideanSpace ℝ β := WithLp.toLp 2 (fun b ↦ x.ofLp (e.symm b))
  have hny : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change (∑ b : β, ‖x.ofLp (e.symm b)‖ ^ 2) = ∑ c : γ, ‖x.ofLp c‖ ^ 2
    exact e.symm.sum_comp (fun c ↦ ‖x.ofLp c‖ ^ 2)
  have hMy : (M.submatrix id e).toEuclideanLin x = M.toEuclideanLin y := by
    ext i
    simp only [toLpLin_apply, mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    change (∑ c : γ, M i (e c) * x.ofLp c) = ∑ b : β, M i b * x.ofLp (e.symm b)
    rw [← e.sum_comp (fun b ↦ M i b * x.ofLp (e.symm b))]
    simp
  rw [← hny]
  change ‖(M.submatrix id e).toEuclideanLin x‖ ≤ ‖M‖ * ‖y‖
  rw [hMy]
  have h := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm y
  rwa [← Matrix.l2_opNorm_def] at h

private lemma l2_opNorm_submatrix_equiv_id {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (M : Matrix α β ℝ) (e : γ ≃ α) :
    ‖M.submatrix e id‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  have hMx : ‖(M.submatrix e id).toEuclideanLin x‖ = ‖M.toEuclideanLin x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change (∑ c : γ, ‖((M.submatrix e id) *ᵥ x.ofLp) c‖ ^ 2) =
      ∑ a : α, ‖(M *ᵥ x.ofLp) a‖ ^ 2
    have hcoord : ∀ c : γ, ((M.submatrix e id) *ᵥ x.ofLp) c = (M *ᵥ x.ofLp) (e c) := by
      intro c; rfl
    simp_rw [hcoord]
    exact e.sum_comp (fun a ↦ ‖(M *ᵥ x.ofLp) a‖ ^ 2)
  change ‖(M.submatrix e id).toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖
  rw [hMx]
  have h := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm x
  rwa [← Matrix.l2_opNorm_def] at h

/-- Uniform real diagonalizability and `N`-independent eigenvector conditioning for the full
`(d + Nd) × (d + Nd)` saddle matrix `saddleMatrixG`: there exist positive bounds `Unorm, UinvNorm`
independent of `N` such that for every `N ≥ 1`, `G` is diagonalized by `U, Uinv` with
`‖U‖ ≤ Unorm`, `‖Uinv‖ ≤ UinvNorm`, and all eigenvalues in `[α, σmax]`. -/
theorem saddleMatrixG_isDiagonalizable_uniform {d : ℕ} [NeZero d]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
    let β := dualStepRatio Ahat hC ρ
    let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
    let α := (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue
    let σmax := 8 * (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
      (ρ + hM.isHermitian.maxEigenvalue)
    0 < α ∧ α ≤ σmax ∧ ∃ Unorm UinvNorm : ℝ, 0 < Unorm ∧ 0 < UinvNorm ∧
      ∀ (N : ℕ) [NeZero N],
        ∃ (U Uinv : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ)
          (eig : Fin d ⊕ (Fin N × Fin d) → ℝ),
          U * Uinv = 1 ∧ Uinv * U = 1 ∧
          Uinv * saddleMatrixG Ahat Chat ρ β * U = Matrix.diagonal eig ∧
          ‖U‖ ≤ Unorm ∧ ‖Uinv‖ ≤ UinvNorm ∧
          ∀ idx, α ≤ eig idx ∧ eig idx ≤ σmax := by
  obtain ⟨hA, hC⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set β := dualStepRatio Ahat hC ρ
  set hM_psd := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
  set α : ℝ := (8 / 9 : ℝ) * hM_psd.isHermitian.minEigenvalue
  set σmax : ℝ := 8 * (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
    (ρ + hM_psd.isHermitian.maxEigenvalue)
  have hM_pd : (Matrix.quadOverLin Ahat Chat).PosDef := posDef_quadOverLin_of_isUnit hA hC
  have hα_pos : 0 < α := by
    have hmin : 0 < hM_psd.isHermitian.minEigenvalue := hM_pd.minEigenvalue_pos
    dsimp only [α]; positivity
  have hβ_pos : 0 < β := dualStepRatio_pos hA hC hρ
  set G₀ := reducedSaddleMatrixG0 Ahat Chat ρ β
  obtain ⟨U₀, eig₀, hdiag₀⟩ :=
    (PaperLib.Matrix.isDiagonalizable_iff G₀).mp (reducedSaddleMatrixG0_isDiagonalizable hfr hρ)
  have heig₀_bd : ∀ j : Fin d ⊕ Fin d, α ≤ eig₀ j ∧ eig₀ j ≤ σmax := by
    intro j
    let v : Fin d ⊕ Fin d → ℝ := (U₀ : Matrix _ _ ℝ) *ᵥ Pi.single j 1
    have hv : v ≠ 0 := by
      intro hv0
      have h1 : (Pi.single j (1 : ℝ) : Fin d ⊕ Fin d → ℝ) = 0 := by
        calc
          Pi.single j (1 : ℝ) = ((↑U₀⁻¹ : Matrix _ _ ℝ) * (U₀ : Matrix _ _ ℝ)) *ᵥ
              Pi.single j 1 := by rw [Units.inv_mul, Matrix.one_mulVec]
          _ = (↑U₀⁻¹ : Matrix _ _ ℝ) *ᵥ v := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      have h0 := congrFun h1 j
      simp at h0
    have heig_v : G₀ *ᵥ v = eig₀ j • v := by
      have hGU₀ : G₀ * (U₀ : Matrix _ _ ℝ) = (U₀ : Matrix _ _ ℝ) * Matrix.diagonal eig₀ := by
        calc
          G₀ * (U₀ : Matrix _ _ ℝ) = (U₀ : Matrix _ _ ℝ) *
              ((↑U₀⁻¹ : Matrix _ _ ℝ) * G₀ * (U₀ : Matrix _ _ ℝ)) := by
            simp [Matrix.mul_assoc]
          _ = (U₀ : Matrix _ _ ℝ) * Matrix.diagonal eig₀ := by rw [hdiag₀]
      have hdiag_single : Matrix.diagonal eig₀ *ᵥ (Pi.single j (1 : ℝ)) =
          eig₀ j • Pi.single j 1 := by
        ext i; by_cases hi : i = j <;> simp [Matrix.mulVec_diagonal, hi]
      calc
        G₀ *ᵥ v = G₀ *ᵥ ((U₀ : Matrix _ _ ℝ) *ᵥ Pi.single j 1) := rfl
        _ = (G₀ * (U₀ : Matrix _ _ ℝ)) *ᵥ Pi.single j 1 := by rw [Matrix.mulVec_mulVec]
        _ = ((U₀ : Matrix _ _ ℝ) * Matrix.diagonal eig₀) *ᵥ Pi.single j 1 := by rw [hGU₀]
        _ = (U₀ : Matrix _ _ ℝ) *ᵥ (Matrix.diagonal eig₀ *ᵥ Pi.single j 1) := by
            rw [Matrix.mulVec_mulVec]
        _ = (U₀ : Matrix _ _ ℝ) *ᵥ (eig₀ j • Pi.single j 1) := by rw [hdiag_single]
        _ = eig₀ j • v := Matrix.mulVec_smul _ _ _
    have hbd := reducedSaddleMatrixG0_eigenvalue_bounds hfr hρ hv heig_v
    exact ⟨hbd.2.1, hbd.2.2.2⟩
  have hα_le_σmax : α ≤ σmax :=
    let j₀ : Fin d ⊕ Fin d := Sum.inl ⟨0, NeZero.pos d⟩
    (heig₀_bd j₀).1.trans (heig₀_bd j₀).2
  set V : Matrix (Fin d) (Fin d) ℝ :=
    (hC.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hVVt : V * Vᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff.mp hC.isHermitian.eigenvectorUnitary.2)
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hVtV : Vᵀ * V = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hC.isHermitian.eigenvectorUnitary.2)
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hChat_spec : Vᵀ * Chat * V = Matrix.diagonal hC.isHermitian.eigenvalues := by
    have hspec := hC.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hspec' : Chat = V * Matrix.diagonal hC.isHermitian.eigenvalues * Vᵀ := by
      simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hspec
    calc
      Vᵀ * Chat * V = Vᵀ * (V * Matrix.diagonal hC.isHermitian.eigenvalues * Vᵀ) * V := by
        conv_lhs => rw [hspec']
      _ = (Vᵀ * V) * Matrix.diagonal hC.isHermitian.eigenvalues * (Vᵀ * V) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hC.isHermitian.eigenvalues := by
        rw [hVtV, Matrix.one_mul, Matrix.mul_one]
  have hβChat_spec : Vᵀ * (β • Chat) * V =
      Matrix.diagonal (fun k ↦ β * hC.isHermitian.eigenvalues k) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hChat_spec, ← Matrix.diagonal_smul]
    rfl
  have hV_norm : ‖V‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self hVtV
  have hVt_norm : ‖Vᵀ‖ ≤ 1 := by
    refine l2_opNorm_le_one_of_transpose_mul_self ?_
    rw [Matrix.transpose_transpose, hVVt]
  have heigC_bd : ∀ k : Fin d, α ≤ β * hC.isHermitian.eigenvalues k ∧
      β * hC.isHermitian.eigenvalues k ≤ σmax := by
    intro k
    have hk_lo := hC.isHermitian.minEigenvalue_le_eigenvalues k
    have hk_hi := hC.isHermitian.eigenvalues_le_maxEigenvalue k
    have hβ_eq : β = 8 * (ρ + hM_psd.isHermitian.maxEigenvalue) / hC.isHermitian.minEigenvalue :=
      dualStepRatio_def Ahat hC ρ
    have hC_min_ne : hC.isHermitian.minEigenvalue ≠ 0 := hC.minEigenvalue_pos.ne'
    have hM_min_pos : 0 < hM_psd.isHermitian.minEigenvalue := hM_pd.minEigenvalue_pos
    have hM_min_le_max : hM_psd.isHermitian.minEigenvalue ≤ hM_psd.isHermitian.maxEigenvalue :=
      hM_psd.isHermitian.minEigenvalue_le_maxEigenvalue
    constructor
    · have h1 : β * hC.isHermitian.minEigenvalue ≤ β * hC.isHermitian.eigenvalues k :=
        mul_le_mul_of_nonneg_left hk_lo hβ_pos.le
      have h2 : β * hC.isHermitian.minEigenvalue = 8 * (ρ + hM_psd.isHermitian.maxEigenvalue) := by
        rw [hβ_eq, div_mul_cancel₀ _ hC_min_ne]
      calc
        α = (8 / 9 : ℝ) * hM_psd.isHermitian.minEigenvalue := rfl
        _ ≤ 8 * (ρ + hM_psd.isHermitian.maxEigenvalue) := by
          linarith [hρ, hM_min_le_max, hM_min_pos]
        _ = β * hC.isHermitian.minEigenvalue := h2.symm
        _ ≤ β * hC.isHermitian.eigenvalues k := h1
    · have h1 : β * hC.isHermitian.eigenvalues k ≤ β * hC.isHermitian.maxEigenvalue :=
        mul_le_mul_of_nonneg_left hk_hi hβ_pos.le
      have h2 : β * hC.isHermitian.maxEigenvalue = σmax := by
        rw [hβ_eq]; dsimp only [σmax]; ring
      linarith
  let Unorm : ℝ := max ‖(U₀ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)‖ 1
  let UinvNorm : ℝ := max ‖(↑U₀⁻¹ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)‖ 1
  have hUnorm_pos : 0 < Unorm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hUinvNorm_pos : 0 < UinvNorm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨hα_pos, hα_le_σmax, Unorm, UinvNorm, hUnorm_pos, hUinvNorm_pos, fun N _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin N
  obtain ⟨hQtQ, hQQt⟩ := saddleOrth_orth (d := d) hR
  let Q := saddleOrth (d := d) R
  let B := Matrix.fromBlocks (U₀ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    0 0 (blockDiagProd (N - 1) V)
  let Binv := Matrix.fromBlocks (↑U₀⁻¹ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    0 0 (blockDiagProd (N - 1) Vᵀ)
  let U_raw := Q * B
  let Uinv_raw := Binv * Qᵀ
  let eig_raw : (Fin d ⊕ Fin d) ⊕ (Fin (N - 1) × Fin d) → ℝ :=
    Sum.elim eig₀ (fun ik : Fin (N - 1) × Fin d ↦ β * hC.isHermitian.eigenvalues ik.2)
  have hBBinv : B * Binv = 1 := by
    simp only [B, Binv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Units.mul_inv, blockDiagProd_mul, hVVt, blockDiagProd_one,
      Matrix.fromBlocks_one]
  have hBinvB : Binv * B = 1 := by
    simp only [B, Binv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Units.inv_mul, blockDiagProd_mul, hVtV, blockDiagProd_one,
      Matrix.fromBlocks_one]
  have hU_raw_inv : U_raw * Uinv_raw = 1 := by
    calc
      (Q * B) * (Binv * Qᵀ) = Q * (B * Binv) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [hBBinv, Matrix.mul_one]
      _ = 1 := hQQt
  have hUinv_raw_U : Uinv_raw * U_raw = 1 := by
    calc
      (Binv * Qᵀ) * (Q * B) = Binv * (Qᵀ * Q) * B := by simp only [Matrix.mul_assoc]
      _ = Binv * B := by rw [hQtQ, Matrix.mul_one]
      _ = 1 := hBinvB
  have hU_raw_diag : Uinv_raw * saddleMatrixG Ahat Chat ρ β * U_raw =
      Matrix.diagonal eig_raw := by
    have hQGQ : Qᵀ * saddleMatrixG Ahat Chat ρ β * Q =
        Matrix.fromBlocks G₀ 0 0 (blockDiagProd (N - 1) (β • Chat)) :=
      saddleOrth_transpose_mul_saddleMatrixG_mul_saddleOrth Ahat Chat ρ β hR
    calc
      (Binv * Qᵀ) * saddleMatrixG Ahat Chat ρ β * (Q * B)
          = Binv * (Qᵀ * saddleMatrixG Ahat Chat ρ β * Q) * B := by
        simp only [Matrix.mul_assoc]
      _ = Binv * Matrix.fromBlocks G₀ 0 0 (blockDiagProd (N - 1) (β • Chat)) * B := by
        rw [hQGQ]
      _ = Matrix.fromBlocks ((↑U₀⁻¹ : Matrix _ _ ℝ) * G₀ * (U₀ : Matrix _ _ ℝ)) 0 0
            (blockDiagProd (N - 1) Vᵀ * blockDiagProd (N - 1) (β • Chat) *
              blockDiagProd (N - 1) V) := by
        simp only [B, Binv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, zero_add]
      _ = Matrix.fromBlocks (Matrix.diagonal eig₀) 0 0
            (Matrix.diagonal (fun ik : Fin (N - 1) × Fin d ↦
              β * hC.isHermitian.eigenvalues ik.2)) := by
        rw [hdiag₀, blockDiagProd_mul, blockDiagProd_mul, hβChat_spec, blockDiagProd_diagonal]
      _ = Matrix.diagonal eig_raw := Matrix.fromBlocks_diagonal _ _
  have hU_raw_norm : ‖U_raw‖ ≤ Unorm := by
    dsimp only [U_raw, Q, B, Unorm]
    have h1 := saddleOrth_mul_fromBlocks_opNorm_le hR
      (U₀ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) V
    exact h1.trans (max_le_max_left _ hV_norm)
  have hUinv_raw_norm : ‖Uinv_raw‖ ≤ UinvNorm := by
    dsimp only [Uinv_raw, Q, Binv, UinvNorm]
    have h1 := fromBlocks_mul_saddleOrth_transpose_opNorm_le hR
      (↑U₀⁻¹ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) Vᵀ
    exact h1.trans (max_le_max_left _ hVt_norm)
  have hcard : Fintype.card ((Fin d ⊕ Fin d) ⊕ (Fin (N - 1) × Fin d)) =
      Fintype.card (Fin d ⊕ (Fin N × Fin d)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hN : 1 ≤ N := NeZero.pos N
    calc
      d + d + (N - 1) * d = d + (1 + (N - 1)) * d := by ring
      _ = d + N * d := by rw [show 1 + (N - 1) = N by omega]
  let e : ((Fin d ⊕ Fin d) ⊕ (Fin (N - 1) × Fin d)) ≃ (Fin d ⊕ (Fin N × Fin d)) :=
    Fintype.equivOfCardEq hcard
  let U := U_raw.submatrix id e.symm
  let Uinv := Uinv_raw.submatrix e.symm id
  let eig := eig_raw ∘ e.symm
  refine ⟨U, Uinv, eig, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change U_raw.submatrix id e.symm * Uinv_raw.submatrix e.symm id = 1
    rw [← Matrix.submatrix_mul U_raw Uinv_raw id e.symm id e.symm.bijective, hU_raw_inv]
    rfl
  · change Uinv_raw.submatrix e.symm id * U_raw.submatrix id e.symm = 1
    rw [← Matrix.submatrix_mul Uinv_raw U_raw e.symm id e.symm Function.bijective_id, hUinv_raw_U]
    ext a b
    simp [Matrix.submatrix_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]
  · change Uinv_raw.submatrix e.symm id * saddleMatrixG Ahat Chat ρ β *
        U_raw.submatrix id e.symm = Matrix.diagonal eig
    have hleft : Uinv_raw.submatrix e.symm id * saddleMatrixG Ahat Chat ρ β =
        (Uinv_raw * saddleMatrixG Ahat Chat ρ β).submatrix e.symm id := by
      have hG : saddleMatrixG (N := N) Ahat Chat ρ β =
          (saddleMatrixG (N := N) Ahat Chat ρ β).submatrix id id := rfl
      conv_lhs => rhs; rw [hG]
      rw [← Matrix.submatrix_mul Uinv_raw (saddleMatrixG (N := N) Ahat Chat ρ β)
        e.symm id id Function.bijective_id]
    rw [hleft, ← Matrix.submatrix_mul (Uinv_raw * saddleMatrixG (N := N) Ahat Chat ρ β) U_raw
      e.symm id e.symm Function.bijective_id, hU_raw_diag]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [eig]
    · simp [hab, e.symm.apply_eq_iff_eq]
  · exact (l2_opNorm_submatrix_id_equiv U_raw e.symm).trans hU_raw_norm
  · exact (l2_opNorm_submatrix_equiv_id Uinv_raw e.symm).trans hUinv_raw_norm
  · intro idx
    change α ≤ eig idx ∧ eig idx ≤ σmax
    dsimp only [eig]
    rcases hidx : e.symm idx with j | k
    · simp only [Function.comp_apply, hidx, eig_raw, Sum.elim_inl]
      exact heig₀_bd j
    · simp only [Function.comp_apply, hidx, eig_raw, Sum.elim_inr]
      exact heigC_bd k.2

/-- Spectral operator norm contraction for a diagonal step `I - γ diag(eig)` when
`eig i ∈ [α, σmax]`, `0 ≤ α`, `0 ≤ γ`, and `γ * σmax ≤ 1`. -/
theorem norm_one_sub_smul_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {eig : ι → ℝ} {α σmax γ : ℝ} (hbd : ∀ i, α ≤ eig i ∧ eig i ≤ σmax)
    (_hα : 0 ≤ α) (hγ : 0 ≤ γ) (hγσ : γ * σmax ≤ 1) :
    ‖(1 : Matrix ι ι ℝ) - γ • Matrix.diagonal eig‖ ≤ 1 - γ * α := by
  have hi₀ : α ≤ σmax :=
    let i₀ := Classical.arbitrary ι
    (hbd i₀).1.trans (hbd i₀).2
  have hnonneg : 0 ≤ 1 - γ * α := by
    have hle : γ * α ≤ γ * σmax := mul_le_mul_of_nonneg_left hi₀ hγ
    linarith
  have hdiag : (1 : Matrix ι ι ℝ) - γ • Matrix.diagonal eig =
      Matrix.diagonal (fun i ↦ 1 - γ * eig i) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_sub]
    rfl
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
  have hlo : γ * α ≤ γ * eig i := mul_le_mul_of_nonneg_left (hbd i).1 hγ
  have hhi : γ * eig i ≤ γ * σmax := mul_le_mul_of_nonneg_left (hbd i).2 hγ
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-! ### 4. Counterexample to Eq. (A.7) Without Factor of `8` -/

/-- Concrete `d = 1`, `N = 1` counterexample (`Ahat = 1`, `Chat = 1`, `ρ = 0`, `β = 8`) exhibiting
the real eigenvalue `σ = 4 + 2 √2 > 1` of `saddleMatrixG`, refuting the upper bound without the
factor of `8` in Eq. (A.7). -/
theorem eigen_G_factor_eight_counterexample :
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Chat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hC : Chat.PosDef := Matrix.PosDef.one
    let β := dualStepRatio Ahat hC 0
    let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
    let σ : ℝ := 4 + 2 * Real.sqrt 2
    HasFullRankEmpiricalMatrices Ahat Chat ∧
    β = 8 ∧
    ∃ v : Fin 1 ⊕ (Fin 1 × Fin 1) → ℝ, v ≠ 0 ∧
      saddleMatrixG (N := 1) Ahat Chat 0 β *ᵥ v = σ • v ∧
      (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
        (0 + hM.isHermitian.maxEigenvalue) < σ ∧
      |hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue| *
        (0 + hM.isHermitian.maxEigenvalue) < σ := by
  intro Ahat Chat hC β hM σ
  have hfr : HasFullRankEmpiricalMatrices Ahat Chat :=
    (hasFullRankEmpiricalMatrices_iff Ahat Chat).mpr ⟨isUnit_one, hC⟩
  have hC_min : hC.isHermitian.minEigenvalue = 1 := Matrix.IsHermitian.minEigenvalue_one
  have hC_max : hC.isHermitian.maxEigenvalue = 1 := Matrix.IsHermitian.maxEigenvalue_one
  have hM_max : hM.isHermitian.maxEigenvalue = 1 := by
    have hq1 : Matrix.quadOverLin Ahat Chat = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [Ahat, Chat]
    calc
      hM.isHermitian.maxEigenvalue = ‖Matrix.quadOverLin Ahat Chat‖ :=
        hM.l2_opNorm_eq_maxEigenvalue.symm
      _ = ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by rw [hq1]
      _ = (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).posSemidef.isHermitian.maxEigenvalue :=
        Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue
      _ = 1 := Matrix.IsHermitian.maxEigenvalue_one
  have hβ : β = 8 := by
    dsimp only [β]
    rw [dualStepRatio_def, hM_max, hC_min]
    norm_num
  let v : Fin 1 ⊕ (Fin 1 × Fin 1) → ℝ := fun x ↦ match x with
    | Sum.inl _ => 2 * Real.sqrt 2
    | Sum.inr _ => 4 + 2 * Real.sqrt 2
  have hv : v ≠ 0 := by
    intro h0
    have hinl := congrFun h0 (Sum.inl 0)
    have hpos : 0 < 2 * Real.sqrt 2 := by positivity
    simp only [v, Pi.zero_apply] at hinl
    linarith
  have hsqrt8 : Real.sqrt (8 / (1 : ℕ)) = 2 * Real.sqrt 2 := by
    rw [Nat.cast_one, div_one, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_entry : ∀ a b : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) a b = 1 := fun a b ↦ by
    simp [Matrix.one_apply, Subsingleton.elim a b]
  have heig : saddleMatrixG (N := 1) Ahat Chat 0 β *ᵥ v = σ • v := by
    ext x
    rcases x with k | ⟨i, k⟩
    · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        saddleMatrixG_inl_inl, saddleMatrixG_inl_inr, hβ, hsqrt8, Ahat, h1_entry,
        zero_mul, zero_add, Pi.smul_apply, smul_eq_mul, v, σ]
      ring
    · have hi : i = 0 := Subsingleton.elim i 0
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        saddleMatrixG_inr_inl, saddleMatrixG_inr_inr, hβ, hsqrt8, Ahat, Chat, h1_entry,
        hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, v, σ]
      calc
        -(2 * Real.sqrt 2) * 1 * (2 * Real.sqrt 2) + 8 * 1 * (4 + 2 * Real.sqrt 2)
            = 32 - 4 * Real.sqrt 2 ^ 2 + 16 * Real.sqrt 2 := by ring
        _ = 16 + 16 * Real.sqrt 2 + 4 * Real.sqrt 2 ^ 2 := by rw [hsq2]; ring
        _ = (4 + 2 * Real.sqrt 2) * (4 + 2 * Real.sqrt 2) := by ring
  have hlt : 1 < σ := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    dsimp only [σ]
    linarith
  refine ⟨hfr, hβ, v, hv, heig, ?_, ?_⟩
  · simpa [hC_min, hC_max, hM_max] using hlt
  · simpa [hC_min, hC_max, hM_max] using hlt

/-! ### 5. Centralized Batch Primal-Dual Linear Convergence (Eq. (11)) -/

/-- Coupled centralized batch primal-dual gradient descent/ascent recursion (Eq. (11)):
`(θ^{t+1}, w^{t+1}) = (θ^t - γ ∇_θ J(θ^t, w^t), (w_i^t + (β γ) h_{w_i}(θ^t, w_i^t))_i)`. -/
noncomputable def centralizedPrimalDualIter {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))
  | 0 => (θInit, wInit)
  | t + 1 =>
    let prev := centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit t
    (prev.1 - γ • centralPrimalGrad Ahat ρ prev.1 prev.2,
      fun i ↦ prev.2 i + (β * γ) • centralDualGrad Ahat Chat (bhat i) prev.1 (prev.2 i))

theorem centralizedPrimalDualIter_def {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) :
    centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit = fun t ↦
      Nat.rec (θInit, wInit)
        (fun _ prev ↦ (prev.1 - γ • centralPrimalGrad Ahat ρ prev.1 prev.2,
          fun i ↦ prev.2 i + (β * γ) • centralDualGrad Ahat Chat (bhat i) prev.1 (prev.2 i)))
        t := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [centralizedPrimalDualIter, ih]

@[simp, grind =]
theorem centralizedPrimalDualIter_zero {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) :
    centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit 0 = (θInit, wInit) := by rfl

@[simp, grind =]
theorem centralizedPrimalDualIter_succ {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit (t + 1) =
      let prev := centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit t
      (prev.1 - γ • centralPrimalGrad Ahat ρ prev.1 prev.2,
        fun i ↦ prev.2 i + (β * γ) • centralDualGrad Ahat Chat (bhat i) prev.1 (prev.2 i)) := by
  rfl

/-- Primal trajectory `θ^t` of the centralized batch primal-dual gradient method (Eq. (11)).
-/
noncomputable def centralizedPrimalIter {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit t).1

/-- Dual trajectory `w^t` of the centralized batch primal-dual gradient method (Eq. (11)).
-/
noncomputable def centralizedDualIter {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  (centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit t).2

theorem centralizedPrimalIter_def {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) :
    centralizedPrimalIter Ahat Chat bhat ρ γ β θInit wInit = fun t ↦
      (centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit t).1 := by
  rfl

@[simp, grind =]
theorem centralizedPrimalIter_zero {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) :
    centralizedPrimalIter Ahat Chat bhat ρ γ β θInit wInit 0 = θInit := by rfl

@[simp, grind =]
theorem centralizedPrimalIter_succ {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    centralizedPrimalIter Ahat Chat bhat ρ γ β θInit wInit (t + 1) =
      centralizedPrimalIter Ahat Chat bhat ρ γ β θInit wInit t -
        γ • centralPrimalGrad Ahat ρ
          (centralizedPrimalIter Ahat Chat bhat ρ γ β θInit wInit t)
          (centralizedDualIter Ahat Chat bhat ρ γ β θInit wInit t) := by
  rfl

theorem centralizedDualIter_def {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) :
    centralizedDualIter Ahat Chat bhat ρ γ β θInit wInit = fun t ↦
      (centralizedPrimalDualIter Ahat Chat bhat ρ γ β θInit wInit t).2 := by
  rfl

@[simp, grind =]
theorem centralizedDualIter_zero {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) :
    centralizedDualIter Ahat Chat bhat ρ γ β θInit wInit 0 = wInit := by rfl

@[simp, grind =]
theorem centralizedDualIter_succ {N d : ℕ}
    (Ahat Chat : Matrix (Fin d) (Fin d) ℝ) (bhat : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ γ β : ℝ) (θInit : EuclideanSpace ℝ (Fin d))
    (wInit : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin N) :
    centralizedDualIter Ahat Chat bhat ρ γ β θInit wInit (t + 1) i =
      centralizedDualIter Ahat Chat bhat ρ γ β θInit wInit t i +
        (β * γ) • centralDualGrad Ahat Chat (bhat i)
          (centralizedPrimalIter Ahat Chat bhat ρ γ β θInit wInit t)
          (centralizedDualIter Ahat Chat bhat ρ γ β θInit wInit t i) := by
  rfl

/-- Under `HasFullRankEmpiricalMatrices Ahat Chat`, `0 ≤ ρ`, `0 < γ`, and `γ * σmax ≤ 1`, the
centralized batch contraction factor satisfies `0 ≤ 1 - γ * α < 1`. -/
theorem centralized_batch_contraction_rate {d : ℕ} [NeZero d]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ_pos : 0 < γ)
    (hγ_le :
      let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
      let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
      let σmax := 8 * (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
        (ρ + hM.isHermitian.maxEigenvalue)
      γ * σmax ≤ 1) :
    let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
    let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
    let α := (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue
    0 ≤ 1 - γ * α ∧ 1 - γ * α < 1 := by
  obtain ⟨hα_pos, hα_le, _⟩ := saddleMatrixG_isDiagonalizable_uniform hfr hρ
  have hle : γ * ((8 / 9 : ℝ) * (Matrix.posSemidef_quadOverLin Ahat
      ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2.posSemidef).isHermitian.minEigenvalue)
      ≤ 1 :=
    (mul_le_mul_of_nonneg_left hα_le hγ_pos.le).trans hγ_le
  exact ⟨by linarith, by nlinarith⟩

/-- Linear convergence of the centralized batch primal-dual gradient method (Eq. (11)):
under `HasFullRankEmpiricalMatrices Ahat Chat`, `0 ≤ ρ`, `0 < γ`, `γ * σmax ≤ 1`, and a
saddle point `(θstar, wstar)`, the squared weighted primal-dual distance decays geometrically as
`‖θ^t - θstar‖^2 + (β N)⁻¹ ∑ i, ‖w_i^t - w_i⋆‖^2 ≤ C * (1 - γ α)^{2t}`. -/
theorem centralized_batch_linear_convergence {N d : ℕ} [NeZero d] [NeZero N]
    {Ahat Chat : Matrix (Fin d) (Fin d) ℝ} (hfr : HasFullRankEmpiricalMatrices Ahat Chat)
    (bhat : Fin N → EuclideanSpace ℝ (Fin d)) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ_pos : 0 < γ)
    (hγ_le :
      let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
      let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
      let σmax := 8 * (hC.isHermitian.maxEigenvalue / hC.isHermitian.minEigenvalue) *
        (ρ + hM.isHermitian.maxEigenvalue)
      γ * σmax ≤ 1)
    (θInit θstar : EuclideanSpace ℝ (Fin d)) (wInit wstar : Fin N → EuclideanSpace ℝ (Fin d))
    (hp : centralPrimalGrad Ahat ρ θstar wstar = 0)
    (hd : ∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0) :
    let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
    let β := dualStepRatio Ahat hC ρ
    let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
    let α := (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      ‖centralizedPrimalIter Ahat Chat bhat ρ γ β θInit wInit t - θstar‖ ^ 2 +
        (β * N)⁻¹ * ∑ i : Fin N,
          ‖centralizedDualIter Ahat Chat bhat ρ γ β θInit wInit t i - wstar i‖ ^ 2 ≤
        C * (1 - γ * α) ^ (2 * t) := by
  obtain ⟨hA, hC⟩ := (hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr
  set β := dualStepRatio Ahat hC ρ
  set hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
  set α : ℝ := (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue
  have hβ_pos : 0 < β := dualStepRatio_pos hA hC hρ
  have hN_pos : 0 < N := NeZero.pos N
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hβN_pos : 0 < β * N := mul_pos hβ_pos hNr_pos
  obtain ⟨hα_pos, _, _, _, _, _, hspec⟩ := saddleMatrixG_isDiagonalizable_uniform hfr hρ
  obtain ⟨U, Uinv, eig, hUUinv, hUinvU, hdiag, _, _, heig_bd⟩ := hspec N
  have hrate : 0 ≤ 1 - γ * α :=
    (centralized_batch_contraction_rate hfr hρ hγ_pos hγ_le).1
  let θSeq := centralizedPrimalIter Ahat Chat bhat ρ γ β θInit wInit
  let wSeq := centralizedDualIter Ahat Chat bhat ρ γ β θInit wInit
  let G := saddleMatrixG (N := N) Ahat Chat ρ β
  let v : ℕ → EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) := fun t ↦
    blockVec (θSeq t - θstar) (fun i ↦ (Real.sqrt (β * N))⁻¹ • (wSeq t i - wstar i))
  have hv_step : ∀ t : ℕ, v (t + 1) = (1 - γ • G).toEuclideanLin (v t) := by
    intro t
    have hgrad := centralGrad_blockVec_eq_saddleMatrixG_mulVec hN_pos hβ_pos Ahat Chat bhat ρ
      (θSeq t) θstar (wSeq t) wstar hp hd
    have hcoeff : (Real.sqrt (β * N))⁻¹ * (β * γ) = γ * Real.sqrt (β / N) := by
      have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ_pos).ne'
      have hbb : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
      rw [Real.sqrt_mul hβ_pos.le, Real.sqrt_div hβ_pos.le, mul_inv]
      calc
        (Real.sqrt β)⁻¹ * (Real.sqrt N)⁻¹ * (β * γ)
            = (Real.sqrt β)⁻¹ * (Real.sqrt N)⁻¹ * ((Real.sqrt β * Real.sqrt β) * γ) := by
          rw [hbb]
        _ = γ * (((Real.sqrt β)⁻¹ * Real.sqrt β) * Real.sqrt β * (Real.sqrt N)⁻¹) := by ring
        _ = γ * (Real.sqrt β / Real.sqrt N) := by
          rw [inv_mul_cancel₀ hsβ, one_mul, div_eq_mul_inv]
    ext x
    have hG_x : ((1 - γ • G).toEuclideanLin (v t)).ofLp x =
        (v t).ofLp x - γ * (G.toEuclideanLin (v t)).ofLp x := by
      simp [toLpLin_apply]
    rw [hG_x, ← hgrad]
    rcases x with k | ⟨i, k⟩
    · simp [v, θSeq, centralizedPrimalIter_succ, sub_eq_add_neg]; ring
    · simp only [v, θSeq, wSeq, centralizedDualIter_succ, blockVec_ofLp_inr, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      calc
        (Real.sqrt (β * N))⁻¹ *
            ((wSeq t i).ofLp k + β * γ *
              (centralDualGrad Ahat Chat (bhat i) (θSeq t) (wSeq t i)).ofLp k -
              (wstar i).ofLp k)
            = (Real.sqrt (β * N))⁻¹ * ((wSeq t i).ofLp k - (wstar i).ofLp k) +
                ((Real.sqrt (β * N))⁻¹ * (β * γ)) *
                  (centralDualGrad Ahat Chat (bhat i) (θSeq t) (wSeq t i)).ofLp k := by ring
        _ = (Real.sqrt (β * N))⁻¹ * ((wSeq t i).ofLp k - (wstar i).ofLp k) -
              γ * (-Real.sqrt (β / N) *
                (centralDualGrad Ahat Chat (bhat i) (θSeq t) (wSeq t i)).ofLp k) := by
          rw [hcoeff]; ring
  let vhat : ℕ → EuclideanSpace ℝ (Fin d ⊕ (Fin N × Fin d)) := fun t ↦ Uinv.toEuclideanLin (v t)
  have hvhat_step : ∀ t : ℕ, ‖vhat (t + 1)‖ ≤ (1 - γ * α) * ‖vhat t‖ := by
    intro t
    have hconj : Uinv * (1 - γ • G) * U =
        (1 : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ) -
          γ • Matrix.diagonal eig := by
      calc
        Uinv * (1 - γ • G) * U = Uinv * U - γ • (Uinv * G * U) := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = 1 - γ • Matrix.diagonal eig := by rw [hUinvU, hdiag]
    have hvhat_eq : vhat (t + 1) =
        ((1 : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ) -
          γ • Matrix.diagonal eig).toEuclideanLin (vhat t) := by
      have hU_v : U.toEuclideanLin (vhat t) = v t := by
        apply WithLp.ofLp_injective 2
        change U *ᵥ (Uinv *ᵥ (v t).ofLp) = (v t).ofLp
        rw [Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
      apply WithLp.ofLp_injective 2
      have h1 : (vhat (t + 1)).ofLp = Uinv *ᵥ ((1 - γ • G) *ᵥ (v t).ofLp) := by
        change Uinv *ᵥ (v (t + 1)).ofLp = _
        rw [hv_step t]
        rfl
      rw [h1, ← hU_v]
      change Uinv *ᵥ ((1 - γ • G) *ᵥ (U *ᵥ (vhat t).ofLp)) =
        ((1 : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ) -
          γ • Matrix.diagonal eig) *ᵥ (vhat t).ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]
    have hop := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      ((1 : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ) -
        γ • Matrix.diagonal eig)).le_opNorm (vhat t)
    rw [← Matrix.l2_opNorm_def] at hop
    have hdiag_norm := norm_one_sub_smul_diagonal_le heig_bd hα_pos.le hγ_pos.le hγ_le
    change ‖((1 : Matrix (Fin d ⊕ (Fin N × Fin d)) (Fin d ⊕ (Fin N × Fin d)) ℝ) -
      γ • Matrix.diagonal eig).toEuclideanLin (vhat t)‖ ≤ _ at hop
    rw [← hvhat_eq] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right hdiag_norm (norm_nonneg _))
  have hvhat_pow : ∀ t : ℕ, ‖vhat t‖ ≤ (1 - γ * α) ^ t * ‖vhat 0‖ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        ‖vhat (t + 1)‖ ≤ (1 - γ * α) * ‖vhat t‖ := hvhat_step t
        _ ≤ (1 - γ * α) * ((1 - γ * α) ^ t * ‖vhat 0‖) :=
          mul_le_mul_of_nonneg_left ih hrate
        _ = (1 - γ * α) ^ (t + 1) * ‖vhat 0‖ := by rw [pow_succ']; ring
  have hv_norm_sq : ∀ t : ℕ, ‖v t‖ ^ 2 =
      ‖θSeq t - θstar‖ ^ 2 + (β * N)⁻¹ * ∑ i : Fin N, ‖wSeq t i - wstar i‖ ^ 2 := by
    intro t
    dsimp only [v]
    rw [norm_blockVec_sq]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt hβN_pos.le]
  refine ⟨(‖U‖ * ‖vhat 0‖) ^ 2, sq_nonneg _, fun t ↦ ?_⟩
  have hU_v : U.toEuclideanLin (vhat t) = v t := by
    apply WithLp.ofLp_injective 2
    change U *ᵥ (Uinv *ᵥ (v t).ofLp) = (v t).ofLp
    rw [Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
  have hopU := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) U).le_opNorm (vhat t)
  rw [← Matrix.l2_opNorm_def] at hopU
  change ‖U.toEuclideanLin (vhat t)‖ ≤ ‖U‖ * ‖vhat t‖ at hopU
  rw [hU_v] at hopU
  have hv_le : ‖v t‖ ≤ (‖U‖ * ‖vhat 0‖) * (1 - γ * α) ^ t := by
    calc
      ‖v t‖ ≤ ‖U‖ * ‖vhat t‖ := hopU
      _ ≤ ‖U‖ * ((1 - γ * α) ^ t * ‖vhat 0‖) :=
        mul_le_mul_of_nonneg_left (hvhat_pow t) (norm_nonneg U)
      _ = (‖U‖ * ‖vhat 0‖) * (1 - γ * α) ^ t := by ring
  rw [← hv_norm_sq t]
  have hsq : ‖v t‖ ^ 2 ≤ ((‖U‖ * ‖vhat 0‖) * (1 - γ * α) ^ t) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv_le 2
  calc
    ‖v t‖ ^ 2 ≤ ((‖U‖ * ‖vhat 0‖) * (1 - γ * α) ^ t) ^ 2 := hsq
    _ = (‖U‖ * ‖vhat 0‖) ^ 2 * (1 - γ * α) ^ (2 * t) := by
      rw [mul_pow, ← pow_mul, mul_comm t 2]

end Papers.arxiv_1806_00877
