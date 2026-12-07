module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Papers.arxiv_1809_00828.BlockAdditiveSchwarz

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Spectral Pseudoinverse Stabilization and Hybrid Schwarz–Jacobi Preconditioner

Eigenvalue-thresholded spectral pseudoinverse stabilization, outer-product expansions, rounding
error positive-semidefinite stabilization, volume-fraction block selection, and hybrid
Additive-Schwarz/Jacobi preconditioner construction from Sections 3.2, 4.3, and 5.2 of Jomo et
al., *Robust and parallel scalable iterative solutions for large-scale finite cell analyses*
(`arXiv:1809.00828v2`), proved under standard Lean axioms.

## Main declarations

- **Relative-threshold spectral pseudoinverse**: `spectralThreshold`, `thresholdPseudoInv`,
  `eq_sum_eigenvalues_vecMulVec`, `inv_eq_sum_inv_eigenvalues_vecMulVec`,
  `thresholdPseudoInv_eq_sum_vecMulVec`, `isSymm_thresholdPseudoInv`,
  `posSemidef_thresholdPseudoInv`, `posSemidef_thresholdPseudoInv_of_maxEigenvalue_nonneg`,
  `posSemidef_thresholdPseudoInv_of_posSemidef`, `dotProduct_mulVec_inv_of_neg_eigenvalue`,
  `l2_opNorm_thresholdPseudoInv_le`, `thresholdPseudoInv_eq_inv_of_posDef`,
  `thresholdPseudoInv_eq_inv_of_nonpos`, `thresholdPseudoInv_mulVec_of_mulVec_eq_smul`,
  `thresholdPseudoInv_mulVec_single_eq_zero`, `hermitianRangeProj_thresholdPseudoInv_eq_cfc`,
  `commute_hermitianRangeProj_thresholdPseudoInv`,
  `thresholdPseudoInv_mul_mul_one_sub_hermitianRangeProj`,
  `l2_opNorm_mul_one_sub_hermitianRangeProj_le`.
- **Volume-fraction block selection and hybrid Schwarz–Jacobi assembly**: `etaSelectedBlocks`,
  `etaSelectedBlocks_mono`, `card_etaSelectedBlocks_mono`, `etaSelectedBlocks_zero_eq_empty`,
  `etaSelectedBlocks_one_eq_univ`, `stabilizedBlockSum`, `isSymm_stabilizedBlockSum`,
  `posSemidef_stabilizedBlockSum`, `computePreconditioner`, `isSymm_computePreconditioner`,
  `posSemidef_computePreconditioner`, `computePreconditioner_eta_zero`,
  `stabilizedBlockSum_diag_eq_zero_iff`, `computePreconditioner_eta_one`,
  `computePreconditioner_eq_schwarz_add_singletons`, `posDef_computePreconditioner`,
  `spectralThreshold_lt_minEigenvalue_of_nonpos`, `posSemidef_computePreconditioner_of_nonneg`,
  `diag_pos_computePreconditioner_of_nonneg`, `posDef_computePreconditioner_paper_eps`.

## Source correspondence

- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  Section 3.2 (*Optimizing the number of blocks*, lines 88–96: `etaSelectedBlocks`,
  `etaSelectedBlocks_mono`, `card_etaSelectedBlocks_mono`), Section 3.2 (*Stabilization using
  pseudo inverses* & Eq. (10), lines 98–119: `spectralThreshold`, `thresholdPseudoInv`,
  `eq_sum_eigenvalues_vecMulVec`, `inv_eq_sum_inv_eigenvalues_vecMulVec`,
  `thresholdPseudoInv_eq_sum_vecMulVec`, `posSemidef_thresholdPseudoInv`,
  `posSemidef_thresholdPseudoInv_of_maxEigenvalue_nonneg`,
  `dotProduct_mulVec_inv_of_neg_eigenvalue`,
  `l2_opNorm_thresholdPseudoInv_le`, `thresholdPseudoInv_eq_inv_of_posDef`).
- `algorithm/algorithm.tex` (`arXiv:1809.00828v2`):
  Algorithm 1 (lines 33–58: `stabilizedBlockSum`, `computePreconditioner`,
  `stabilizedBlockSum_diag_eq_zero_iff`, `computePreconditioner_eq_schwarz_add_singletons`,
  `posDef_computePreconditioner`, `spectralThreshold_lt_minEigenvalue_of_nonpos`,
  `posSemidef_computePreconditioner_of_nonneg`, `diag_pos_computePreconditioner_of_nonneg`,
  `posDef_computePreconditioner_paper_eps`).
- `numericalresults/numericalresults.tex` (`arXiv:1809.00828v2`):
  Section 5.2 (line 164: `thresholdPseudoInv_mulVec_single_eq_zero`,
  `thresholdPseudoInv_eq_inv_of_posDef`), Section 5.2 (*Influence of the selection parameter
  η̄*, lines 166–175: `computePreconditioner_eta_zero`, `computePreconditioner_eta_one`).
-/

public section

namespace Papers.arxiv_1809_00828

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Relative-Threshold Spectral Pseudoinverse -/
section SpectralPseudoinverse

section ThresholdDef
variable {B : Type*} [Fintype B]

/-- Relative eigenvalue threshold `λ_tres = ε * λ_max(M)` for symmetric `M` (`0` otherwise). -/
def spectralThreshold (M : Matrix B B ℝ) (ε : ℝ) : ℝ :=
  if hM : Mᵀ = M then ε * (show M.IsSymm from hM).maxEigenvalue else 0

/-- Definitional expansion of `spectralThreshold`. -/
theorem spectralThreshold_def (M : Matrix B B ℝ) (ε : ℝ) :
    spectralThreshold M ε =
      if hM : Mᵀ = M then ε * (show M.IsSymm from hM).maxEigenvalue else 0 := by rfl

/-- For symmetric `M`, `spectralThreshold M ε = ε * hM.maxEigenvalue`. -/
theorem spectralThreshold_of_isSymm {M : Matrix B B ℝ} (hM : M.IsSymm) (ε : ℝ) :
    spectralThreshold M ε = ε * hM.maxEigenvalue := by
  have h : Mᵀ = M := hM; simp [spectralThreshold_def, h]

/-- Outside symmetric matrices, `spectralThreshold` evaluates to `0`. -/
@[simp, grind =] theorem spectralThreshold_of_not_isSymm {M : Matrix B B ℝ} (hM : ¬ M.IsSymm)
    (ε : ℝ) : spectralThreshold M ε = 0 := by
  have h : ¬ Mᵀ = M := hM; simp [spectralThreshold_def, h]

/-- The spectral threshold of the zero matrix vanishes for every tolerance `ε`. -/
@[simp, grind =] theorem spectralThreshold_zero (ε : ℝ) :
    spectralThreshold (0 : Matrix B B ℝ) ε = 0 := by
  classical
  rw [spectralThreshold_of_isSymm Matrix.isSymm_zero, Matrix.IsSymm.maxEigenvalue_def]
  have hzero : (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_zero (n := B) (α := ℝ))).eigenvalues = 0 :=
    (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).mpr rfl
  rcases isEmpty_or_nonempty B with _ | _
  · rw [Set.range_eq_empty, Real.sSup_empty, mul_zero]
  · rw [hzero, Pi.zero_def, Set.range_const, csSup_singleton, mul_zero]

/-- For positive-semidefinite `M` and `0 ≤ ε`, `0 ≤ spectralThreshold M ε`. -/
theorem spectralThreshold_nonneg_of_posSemidef {M : Matrix B B ℝ} (hM : M.PosSemidef)
    {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ spectralThreshold M ε := by
  classical
  rw [spectralThreshold_of_isSymm hM.isHermitian.isSymm]
  refine mul_nonneg hε ?_
  rw [Matrix.IsSymm.maxEigenvalue_def]
  rcases isEmpty_or_nonempty B with _ | ⟨⟨i₀⟩⟩
  · rw [Set.range_eq_empty, Real.sSup_empty]
  · exact (hM.eigenvalues_nonneg i₀).trans (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)

/-- For nonempty index type `B`, SPD `M`, and `0 < ε`, `0 < spectralThreshold M ε`. -/
theorem spectralThreshold_pos_of_posDef [Nonempty B] {M : Matrix B B ℝ} (hM : M.PosDef)
    {ε : ℝ} (hε : 0 < ε) : 0 < spectralThreshold M ε := by
  rw [spectralThreshold_of_isSymm hM.isHermitian.isSymm]
  exact mul_pos hε hM.maxEigenvalue_pos

end ThresholdDef

section PseudoInvAPI
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The **relative-threshold spectral pseudoinverse** `M_+⁻¹` via continuous functional calculus. -/
def thresholdPseudoInv (M : Matrix B B ℝ) (ε : ℝ) : Matrix B B ℝ :=
  cfc (fun lam : ℝ ↦ if spectralThreshold M ε < lam then lam⁻¹ else 0) M

/-- Definitional expansion of `thresholdPseudoInv`. -/
theorem thresholdPseudoInv_def (M : Matrix B B ℝ) (ε : ℝ) :
    thresholdPseudoInv M ε =
      cfc (fun lam : ℝ ↦ if spectralThreshold M ε < lam then lam⁻¹ else 0) M := by rfl

/-- The thresholded spectral pseudoinverse of the zero matrix is zero. -/
@[simp, grind =] theorem thresholdPseudoInv_zero (ε : ℝ) :
    thresholdPseudoInv (0 : Matrix B B ℝ) ε = 0 := by simp [thresholdPseudoInv_def]

/-- Outside symmetric matrices, `thresholdPseudoInv` evaluates to `0`. -/
@[simp, grind =] theorem thresholdPseudoInv_of_not_isSymm {M : Matrix B B ℝ} (hM : ¬ M.IsSymm)
    (ε : ℝ) : thresholdPseudoInv M ε = 0 := by
  have hnot : ¬ IsSelfAdjoint M := by
    rwa [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.isHermitian_iff_isSymm]
  rw [thresholdPseudoInv_def, cfc_apply_of_not_predicate M hnot]

private lemma cfc_eq_sum_vecMulVec {M : Matrix B B ℝ} (hM : M.IsSymm) (f : ℝ → ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hM
    cfc f M = ∑ k : B, f (hH.eigenvalues k) •
      Matrix.vecMulVec (hH.eigenvectorBasis k).ofLp (hH.eigenvectorBasis k).ofLp := by
  intro hH; ext i j
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private lemma l2_opNorm_cfc_le {M : Matrix B B ℝ} (hH : M.IsHermitian) (f : ℝ → ℝ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ i : B, ‖f (hH.eigenvalues i)‖ ≤ C) : ‖cfc f M‖ ≤ C := by
  let U := hH.eigenvectorUnitary
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC0).mpr fun i ↦ by simpa using hC i

/-- Spectral rank-one outer-product expansion `M = ∑ k, λ_k (v_k ⊗ v_k)` for symmetric `M`. -/
theorem eq_sum_eigenvalues_vecMulVec {M : Matrix B B ℝ} (hM : M.IsSymm) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hM
    M = ∑ k : B, hH.eigenvalues k •
      Matrix.vecMulVec (hH.eigenvectorBasis k).ofLp (hH.eigenvectorBasis k).ofLp := by
  intro hH
  simpa only [cfc_id' ℝ M hH.isSelfAdjoint] using cfc_eq_sum_vecMulVec hM (fun x : ℝ ↦ x)

/-- Spectral rank-one outer-product expansion `M⁻¹ = ∑ k, λ_k⁻¹ (v_k ⊗ v_k)` for SPD `M`. -/
theorem inv_eq_sum_inv_eigenvalues_vecMulVec {M : Matrix B B ℝ} (hM : M.PosDef) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hM.isHermitian.isSymm
    M⁻¹ = ∑ k : B, (hH.eigenvalues k)⁻¹ •
      Matrix.vecMulVec (hH.eigenvectorBasis k).ofLp (hH.eigenvectorBasis k).ofLp := by
  intro hH; rw [← Matrix.hermitianPseudoInverse_of_posDef hM, Matrix.hermitianPseudoInverse_def]
  exact cfc_eq_sum_vecMulVec hM.isHermitian.isSymm (fun x : ℝ ↦ x⁻¹)

/-- Spectral rank-one outer-product formula for `thresholdPseudoInv`. -/
theorem thresholdPseudoInv_eq_sum_vecMulVec {M : Matrix B B ℝ} (hM : M.IsSymm) (ε : ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hM
    thresholdPseudoInv M ε = ∑ k : B,
      (if spectralThreshold M ε < hH.eigenvalues k then (hH.eigenvalues k)⁻¹ else 0) •
        Matrix.vecMulVec (hH.eigenvectorBasis k).ofLp (hH.eigenvectorBasis k).ofLp :=
  cfc_eq_sum_vecMulVec hM _

/-- `thresholdPseudoInv M ε` is symmetric when `M` is symmetric. -/
theorem isSymm_thresholdPseudoInv {M : Matrix B B ℝ} (hM : M.IsSymm) (ε : ℝ) :
    (thresholdPseudoInv M ε).IsSymm := by
  rw [Matrix.IsSymm, thresholdPseudoInv_eq_sum_vecMulVec hM ε, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- **Rounding-error positive-semidefinite stabilization**: for symmetric `M` with
`0 ≤ spectralThreshold M ε`, `thresholdPseudoInv M ε` is positive semidefinite even if `M` has
negative eigenvalues. -/
theorem posSemidef_thresholdPseudoInv {M : Matrix B B ℝ} (hM : M.IsSymm) {ε : ℝ}
    (hth : 0 ≤ spectralThreshold M ε) : (thresholdPseudoInv M ε).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_thresholdPseudoInv hM ε)) fun x ↦ ?_
  rw [star_trivial, thresholdPseudoInv_eq_sum_vecMulVec hM ε, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg ?_ ?_
  · split_ifs with hlt
    · exact inv_nonneg.mpr (hth.trans hlt.le)
    · exact le_rfl
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct, smul_eq_mul,
      dotProduct_comm x _]
    exact mul_self_nonneg _

/-- Symmetric matrices with `0 ≤ λ_max(M)` and `0 ≤ ε` have positive-semidefinite
`thresholdPseudoInv M ε` regardless of negative rounding eigenvalues. -/
theorem posSemidef_thresholdPseudoInv_of_maxEigenvalue_nonneg {M : Matrix B B ℝ} (hM : M.IsSymm)
    {ε : ℝ} (hε : 0 ≤ ε) (hmax : 0 ≤ hM.maxEigenvalue) :
    (thresholdPseudoInv M ε).PosSemidef :=
  posSemidef_thresholdPseudoInv hM
    (by rw [spectralThreshold_of_isSymm hM]; exact mul_nonneg hε hmax)

/-- Positive-semidefinite `M` and `0 ≤ ε` yield `(thresholdPseudoInv M ε).PosSemidef`. -/
theorem posSemidef_thresholdPseudoInv_of_posSemidef {M : Matrix B B ℝ} (hM : M.PosSemidef)
    {ε : ℝ} (hε : 0 ≤ ε) : (thresholdPseudoInv M ε).PosSemidef :=
  posSemidef_thresholdPseudoInv hM.isHermitian.isSymm
    (spectralThreshold_nonneg_of_posSemidef hM hε)

/-- **Unstabilized inverse instability**: if invertible `M` has unit eigenvector `u` with negative
eigenvalue `-δ` (`0 < δ`), then `u ⬝ᵥ (M⁻¹ *ᵥ u) = -δ⁻¹ < 0`. -/
theorem dotProduct_mulVec_inv_of_neg_eigenvalue {M : Matrix B B ℝ} (hu_unit : IsUnit M)
    {u : B → ℝ} (hu_norm : dotProduct u u = 1) {δ : ℝ} (hδ : 0 < δ)
    (heig : M *ᵥ u = (-δ) • u) :
    dotProduct u (M⁻¹ *ᵥ u) = -δ⁻¹ ∧ -δ⁻¹ < 0 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu_unit
  have hmul : (-δ) • (M⁻¹ *ᵥ u) = u := by
    rw [← Matrix.mulVec_smul, ← heig, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet,
      Matrix.one_mulVec]
  have hinv_eig : M⁻¹ *ᵥ u = (-δ⁻¹) • u := by
    calc M⁻¹ *ᵥ u = (-δ)⁻¹ • ((-δ) • (M⁻¹ *ᵥ u)) := by
            rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hδ.ne'), one_smul]
      _ = (-δ⁻¹) • u := by rw [hmul, inv_neg]
  rw [hinv_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
  exact ⟨rfl, neg_lt_zero.mpr (inv_pos.mpr hδ)⟩

/-- Euclidean `ℓ²` operator-norm bound `‖thresholdPseudoInv M ε‖ ≤ (spectralThreshold M ε)⁻¹`
whenever `0 < spectralThreshold M ε`. -/
theorem l2_opNorm_thresholdPseudoInv_le {M : Matrix B B ℝ} {ε : ℝ}
    (hth : 0 < spectralThreshold M ε) :
    ‖thresholdPseudoInv M ε‖ ≤ (spectralThreshold M ε)⁻¹ := by
  have hM : M.IsSymm := by
    by_contra hnot; rw [spectralThreshold_of_not_isSymm hnot] at hth; exact lt_irrefl 0 hth
  refine l2_opNorm_cfc_le (Matrix.isHermitian_iff_isSymm.mpr hM) _ (inv_nonneg.mpr hth.le)
    fun i ↦ ?_
  split_ifs with hlt
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (hth.trans hlt).le)]; exact inv_anti₀ hth hlt.le
  · simp [hth.le]

/-- **Full-inverse agreement**: if `M` is SPD and `spectralThreshold M ε < λ_min(M)`, then
`thresholdPseudoInv M ε = M⁻¹`. -/
theorem thresholdPseudoInv_eq_inv_of_posDef {M : Matrix B B ℝ} (hM : M.PosDef) {ε : ℝ}
    (hlt : spectralThreshold M ε < hM.isHermitian.isSymm.minEigenvalue) :
    thresholdPseudoInv M ε = M⁻¹ := by
  rw [thresholdPseudoInv_def, ← Matrix.hermitianPseudoInverse_of_posDef hM,
    Matrix.hermitianPseudoInverse_def]
  refine cfc_congr fun lam hlam ↦ ?_
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hlam; rcases hlam with ⟨i, rfl⟩
  have hmin_le : hM.isHermitian.isSymm.minEigenvalue ≤ hM.isHermitian.eigenvalues i := by
    rw [Matrix.IsSymm.minEigenvalue_def]; exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (hlt.trans_le hmin_le)).elim

/-- For SPD `M` and `ε ≤ 0` (including empty `B`), `thresholdPseudoInv M ε = M⁻¹`. -/
theorem thresholdPseudoInv_eq_inv_of_nonpos {M : Matrix B B ℝ} (hM : M.PosDef) {ε : ℝ}
    (hε : ε ≤ 0) : thresholdPseudoInv M ε = M⁻¹ := by
  rcases isEmpty_or_nonempty B with _ | _
  · exact Subsingleton.elim _ _
  · refine thresholdPseudoInv_eq_inv_of_posDef hM ?_
    rw [spectralThreshold_of_isSymm hM.isHermitian.isSymm]
    exact (mul_nonpos_of_nonpos_of_nonneg hε hM.maxEigenvalue_pos.le).trans_lt
      hM.isSymm_minEigenvalue_pos

/-- Action of `thresholdPseudoInv M ε` on an eigenvector `M *ᵥ v = μ • v` of symmetric `M`. -/
theorem thresholdPseudoInv_mulVec_of_mulVec_eq_smul {M : Matrix B B ℝ} (hM : M.IsSymm)
    (ε : ℝ) {v : B → ℝ} {μ : ℝ} (hv : M *ᵥ v = μ • v) :
    thresholdPseudoInv M ε *ᵥ v =
      (if spectralThreshold M ε < μ then μ⁻¹ else 0) • v := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  let f : ℝ → ℝ := fun lam ↦ if spectralThreshold M ε < lam then lam⁻¹ else 0
  let vL : EuclideanSpace ℝ B := WithLp.toLp 2 v
  have heig : M.toEuclideanLin vL = (μ : ℝ) • vL := by
    apply WithLp.ofLp_injective 2; simpa [vL, Matrix.toLpLin_apply] using hv
  have hcfc := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
  have hval := congr_arg (WithLp.ofLp (p := 2)) hcfc
  rw [WithLp.ofLp_smul] at hval
  simp only [f, Matrix.toLpLin_apply, RCLike.ofReal_real_eq_id, id_eq, vL] at hval
  rw [thresholdPseudoInv_def]
  exact hval

/-- **Zero-DOF annihilation**: for PSD `M`, `0 ≤ ε`, and `M *ᵥ Pi.single k 1 = 0`,
`thresholdPseudoInv M ε *ᵥ Pi.single k 1 = 0`. -/
theorem thresholdPseudoInv_mulVec_single_eq_zero {M : Matrix B B ℝ} (hM : M.PosSemidef)
    {ε : ℝ} (hε : 0 ≤ ε) {k : B} (hk : M *ᵥ Pi.single k 1 = 0) :
    thresholdPseudoInv M ε *ᵥ Pi.single k 1 = 0 := by
  have heig : M *ᵥ Pi.single k (1 : ℝ) = (0 : ℝ) • Pi.single k (1 : ℝ) := by rw [zero_smul, hk]
  rw [thresholdPseudoInv_mulVec_of_mulVec_eq_smul hM.isHermitian.isSymm ε heig,
    ite_eq_right_iff.mpr fun hlt ↦
      (not_lt.mpr (spectralThreshold_nonneg_of_posSemidef hM hε) hlt).elim, zero_smul]

/-- Functional-calculus representation of the orthogonal range projector of
`thresholdPseudoInv A ε` for SPD `A`. -/
theorem hermitianRangeProj_thresholdPseudoInv_eq_cfc {A : Matrix B B ℝ} (hA : A.PosDef) (ε : ℝ) :
    (thresholdPseudoInv A ε).hermitianRangeProj =
      cfc (fun lam : ℝ ↦ if spectralThreshold A ε < lam then 1 else 0) A := by
  have hSH : (thresholdPseudoInv A ε).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_thresholdPseudoInv hA.isHermitian.isSymm ε)
  rw [Matrix.hermitianRangeProj_eq_cfc_indicator hSH, thresholdPseudoInv_def,
    ← cfc_comp (({(0 : ℝ)}ᶜ : Set ℝ).indicator 1)
      (fun lam : ℝ ↦ if spectralThreshold A ε < lam then lam⁻¹ else 0) A
      (hg := (A.finite_real_spectrum.image _).continuousOn _)
      (hf := A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun lam hlam ↦ ?_
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hlam; rcases hlam with ⟨i, rfl⟩
  have hne : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
  by_cases hlt : spectralThreshold A ε < hA.isHermitian.eigenvalues i <;>
    simp [hlt, Set.indicator, inv_ne_zero hne]

/-- The range projector of `thresholdPseudoInv A ε` commutes with SPD `A`. -/
theorem commute_hermitianRangeProj_thresholdPseudoInv {A : Matrix B B ℝ} (hA : A.PosDef) (ε : ℝ) :
    (thresholdPseudoInv A ε).hermitianRangeProj * A =
      A * (thresholdPseudoInv A ε).hermitianRangeProj := by
  rw [hermitianRangeProj_thresholdPseudoInv_eq_cfc hA ε, hA.isHermitian.cfc_mul,
    hA.isHermitian.mul_cfc]
  exact cfc_congr fun _ _ ↦ mul_comm _ _

private lemma mul_one_sub_hermitianRangeProj_eq_cfc {A : Matrix B B ℝ} (hA : A.PosDef) (ε : ℝ) :
    A * (1 - (thresholdPseudoInv A ε).hermitianRangeProj) =
      cfc (fun lam : ℝ ↦ if spectralThreshold A ε < lam then 0 else lam) A := by
  have hcont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) := A.finite_real_spectrum.continuousOn g
  have h1_sub : 1 - (thresholdPseudoInv A ε).hermitianRangeProj =
      cfc (fun lam : ℝ ↦ if spectralThreshold A ε < lam then 0 else 1) A := by
    rw [hermitianRangeProj_thresholdPseudoInv_eq_cfc hA ε,
      show (1 : Matrix B B ℝ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) A from
        (cfc_const (1 : ℝ) A hA.isHermitian.isSelfAdjoint).symm.trans (by simp),
      ← cfc_sub _ _ A (hcont _) (hcont _)]
    exact cfc_congr fun lam _ ↦ by split_ifs <;> norm_num
  rw [h1_sub, hA.isHermitian.mul_cfc]
  exact cfc_congr fun lam _ ↦ by split_ifs <;> simp

/-- `thresholdPseudoInv A ε` annihilates the discarded spectral component
`A * (1 - (thresholdPseudoInv A ε).hermitianRangeProj)`. -/
theorem thresholdPseudoInv_mul_mul_one_sub_hermitianRangeProj {A : Matrix B B ℝ} (hA : A.PosDef)
    (ε : ℝ) :
    thresholdPseudoInv A ε * (A * (1 - (thresholdPseudoInv A ε).hermitianRangeProj)) = 0 := by
  have hcont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) := A.finite_real_spectrum.continuousOn g
  rw [mul_one_sub_hermitianRangeProj_eq_cfc hA ε, thresholdPseudoInv_def,
    ← cfc_mul _ _ A (hcont _) (hcont _)]
  calc cfc (fun lam : ℝ ↦ (if spectralThreshold A ε < lam then lam⁻¹ else 0) *
        (if spectralThreshold A ε < lam then 0 else lam)) A
      = cfc (fun _ : ℝ ↦ (0 : ℝ)) A := cfc_congr fun lam _ ↦ by split_ifs <;> simp
    _ = 0 := by simp

/-- Euclidean `ℓ²` operator-norm bound `‖A * (1 - P_keep)‖ ≤ spectralThreshold A ε` on the
discarded spectral component of SPD `A` for `0 ≤ ε`. -/
theorem l2_opNorm_mul_one_sub_hermitianRangeProj_le {A : Matrix B B ℝ} (hA : A.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ‖A * (1 - (thresholdPseudoInv A ε).hermitianRangeProj)‖ ≤ spectralThreshold A ε := by
  have hτ : 0 ≤ spectralThreshold A ε := spectralThreshold_nonneg_of_posSemidef hA.posSemidef hε
  rw [mul_one_sub_hermitianRangeProj_eq_cfc hA ε]
  refine l2_opNorm_cfc_le hA.isHermitian _ hτ fun i ↦ ?_
  split_ifs with hlt
  · simp [hτ]
  · rw [Real.norm_of_nonneg (hA.eigenvalues_pos i).le]; exact not_lt.mp hlt

end PseudoInvAPI
end SpectralPseudoinverse

/-! ### 2. Volume-Fraction Block Selection and Hybrid Schwarz–Jacobi Assembly -/
section AlgorithmOne

section EtaSelection
variable {κ : Type*} [Fintype κ]

/-- Subset of block indices whose element volume fraction satisfies `η_elem b ≤ η_bar`. -/
def etaSelectedBlocks (η_elem : κ → ℝ) (η_bar : ℝ) : Finset κ :=
  @Finset.filter κ (fun b ↦ η_elem b ≤ η_bar) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `etaSelectedBlocks`. -/
theorem etaSelectedBlocks_def (η_elem : κ → ℝ) (η_bar : ℝ) :
    etaSelectedBlocks η_elem η_bar =
      @Finset.filter κ (fun b ↦ η_elem b ≤ η_bar) (Classical.decPred _) Finset.univ := by rfl

/-- Membership criterion `b ∈ etaSelectedBlocks η_elem η_bar ↔ η_elem b ≤ η_bar`. -/
@[simp, grind =] theorem mem_etaSelectedBlocks_iff {η_elem : κ → ℝ}
    {η_bar : ℝ} {b : κ} : b ∈ etaSelectedBlocks η_elem η_bar ↔ η_elem b ≤ η_bar := by
  classical
  simp [etaSelectedBlocks_def]

/-- Monotonicity of `etaSelectedBlocks` in `η_bar`. -/
theorem etaSelectedBlocks_mono (η_elem : κ → ℝ) {η₁ η₂ : ℝ}
    (hη : η₁ ≤ η₂) : etaSelectedBlocks η_elem η₁ ⊆ etaSelectedBlocks η_elem η₂ :=
  fun _ hb ↦ mem_etaSelectedBlocks_iff.mpr ((mem_etaSelectedBlocks_iff.mp hb).trans hη)

/-- Cardinality monotonicity of `etaSelectedBlocks` in `η_bar`. -/
theorem card_etaSelectedBlocks_mono (η_elem : κ → ℝ) {η₁ η₂ : ℝ}
    (hη : η₁ ≤ η₂) :
    (etaSelectedBlocks η_elem η₁).card ≤ (etaSelectedBlocks η_elem η₂).card :=
  Finset.card_le_card (etaSelectedBlocks_mono η_elem hη)

/-- When `∀ b, 0 < η_elem b`, `etaSelectedBlocks η_elem 0 = ∅`. -/
theorem etaSelectedBlocks_zero_eq_empty {η_elem : κ → ℝ}
    (hpos : ∀ b, 0 < η_elem b) : etaSelectedBlocks η_elem 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦
    not_le_of_gt (hpos b) (mem_etaSelectedBlocks_iff.mp hb)

/-- When `∀ b, η_elem b ≤ 1`, `etaSelectedBlocks η_elem 1 = Finset.univ`. -/
theorem etaSelectedBlocks_one_eq_univ {η_elem : κ → ℝ}
    (hle : ∀ b, η_elem b ≤ 1) : etaSelectedBlocks η_elem 1 = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun b ↦ mem_etaSelectedBlocks_iff.mpr (hle b)

end EtaSelection

section BlockMatrixAPI
variable {I κ : Type*} [Fintype I] [DecidableEq I]

/-- Prolonged sum of relative-threshold pseudoinverses over `selected` blocks. -/
def stabilizedBlockSum (A : Matrix I I ℝ) (selected : Finset κ) (blocks : κ → Finset I)
    (ε : ℝ) : Matrix I I ℝ :=
  ∑ b ∈ selected, (blockRestrict (blocks b))ᵀ *
    thresholdPseudoInv (blockSubmatrix A (blocks b)) ε * blockRestrict (blocks b)

/-- Definitional expansion of `stabilizedBlockSum`. -/
theorem stabilizedBlockSum_def (A : Matrix I I ℝ) (selected : Finset κ) (blocks : κ → Finset I)
    (ε : ℝ) :
    stabilizedBlockSum A selected blocks ε = ∑ b ∈ selected, (blockRestrict (blocks b))ᵀ *
      thresholdPseudoInv (blockSubmatrix A (blocks b)) ε * blockRestrict (blocks b) := by rfl

/-- The prolonged stabilized sum over the empty block set is zero. -/
@[simp, grind =] theorem stabilizedBlockSum_empty (A : Matrix I I ℝ) (blocks : κ → Finset I)
    (ε : ℝ) : stabilizedBlockSum A (∅ : Finset κ) blocks ε = 0 := by simp [stabilizedBlockSum_def]

/-- Hybrid stabilized Additive-Schwarz and Jacobi preconditioner assembling prolonged spectral
pseudoinverses on `selected` blocks with diagonal scaling on uncovered degrees of freedom. -/
def computePreconditioner (A : Matrix I I ℝ) (selected : Finset κ) (blocks : κ → Finset I)
    (ε : ℝ) : Matrix I I ℝ :=
  let S0 := stabilizedBlockSum A selected blocks ε
  S0 + Matrix.diagonal (fun l : I ↦ if S0 l l = 0 then (A l l)⁻¹ else 0)

/-- Definitional expansion of `computePreconditioner`. -/
theorem computePreconditioner_def (A : Matrix I I ℝ) (selected : Finset κ) (blocks : κ → Finset I)
    (ε : ℝ) :
    computePreconditioner A selected blocks ε =
      let S0 := stabilizedBlockSum A selected blocks ε
      S0 + Matrix.diagonal (fun l : I ↦ if S0 l l = 0 then (A l l)⁻¹ else 0) := by rfl

/-- On an empty block set, `computePreconditioner` reduces to the Jacobi diagonal inverse. -/
@[simp, grind =] theorem computePreconditioner_empty (A : Matrix I I ℝ) (blocks : κ → Finset I)
    (ε : ℝ) : computePreconditioner A (∅ : Finset κ) blocks ε =
      Matrix.diagonal (fun l : I ↦ (A l l)⁻¹) := by simp [computePreconditioner_def]

/-- `stabilizedBlockSum` is symmetric when `A` is symmetric. -/
theorem isSymm_stabilizedBlockSum {A : Matrix I I ℝ} (hA : A.IsSymm) (selected : Finset κ)
    (blocks : κ → Finset I) (ε : ℝ) : (stabilizedBlockSum A selected blocks ε).IsSymm := by
  rw [Matrix.IsSymm, stabilizedBlockSum_def, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_thresholdPseudoInv (isSymm_blockSubmatrix hA (blocks b)) ε).eq, Matrix.mul_assoc]

/-- `computePreconditioner` is symmetric and cancels `A l l` on zero-diagonal entries of
`stabilizedBlockSum` when `A` is symmetric with nonzero diagonal entries. -/
theorem isSymm_computePreconditioner {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hdiag : ∀ l : I, A l l ≠ 0) (selected : Finset κ) (blocks : κ → Finset I) (ε : ℝ) :
    (computePreconditioner A selected blocks ε).IsSymm ∧
      ∀ l : I, stabilizedBlockSum A selected blocks ε l l = 0 →
        computePreconditioner A selected blocks ε l l * A l l = 1 :=
  ⟨(isSymm_stabilizedBlockSum hA selected blocks ε).add (Matrix.isSymm_diagonal _), by
    intro l hl
    rw [computePreconditioner_def]
    dsimp only
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq, hl, zero_add, ite_eq_left rfl,
      inv_mul_cancel₀ (hdiag l)]⟩

/-- Positive semidefiniteness of `stabilizedBlockSum` for symmetric `A` whenever every selected
block has nonnegative spectral threshold (in particular for PSD `A` and `0 ≤ ε`). -/
theorem posSemidef_stabilizedBlockSum {A : Matrix I I ℝ} (hA : A.IsSymm) {selected : Finset κ}
    {blocks : κ → Finset I} {ε : ℝ}
    (hth : ∀ b ∈ selected, 0 ≤ spectralThreshold (blockSubmatrix A (blocks b)) ε) :
    (stabilizedBlockSum A selected blocks ε).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_stabilizedBlockSum hA selected blocks ε))
    fun x ↦ ?_
  rw [star_trivial, stabilizedBlockSum_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun b hb ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simpa only [star_trivial] using
    (posSemidef_thresholdPseudoInv (isSymm_blockSubmatrix hA (blocks b))
      (hth b hb)).dotProduct_mulVec_nonneg _

/-- Positive semidefiniteness of `computePreconditioner` when `A` is symmetric with positive
diagonal entries and every selected block has nonnegative spectral threshold. -/
theorem posSemidef_computePreconditioner {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hdiag : ∀ l : I, 0 < A l l) {selected : Finset κ} {blocks : κ → Finset I} {ε : ℝ}
    (hth : ∀ b ∈ selected, 0 ≤ spectralThreshold (blockSubmatrix A (blocks b)) ε) :
    (computePreconditioner A selected blocks ε).PosSemidef := by
  rw [computePreconditioner_def]
  refine (posSemidef_stabilizedBlockSum hA hth).add (Matrix.PosSemidef.diagonal ?_)
  intro l; dsimp only; split_ifs
  · exact inv_nonneg.mpr (hdiag l).le
  · exact le_rfl

/-- **Jacobi and singleton-Schwarz reduction at `η_bar = 0`**: for SPD `A`, when
`∀ b, 0 < η_elem b`, `computePreconditioner` at `η_bar = 0` coincides with both
`Matrix.diagonal (fun l ↦ (A l l)⁻¹)` and `blockSchwarzPrecond A (fun l ↦ {l})`. -/
theorem computePreconditioner_eta_zero [Fintype κ] {A : Matrix I I ℝ} (hA : A.PosDef)
    {η_elem : κ → ℝ} (hpos : ∀ b, 0 < η_elem b) (blocks : κ → Finset I) (ε : ℝ) :
    computePreconditioner A (etaSelectedBlocks η_elem 0) blocks ε =
        Matrix.diagonal (fun l : I ↦ (A l l)⁻¹) ∧
      computePreconditioner A (etaSelectedBlocks η_elem 0) blocks ε =
        blockSchwarzPrecond A (fun l : I ↦ ({l} : Finset I)) := by
  have h0 : computePreconditioner A (etaSelectedBlocks η_elem 0) blocks ε =
      Matrix.diagonal (fun l : I ↦ (A l l)⁻¹) := by
    rw [etaSelectedBlocks_zero_eq_empty hpos, computePreconditioner_empty]
  refine ⟨h0, h0.trans ?_⟩
  rw [blockSchwarzPrecond_eq_sum]; ext j k; rw [Matrix.sum_apply, Matrix.diagonal_apply]
  have hterm : ∀ i : I, (((blockRestrict ({i} : Finset I))ᵀ *
        (blockSubmatrix A ({i} : Finset I))⁻¹ * blockRestrict ({i} : Finset I)) j k) =
      if j = i ∧ k = i then (A i i)⁻¹ else 0 := fun i ↦ by
    let e : ({i} : Finset I) ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ ⟨i, Finset.mem_singleton_self i⟩,
      fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm, fun _ ↦ rfl⟩
    let M : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ A i i
    have hsub : blockSubmatrix A ({i} : Finset I) = M.submatrix e e := by
      ext ⟨x, hx⟩ ⟨y, hy⟩; simp [M, Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    have hinv : M⁻¹ () () = (A i i)⁻¹ := by
      have hne : M () () ≠ 0 := (hA.diag_pos (i := i)).ne'
      have hm : M⁻¹ = Matrix.of fun _ _ ↦ (M () ())⁻¹ :=
        Matrix.inv_eq_right_inv (by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_cancel₀ hne])
      rw [hm, Matrix.of_apply]; rfl
    rw [transpose_blockRestrict_mul_apply]
    rcases eq_or_ne j i with rfl | hji
    · rcases eq_or_ne k j with rfl | hkj
      · simpa [hsub, e] using hinv
      · simp [Finset.mem_singleton, hkj]
    · simp [Finset.mem_singleton, hji]
  simp_rw [hterm]; rw [sum_univ_eq_single _ j (fun i hij ↦ by simp [hij.symm])]
  by_cases hjk : j = k <;> simp [hjk, eq_comm]

private lemma block_inv_diag_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (B : Finset I) (l : I) :
    0 ≤ ((blockRestrict B)ᵀ * (blockSubmatrix A B)⁻¹ * blockRestrict B) l l := by
  rw [transpose_blockRestrict_mul_apply]
  split_ifs with hl
  · exact ((posDef_blockSubmatrix hA B).inv.diag_pos (i := ⟨l, hl⟩)).le
  · exact le_rfl

private lemma stabilizedBlockSum_eq_exact_of_threshold {A : Matrix I I ℝ} (hA : A.PosDef)
    {selected : Finset κ} {blocks : κ → Finset I} {ε : ℝ}
    (hth : ∀ b ∈ selected, [Nonempty (blocks b)] →
      spectralThreshold (blockSubmatrix A (blocks b)) ε <
        (posDef_blockSubmatrix hA (blocks b)).isHermitian.isSymm.minEigenvalue) :
    stabilizedBlockSum A selected blocks ε = ∑ b ∈ selected,
      (blockRestrict (blocks b))ᵀ * (blockSubmatrix A (blocks b))⁻¹ * blockRestrict (blocks b) := by
  rw [stabilizedBlockSum_def]; refine Finset.sum_congr rfl fun b hb ↦ ?_
  by_cases hne : (blocks b).Nonempty
  · have : Nonempty (blocks b) := hne.to_subtype
    rw [thresholdPseudoInv_eq_inv_of_posDef (posDef_blockSubmatrix hA (blocks b)) (hth b hb)]
  · have : IsEmpty (blocks b) := by
      rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; infer_instance
    congr 2; exact Subsingleton.elim _ _

/-- **Uncovered-DOF characterization**: for SPD `A` and blocks with
`spectralThreshold < minEigenvalue`,
`stabilizedBlockSum A selected blocks ε l l = 0 ↔ ∀ b ∈ selected, l ∉ blocks b`. -/
theorem stabilizedBlockSum_diag_eq_zero_iff {A : Matrix I I ℝ} (hA : A.PosDef)
    (selected : Finset κ) (blocks : κ → Finset I) {ε : ℝ}
    (hth : ∀ b ∈ selected, [Nonempty (blocks b)] →
      spectralThreshold (blockSubmatrix A (blocks b)) ε <
        (posDef_blockSubmatrix hA (blocks b)).isHermitian.isSymm.minEigenvalue)
    (l : I) :
    stabilizedBlockSum A selected blocks ε l l = 0 ↔ ∀ b ∈ selected, l ∉ blocks b := by
  have hexact := stabilizedBlockSum_eq_exact_of_threshold hA hth
  rw [hexact, Matrix.sum_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ block_inv_diag_nonneg hA (blocks b) l]
  refine forall₂_congr fun b _ ↦ ?_
  rw [transpose_blockRestrict_mul_apply]; split_ifs with hl
  · exact iff_of_false
      ((posDef_blockSubmatrix hA (blocks b)).inv.diag_pos (i := ⟨l, hl⟩)).ne'
      (fun hnot ↦ hnot hl)
  · simp [hl]

/-- **Full Additive-Schwarz reduction at `η_bar = 1`**: under `∀ b, η_elem b ≤ 1`, SPD `A`,
covering blocks `∀ l, ∃ b, l ∈ blocks b`, and `spectralThreshold < minEigenvalue` on nonempty
blocks, every diagonal entry of `stabilizedBlockSum` is positive and `computePreconditioner` equals
`blockSchwarzPrecond A blocks`. -/
theorem computePreconditioner_eta_one [Fintype κ] {A : Matrix I I ℝ} (hA : A.PosDef)
    {η_elem : κ → ℝ} (hle : ∀ b, η_elem b ≤ 1) {blocks : κ → Finset I}
    (hcov : ∀ l : I, ∃ b : κ, l ∈ blocks b) {ε : ℝ}
    (hth : ∀ b : κ, [Nonempty (blocks b)] →
      spectralThreshold (blockSubmatrix A (blocks b)) ε <
        (posDef_blockSubmatrix hA (blocks b)).isHermitian.isSymm.minEigenvalue) :
    (∀ l : I, 0 < stabilizedBlockSum A (etaSelectedBlocks η_elem 1) blocks ε l l) ∧
      computePreconditioner A (etaSelectedBlocks η_elem 1) blocks ε =
        blockSchwarzPrecond A blocks := by
  rw [etaSelectedBlocks_one_eq_univ hle]
  have hexact := stabilizedBlockSum_eq_exact_of_threshold hA (selected := Finset.univ)
    (fun b _ _ ↦ hth b)
  have hdiag_pos : ∀ l : I, 0 < stabilizedBlockSum A Finset.univ blocks ε l l := fun l ↦ by
    obtain ⟨b₀, hb₀⟩ := hcov l
    rw [hexact, Matrix.sum_apply]
    refine Finset.sum_pos' (fun b _ ↦ block_inv_diag_nonneg hA (blocks b) l)
      ⟨b₀, Finset.mem_univ b₀, ?_⟩
    rw [transpose_blockRestrict_mul_apply]; simp only [hb₀, ↓reduceDIte]
    exact (posDef_blockSubmatrix hA (blocks b₀)).inv.diag_pos (i := ⟨l, hb₀⟩)
  refine ⟨hdiag_pos, ?_⟩
  rw [computePreconditioner_def]; dsimp only
  have hzero_diag : Matrix.diagonal
      (fun l : I ↦ if stabilizedBlockSum A Finset.univ blocks ε l l = 0 then (A l l)⁻¹ else 0) =
      0 := by ext i j; simp [(hdiag_pos i).ne', Matrix.diagonal_apply]
  rw [hzero_diag, add_zero, hexact, blockSchwarzPrecond_eq_sum]

/-- **Singleton-block equivalence**: for SPD `A` and selected blocks with
`spectralThreshold < minEigenvalue`, `computePreconditioner` equals the exact Additive-Schwarz sum
over `selected` plus singleton blocks `Matrix.single l l (A l l)⁻¹` over uncovered degrees of
freedom `l`. -/
theorem computePreconditioner_eq_schwarz_add_singletons {A : Matrix I I ℝ} (hA : A.PosDef)
    (selected : Finset κ) (blocks : κ → Finset I) {ε : ℝ}
    (hth : ∀ b ∈ selected, [Nonempty (blocks b)] →
      spectralThreshold (blockSubmatrix A (blocks b)) ε <
        (posDef_blockSubmatrix hA (blocks b)).isHermitian.isSymm.minEigenvalue) :
    computePreconditioner A selected blocks ε =
      (∑ b ∈ selected, (blockRestrict (blocks b))ᵀ *
        (blockSubmatrix A (blocks b))⁻¹ * blockRestrict (blocks b)) +
      ∑ l ∈ Finset.univ.filter (fun l : I ↦ ∀ b ∈ selected, l ∉ blocks b),
        Matrix.single l l (A l l)⁻¹ := by
  rw [computePreconditioner_def]; dsimp only; congr 1
  · exact stabilizedBlockSum_eq_exact_of_threshold hA hth
  · ext i j; rw [Matrix.diagonal_apply, Matrix.sum_apply]
    simp_rw [stabilizedBlockSum_diag_eq_zero_iff hA selected blocks hth, Matrix.single,
      Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases huncov : ∀ b ∈ selected, i ∉ blocks b
      · rw [ite_eq_left_iff.mpr fun h ↦ (h huncov).elim, Finset.sum_eq_single i
          (fun l _ hli ↦ by simp [hli])
          (fun hni ↦ (hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, huncov⟩)).elim)]
        simp
      · simp only [huncov, ↓reduceIte]; refine (Finset.sum_eq_zero fun l hl ↦ ?_).symm
        simp [show l ≠ i from fun h ↦ huncov (h ▸ (Finset.mem_filter.mp hl).2)]
    · simp only [hij, ↓reduceIte]; refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
      by_cases hli : l = i <;> simp [hli, hij]

/-- **Positive definiteness for every selected block subset**: when `A` is SPD and every nonempty
selected block satisfies `spectralThreshold < minEigenvalue`,
`computePreconditioner A selected blocks ε` is SPD for every `selected : Finset κ`. -/
theorem posDef_computePreconditioner {A : Matrix I I ℝ} (hA : A.PosDef)
    (selected : Finset κ) (blocks : κ → Finset I) {ε : ℝ}
    (hth : ∀ b ∈ selected, [Nonempty (blocks b)] →
      spectralThreshold (blockSubmatrix A (blocks b)) ε <
        (posDef_blockSubmatrix hA (blocks b)).isHermitian.isSymm.minEigenvalue) :
    (computePreconditioner A selected blocks ε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_computePreconditioner hA.isHermitian.isSymm
        (fun l ↦ (hA.diag_pos (i := l)).ne') selected blocks ε).1)
    fun x hx ↦ ?_
  rw [star_trivial, computePreconditioner_eq_schwarz_add_singletons hA selected blocks hth,
    Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum, Matrix.sum_mulVec,
    dotProduct_sum]
  have hterm1 : ∀ b : κ, dotProduct x (((blockRestrict (blocks b))ᵀ *
      (blockSubmatrix A (blocks b))⁻¹ * blockRestrict (blocks b)) *ᵥ x) =
      dotProduct (blockRestrict (blocks b) *ᵥ x)
        ((blockSubmatrix A (blocks b))⁻¹ *ᵥ (blockRestrict (blocks b) *ᵥ x)) := fun b ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hterm2 : ∀ l : I,
      dotProduct x (Matrix.single l l (A l l)⁻¹ *ᵥ x) = (A l l)⁻¹ * (x l) ^ 2 := fun l ↦ by
    have hmv : Matrix.single l l (A l l)⁻¹ *ᵥ x = Pi.single l ((A l l)⁻¹ * x l) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.single, Matrix.of_apply]
      by_cases hli : l = i
      · subst hli
        rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl.symm])
          (fun hnl ↦ (hnl (Finset.mem_univ l)).elim)]; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hli)]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hli]
    rw [hmv, dotProduct_single, mul_left_comm, ← sq]
  have h1_nonneg : ∀ b ∈ selected, 0 ≤ dotProduct x (((blockRestrict (blocks b))ᵀ *
      (blockSubmatrix A (blocks b))⁻¹ * blockRestrict (blocks b)) *ᵥ x) := fun b _ ↦ by
    rw [hterm1 b]; simpa only [star_trivial] using
      (posDef_blockSubmatrix hA (blocks b)).inv.posSemidef.dotProduct_mulVec_nonneg _
  have h2_nonneg : ∀ l ∈ Finset.univ.filter (fun l : I ↦ ∀ b ∈ selected, l ∉ blocks b),
      0 ≤ dotProduct x (Matrix.single l l (A l l)⁻¹ *ᵥ x) := fun l _ ↦ by
    rw [hterm2 l]; exact mul_nonneg (inv_nonneg.mpr (hA.diag_pos (i := l)).le) (sq_nonneg _)
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hx
  by_cases hcov : ∃ b₀ ∈ selected, l₀ ∈ blocks b₀
  · obtain ⟨b₀, hb₀_mem, hl₀_mem⟩ := hcov
    have hy_ne : blockRestrict (blocks b₀) *ᵥ x ≠ 0 :=
      fun hy0 ↦ hl₀ (by simpa using congr_fun hy0 ⟨l₀, hl₀_mem⟩)
    have hb₀_pos : 0 < dotProduct x (((blockRestrict (blocks b₀))ᵀ *
        (blockSubmatrix A (blocks b₀))⁻¹ * blockRestrict (blocks b₀)) *ᵥ x) := by
      rw [hterm1 b₀]; simpa only [star_trivial] using
        (posDef_blockSubmatrix hA (blocks b₀)).inv.dotProduct_mulVec_pos hy_ne
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos' h1_nonneg ⟨b₀, hb₀_mem, hb₀_pos⟩)
      (Finset.sum_nonneg h2_nonneg)
  · push Not at hcov
    have hl₀_pos : 0 < dotProduct x (Matrix.single l₀ l₀ (A l₀ l₀)⁻¹ *ᵥ x) := by
      rw [hterm2 l₀]; exact mul_pos (inv_pos.mpr (hA.diag_pos (i := l₀))) (sq_pos_of_ne_zero hl₀)
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg h1_nonneg)
      (Finset.sum_pos' h2_nonneg ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hcov⟩, hl₀_pos⟩)

/-- For SPD `A` and `ε ≤ 0`, every nonempty block satisfies
`spectralThreshold (blockSubmatrix A (blocks b)) ε < λ_min`. -/
theorem spectralThreshold_lt_minEigenvalue_of_nonpos {A : Matrix I I ℝ} (hA : A.PosDef)
    (blocks : κ → Finset I) {ε : ℝ} (hε : ε ≤ 0) (b : κ) [Nonempty (blocks b)] :
    spectralThreshold (blockSubmatrix A (blocks b)) ε <
      (posDef_blockSubmatrix hA (blocks b)).isHermitian.isSymm.minEigenvalue := by
  have hB := posDef_blockSubmatrix hA (blocks b)
  rw [spectralThreshold_of_isSymm hB.isHermitian.isSymm]
  exact (mul_nonpos_of_nonpos_of_nonneg hε hB.maxEigenvalue_pos.le).trans_lt
    hB.isSymm_minEigenvalue_pos

/-- **Unconditional PSD for `0 ≤ ε`**: for SPD `A`, any `selected`, any `blocks`, and any
`0 ≤ ε`, `computePreconditioner A selected blocks ε` is positive semidefinite even when spectral
thresholding drops degenerate modes. -/
theorem posSemidef_computePreconditioner_of_nonneg {A : Matrix I I ℝ} (hA : A.PosDef)
    (selected : Finset κ) (blocks : κ → Finset I) {ε : ℝ} (hε : 0 ≤ ε) :
    (computePreconditioner A selected blocks ε).PosSemidef :=
  posSemidef_computePreconditioner hA.isHermitian.isSymm (fun l ↦ hA.diag_pos (i := l)) fun b _ ↦
    spectralThreshold_nonneg_of_posSemidef (posDef_blockSubmatrix hA (blocks b)).posSemidef hε

/-- **Unconditional positive diagonal entries for `0 ≤ ε`**: for SPD `A`, any `selected`, any
`blocks`, and any `0 ≤ ε`, every diagonal entry of `computePreconditioner A selected blocks ε` is
strictly positive thanks to the diagonal Jacobi fallback. -/
theorem diag_pos_computePreconditioner_of_nonneg {A : Matrix I I ℝ} (hA : A.PosDef)
    (selected : Finset κ) (blocks : κ → Finset I) {ε : ℝ} (hε : 0 ≤ ε) (l : I) :
    0 < computePreconditioner A selected blocks ε l l := by
  have hS0 : (stabilizedBlockSum A selected blocks ε).PosSemidef :=
    posSemidef_stabilizedBlockSum hA.isHermitian.isSymm fun b _ ↦
      spectralThreshold_nonneg_of_posSemidef (posDef_blockSubmatrix hA (blocks b)).posSemidef hε
  have hdiag_nn : 0 ≤ stabilizedBlockSum A selected blocks ε l l := hS0.diag_nonneg
  rw [computePreconditioner_def]
  dsimp only
  rw [Matrix.add_apply, Matrix.diagonal_apply_eq]
  rcases hdiag_nn.eq_or_lt with h0 | hpos
  · rw [ite_eq_left_iff.mpr fun hne ↦ (hne h0.symm).elim, ← h0, zero_add]
    exact inv_pos.mpr (hA.diag_pos (i := l))
  · rw [ite_eq_right_iff.mpr fun h ↦ (hpos.ne' h).elim]
    simpa only [add_zero] using hpos

/-- **Paper regime `ε = 10⁻¹³` positive definiteness**: when every nonempty selected block has
spectral condition number `< 10¹³`, `computePreconditioner A selected blocks ((10 : ℝ) ^ (-13 : ℤ))`
is SPD. -/
theorem posDef_computePreconditioner_paper_eps {A : Matrix I I ℝ} (hA : A.PosDef)
    (selected : Finset κ) (blocks : κ → Finset I)
    (hcond : ∀ b ∈ selected, [Nonempty (blocks b)] →
      (posDef_blockSubmatrix hA (blocks b)).spectralCond < (10 : ℝ) ^ (13 : ℤ)) :
    (computePreconditioner A selected blocks ((10 : ℝ) ^ (-13 : ℤ))).PosDef := by
  refine posDef_computePreconditioner hA selected blocks fun b hb hne ↦ ?_
  have hB := posDef_blockSubmatrix hA (blocks b)
  rw [spectralThreshold_of_isSymm hB.isHermitian.isSymm]
  have hlt : hB.isHermitian.isSymm.maxEigenvalue / hB.isHermitian.isSymm.minEigenvalue <
      (10 : ℝ) ^ (13 : ℤ) := by
    simpa only [Matrix.PosDef.spectralCond_def] using hcond b hb
  have hmin_pos : 0 < hB.isHermitian.isSymm.minEigenvalue := hB.isSymm_minEigenvalue_pos
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (13 : ℤ) := by norm_num
  have hmul : hB.isHermitian.isSymm.maxEigenvalue <
      (10 : ℝ) ^ (13 : ℤ) * hB.isHermitian.isSymm.minEigenvalue :=
    (div_lt_iff₀ hmin_pos).mp hlt
  calc
    (10 : ℝ) ^ (-13 : ℤ) * hB.isHermitian.isSymm.maxEigenvalue
      < (10 : ℝ) ^ (-13 : ℤ) * ((10 : ℝ) ^ (13 : ℤ) * hB.isHermitian.isSymm.minEigenvalue) :=
        mul_lt_mul_of_pos_left hmul (by norm_num)
    _ = hB.isHermitian.isSymm.minEigenvalue := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
        norm_num

end BlockMatrixAPI
end AlgorithmOne

end

end Papers.arxiv_1809_00828
