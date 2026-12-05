module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Childs, Aaron Ostrander, Yuan Su,
   "Faster quantum simulation by randomization", arXiv:1805.08385,
   https://arxiv.org/abs/1805.08385, DOI: https://doi.org/10.22331/q-2019-09-02-182. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quantum channels, diamond norm, and the mixing lemma

This module formalizes the operator-norm and trace-norm foundations, the diamond norm of linear
superoperators on finite-dimensional complex matrix algebras, subadditivity of diamond-norm
distance under channel composition, and the Campbell–Hastings mixing lemma (`lem:mix`) from
Section 2 of Childs–Ostrander–Su (`arXiv:1805.08385`).

## Main definitions

* `Papers.arxiv_1805_08385.unitaryChannel`: quantum channel `ρ ↦ U * ρ * Uᴴ`
  (`Cslib.Quantum.densityConj`).
* `Papers.arxiv_1805_08385.tensorId`: tensor extension `ℰ ⊗ 𝟙` of a linear map `ℰ` on matrices.
* `Papers.arxiv_1805_08385.diamondNorm`: diamond norm `‖ℰ‖_◇ = sup {‖(ℰ ⊗ 𝟙)(Y)‖₁ | ‖Y‖₁ ≤ 1}`.

## Main results

* `Papers.arxiv_1805_08385.traceNorm_mul_le_opNorm_mul_traceNorm`: Schatten Hölder inequality
  `‖A * B‖₁ ≤ ‖A‖ * ‖B‖₁`.
* `Papers.arxiv_1805_08385.diamondNorm_pow_sub_pow_le`: subadditivity of diamond-norm distance
  under `r`-fold channel composition.
* `Papers.arxiv_1805_08385.diamondNorm_unitaryChannel_sub_le`: bound `‖𝒰 - 𝒱‖_◇ ≤ 2 ‖U - V‖`.
* `Papers.arxiv_1805_08385.mixing_lemma`: Lemma 1 (`lem:mix`), bounding `‖∑ pⱼ 𝒰ⱼ - 𝒱‖_◇` by
  `a ^ 2 + 2 * b`.
-/

public section

namespace Papers.arxiv_1805_08385

open scoped Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

section MatrixNorms

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ### Spectral norm, trace norm, and Kronecker product bounds -/

/-- Every unitary matrix has spectral norm at most `1`. -/
theorem l2_opNorm_unitary_le_one {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    ‖U‖ ≤ 1 := by
  have hmul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- Tensoring a matrix with the identity matrix on the right does not increase its spectral norm. -/
theorem l2_opNorm_kronecker_one_le {d' : Type*} [Fintype d'] [DecidableEq d']
    (A : Matrix d d ℂ) :
    ‖A ⊗ₖ (1 : Matrix d' d' ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := d × d') (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix d' d' ℂ)) v‖ ^ 2 ≤
      (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let vj : EuclideanSpace ℂ d := WithLp.toLp 2 fun i => v.ofLp (i, j)
    have hmul : ∀ i : d,
        ((A ⊗ₖ (1 : Matrix d' d' ℂ)) *ᵥ v.ofLp) (i, j) = (A *ᵥ vj.ofLp) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type_right, vj]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hj']
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hstep :
        ∑ i : d, ‖((A ⊗ₖ (1 : Matrix d' d' ℂ)) *ᵥ v.ofLp) (i, j)‖ ^ 2 =
          ‖(EuclideanSpace.equiv d ℂ).symm (A *ᵥ vj.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmul i]
      rfl
    have hle := A.l2_opNorm_mulVec vj
    have hsq' : ‖(EuclideanSpace.equiv d ℂ).symm (A *ᵥ vj.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖vj‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [← hstep, mul_pow, EuclideanSpace.norm_sq_eq] at hsq'
    exact hsq'
  have h0 : 0 ≤ ‖A‖ * ‖v‖ := mul_nonneg (norm_nonneg A) (norm_nonneg v)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := d × d') (𝕜 := ℂ)
      (A ⊗ₖ (1 : Matrix d' d' ℂ)) v), h0, hsq]

/-- For a positive semidefinite matrix `H` and any matrix `M`, the real trace pairing
`Re tr(M * H)` is bounded by `‖M‖ * Re tr(H)`. -/
private theorem re_trace_mul_le_opNorm_mul_re_trace_of_posSemidef
    (M H : Matrix d d ℂ) (hH : H.PosSemidef) :
    (M * H).trace.re ≤ ‖M‖ * H.trace.re := by
  let U : Matrix d d ℂ := hH.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup d ℂ := hH.isHermitian.eigenvectorUnitary.2
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hU
  let lam : d → ℝ := hH.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hH.eigenvalues_nonneg
  have hspec : H = U * Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.isHermitian.spectral_theorem
  let N : Matrix d d ℂ := Uᴴ * M * U
  have hN : ‖N‖ ≤ ‖M‖ := by
    calc
      ‖N‖ = ‖Uᴴ * M * U‖ := rfl
      _ ≤ ‖Uᴴ * M‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖M‖) * ‖U‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖M‖) * 1 := by
        gcongr
        · exact l2_opNorm_unitary_le_one hUstar
        · exact l2_opNorm_unitary_le_one hU
      _ = ‖M‖ := by ring
  have htr : (M * H).trace = (N * Matrix.diagonal (Complex.ofReal ∘ lam)).trace := by
    rw [hspec]
    calc
      (M * (U * Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ)).trace
          = ((M * (U * Matrix.diagonal (Complex.ofReal ∘ lam))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (M * (U * Matrix.diagonal (Complex.ofReal ∘ lam)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (N * Matrix.diagonal (Complex.ofReal ∘ lam)).trace := by
            simp only [N, Matrix.mul_assoc]
  have htr_re : (M * H).trace.re = ∑ i : d, (N i i).re * lam i := by
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hHtr : H.trace.re = ∑ i : d, lam i := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues]
    simp [lam]
  rw [htr_re, hHtr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (N i i).re ≤ ‖N i i‖ := Complex.re_le_norm (N i i)
  have h2 : ‖N i i‖ ≤ ‖N‖ := Matrix.norm_apply_le_l2_opNorm N i i
  exact mul_le_mul_of_nonneg_right (h1.trans (h2.trans hN)) (hlam i)

/-- Schatten Hölder inequality: `‖A * B‖₁ ≤ ‖A‖ * ‖B‖₁`. -/
theorem traceNorm_mul_le_opNorm_mul_traceNorm (A B : Matrix d d ℂ) :
    (A * B).traceNorm ≤ ‖A‖ * B.traceNorm := by
  obtain ⟨U, hU, hUeq, _⟩ := (A * B).traceNorm_eq_max_re_trace
  obtain ⟨W, hW, hWB⟩ := B.exists_unitary_polar
  let H : Matrix d d ℂ := CFC.sqrt (Bᴴ * B)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))
  have hHtr : H.trace.re = B.traceNorm := rfl
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hU
  have hMnorm : ‖Uᴴ * A * W‖ ≤ ‖A‖ := by
    calc
      ‖Uᴴ * A * W‖ ≤ ‖Uᴴ * A‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖A‖) * ‖W‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := by
        gcongr
        · exact l2_opNorm_unitary_le_one hUstar
        · exact l2_opNorm_unitary_le_one hW
      _ = ‖A‖ := by ring
  calc
    (A * B).traceNorm = (Uᴴ * (A * B)).trace.re := hUeq.symm
    _ = ((Uᴴ * A * W) * H).trace.re := by
      rw [← hWB]
      simp only [H, Matrix.mul_assoc]
    _ ≤ ‖Uᴴ * A * W‖ * H.trace.re :=
      re_trace_mul_le_opNorm_mul_re_trace_of_posSemidef _ _ hH
    _ ≤ ‖A‖ * H.trace.re :=
      mul_le_mul_of_nonneg_right hMnorm (hHtr.symm ▸ Matrix.traceNorm_nonneg B)
    _ = ‖A‖ * B.traceNorm := by rw [hHtr]

/-- Schatten Hölder inequality on the right: `‖A * B‖₁ ≤ ‖A‖₁ * ‖B‖`. -/
theorem traceNorm_mul_le_traceNorm_mul_opNorm (A B : Matrix d d ℂ) :
    (A * B).traceNorm ≤ A.traceNorm * ‖B‖ := by
  calc
    (A * B).traceNorm = (A * B)ᴴ.traceNorm := (Matrix.traceNorm_conjTranspose _).symm
    _ = (Bᴴ * Aᴴ).traceNorm := by rw [Matrix.conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * Aᴴ.traceNorm := traceNorm_mul_le_opNorm_mul_traceNorm Bᴴ Aᴴ
    _ = A.traceNorm * ‖B‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, Matrix.traceNorm_conjTranspose, mul_comm]

/-- Spectral norm is bounded above by the trace norm: `‖A‖ ≤ ‖A‖₁`. -/
theorem l2_opNorm_le_traceNorm (A : Matrix d d ℂ) : ‖A‖ ≤ A.traceNorm := by
  obtain ⟨W, hW, hWA⟩ := A.exists_unitary_polar
  let H : Matrix d d ℂ := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hHtr : H.trace.re = A.traceNorm := rfl
  let U : Matrix d d ℂ := hH.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup d ℂ := hH.isHermitian.eigenvectorUnitary.2
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hU
  let lam : d → ℝ := hH.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hH.eigenvalues_nonneg
  have hspec : H = U * Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.isHermitian.spectral_theorem
  have hdiag : ‖Matrix.diagonal (Complex.ofReal ∘ lam)‖ ≤ ∑ i : d, lam i := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hlam i)).mpr fun i => ?_
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (hlam i)]
    exact Finset.single_le_sum (fun j _ => hlam j) (Finset.mem_univ i)
  have hHnorm : ‖H‖ ≤ H.trace.re := by
    rw [hH.isHermitian.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum]
    have hsum0 : 0 ≤ ∑ i : d, lam i := Finset.sum_nonneg fun i _ => hlam i
    have hUn : ‖U‖ ≤ 1 := l2_opNorm_unitary_le_one hU
    have hUsn : ‖Uᴴ‖ ≤ 1 := l2_opNorm_unitary_le_one hUstar
    conv_lhs => rw [hspec]
    calc
      ‖U * Matrix.diagonal (Complex.ofReal ∘ lam) * Uᴴ‖
          ≤ ‖U * Matrix.diagonal (Complex.ofReal ∘ lam)‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖Matrix.diagonal (Complex.ofReal ∘ lam)‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * (∑ i : d, lam i)) * 1 := by
        gcongr
      _ = ∑ i : d, lam i := by ring
  calc
    ‖A‖ = ‖W * H‖ := by rw [← hWA]
    _ ≤ ‖W‖ * ‖H‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * H.trace.re := by
      gcongr
      exact l2_opNorm_unitary_le_one hW
    _ = A.traceNorm := by rw [one_mul, hHtr]

/-- Triangle inequality for finite sums in the trace norm. -/
theorem traceNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix d d ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- If `H` is Hermitian and `t ∈ ℝ`, then `exp (-i t H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup d ℂ := by
  let A : Matrix d d ℂ := (-Complex.I * (t : ℂ)) • H
  have hA : Aᴴ = -A := by
    simp [A, Matrix.conjTranspose_smul, hH.eq]
  have hcomm : Commute Aᴴ A := by
    rw [hA]
    exact Commute.neg_left rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1
  rw [← Matrix.exp_conjTranspose, ← Matrix.exp_add_of_commute Aᴴ A hcomm, hA,
    neg_add_cancel, NormedSpace.exp_zero]

end MatrixNorms

/-! ### Unitary channels, tensor extension, and the diamond norm -/

section TensorId

variable {d : Type*}

/-- Tensor extension `ℰ ⊗ 𝟙` of a linear map `ℰ` on `Matrix d d ℂ` to bipartite matrices
on `d × d`. -/
noncomputable def tensorId (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    Matrix (d × d) (d × d) ℂ →ₗ[ℂ] Matrix (d × d) (d × d) ℂ where
  toFun Y i j := ℰ (Matrix.of fun i₁ j₁ => Y (i₁, i.2) (j₁, j.2)) i.1 j.1
  map_add' Y₁ Y₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hmat :
        (Matrix.of fun a b => (Y₁ + Y₂) (a, i₂) (b, j₂)) =
          (Matrix.of fun a b => Y₁ (a, i₂) (b, j₂)) +
            (Matrix.of fun a b => Y₂ (a, i₂) (b, j₂)) := by
      ext a b; rfl
    change ℰ (Matrix.of fun a b => (Y₁ + Y₂) (a, i₂) (b, j₂)) i₁ j₁ =
      ℰ (Matrix.of fun a b => Y₁ (a, i₂) (b, j₂)) i₁ j₁ +
        ℰ (Matrix.of fun a b => Y₂ (a, i₂) (b, j₂)) i₁ j₁
    rw [hmat, map_add, Matrix.add_apply]
  map_smul' c Y := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hmat :
        (Matrix.of fun a b => (c • Y) (a, i₂) (b, j₂)) =
          c • (Matrix.of fun a b => Y (a, i₂) (b, j₂)) := by
      ext a b; rfl
    change ℰ (Matrix.of fun a b => (c • Y) (a, i₂) (b, j₂)) i₁ j₁ =
      c * ℰ (Matrix.of fun a b => Y (a, i₂) (b, j₂)) i₁ j₁
    rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- Evaluation formula for `tensorId`. -/
theorem tensorId_apply (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (Y : Matrix (d × d) (d × d) ℂ) (i j : d × d) :
    tensorId ℰ Y i j = ℰ (Matrix.of fun i₁ j₁ => Y (i₁, i.2) (j₁, j.2)) i.1 j.1 := by
  rfl

/-- `tensorId` preserves the identity map. -/
theorem tensorId_one : tensorId (1 : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) = 1 := by
  ext Y ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- `tensorId` preserves composition of linear maps. -/
theorem tensorId_mul (ℰ₁ ℰ₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    tensorId (ℰ₁ * ℰ₂) = tensorId ℰ₁ * tensorId ℰ₂ := by
  ext Y ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- `tensorId` preserves addition of linear maps. -/
theorem tensorId_add (ℰ₁ ℰ₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    tensorId (ℰ₁ + ℰ₂) = tensorId ℰ₁ + tensorId ℰ₂ := by
  ext Y ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- `tensorId` preserves subtraction of linear maps. -/
theorem tensorId_sub (ℰ₁ ℰ₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    tensorId (ℰ₁ - ℰ₂) = tensorId ℰ₁ - tensorId ℰ₂ := by
  ext Y ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- `tensorId` preserves scalar multiplication of linear maps. -/
theorem tensorId_smul (c : ℂ) (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    tensorId (c • ℰ) = c • tensorId ℰ := by
  ext Y ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- `tensorId` preserves finite sums of linear maps. -/
theorem tensorId_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    tensorId (∑ i ∈ s, f i) = ∑ i ∈ s, tensorId (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext Y ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [tensorId_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorId_add, ih]

/-- `tensorId` preserves powers of linear maps. -/
theorem tensorId_pow (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (r : ℕ) :
    tensorId (ℰ ^ r) = (tensorId ℰ) ^ r := by
  induction r with
  | zero => exact tensorId_one
  | succ r ih => rw [pow_succ, pow_succ, tensorId_mul, ih]

end TensorId

section DiamondNorm

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The unitary conjugation channel `ρ ↦ U * ρ * Uᴴ` associated with a matrix `U`,
reusing `Cslib.Quantum.densityConj`. -/
public noncomputable abbrev unitaryChannel (U : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  Cslib.Quantum.densityConj U

/-- The conjugation channel of the identity matrix is the identity channel. -/
theorem unitaryChannel_one : unitaryChannel (1 : Matrix d d ℂ) = 1 := by
  ext ρ i j
  simp [unitaryChannel, Cslib.Quantum.densityConj_one]

omit [DecidableEq d] in
/-- Composition of conjugation channels corresponds to matrix multiplication. -/
theorem unitaryChannel_mul (U V : Matrix d d ℂ) :
    unitaryChannel (U * V) = unitaryChannel U * unitaryChannel V := by
  ext ρ i j
  simp [unitaryChannel, mul_apply_eq_comp, Cslib.Quantum.densityConj_mul]

/-- The `n`-fold power of a conjugation channel equals the conjugation channel of `U ^ n`. -/
theorem unitaryChannel_pow (U : Matrix d d ℂ) (n : ℕ) :
    unitaryChannel U ^ n = unitaryChannel (U ^ n) := by
  induction n with
  | zero => exact unitaryChannel_one.symm
  | succ n ih => rw [pow_succ', pow_succ', ih, unitaryChannel_mul]

/-- Action of `tensorId (unitaryChannel U)` as conjugation by `U ⊗ₖ 1`. -/
theorem tensorId_unitaryChannel (U : Matrix d d ℂ) (Y : Matrix (d × d) (d × d) ℂ) :
    tensorId (unitaryChannel U) Y =
      (U ⊗ₖ (1 : Matrix d d ℂ)) * Y * (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [tensorId_apply, unitaryChannel, Cslib.Quantum.densityConj_apply,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  symm
  rw [Finset.sum_eq_single j₂]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one]
    symm
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    congr 1
    symm
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single i₂]
    · symm
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      simp [Matrix.kroneckerMap_apply]
    · intro a₂ _ ha₂
      refine Finset.sum_eq_zero fun a₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm ha₂]
    · intro hi₂
      exact absurd (Finset.mem_univ i₂) hi₂
  · intro b₂ _ hb₂
    refine Finset.sum_eq_zero fun b₁ _ => ?_
    simp [Matrix.kroneckerMap_apply, hb₂]
  · intro hj₂
    exact absurd (Finset.mem_univ j₂) hj₂

/-- The diamond norm `‖ℰ‖_◇ = sup {‖(ℰ ⊗ 𝟙)(Y)‖₁ | ‖Y‖₁ ≤ 1}` of a linear map on matrices. -/
noncomputable def diamondNorm (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : ℝ :=
  sSup { r : ℝ | ∃ Y : Matrix (d × d) (d × d) ℂ, Y.traceNorm ≤ 1 ∧ (tensorId ℰ Y).traceNorm = r }

/-- Every linear superoperator is bounded on the trace-norm unit ball. -/
private theorem bddAbove_diamondNormSet (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    BddAbove
      { r : ℝ |
        ∃ Y : Matrix (d × d) (d × d) ℂ, Y.traceNorm ≤ 1 ∧ (tensorId ℰ Y).traceNorm = r } := by
  refine ⟨∑ p : (d × d) × (d × d), (tensorId ℰ (Matrix.single p.1 p.2 1)).traceNorm, ?_⟩
  rintro r ⟨Y, hY, rfl⟩
  have hYexp : Y = ∑ p : (d × d) × (d × d), Y p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp
      have : ¬(p.1 = i ∧ p.2 = j) := by
        rintro ⟨rfl, rfl⟩
        exact hp rfl
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ (i, j)) h
  have hmap : tensorId ℰ Y =
      ∑ p : (d × d) × (d × d), Y p.1 p.2 • tensorId ℰ (Matrix.single p.1 p.2 1) := by
    conv_lhs => rw [hYexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => map_smul _ _ _
  rw [hmap]
  refine (traceNorm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Matrix.traceNorm_smul]
  have hentry : ‖Y p.1 p.2‖ ≤ 1 :=
    (Matrix.norm_apply_le_l2_opNorm Y p.1 p.2).trans ((l2_opNorm_le_traceNorm Y).trans hY)
  calc
    ‖Y p.1 p.2‖ * (tensorId ℰ (Matrix.single p.1 p.2 1)).traceNorm
        ≤ 1 * (tensorId ℰ (Matrix.single p.1 p.2 1)).traceNorm :=
          mul_le_mul_of_nonneg_right hentry (Matrix.traceNorm_nonneg _)
    _ = (tensorId ℰ (Matrix.single p.1 p.2 1)).traceNorm := one_mul _

/-- The diamond norm is nonnegative. -/
theorem diamondNorm_nonneg (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : 0 ≤ diamondNorm ℰ := by
  refine le_csSup_of_le (bddAbove_diamondNormSet ℰ) ?_ (Matrix.traceNorm_nonneg (tensorId ℰ 0))
  exact ⟨0, by simp [Matrix.traceNorm_zero], rfl⟩

/-- Upper-bound characterization of the diamond norm. -/
theorem diamondNorm_le_iff {ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ} {C : ℝ} :
    diamondNorm ℰ ≤ C ↔
      ∀ Y : Matrix (d × d) (d × d) ℂ, Y.traceNorm ≤ 1 → (tensorId ℰ Y).traceNorm ≤ C := by
  constructor
  · intro h Y hY
    exact le_trans (le_csSup (bddAbove_diamondNormSet ℰ) ⟨Y, hY, rfl⟩) h
  · intro h
    refine csSup_le ⟨0, ⟨0, by simp [Matrix.traceNorm_zero], by simp [Matrix.traceNorm_zero]⟩⟩ ?_
    rintro r ⟨Y, hY, rfl⟩
    exact h Y hY

/-- Scaling bound `‖(ℰ ⊗ 𝟙)(Y)‖₁ ≤ ‖ℰ‖_◇ * ‖Y‖₁` for all bipartite matrices `Y`. -/
theorem traceNorm_tensorId_le_diamondNorm_mul (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (Y : Matrix (d × d) (d × d) ℂ) :
    (tensorId ℰ Y).traceNorm ≤ diamondNorm ℰ * Y.traceNorm := by
  by_cases hY : Y.traceNorm = 0
  · have hY0 : Y = 0 := (Matrix.traceNorm_eq_zero_iff Y).mp hY
    simp [hY0, Matrix.traceNorm_zero]
  · have hpos : 0 < Y.traceNorm := lt_of_le_of_ne (Matrix.traceNorm_nonneg Y) (Ne.symm hY)
    let Z : Matrix (d × d) (d × d) ℂ := ((Y.traceNorm : ℂ)⁻¹) • Y
    have hZ : Z.traceNorm ≤ 1 := by
      rw [Matrix.traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    have hbound := (diamondNorm_le_iff (ℰ := ℰ)).mp le_rfl Z hZ
    rw [map_smul, Matrix.traceNorm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hpos.le] at hbound
    exact ((inv_mul_le_iff₀ hpos).mp hbound).trans_eq (mul_comm _ _)

/-- Triangle inequality for the diamond norm. -/
theorem diamondNorm_add_le (ℰ₁ ℰ₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    diamondNorm (ℰ₁ + ℰ₂) ≤ diamondNorm ℰ₁ + diamondNorm ℰ₂ := by
  refine diamondNorm_le_iff.mpr fun Y hY => ?_
  rw [tensorId_add, LinearMap.add_apply]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact diamondNorm_le_iff.mp le_rfl Y hY
  · exact diamondNorm_le_iff.mp le_rfl Y hY

/-- Symmetry of the diamond norm under negation. -/
theorem diamondNorm_neg (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    diamondNorm (-ℰ) = diamondNorm ℰ := by
  have hle : ∀ Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ, diamondNorm (-Φ) ≤ diamondNorm Φ := fun Φ => by
    refine diamondNorm_le_iff.mpr fun Y hY => ?_
    have hneg : tensorId (-Φ) Y = -(tensorId Φ Y) := by
      have := tensorId_smul (-1 : ℂ) Φ
      simpa using congrArg (fun L => L Y) this
    rw [hneg, Matrix.traceNorm_neg]
    exact diamondNorm_le_iff.mp le_rfl Y hY
  exact le_antisymm (hle ℰ) (by simpa using hle (-ℰ))

/-- Symmetry of the diamond-norm distance: `‖ℰ₁ - ℰ₂‖_◇ = ‖ℰ₂ - ℰ₁‖_◇`. -/
theorem diamondNorm_sub_comm (ℰ₁ ℰ₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    diamondNorm (ℰ₁ - ℰ₂) = diamondNorm (ℰ₂ - ℰ₁) := by
  rw [← neg_sub ℰ₁ ℰ₂, diamondNorm_neg]

/-- Submultiplicativity of the diamond norm under composition. -/
theorem diamondNorm_mul_le (ℰ₁ ℰ₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    diamondNorm (ℰ₁ * ℰ₂) ≤ diamondNorm ℰ₁ * diamondNorm ℰ₂ := by
  refine diamondNorm_le_iff.mpr fun Y hY => ?_
  rw [tensorId_mul, mul_apply_eq_comp]
  calc
    (tensorId ℰ₁ (tensorId ℰ₂ Y)).traceNorm
        ≤ diamondNorm ℰ₁ * (tensorId ℰ₂ Y).traceNorm :=
          traceNorm_tensorId_le_diamondNorm_mul ℰ₁ _
    _ ≤ diamondNorm ℰ₁ * diamondNorm ℰ₂ :=
          mul_le_mul_of_nonneg_left
            (diamondNorm_le_iff.mp le_rfl Y hY)
            (diamondNorm_nonneg ℰ₁)

/-- Every unitary channel has diamond norm at most `1`. -/
theorem diamondNorm_unitaryChannel_le_one {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    diamondNorm (unitaryChannel U) ≤ 1 := by
  refine diamondNorm_le_iff.mpr fun Y hY => ?_
  rw [tensorId_unitaryChannel]
  have hnorm : ‖U ⊗ₖ (1 : Matrix d d ℂ)‖ ≤ 1 :=
    (l2_opNorm_kronecker_one_le U).trans (l2_opNorm_unitary_le_one hU)
  calc
    ((U ⊗ₖ (1 : Matrix d d ℂ)) * Y * (U ⊗ₖ (1 : Matrix d d ℂ))ᴴ).traceNorm
        ≤ ((U ⊗ₖ (1 : Matrix d d ℂ)) * Y).traceNorm * ‖(U ⊗ₖ (1 : Matrix d d ℂ))ᴴ‖ :=
          traceNorm_mul_le_traceNorm_mul_opNorm _ _
    _ ≤ (‖U ⊗ₖ (1 : Matrix d d ℂ)‖ * Y.traceNorm) * ‖U ⊗ₖ (1 : Matrix d d ℂ)‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
      exact traceNorm_mul_le_opNorm_mul_traceNorm _ _
    _ ≤ (1 * 1) * 1 := by
      have h0 : 0 ≤ Y.traceNorm := Matrix.traceNorm_nonneg Y
      gcongr
    _ = 1 := by ring

/-- Every convex combination of unitary channels has diamond norm at most `1`. -/
theorem diamondNorm_convexComb_unitaryChannel_le_one {ι : Type*} {s : Finset ι}
    {U : ι → Matrix d d ℂ} (hU : ∀ j ∈ s, U j ∈ Matrix.unitaryGroup d ℂ)
    {p : ι → ℝ} (hp : ∀ j ∈ s, 0 ≤ p j) (hsum : ∑ j ∈ s, p j = 1) :
    diamondNorm (∑ j ∈ s, (p j : ℂ) • unitaryChannel (U j)) ≤ 1 := by
  refine diamondNorm_le_iff.mpr fun Y hY => ?_
  rw [tensorId_sum, LinearMap.sum_apply]
  refine (traceNorm_sum_le s _).trans ?_
  calc
    ∑ j ∈ s, (tensorId ((p j : ℂ) • unitaryChannel (U j)) Y).traceNorm
        = ∑ j ∈ s, p j * (tensorId (unitaryChannel (U j)) Y).traceNorm := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [tensorId_smul, LinearMap.smul_apply, Matrix.traceNorm_smul,
            Complex.norm_real, Real.norm_of_nonneg (hp j hj)]
    _ ≤ ∑ j ∈ s, p j * 1 := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_left
            (diamondNorm_le_iff.mp (diamondNorm_unitaryChannel_le_one (hU j hj)) Y hY)
            (hp j hj)
    _ = 1 := by simp [hsum]

/-- Subadditivity of the diamond-norm distance under `r`-fold channel composition. -/
theorem diamondNorm_pow_sub_pow_le {ℰ₁ ℰ₂ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (h₁ : diamondNorm ℰ₁ ≤ 1) (h₂ : diamondNorm ℰ₂ ≤ 1) (r : ℕ) :
    diamondNorm (ℰ₁ ^ r - ℰ₂ ^ r) ≤ (r : ℝ) * diamondNorm (ℰ₁ - ℰ₂) := by
  have hpow₂ : ∀ k : ℕ, diamondNorm (ℰ₂ ^ k) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      refine diamondNorm_le_iff.mpr fun Y hY => ?_
      rw [pow_zero, tensorId_one]
      exact hY
    | succ k ih =>
      rw [pow_succ]
      calc
        diamondNorm (ℰ₂ ^ k * ℰ₂) ≤ diamondNorm (ℰ₂ ^ k) * diamondNorm ℰ₂ :=
          diamondNorm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ih h₂ (diamondNorm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, Nat.cast_zero, zero_mul]
    refine diamondNorm_le_iff.mpr fun Y _ => ?_
    have h0 : tensorId (0 : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) Y = 0 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      rfl
    rw [h0, Matrix.traceNorm_zero]
  | succ r ih =>
    have hsplit : ℰ₁ ^ (r + 1) - ℰ₂ ^ (r + 1) =
        ℰ₁ * (ℰ₁ ^ r - ℰ₂ ^ r) + (ℰ₁ - ℰ₂) * ℰ₂ ^ r := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul, sub_add_sub_cancel]
    rw [hsplit]
    have hnn₁ : 0 ≤ diamondNorm (ℰ₁ ^ r - ℰ₂ ^ r) := diamondNorm_nonneg _
    have hnn₂ : 0 ≤ diamondNorm (ℰ₁ - ℰ₂) := diamondNorm_nonneg _
    calc
      diamondNorm (ℰ₁ * (ℰ₁ ^ r - ℰ₂ ^ r) + (ℰ₁ - ℰ₂) * ℰ₂ ^ r)
          ≤ diamondNorm (ℰ₁ * (ℰ₁ ^ r - ℰ₂ ^ r)) + diamondNorm ((ℰ₁ - ℰ₂) * ℰ₂ ^ r) :=
            diamondNorm_add_le _ _
      _ ≤ diamondNorm ℰ₁ * diamondNorm (ℰ₁ ^ r - ℰ₂ ^ r) +
            diamondNorm (ℰ₁ - ℰ₂) * diamondNorm (ℰ₂ ^ r) :=
            add_le_add (diamondNorm_mul_le _ _) (diamondNorm_mul_le _ _)
      _ ≤ 1 * ((r : ℝ) * diamondNorm (ℰ₁ - ℰ₂)) + diamondNorm (ℰ₁ - ℰ₂) * 1 := by
            have := hpow₂ r
            gcongr
      _ = ((r + 1 : ℕ) : ℝ) * diamondNorm (ℰ₁ - ℰ₂) := by
            push_cast
            ring

/-- Diamond-norm distance between two unitary channels is at most twice the spectral-norm
distance between their unitaries (Berry et al. 2015, Lemma 7). -/
theorem diamondNorm_unitaryChannel_sub_le {U V : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) (hV : V ∈ Matrix.unitaryGroup d ℂ) :
    diamondNorm (unitaryChannel U - unitaryChannel V) ≤ 2 * ‖U - V‖ := by
  refine diamondNorm_le_iff.mpr fun Y hY => ?_
  rw [tensorId_sub, LinearMap.sub_apply, tensorId_unitaryChannel, tensorId_unitaryChannel]
  let Ut := U ⊗ₖ (1 : Matrix d d ℂ)
  let Vt := V ⊗ₖ (1 : Matrix d d ℂ)
  have hdecomp : Ut * Y * Utᴴ - Vt * Y * Vtᴴ =
      (Ut - Vt) * Y * Utᴴ + Vt * Y * (Ut - Vt)ᴴ := by
    simp only [sub_mul, mul_sub, Matrix.conjTranspose_sub]
    abel
  have hsub : Ut - Vt = (U - V) ⊗ₖ (1 : Matrix d d ℂ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Ut, Vt, Matrix.kroneckerMap_apply, sub_mul]
  have hnorm_sub : ‖Ut - Vt‖ ≤ ‖U - V‖ := by
    rw [hsub]
    exact l2_opNorm_kronecker_one_le (U - V)
  have hnormU : ‖Ut‖ ≤ 1 := (l2_opNorm_kronecker_one_le U).trans (l2_opNorm_unitary_le_one hU)
  have hnormV : ‖Vt‖ ≤ 1 := (l2_opNorm_kronecker_one_le V).trans (l2_opNorm_unitary_le_one hV)
  rw [hdecomp]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  have h1 : ((Ut - Vt) * Y * Utᴴ).traceNorm ≤ ‖U - V‖ := by
    calc
      ((Ut - Vt) * Y * Utᴴ).traceNorm
          ≤ ((Ut - Vt) * Y).traceNorm * ‖Utᴴ‖ := traceNorm_mul_le_traceNorm_mul_opNorm _ _
      _ ≤ (‖Ut - Vt‖ * Y.traceNorm) * ‖Ut‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        exact traceNorm_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ (‖U - V‖ * 1) * 1 := by
        have h0 : 0 ≤ Y.traceNorm := Matrix.traceNorm_nonneg Y
        gcongr
      _ = ‖U - V‖ := by ring
  have h2 : (Vt * Y * (Ut - Vt)ᴴ).traceNorm ≤ ‖U - V‖ := by
    calc
      (Vt * Y * (Ut - Vt)ᴴ).traceNorm
          ≤ (Vt * Y).traceNorm * ‖(Ut - Vt)ᴴ‖ := traceNorm_mul_le_traceNorm_mul_opNorm _ _
      _ ≤ (‖Vt‖ * Y.traceNorm) * ‖Ut - Vt‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        exact traceNorm_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ (1 * 1) * ‖U - V‖ := by
        have h0 : 0 ≤ Y.traceNorm := Matrix.traceNorm_nonneg Y
        gcongr
      _ = ‖U - V‖ := by ring
  linarith

/-! ### Lemma 1: Mixing lemma (`lem:mix`) -/

/-- **Lemma 1 (Mixing lemma, `lem:mix`)** of Childs–Ostrander–Su (`arXiv:1805.08385`, after
Campbell 2017 and Hastings 2017).

Given a unitary matrix `V`, a finite collection of matrices `{U_j}_{j ∈ s}`, and nonnegative weights
`{p_j}_{j ∈ s}` with `∑_{j ∈ s} p_j = 1`, if `‖U_j - V‖ ≤ a` for all `j ∈ s` and
`‖(∑_{j ∈ s} p_j U_j) - V‖ ≤ b`, then the average channel `ℰ := ∑_{j ∈ s} p_j 𝒰_j` satisfies
`‖ℰ - 𝒱‖_◇ ≤ a ^ 2 + 2 * b`.

Note: unitarity of `U_j` is not required for this inequality (it generalizes `lem:mix` to
arbitrary matrices `U_j` and nonnegative weights `p_j ≥ 0`). -/
theorem mixing_lemma {ι : Type*} {s : Finset ι}
    {V : Matrix d d ℂ} (hV : V ∈ Matrix.unitaryGroup d ℂ)
    {U : ι → Matrix d d ℂ}
    {p : ι → ℝ} (hp : ∀ j ∈ s, 0 ≤ p j) (hsum : ∑ j ∈ s, p j = 1)
    {a b : ℝ} (ha : ∀ j ∈ s, ‖U j - V‖ ≤ a)
    (hb : ‖(∑ j ∈ s, (p j : ℂ) • U j) - V‖ ≤ b) :
    diamondNorm ((∑ j ∈ s, (p j : ℂ) • unitaryChannel (U j)) - unitaryChannel V) ≤
      a ^ 2 + 2 * b := by
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) hb
  have ha0 : 0 ≤ a := by
    by_contra hlt
    push Not at hlt
    have hsne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum
    obtain ⟨j, hj⟩ := hsne
    linarith [norm_nonneg (U j - V), ha j hj]
  refine diamondNorm_le_iff.mpr fun Y hY => ?_
  let Vt : Matrix (d × d) (d × d) ℂ := V ⊗ₖ (1 : Matrix d d ℂ)
  let E : ι → Matrix d d ℂ := fun j => U j - V
  let Ebar : Matrix d d ℂ := (∑ j ∈ s, (p j : ℂ) • U j) - V
  let Et : ι → Matrix (d × d) (d × d) ℂ := fun j => E j ⊗ₖ (1 : Matrix d d ℂ)
  let Ebart : Matrix (d × d) (d × d) ℂ := Ebar ⊗ₖ (1 : Matrix d d ℂ)
  have hsumC : (∑ j ∈ s, (p j : ℂ)) = 1 := by
    exact_mod_cast hsum
  have hEbar_eq : Ebar = ∑ j ∈ s, (p j : ℂ) • E j := by
    simp only [Ebar, E, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsumC, one_smul]
  have hEbarts : Ebart = ∑ j ∈ s, (p j : ℂ) • Et j := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Ebart, Et, hEbar_eq, Matrix.kroneckerMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  have hdiff :
      tensorId ((∑ j ∈ s, (p j : ℂ) • unitaryChannel (U j)) - unitaryChannel V) Y =
        Ebart * Y * Vtᴴ + Vt * Y * Ebartᴴ +
          ∑ j ∈ s, (p j : ℂ) • (Et j * Y * (Et j)ᴴ) := by
    rw [tensorId_sub, LinearMap.sub_apply, tensorId_sum, LinearMap.sum_apply,
      tensorId_unitaryChannel]
    have hVsplit : Vt * Y * Vtᴴ = ∑ j ∈ s, (p j : ℂ) • (Vt * Y * Vtᴴ) := by
      rw [← Finset.sum_smul, hsumC, one_smul]
    conv_lhs => rw [hVsplit]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ s,
        tensorId ((p j : ℂ) • unitaryChannel (U j)) Y - (p j : ℂ) • (Vt * Y * Vtᴴ) =
          (p j : ℂ) • (Et j * Y * Vtᴴ) + (p j : ℂ) • (Vt * Y * (Et j)ᴴ) +
            (p j : ℂ) • (Et j * Y * (Et j)ᴴ) := by
      intro j _
      rw [tensorId_smul, LinearMap.smul_apply, tensorId_unitaryChannel, ← smul_sub]
      have hUeq : U j ⊗ₖ (1 : Matrix d d ℂ) = Vt + Et j := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp [Vt, Et, E, Matrix.kroneckerMap_apply, sub_mul]
      rw [hUeq, Matrix.conjTranspose_add]
      have halg : (Vt + Et j) * Y * (Vtᴴ + (Et j)ᴴ) - Vt * Y * Vtᴴ =
          Et j * Y * Vtᴴ + Vt * Y * (Et j)ᴴ + Et j * Y * (Et j)ᴴ := by
        simp only [add_mul, mul_add]
        abel
      rw [halg, smul_add, smul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ s, (p j : ℂ) • (Et j * Y * Vtᴴ)) = Ebart * Y * Vtᴴ := by
      rw [hEbarts, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by simp
    have h2 : (∑ j ∈ s, (p j : ℂ) • (Vt * Y * (Et j)ᴴ)) = Vt * Y * Ebartᴴ := by
      rw [hEbarts, Matrix.conjTranspose_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul]
    rw [h1, h2]
  have hnormV : ‖Vt‖ ≤ 1 := (l2_opNorm_kronecker_one_le V).trans (l2_opNorm_unitary_le_one hV)
  have hnormEbar : ‖Ebart‖ ≤ b := (l2_opNorm_kronecker_one_le Ebar).trans hb
  have hnormE : ∀ j ∈ s, ‖Et j‖ ≤ a := fun j hj =>
    (l2_opNorm_kronecker_one_le (E j)).trans (ha j hj)
  have hY0 : 0 ≤ Y.traceNorm := Matrix.traceNorm_nonneg Y
  have hbound1 : (Ebart * Y * Vtᴴ).traceNorm ≤ b := by
    calc
      (Ebart * Y * Vtᴴ).traceNorm
          ≤ (Ebart * Y).traceNorm * ‖Vtᴴ‖ := traceNorm_mul_le_traceNorm_mul_opNorm _ _
      _ ≤ (‖Ebart‖ * Y.traceNorm) * ‖Vt‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        exact traceNorm_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ (b * 1) * 1 := by gcongr
      _ = b := by ring
  have hbound2 : (Vt * Y * Ebartᴴ).traceNorm ≤ b := by
    calc
      (Vt * Y * Ebartᴴ).traceNorm
          ≤ (Vt * Y).traceNorm * ‖Ebartᴴ‖ := traceNorm_mul_le_traceNorm_mul_opNorm _ _
      _ ≤ (‖Vt‖ * Y.traceNorm) * ‖Ebart‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
        exact traceNorm_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ (1 * 1) * b := by gcongr
      _ = b := by ring
  have hbound3 : (∑ j ∈ s, (p j : ℂ) • (Et j * Y * (Et j)ᴴ)).traceNorm ≤ a ^ 2 := by
    refine (traceNorm_sum_le s _).trans ?_
    calc
      ∑ j ∈ s, ((p j : ℂ) • (Et j * Y * (Et j)ᴴ)).traceNorm
          = ∑ j ∈ s, p j * (Et j * Y * (Et j)ᴴ).traceNorm := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hp j hj)]
      _ ≤ ∑ j ∈ s, p j * a ^ 2 := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hp j hj)
            calc
              (Et j * Y * (Et j)ᴴ).traceNorm
                  ≤ (Et j * Y).traceNorm * ‖(Et j)ᴴ‖ :=
                    traceNorm_mul_le_traceNorm_mul_opNorm _ _
              _ ≤ (‖Et j‖ * Y.traceNorm) * ‖Et j‖ := by
                rw [Matrix.l2_opNorm_conjTranspose]
                gcongr
                exact traceNorm_mul_le_opNorm_mul_traceNorm _ _
              _ ≤ (a * 1) * a := by
                have := hnormE j hj
                gcongr
              _ = a ^ 2 := by ring
      _ = a ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  rw [hdiff]
  have htri :
      (Ebart * Y * Vtᴴ + Vt * Y * Ebartᴴ +
        ∑ j ∈ s, (p j : ℂ) • (Et j * Y * (Et j)ᴴ)).traceNorm ≤
      (Ebart * Y * Vtᴴ).traceNorm + (Vt * Y * Ebartᴴ).traceNorm +
        (∑ j ∈ s, (p j : ℂ) • (Et j * Y * (Et j)ᴴ)).traceNorm := by
    refine (Matrix.traceNorm_add_le _ _).trans ?_
    exact add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
  linarith

end DiamondNorm

end Papers.arxiv_1805_08385
