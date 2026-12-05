module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Rudi, Leonard Wossnig, Carlo
   Ciliberto, Andrea Rocchetto, Massimiliano Pontil, Simone Severini, "Approximating Hamiltonian
   dynamics with the Nyström method", arXiv:1804.02484, https://arxiv.org/abs/1804.02484, DOI:
   https://doi.org/10.22331/q-2020-02-20-234. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Nyström Hamiltonian Simulation (`arXiv:1804.02484`)

This module defines the shared mathematical objects used across Sections 2–6 of
Rudi, Wossnig, Ciliberto, Rocchetto, Pontil, and Severini,
*Approximating Hamiltonian dynamics with the Nyström method* (`arXiv:1804.02484`,
DOI `10.22331/q-2020-02-20-234`):

* Binary qubit index strings `QubitIdx n = Fin n → Bool` (size `2 ^ n`) and prefix sets
  `prefixSet` / marginal weights `prefixWeight` (Section 3, Definition `cond:row-search`,
  Eq. `norm_diag`).
* Frobenius norm `frobeniusNorm` paired with Mathlib's canonical spectral operator norm
  (`Matrix.Norms.L2Operator`) and true Hamiltonian time evolution `trueState` (`eq:true-state`).
* Canonical sampling distributions (`PMF`): Tang's vector sample access `vectorSamplePMF`
  (`def:Tang`), PSD diagonal sampling `psdDiagSamplePMF` (`eq:probabilities`), general Hermitian
  row-norm sampling `hermitianRowSamplePMF` (`def:our`, Section 5), and i.i.d. product sampling
  `iidSamplePMF` via `Cslib.Probability.PMF.pi`.
* PSD Nyström estimator `psdNystromH` (using `TauCeti`'s SVD-based `LinearMap.moorePenroseInverse`),
  truncated series operator `psdApproxOp`, Horner vector iteration `psdHornerVec`, approximate state
  `psdApproxState` (`eq:algo`), covariance operators `psdFactorC` / `psdEmpiricalC`, and
  largest-eigenvalue functional `maxEig` / `nystromBeta` (Section 4).
* General Hermitian rescaled subsampling matrix `hermitianSampleA`, truncated auxiliary series
  `hermitianFTrunc` / `hermitianGTrunc`, operator approximations `hermitianZTrunc` /
  `hermitianZExact`, and approximate state `hermitianApproxState` (`eq:algo-frob`, Section 5).
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_1804_02484

/-! ### Qubit index space and Frobenius norm -/

/-- The computational basis index set `{0, 1}^n` of cardinality `2 ^ n` for an `n`-qubit system
(`main.tex`, Section 3). -/
public abbrev QubitIdx (n : ℕ) : Type := Fin n → Bool

theorem card_qubitIdx (n : ℕ) : Fintype.card (QubitIdx n) = 2 ^ n := by
  simp [QubitIdx]

/-- The squared Frobenius norm `‖A‖_F^2 = ∑ i j, ‖A i j‖^2` of a complex matrix (`main.tex`,
Section 2). -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- The Frobenius norm `‖A‖_F = √(∑ i j, ‖A i j‖^2)` of a complex matrix (`main.tex`,
Section 2). -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

/-- The squared Euclidean norm `‖H_{:,i}‖^2 = ∑ j, ‖H j i‖^2` of column `i` of a matrix
(`main.tex`, Section 3, Definition `cond:row-search`). -/
noncomputable def colNormSq {m n : Type*} [Fintype m] (A : Matrix m n ℂ) (i : n) : ℝ :=
  ∑ j, ‖A j i‖ ^ 2

/-- Definitional sum expansion of `colNormSq`. -/
theorem colNormSq_eq {m n : Type*} [Fintype m] (A : Matrix m n ℂ) (i : n) :
    colNormSq A i = ∑ j, ‖A j i‖ ^ 2 := by
  rfl

theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

theorem colNormSq_nonneg {m n : Type*} [Fintype m] (A : Matrix m n ℂ) (i : n) :
    0 ≤ colNormSq A i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_colNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ∑ i, colNormSq A i = frobeniusNormSq A := by
  unfold colNormSq frobeniusNormSq
  exact Finset.sum_comm

theorem frobeniusNormSq_eq_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = (A * Aᴴ).trace.re := by
  unfold frobeniusNormSq
  exact (Matrix.re_trace_mul_conjTranspose_self (𝕜 := ℂ) A).symm

theorem frobeniusNormSq_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = (Aᴴ * A).trace.re := by
  rw [frobeniusNormSq_eq_trace_mul_conjTranspose, Matrix.trace_mul_comm]

theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  unfold frobeniusNormSq
  constructor
  · intro h
    ext i j
    have hi : ∑ j', ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)).mp h
        i (Finset.mem_univ i)
    have hj : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    simpa using hj
  · rintro rfl
    simp

theorem frobeniusNormSq_pos_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} :
    0 < frobeniusNormSq A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (frobeniusNormSq_nonneg A), ne_comm,
    ne_eq, frobeniusNormSq_eq_zero_iff]

theorem frobeniusNorm_pos_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} :
    0 < frobeniusNorm A ↔ A ≠ 0 := by
  unfold frobeniusNorm
  rw [Real.sqrt_pos, frobeniusNormSq_pos_iff]

theorem colNormSq_eq_zero_iff {m n : Type*} [Fintype m] {A : Matrix m n ℂ} {i : n} :
    colNormSq A i = 0 ↔ ∀ j, A j i = 0 := by
  unfold colNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

theorem opNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    ‖A‖ ≤ frobeniusNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
      frobeniusNormSq A * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : m, ‖∑ j : n, A i j * x.ofLp j‖ ^ 2 ≤
        (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
      intro i
      have h1 : ‖∑ j : n, A i j * x.ofLp j‖ ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
        (fun j => ‖A i j‖) (fun j => ‖x.ofLp j‖)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    calc
      ∑ i : m, ‖(((Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ
          LinearMap.toContinuousLinearMap) A) x).ofLp i‖ ^ 2
          = ∑ i : m, ‖∑ j : n, A i j * x.ofLp j‖ ^ 2 := by
            rfl
      _ ≤ ∑ i : m, (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hrow i
      _ = frobeniusNormSq A * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
            rw [← Finset.sum_mul, frobeniusNormSq]
  have hsq' : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
      (frobeniusNorm A * ‖x‖) ^ 2 := by
    rw [mul_pow, frobeniusNorm_sq]
    exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x))).mp hsq'

theorem frobeniusNormSq_le_card_mul_opNorm_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    frobeniusNormSq A ≤ (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by
  simpa [frobeniusNormSq] using Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq (𝕜 := ℂ) A

theorem opNorm_sq_le_frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 ≤ frobeniusNormSq A := by
  rw [← frobeniusNorm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_frobeniusNorm A) 2

theorem frobeniusNorm_le_sqrt_card_mul_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card m : ℝ) * ‖A‖ := by
  unfold frobeniusNorm
  calc
    Real.sqrt (frobeniusNormSq A) ≤ Real.sqrt ((Fintype.card m : ℝ) * ‖A‖ ^ 2) :=
      Real.sqrt_le_sqrt (frobeniusNormSq_le_card_mul_opNorm_sq A)
    _ = Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (‖A‖ ^ 2) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt (Fintype.card m : ℝ) * ‖A‖ := by
      rw [Real.sqrt_sq (norm_nonneg _)]

theorem frobeniusNormSq_eq_trace_sq_of_isHermitian {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    frobeniusNormSq H = (H * H).trace.re := by
  rw [frobeniusNormSq_eq_trace_mul_conjTranspose, hH.eq]

/-! ### Matrix action on `EuclideanSpace` and true time evolution -/

/-- Apply a matrix `A : Matrix m n ℂ` to a state vector `ψ : EuclideanSpace ℂ n`. -/
def matMulEuclidean {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (ψ : EuclideanSpace ℂ n) : EuclideanSpace ℂ m :=
  WithLp.toLp 2 (A *ᵥ ψ.ofLp)

theorem ofLp_matMulEuclidean {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (ψ : EuclideanSpace ℂ n) :
    (matMulEuclidean A ψ).ofLp = A *ᵥ ψ.ofLp := by
  simp [matMulEuclidean]

theorem norm_matMulEuclidean_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (ψ : EuclideanSpace ℂ n) :
    ‖matMulEuclidean A ψ‖ ≤ ‖A‖ * ‖ψ‖ :=
  Matrix.l2_opNorm_mulVec A ψ

theorem matMulEuclidean_add {m n : Type*} [Fintype n] (A B : Matrix m n ℂ)
    (ψ : EuclideanSpace ℂ n) :
    matMulEuclidean (A + B) ψ = matMulEuclidean A ψ + matMulEuclidean B ψ := by
  ext i
  simp [matMulEuclidean, Matrix.add_mulVec]

theorem matMulEuclidean_sub {m n : Type*} [Fintype n] (A B : Matrix m n ℂ)
    (ψ : EuclideanSpace ℂ n) :
    matMulEuclidean (A - B) ψ = matMulEuclidean A ψ - matMulEuclidean B ψ := by
  ext i
  simp [matMulEuclidean, Matrix.sub_mulVec]

theorem matMulEuclidean_mul {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n ℂ) (B : Matrix n k ℂ) (ψ : EuclideanSpace ℂ k) :
    matMulEuclidean (A * B) ψ = matMulEuclidean A (matMulEuclidean B ψ) := by
  ext i
  simp [matMulEuclidean, Matrix.mulVec_mulVec]

theorem matMulEuclidean_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    matMulEuclidean (1 : Matrix ι ι ℂ) ψ = ψ := by
  ext i
  simp [matMulEuclidean]

theorem matMulEuclidean_smul {m n : Type*} [Fintype n] (c : ℂ) (A : Matrix m n ℂ)
    (ψ : EuclideanSpace ℂ n) :
    matMulEuclidean (c • A) ψ = c • matMulEuclidean A ψ := by
  ext i
  simp [matMulEuclidean, Matrix.smul_mulVec]

/-- The exact Hamiltonian time evolution operator `exp(i H t)` (`main.tex`, Eq. `eq:true-state`). -/
noncomputable def trueEvolutionOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

/-- The true time-evolved quantum state `ψ(t) = exp(i H t) ψ` (`main.tex`, Eq. `eq:true-state`). -/
noncomputable def trueState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  matMulEuclidean (trueEvolutionOp H t) ψ

/-! ### Largest eigenvalue of a Hermitian matrix -/

/-- The largest real eigenvalue `λ_max(A)` of a Hermitian matrix on a nonempty index set
(`main.tex`, Section 4). -/
noncomputable def maxEig {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩

theorem eigenvalues_le_maxEig {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ maxEig hA := by
  unfold maxEig Matrix.IsHermitian.eigenvalues
  exact hA.eigenvalues₀_antitone (Fin.zero_le _)

theorem exists_eigenvalue_eq_maxEig {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ i : ι, hA.eigenvalues i = maxEig hA := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine ⟨e ⟨0, Fintype.card_pos⟩, ?_⟩
  simp [maxEig, Matrix.IsHermitian.eigenvalues, e]

theorem maxEig_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} :
    maxEig hA ≤ c ↔ ∀ i : ι, hA.eigenvalues i ≤ c := by
  constructor
  · intro h i
    exact (eigenvalues_le_maxEig hA i).trans h
  · intro h
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq_maxEig hA
    rw [← hi]
    exact h i

theorem maxEig_le_iff_loewner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} :
    maxEig hA ≤ c ↔ (c • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  rw [maxEig_le_iff]
  have hspec := hA.spectral_theorem
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mem := hA.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hA_eq : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using hspec
  have hsub : c • (1 : Matrix ι ι ℂ) - A =
      U * diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : c • (1 : Matrix ι ι ℂ) = U * diagonal (fun _ => (c : ℂ)) * Uᴴ := by
      have hdiag_c : (diagonal (fun _ : ι => (c : ℂ))) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      rw [hdiag_c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      ext i j; simp [Complex.real_smul]
    rw [h1]
    conv_lhs => rhs; rw [hA_eq]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hsub]
  constructor
  · intro h
    have hdiag : (diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast sub_nonneg.mpr (h i)
    simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U
  · intro h i
    have hconj := h.conjTranspose_mul_mul_same U
    have hdiag : (diagonal (fun j => ((c - hA.eigenvalues j : ℝ) : ℂ))).PosSemidef := by
      have : Uᴴ * (U * diagonal (fun j => ((c - hA.eigenvalues j : ℝ) : ℂ)) * Uᴴ) * U =
          diagonal (fun j => ((c - hA.eigenvalues j : ℝ) : ℂ)) := by
        calc
          Uᴴ * (U * diagonal (fun j => ((c - hA.eigenvalues j : ℝ) : ℂ)) * Uᴴ) * U
              = (Uᴴ * U) * diagonal (fun j => ((c - hA.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = diagonal (fun j => ((c - hA.eigenvalues j : ℝ) : ℂ)) := by
                rw [hUU', Matrix.one_mul, Matrix.mul_one]
      rw [← this]
      exact hconj
    have hi := (Matrix.posSemidef_diagonal_iff.mp hdiag) i
    have hre : 0 ≤ c - hA.eigenvalues i := by exact_mod_cast hi
    linarith

/-! ### Canonical sampling PMFs (`def:Tang`, `def:our`, `eq:probabilities`) -/

/-- Tang's vector sample access distribution `p(i) = ‖x_i‖^2 / ‖x‖^2` (`main.tex`, Definition
`def:Tang`). -/
noncomputable def vectorSamplePMF {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι)
    (hx : x ≠ 0) : PMF ι :=
  PMF.ofFintype (fun i => ENNReal.ofReal (‖x.ofLp i‖ ^ 2 / ‖x‖ ^ 2)) <| by
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (sq_nonneg _) hpos.le),
      ← Finset.sum_div, ← EuclideanSpace.norm_sq_eq x, div_self hpos.ne', ENNReal.ofReal_one]

theorem vectorSamplePMF_apply_toReal {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι)
    (hx : x ≠ 0) (i : ι) :
    (vectorSamplePMF x hx i).toReal = ‖x.ofLp i‖ ^ 2 / ‖x‖ ^ 2 := by
  simp only [vectorSamplePMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Diagonal entries of a positive semidefinite complex matrix are real and nonnegative. -/
theorem posSemidef_diag_re_nonneg {ι : Type*}
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (q : ι) :
    0 ≤ (H q q).re := by
  have h := hH.diag_nonneg (i := q)
  exact (Complex.nonneg_iff.mp h).1

theorem posSemidef_diag_eq_ofReal_re {ι : Type*}
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (q : ι) :
    H q q = ((H q q).re : ℂ) := by
  have h := hH.diag_nonneg (i := q)
  apply Complex.ext
  · simp
  · exact (Complex.nonneg_iff.mp h).2.symm

theorem posSemidef_trace_re_nonneg {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    0 ≤ H.trace.re := by
  have h := hH.trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

private theorem trace_re_eq_sum_diag_re {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) :
    H.trace.re = ∑ q, (H q q).re := by
  simp [Matrix.trace, Matrix.diag]

/-- Diagonal-proportional sampling distribution `p(q) = H_{q,q} / Tr(H)` for a nonzero positive
semidefinite Hamiltonian `H` (`main.tex`, Section 4, Eq. `eq:probabilities`). -/
noncomputable def psdDiagSamplePMF {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) (hTr : 0 < H.trace.re) : PMF ι :=
  PMF.ofFintype (fun q => ENNReal.ofReal ((H q q).re / H.trace.re)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ =>
      div_nonneg (posSemidef_diag_re_nonneg hH q) hTr.le),
      ← Finset.sum_div, ← trace_re_eq_sum_diag_re, div_self hTr.ne', ENNReal.ofReal_one]

theorem psdDiagSamplePMF_apply_toReal {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) (hTr : 0 < H.trace.re) (q : ι) :
    (psdDiagSamplePMF H hH hTr q).toReal = (H q q).re / H.trace.re := by
  simp only [psdDiagSamplePMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (posSemidef_diag_re_nonneg hH q) hTr.le)

theorem psdDiagSamplePMF_support_iff {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) (hTr : 0 < H.trace.re) (q : ι) :
    q ∈ (psdDiagSamplePMF H hH hTr).support ↔ 0 < (H q q).re := by
  rw [PMF.mem_support_iff]
  simp only [psdDiagSamplePMF, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos_iff_of_pos_right hTr

/-- Row/column-norm sampling distribution `p(i) = ‖H_{:,i}‖^2 / ‖H‖_F^2` for a nonzero Hermitian
matrix `H` (`main.tex`, Definition `def:our`, Section 5). -/
noncomputable def hermitianRowSamplePMF {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (hH : H ≠ 0) : PMF ι :=
  PMF.ofFintype (fun i => ENNReal.ofReal (colNormSq H i / frobeniusNormSq H)) <| by
    have hpos : 0 < frobeniusNormSq H := frobeniusNormSq_pos_iff.mpr hH
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (colNormSq_nonneg H i) hpos.le),
      ← Finset.sum_div, sum_colNormSq, div_self hpos.ne', ENNReal.ofReal_one]

theorem hermitianRowSamplePMF_apply_toReal {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (hH : H ≠ 0) (i : ι) :
    (hermitianRowSamplePMF H hH i).toReal = colNormSq H i / frobeniusNormSq H := by
  simp only [hermitianRowSamplePMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (colNormSq_nonneg H i) (frobeniusNormSq_nonneg H))

theorem hermitianRowSamplePMF_support_iff {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (hH : H ≠ 0) (i : ι) :
    i ∈ (hermitianRowSamplePMF H hH).support ↔ 0 < colNormSq H i := by
  have hpos : 0 < frobeniusNormSq H := frobeniusNormSq_pos_iff.mpr hH
  rw [PMF.mem_support_iff]
  simp only [hermitianRowSamplePMF, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos_iff_of_pos_right hpos

/-- The product distribution of `M` i.i.d. samples from `p`, built on `Cslib.Probability.PMF.pi`. -/
noncomputable def iidSamplePMF {ι : Type*} [Fintype ι] (M : ℕ) (p : PMF ι) :
    PMF (Fin M → ι) :=
  Cslib.Probability.PMF.pi (fun _ : Fin M => p)

/-! ### Section 3: Binary prefix sets and binary-tree row-sampling -/

/-- The subset `S(L) = {L} × {0, 1}^{n - |L|}` of `n`-bit strings starting with prefix `L`
(`main.tex`, Section 3, Eq. 349). -/
def prefixSet (n : ℕ) {k : ℕ} (hk : k ≤ n) (L : Fin k → Bool) : Finset (QubitIdx n) :=
  Finset.univ.filter fun x => ∀ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = L i

/-- The marginal prefix weight `w(S(L)) = ∑_{i ∈ S(L)} w(i)` (`main.tex`, Eq. `norm_diag`). -/
def prefixWeight {n : ℕ} (w : QubitIdx n → ℝ) {k : ℕ} (hk : k ≤ n) (L : Fin k → Bool) : ℝ :=
  ∑ x ∈ prefixSet n hk L, w x

/-- Append a single bit `b` to a length-`k` binary prefix `L`. -/
def snocBool {k : ℕ} (L : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  Fin.snoc L b

/-- Binary-tree inverse-CDF sampling step starting from prefix `L` of length `k ≤ n` with remaining
threshold `q` (`main.tex`, Algorithm `alg:sampling` and lines 390–394). -/
noncomputable def binaryTreeLoop {n : ℕ} (w : QubitIdx n → ℝ) :
    ∀ (k : ℕ), k ≤ n → (Fin k → Bool) → ℝ → QubitIdx n
  | k, _hk, L, q =>
    if hlt : k < n then
      let leftW := prefixWeight w hlt (snocBool L false)
      if q < leftW then
        binaryTreeLoop w (k + 1) hlt (snocBool L false) q
      else
        binaryTreeLoop w (k + 1) hlt (snocBool L true) (q - leftW)
    else
      fun i => L ⟨i.1, lt_of_lt_of_le i.2 (le_of_not_gt hlt)⟩
termination_by k => n - k

/-- Binary-tree inverse-CDF sampling algorithm mapping `q ∈ [0, w({0,1}^n))` to a basis index
`j ∈ {0, 1}^n` (`main.tex`, Algorithm `alg:sampling`, lines 390–394). -/
noncomputable def binaryTreeSample {n : ℕ} (w : QubitIdx n → ℝ) (q : ℝ) : QubitIdx n :=
  binaryTreeLoop w 0 (Nat.zero_le n) Fin.elim0 q

/-! ### Section 4: PSD Nyström approximation and Horner evaluation -/

/-- Sampled column submatrix `A ∈ ℂ^{N × M}` with `A_{i,j} = H_{i, t_j}` (`main.tex`,
Section 4). -/
def psdSampleA {ι : Type*} {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι) :
    Matrix ι (Fin M) ℂ :=
  H.submatrix id t

/-- Sampled principal submatrix `B ∈ ℂ^{M × M}` with `B_{i,j} = H_{t_i, t_j}` (`main.tex`,
Section 4). -/
def psdSampleB {ι : Type*} {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι) :
    Matrix (Fin M) (Fin M) ℂ :=
  H.submatrix t t

/-- The Moore–Penrose pseudoinverse `X⁺` of a complex matrix `X`, induced via `EuclideanSpace` from
`TauCeti`'s SVD-based `LinearMap.moorePenroseInverse`. -/
noncomputable def matrixPinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℂ) : Matrix n m ℂ :=
  Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin X).moorePenroseInverse

/-- Euclidean linear-map characterization of `matrixPinv`. -/
theorem toEuclideanLin_matrixPinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    (matrixPinv X).toEuclideanLin = X.toEuclideanLin.moorePenroseInverse := by
  exact Matrix.toEuclideanLin.apply_symm_apply _

/-- The Nyström approximation `Ĥ = A B⁺ A*` (`main.tex`, Section 4). -/
noncomputable def psdNystromH {ι : Type*} {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι) :
    Matrix ι ι ℂ :=
  psdSampleA H t * matrixPinv (psdSampleB H t) * (psdSampleA H t)ᴴ

/-- Definition formula for the Nyström approximation `Ĥ = A B⁺ A*`. -/
theorem psdNystromH_eq_mul_pinv {ι : Type*} {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι) :
    psdNystromH H t = psdSampleA H t * matrixPinv (psdSampleB H t) * (psdSampleA H t)ᴴ := by rfl

/-- Truncated exponential operator `∑_{k=0}^K ((i t)^k / k!) Ĥ^k = I + g_K(Ĥ) Ĥ` (`main.tex`,
Section 4, Eq. `eq:algo`). -/
noncomputable def psdApproxOp {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (t : Fin M → ι) (K : ℕ) (time : ℝ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (K + 1),
    (((Complex.I * (time : ℂ)) ^ k / (k.factorial : ℂ)) • psdNystromH H t ^ k)

/-- Approximate evolved state `ψ̂_{K, M}(t) = (I + g_K(Ĥ) Ĥ) ψ` (`main.tex`, Eq. `eq:algo`). -/
noncomputable def psdApproxState {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (t : Fin M → ι) (K : ℕ) (time : ℝ)
    (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  matMulEuclidean (psdApproxOp H t K time) ψ

/-- Horner recurrence `b_0 = ((i t)^K / K!) v`, `b_{j+1} = ((i t)^{K-(j+1)} / (K-(j+1))!) v + D b_j`
(`main.tex`, Section 4, lines 432–435). -/
noncomputable def psdHornerVec {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ)
    (K : ℕ) (time : ℝ) : ℕ → Fin M → ℂ
  | 0 => (((Complex.I * (time : ℂ)) ^ K / (K.factorial : ℂ)) • v)
  | j + 1 =>
    (((Complex.I * (time : ℂ)) ^ (K - (j + 1)) / ((K - (j + 1)).factorial : ℂ)) • v) +
      D *ᵥ psdHornerVec D v K time j

/-- Selection matrix `V ∈ ℂ^{M × N}` with `V_{j, t_j} = 1` and `0` elsewhere (`main.tex`,
Lemma `lemma:nystrom-analytic-bound`, line 534). -/
def selectionMatrix {ι : Type*} [DecidableEq ι] {M : ℕ} (t : Fin M → ι) :
    Matrix (Fin M) ι ℂ :=
  Matrix.of fun j i => if i = t j then 1 else 0

/-- Population Gram operator `C = Sᴴ S` for a factorization `H = S Sᴴ` (`main.tex`, Section 4,
line 523). -/
def psdFactorC {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Sᴴ * S

/-- Empirical reweighted covariance operator
`C̃ = (1 / M) ∑_{j=1}^M (Tr(H) / H_{t_j, t_j}) s_{t_j} s_{t_j}ᴴ` (`main.tex`, line 523), where
`s_q` is the `q`-th column of `Sᴴ`. -/
noncomputable def psdEmpiricalC {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H S : Matrix ι ι ℂ) (t : Fin M → ι) : Matrix ι ι ℂ :=
  let L : Matrix (Fin M) (Fin M) ℂ :=
    diagonal fun j => ((H.trace.re / ((M : ℝ) * (H (t j) (t j)).re) : ℝ) : ℂ)
  Sᴴ * (selectionMatrix t)ᴴ * L * selectionMatrix t * S

/-- The whitened deviation matrix `(C + τ I)^{-1/2} (C - C̃) (C + τ I)^{-1/2}` appearing in
Lemmas `lemma:nystrom-analytic-bound` and `lemma:nystrom-probabilistic-bound`. -/
noncomputable def nystromDeviation {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H S : Matrix ι ι ℂ) (t : Fin M → ι) (τ : ℝ) : Matrix ι ι ℂ :=
  let C := psdFactorC S
  let R := (CFC.sqrt (C + (τ : ℂ) • (1 : Matrix ι ι ℂ)))⁻¹
  R * (C - psdEmpiricalC H S t) * R

theorem psdFactorC_posSemidef {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ) :
    (psdFactorC S).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self S

theorem psdEmpiricalC_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (S : Matrix ι ι ℂ) (t : Fin M → ι) :
    (psdEmpiricalC H S t).PosSemidef := by
  unfold psdEmpiricalC
  set L : Matrix (Fin M) (Fin M) ℂ :=
    diagonal fun j => ((H.trace.re / ((M : ℝ) * (H (t j) (t j)).re) : ℝ) : ℂ)
  have hL : L.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro j
    have hnn : 0 ≤ H.trace.re / ((M : ℝ) * (H (t j) (t j)).re) :=
      div_nonneg (posSemidef_trace_re_nonneg hH)
        (mul_nonneg (Nat.cast_nonneg _) (posSemidef_diag_re_nonneg hH _))
    exact_mod_cast hnn
  have hassoc : Sᴴ * (selectionMatrix t)ᴴ * L * selectionMatrix t * S =
      (selectionMatrix t * S)ᴴ * L * (selectionMatrix t * S) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc]
  exact hL.conjTranspose_mul_mul_same (selectionMatrix t * S)

theorem psdFactorC_add_tau_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℂ) {τ : ℝ} (hτ : 0 < τ) :
    (psdFactorC S + (τ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have h1 : ((τ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    have hpos : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
    simpa [Complex.real_smul] using hpos.smul hτ
  rw [add_comm]
  exact h1.add_posSemidef (psdFactorC_posSemidef S)

theorem nystromDeviation_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (S : Matrix ι ι ℂ) (t : Fin M → ι)
    (τ : ℝ) :
    (nystromDeviation H S t τ).IsHermitian := by
  unfold nystromDeviation
  set C := psdFactorC S
  set D := C + (τ : ℂ) • (1 : Matrix ι ι ℂ)
  have hsqrt_psd : (CFC.sqrt D).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hsqrt_h : (CFC.sqrt D).IsHermitian := hsqrt_psd.isHermitian
  have hR_h : (CFC.sqrt D)⁻¹.IsHermitian := hsqrt_h.inv
  have hdiff_h : (C - psdEmpiricalC H S t).IsHermitian :=
    (psdFactorC_posSemidef S).isHermitian.sub (psdEmpiricalC_posSemidef hH S t).isHermitian
  change ((CFC.sqrt D)⁻¹ * (C - psdEmpiricalC H S t) * (CFC.sqrt D)⁻¹)ᴴ =
    (CFC.sqrt D)⁻¹ * (C - psdEmpiricalC H S t) * (CFC.sqrt D)⁻¹
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hR_h.eq, hdiff_h.eq, Matrix.mul_assoc]

/-- The spectral deviation parameter `β(τ) = λ_max((C + τ I)^{-1/2}(C - C̃)(C + τ I)^{-1/2})`
(`main.tex`, Lemma `lemma:nystrom-analytic-bound`, line 529). -/
noncomputable def nystromBeta {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : ℕ}
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (S : Matrix ι ι ℂ) (t : Fin M → ι)
    (τ : ℝ) : ℝ :=
  maxEig (nystromDeviation_isHermitian hH S t τ)

/-! ### Section 5: General Hermitian subsampling estimator -/

/-- Rescaled sampled column matrix `A ∈ ℂ^{N × M}` with column `j` given by
`(1 / √(M p(t_j))) H_{:, t_j}` (`main.tex`, Section 5, line 655). -/
noncomputable def hermitianSampleA {ι : Type*} [Fintype ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (hH : H ≠ 0) (samples : Fin M → ι) : Matrix ι (Fin M) ℂ :=
  Matrix.of fun r j =>
    let pj := (hermitianRowSamplePMF H hH (samples j)).toReal
    ((1 / Real.sqrt ((M : ℝ) * pj) : ℝ) : ℂ) * H r (samples j)

/-- Truncated Taylor series `f_K(X) = ∑_{j=0}^K ((-1)^{j+1} / (2j+2)!) X^j` (`main.tex`,
Section 5, line 661). -/
noncomputable def hermitianFTrunc {m : Type*} [Fintype m] [DecidableEq m]
    (K : ℕ) (X : Matrix m m ℂ) : Matrix m m ℂ :=
  ∑ j ∈ Finset.range (K + 1),
    ((((-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ)) : ℝ) : ℂ) • X ^ j

/-- Truncated Taylor series `g_K(X) = ∑_{j=0}^K ((-1)^{j+1} / (2j+3)!) X^j` (`main.tex`,
Section 5, line 661). -/
noncomputable def hermitianGTrunc {m : Type*} [Fintype m] [DecidableEq m]
    (K : ℕ) (X : Matrix m m ℂ) : Matrix m m ℂ :=
  ∑ j ∈ Finset.range (K + 1),
    ((((-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ)) : ℝ) : ℂ) • X ^ j

/-- The truncated general-Hermitian simulation operator
`Ẑ_K(Ht, At) = I + i t H + t^2 A f_K(t^2 Aᴴ A) Aᴴ + i t^3 A g_K(t^2 Aᴴ A) Aᴴ H`
(`main.tex`, Eq. `eq:algo-frob`, line 735). -/
noncomputable def hermitianZTrunc {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (A : Matrix ι (Fin M) ℂ) (K : ℕ) (t : ℝ) : Matrix ι ι ℂ :=
  (1 : Matrix ι ι ℂ) + (Complex.I * (t : ℂ)) • H +
    ((t ^ 2 : ℝ) : ℂ) • (A * hermitianFTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ) +
    (Complex.I * ((t ^ 3 : ℝ) : ℂ)) •
      (A * hermitianGTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ * H)

/-- The approximate state `ψ̂_{K, M}(t)` computed by Eq. `eq:algo-frob` (`main.tex`, line 666)
from `M` row-norm samples of a nonzero Hermitian matrix `H`. -/
noncomputable def hermitianApproxState {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (hH : H ≠ 0) (samples : Fin M → ι) (K : ℕ) (t : ℝ)
    (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  matMulEuclidean (hermitianZTrunc H (hermitianSampleA H hH samples) K t) ψ

/-- Real auxiliary function `l(x) = cos(√x) - 1` for `x ≥ 0` (`main.tex`, Section 5, line 743). -/
noncomputable def hermitianAuxL (x : ℝ) : ℝ :=
  Real.cos (Real.sqrt x) - 1

/-- Real auxiliary function `m(x) = sin(√x)/√x - 1` for `x > 0`, `m(0) = 0` (`main.tex`,
Section 5, line 743). -/
noncomputable def hermitianAuxM (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.sin (Real.sqrt x) / Real.sqrt x - 1

/-- The exact (untruncated) operator `Ẑ(Ht, At) = I + i t H + l(t^2 A Aᴴ) + i t m(t^2 A Aᴴ) H`
defined via the Hermitian continuous functional calculus (`main.tex`, line 736 & line 747). -/
noncomputable def hermitianZExact {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (A : Matrix ι (Fin M) ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (1 : Matrix ι ι ℂ) + (Complex.I * (t : ℂ)) • H +
    cfc hermitianAuxL (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) +
    (Complex.I * (t : ℂ)) • (cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) * H)

/-! ### Semantic API lemmas for cross-module encapsulation -/

/-- A real scalar multiple of a Hermitian complex matrix is Hermitian. -/
theorem isHermitian_smul_real {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
    map_mul, Complex.star_def, Complex.conj_ofReal]
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j) hA.eq
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  rw [h]

/-- A finite sum of Hermitian complex matrices is Hermitian. -/
theorem isHermitian_finset_sum {ι κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (hf : ∀ k ∈ s, (f k).IsHermitian) :
    (∑ k ∈ s, f k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j) (hf k hk).eq
  simpa [Matrix.conjTranspose_apply] using h

/-- Formula for the exact unitary time-evolution operator `e^{i t H}`. -/
theorem trueEvolutionOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (t : ℝ) :
    trueEvolutionOp H t = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by rfl

/-- Action of the exact unitary time-evolution operator on a state vector. -/
theorem trueState_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (t : ℝ)
    (ψ : EuclideanSpace ℂ ι) :
    trueState H t ψ = matMulEuclidean (trueEvolutionOp H t) ψ := by rfl

/-- Characterization of the `M`-fold i.i.d. product distribution. -/
theorem iidSamplePMF_eq {ι : Type*} [Fintype ι] (M : ℕ) (p : PMF ι) :
    iidSamplePMF M p = Cslib.Probability.PMF.pi (fun _ : Fin M => p) := by rfl

/-- Membership characterization for the bitstring prefix set `prefixSet`. -/
theorem mem_prefixSet {n k : ℕ} (hk : k ≤ n) (L : Fin k → Bool) (x : QubitIdx n) :
    x ∈ prefixSet n hk L ↔ ∀ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = L i := by
  simp [prefixSet]

/-- Sum formula for the prefix weight `prefixWeight`. -/
theorem prefixWeight_eq_sum {n k : ℕ} (w : QubitIdx n → ℝ) (hk : k ≤ n) (L : Fin k → Bool) :
    prefixWeight w hk L = ∑ x ∈ prefixSet n hk L, w x := by rfl

/-- Entrywise evaluation of `snocBool`. -/
theorem snocBool_apply {k : ℕ} (L : Fin k → Bool) (b : Bool) (i : Fin (k + 1)) :
    snocBool L b i = Fin.snoc (α := fun _ => Bool) L b i := by rfl

/-- Last entry of `snocBool L b` is `b`. -/
theorem snocBool_last {k : ℕ} (L : Fin k → Bool) (b : Bool) :
    snocBool L b (Fin.last k) = b := by
  simp [snocBool]

/-- Prefix entries of `snocBool L b` agree with `L`. -/
theorem snocBool_castSucc {k : ℕ} (L : Fin k → Bool) (b : Bool) (i : Fin k) :
    snocBool L b i.castSucc = L i := by
  simp [snocBool]

/-- One-step recursion equation for `binaryTreeLoop` when `k < n`. -/
theorem binaryTreeLoop_of_lt {n k : ℕ} (w : QubitIdx n → ℝ) (hlt : k < n) (L : Fin k → Bool)
    (q : ℝ) :
    binaryTreeLoop w k (le_of_lt hlt) L q =
      let leftW := prefixWeight w hlt (snocBool L false)
      if q < leftW then
        binaryTreeLoop w (k + 1) hlt (snocBool L false) q
      else
        binaryTreeLoop w (k + 1) hlt (snocBool L true) (q - leftW) := by
  rw [binaryTreeLoop]
  simp [hlt]

/-- Termination equation for `binaryTreeLoop` at depth `n`. -/
theorem binaryTreeLoop_of_eq {n : ℕ} (w : QubitIdx n → ℝ) (L : Fin n → Bool) (q : ℝ) :
    binaryTreeLoop w n (le_refl n) L q = L := by
  rw [binaryTreeLoop]
  simp

/-- Root call equation for `binaryTreeSample`. -/
theorem binaryTreeSample_eq {n : ℕ} (w : QubitIdx n → ℝ) (q : ℝ) :
    binaryTreeSample w q = binaryTreeLoop w 0 (Nat.zero_le n) Fin.elim0 q := by rfl

/-- Entry formula for the sampled column submatrix `psdSampleA`. -/
theorem psdSampleA_apply {ι : Type*} {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι) (i : ι)
    (j : Fin M) :
    psdSampleA H t i j = H i (t j) := by rfl

/-- Entry formula for the sampled principal submatrix `psdSampleB`. -/
theorem psdSampleB_apply {ι : Type*} {M : ℕ} (H : Matrix ι ι ℂ) (t : Fin M → ι)
    (i j : Fin M) :
    psdSampleB H t i j = H (t i) (t j) := by rfl

/-- Truncated Taylor series formula for `psdApproxOp`. -/
theorem psdApproxOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (t : Fin M → ι) (K : ℕ) (time : ℝ) :
    psdApproxOp H t K time =
      ∑ k ∈ Finset.range (K + 1),
        (((Complex.I * (time : ℂ)) ^ k / (k.factorial : ℂ)) • psdNystromH H t ^ k) := by rfl

/-- Action of `psdApproxOp` defining `psdApproxState`. -/
theorem psdApproxState_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (t : Fin M → ι) (K : ℕ) (time : ℝ) (ψ : EuclideanSpace ℂ ι) :
    psdApproxState H t K time ψ = matMulEuclidean (psdApproxOp H t K time) ψ := by rfl

/-- Base step of the Horner recurrence `psdHornerVec`. -/
theorem psdHornerVec_zero {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ)
    (K : ℕ) (time : ℝ) :
    psdHornerVec D v K time 0 = (((Complex.I * (time : ℂ)) ^ K / (K.factorial : ℂ)) • v) := by rfl

/-- Inductive step of the Horner recurrence `psdHornerVec`. -/
theorem psdHornerVec_succ {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ)
    (K : ℕ) (time : ℝ) (j : ℕ) :
    psdHornerVec D v K time (j + 1) =
      (((Complex.I * (time : ℂ)) ^ (K - (j + 1)) / ((K - (j + 1)).factorial : ℂ)) • v) +
        D *ᵥ psdHornerVec D v K time j := by rfl

/-- Entry formula for the coordinate selection matrix `selectionMatrix`. -/
theorem selectionMatrix_apply {ι : Type*} [DecidableEq ι] {M : ℕ} (t : Fin M → ι)
    (j : Fin M) (i : ι) :
    selectionMatrix t j i = if i = t j then 1 else 0 := by rfl

/-- Formula `C = Sᴴ S` for `psdFactorC`. -/
theorem psdFactorC_eq {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ) :
    psdFactorC S = Sᴴ * S := by rfl

/-- Reweighted empirical Gram matrix formula for `psdEmpiricalC`. -/
theorem psdEmpiricalC_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H S : Matrix ι ι ℂ) (t : Fin M → ι) :
    psdEmpiricalC H S t =
      Sᴴ * (selectionMatrix t)ᴴ *
        (diagonal fun j => ((H.trace.re / ((M : ℝ) * (H (t j) (t j)).re) : ℝ) : ℂ)) *
        selectionMatrix t * S := by rfl

/-- Formula for the regularized Nyström deviation matrix `nystromDeviation`. -/
theorem nystromDeviation_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H S : Matrix ι ι ℂ) (t : Fin M → ι) (τ : ℝ) :
    nystromDeviation H S t τ =
      (CFC.sqrt (psdFactorC S + (τ : ℂ) • (1 : Matrix ι ι ℂ)))⁻¹ *
        (psdFactorC S - psdEmpiricalC H S t) *
        (CFC.sqrt (psdFactorC S + (τ : ℂ) • (1 : Matrix ι ι ℂ)))⁻¹ := by rfl

/-- Characterization of `nystromBeta` as the top eigenvalue of `nystromDeviation`. -/
theorem nystromBeta_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : ℕ}
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (S : Matrix ι ι ℂ) (t : Fin M → ι) (τ : ℝ) :
    nystromBeta hH S t τ = maxEig (nystromDeviation_isHermitian hH S t τ) := by rfl

/-- Entry formula for the reweighted sampled column matrix `hermitianSampleA`. -/
theorem hermitianSampleA_apply {ι : Type*} [Fintype ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (hH : H ≠ 0) (samples : Fin M → ι) (r : ι) (j : Fin M) :
    hermitianSampleA H hH samples r j =
      ((1 / Real.sqrt ((M : ℝ) * (hermitianRowSamplePMF H hH (samples j)).toReal) : ℝ) : ℂ) *
        H r (samples j) := by rfl

/-- Truncated polynomial formula for `hermitianFTrunc`. -/
theorem hermitianFTrunc_eq {m : Type*} [Fintype m] [DecidableEq m]
    (K : ℕ) (X : Matrix m m ℂ) :
    hermitianFTrunc K X =
      ∑ j ∈ Finset.range (K + 1),
        ((((-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ)) : ℝ) : ℂ) • X ^ j := by rfl

/-- Truncated polynomial formula for `hermitianGTrunc`. -/
theorem hermitianGTrunc_eq {m : Type*} [Fintype m] [DecidableEq m]
    (K : ℕ) (X : Matrix m m ℂ) :
    hermitianGTrunc K X =
      ∑ j ∈ Finset.range (K + 1),
        ((((-1 : ℝ) ^ (j + 1) / ((2 * j + 3).factorial : ℝ)) : ℝ) : ℂ) • X ^ j := by rfl

/-- Explicit expansion of the truncated Hermitian simulation operator `hermitianZTrunc`. -/
theorem hermitianZTrunc_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (A : Matrix ι (Fin M) ℂ) (K : ℕ) (t : ℝ) :
    hermitianZTrunc H A K t =
      (1 : Matrix ι ι ℂ) + (Complex.I * (t : ℂ)) • H +
        ((t ^ 2 : ℝ) : ℂ) • (A * hermitianFTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ) +
        (Complex.I * ((t ^ 3 : ℝ) : ℂ)) •
          (A * hermitianGTrunc K (((t ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) * Aᴴ * H) := by rfl

/-- Action of `hermitianZTrunc` defining `hermitianApproxState`. -/
theorem hermitianApproxState_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (hH : H ≠ 0) (samples : Fin M → ι) (K : ℕ) (t : ℝ)
    (ψ : EuclideanSpace ℂ ι) :
    hermitianApproxState H hH samples K t ψ =
      matMulEuclidean (hermitianZTrunc H (hermitianSampleA H hH samples) K t) ψ := by rfl

/-- Formula for the cosine auxiliary function `hermitianAuxL`. -/
theorem hermitianAuxL_eq (x : ℝ) : hermitianAuxL x = Real.cos (Real.sqrt x) - 1 := by rfl

/-- Value of `hermitianAuxM` on nonpositive inputs. -/
theorem hermitianAuxM_of_nonpos {x : ℝ} (hx : x ≤ 0) : hermitianAuxM x = 0 := by
  simp [hermitianAuxM, hx]

/-- Value of `hermitianAuxM` on positive inputs. -/
theorem hermitianAuxM_of_pos {x : ℝ} (hx : 0 < x) :
    hermitianAuxM x = Real.sin (Real.sqrt x) / Real.sqrt x - 1 := by
  simp [hermitianAuxM, not_le.mpr hx]

/-- Explicit expansion of the exact Nyström operator `hermitianZExact`. -/
theorem hermitianZExact_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix ι ι ℂ) (A : Matrix ι (Fin M) ℂ) (t : ℝ) :
    hermitianZExact H A t =
      (1 : Matrix ι ι ℂ) + (Complex.I * (t : ℂ)) • H +
        cfc hermitianAuxL (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) +
        (Complex.I * (t : ℂ)) • (cfc hermitianAuxM (((t ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) * H) := by rfl

end Papers.arxiv_1804_02484
