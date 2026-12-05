module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Papers.arxiv_1811_01170.HilbertStarSpace

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Operator Hilbert Space `H_o`, Pisier's Matrix Schwarz Inequality, and Self-Duality (Section 3.2)

Formalization of Pisier's operator Hilbert space structure `H_o`, Pisier's Matrix Schwarz
Inequality (Effros–Ruan 3.5.1), complete contractivity of orthogonal projections, the
`OperatorSpace ℂ` instance on `OpHilbert H`, and self-duality
`\mathfrak{B}^⊙ = \overline{\mathfrak{B}}` (Effros–Ruan 3.5.2) from Section 3.2 of Anar Dosi's
paper *Separable morphisms of operator Hilbert systems, Pietsch factorizations and entanglement
breaking maps* (`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».ohMatrixNorm`, `pisier_matrix_schwarz`,
  `ohMatrixNorm_le_add_of_orthogonal`, `ohMatrixNorm_starProjection_le`, `projAlong`, `projPerp`,
  `ohMatrixNorm_projAlong_le`, `ohMatrixNorm_projPerp_le`: operator Hilbert space matrix norm
  `‖·‖_o`, Pisier's Matrix Schwarz Inequality, and complete contractivity of orthogonal projections.
* `Papers.«arxiv-1811.01170».OpHilbert`, `toOpHilbert`, `instOperatorSpaceOpHilbert`: canonical
  `OperatorSpace ℂ` structure on `H_o`.
* `Papers.«arxiv-1811.01170».ohBall`, `isAbsMatrixConvex_ohBall`, `absMatrixPolar_ohBall`,
  `ohMatrixNorm_eq_sSup_matrixPairingProd`: matrix unit ball `\mathfrak{B}` and self-duality
  `\mathfrak{B}^⊙ = \overline{\mathfrak{B}}`.

## Source correspondence

* `main.tex`, Section 3.2 (lines 1080–1127).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

section OperatorHilbertSpace

section OHBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Operator Hilbert space matrix norm `‖ζ‖_o = ‖⟪ζ, \overline{ζ}⟫‖^{1/2}` on `M_{m,n}(H)`. -/
def ohMatrixNorm {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) : ℝ :=
  Real.sqrt (Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ (ζ.map toConj)))

@[simp] theorem ohMatrixNorm_nonneg {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) :
    0 ≤ ohMatrixNorm ζ := Real.sqrt_nonneg _

theorem ohMatrixNorm_sq {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) :
    ohMatrixNorm ζ ^ 2 = Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ (ζ.map toConj)) :=
  Real.sq_sqrt (Matrix.l2OpNorm_nonneg _)

@[simp] theorem ohMatrixNorm_zero (m n : ℕ) : ohMatrixNorm (0 : Matrix (Fin m) (Fin n) H) = 0 := by
  have h0 : matrixPairingProd hilbertPairing (0 : Matrix (Fin m) (Fin n) H)
      ((0 : Matrix (Fin m) (Fin n) H).map toConj) = 0 := by ext ⟨i, s⟩ ⟨j, t⟩; simp
  simp [ohMatrixNorm, h0]

theorem ohMatrixNorm_one_one (v : H) : ohMatrixNorm (Matrix.of fun (_ _ : Fin 1) ↦ v) = ‖v‖ := by
  have hsingle : matrixPairingProd hilbertPairing (Matrix.of fun (_ _ : Fin 1) ↦ v)
      ((Matrix.of fun (_ _ : Fin 1) ↦ v).map toConj) =
      Matrix.single ((0 : Fin 1), (0 : Fin 1)) ((0 : Fin 1), (0 : Fin 1)) ⟪v, v⟫_ℂ := by
    ext ⟨i, s⟩ ⟨j, t⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim s 0, Subsingleton.elim j 0, Subsingleton.elim t 0]
    simp
  rw [ohMatrixNorm, hsingle, Matrix.l2OpNorm_single, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v), Real.sqrt_sq (norm_nonneg v)]

theorem ohMatrixNorm_smul {m n : ℕ} (c : ℂ) (ζ : Matrix (Fin m) (Fin n) H) :
    ohMatrixNorm (c • ζ) = ‖c‖ * ohMatrixNorm ζ := by
  have hsm : matrixPairingProd hilbertPairing (c • ζ) ((c • ζ).map toConj) =
      (c * star c) • matrixPairingProd hilbertPairing ζ (ζ.map toConj) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [matrixPairingProd_apply, Matrix.map_apply, Matrix.smul_apply, toConj_smul,
      hilbertPairing_apply, ofConj_smul, ofConj_toConj, inner_smul_left, inner_smul_right,
      smul_eq_mul, RCLike.star_def, starRingEnd_self_apply]; ring
  rw [ohMatrixNorm, hsm, Matrix.l2OpNorm_smul, norm_mul, norm_star, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]; rfl

/-- `ohMatrixNorm` is invariant under conjugate transposition in a Hilbert `*`-space
(lines 1072–1079). -/
@[simp] theorem ohMatrixNorm_star [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) : ohMatrixNorm ζᴴ = ohMatrixNorm ζ := by
  rw [ohMatrixNorm, ← map_toConj_conjTranspose, matrixPairingProd_conjTranspose_hilbert,
    Matrix.l2OpNorm_conjTranspose, ohMatrixNorm]

/-- Ruan's axiom `(R₁)` for `ohMatrixNorm`: bimodule submultiplicativity. -/
theorem ohMatrixNorm_opBimodule_le {p m n q : ℕ} (α : Matrix (Fin p) (Fin m) ℂ)
    (ζ : Matrix (Fin m) (Fin n) H) (β : Matrix (Fin n) (Fin q) ℂ) :
    ohMatrixNorm (Matrix.opBimodule α ζ β) ≤
      Matrix.l2OpNorm α * ohMatrixNorm ζ * Matrix.l2OpNorm β := by
  have hα0 := Matrix.l2OpNorm_nonneg α
  have hβ0 := Matrix.l2OpNorm_nonneg β
  have hζ0 := ohMatrixNorm_nonneg ζ
  refine (sq_le_sq₀ (ohMatrixNorm_nonneg _) (mul_nonneg (mul_nonneg hα0 hζ0) hβ0)).mp ?_
  rw [ohMatrixNorm_sq, faeb, matrixPairingProd_opBimodule_left,
    matrixPairingProd_opBimodule_right]
  have hα₂ : Matrix.l2OpNorm (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) αᴴᵀ) ≤
      Matrix.l2OpNorm α :=
    (l2OpNorm_one_kronecker_le (k := m) αᴴᵀ).trans_eq <| by
      rw [Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_conjTranspose]
  have hβ₁ : Matrix.l2OpNorm (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) βᴴᵀ) ≤
      Matrix.l2OpNorm β :=
    (l2OpNorm_one_kronecker_le (k := n) βᴴᵀ).trans_eq <| by
      rw [Matrix.l2OpNorm_transpose, Matrix.l2OpNorm_conjTranspose]
  have hmid : Matrix.l2OpNorm
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) αᴴᵀ *
        matrixPairingProd hilbertPairing ζ (ζ.map toConj) *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) βᴴᵀ) ≤
      Matrix.l2OpNorm α * ohMatrixNorm ζ ^ 2 * Matrix.l2OpNorm β :=
    (Matrix.l2OpNorm_mul_le _ _).trans <|
      mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans <| by
        rw [← ohMatrixNorm_sq]; exact mul_le_mul_of_nonneg_right hα₂ (sq_nonneg _))
      hβ₁ (Matrix.l2OpNorm_nonneg _) (mul_nonneg hα0 (sq_nonneg _))
  refine ((Matrix.l2OpNorm_mul_le _ _).trans <|
    mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans <|
      mul_le_mul (l2OpNorm_kronecker_one_le (k := p) α) hmid (Matrix.l2OpNorm_nonneg _) hα0)
    (l2OpNorm_kronecker_one_le (k := q) β) (Matrix.l2OpNorm_nonneg _)
    (mul_nonneg hα0 (mul_nonneg (mul_nonneg hα0 (sq_nonneg _)) hβ0))).trans_eq (by ring)

end OHBasic

/-- Hilbert–Schmidt (Frobenius) bound on `Matrix.l2OpNorm`. -/
theorem l2OpNorm_le_sqrt_sum_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : Matrix.l2OpNorm A ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ‖(Matrix.toEuclideanRectCLM A x).ofLp i‖ ≤ ∑ j, ‖A i j‖ * ‖x.ofLp j‖ :=
    (norm_sum_le _ _).trans_eq (by simp)
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr h1).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖))

/-- Trace identity for the squared Frobenius norm of a complex matrix. -/
private lemma trace_mul_conjTranspose_eq_sum_norm_sq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) :
    (A * Aᴴ).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Square-root factorization of a rectangular complex matrix `X = P * Q` with
`‖P * Pᴴ‖_HS = ‖Qᴴ * Q‖_HS = ‖X‖_HS`, proved via the spectral theorem on `X * Xᴴ`. -/
private lemma exists_sq_factor_hs {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    ∃ (P : Matrix (Fin p) (Fin p) ℂ) (Q : Matrix (Fin p) (Fin q) ℂ),
      X = P * Q ∧
      (∑ i, ∑ j, ‖(P * Pᴴ) i j‖ ^ 2) = ∑ i, ∑ j, ‖X i j‖ ^ 2 ∧
      (∑ i, ∑ j, ‖(Qᴴ * Q) i j‖ ^ 2) = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  let M : Matrix (Fin p) (Fin p) ℂ := X * Xᴴ
  have hM : M.PosSemidef := by simpa [M] using Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  have hH : M.IsHermitian := hM.isHermitian
  let U : Matrix (Fin p) (Fin p) ℂ := hH.eigenvectorUnitary
  let ev : Fin p → ℝ := hH.eigenvalues
  have hev : ∀ i, 0 ≤ ev i := hM.eigenvalues_nonneg
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let D_ev : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal (fun i ↦ (ev i : ℂ))
  let D_sq : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (ev i) : ℂ))
  have hDsq : D_sq * D_sq = D_ev := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal <| funext fun i ↦ by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev i)]
  have hspec : M = U * D_ev * Uᴴ := by
    simpa [U, ev, D_ev, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let Y : Matrix (Fin p) (Fin q) ℂ := Uᴴ * X
  have hYY : Y * Yᴴ = D_ev := by
    calc Y * Yᴴ = Uᴴ * M * U := by simp [Y, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Uᴴ * U) * D_ev * (Uᴴ * U) := by rw [hspec]; simp [Matrix.mul_assoc]
      _ = D_ev := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
  have hY_zero : ∀ i, ev i = 0 → ∀ j, Y i j = 0 := fun i hi j ↦ by
    have hsum : ∑ k : Fin q, ‖Y i k‖ ^ 2 = 0 := Complex.ofReal_injective <| by
      have hdiag : (Y * Yᴴ) i i = 0 := by rw [hYY]; simp [D_ev, hi]
      rw [Complex.ofReal_zero, ← hdiag]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖Y i k‖).mp hsum j (Finset.mem_univ j))
  let s : Fin p → ℝ := fun i ↦ Real.sqrt (Real.sqrt (ev i))
  have hs_sq : ∀ i, s i * s i = Real.sqrt (ev i) := fun i ↦ Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hs_ne : ∀ i, ev i ≠ 0 → s i ≠ 0 := fun i hi hs0 ↦
    hi ((Real.sqrt_eq_zero (hev i)).mp (by rw [← hs_sq i, hs0, mul_zero]))
  let D₁ : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal (fun i ↦ (s i : ℂ))
  let D₂ : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal (fun i ↦ if ev i = 0 then 0 else (((s i)⁻¹ : ℝ) : ℂ))
  refine ⟨U * D₁, D₂ * Y, ?_, ?_, ?_⟩
  · have hD12Y : D₁ * (D₂ * Y) = Y := by
      ext i j; simp only [D₁, D₂, Matrix.diagonal_mul]
      by_cases hi : ev i = 0
      · simp [hi, hY_zero i hi j]
      · simp only [hi, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (hs_ne i hi), Complex.ofReal_one, one_mul]
    symm; calc (U * D₁) * (D₂ * Y) = U * (D₁ * (D₂ * Y)) := by simp [Matrix.mul_assoc]
      _ = (U * Uᴴ) * X := by rw [hD12Y]; simp [Y, Matrix.mul_assoc]
      _ = X := by rw [hUU, Matrix.one_mul]
  · refine Complex.ofReal_injective ?_
    rw [← trace_mul_conjTranspose_eq_sum_norm_sq, ← trace_mul_conjTranspose_eq_sum_norm_sq]
    have hD1H : D₁ᴴ = D₁ := by ext i j; by_cases hij : i = j <;> simp [D₁, hij, Ne.symm]
    have hPP : (U * D₁) * (U * D₁)ᴴ = U * D_sq * Uᴴ := by
      rw [Matrix.conjTranspose_mul, hD1H, ← Matrix.mul_assoc, Matrix.mul_assoc U D₁ D₁,
        Matrix.diagonal_mul_diagonal]
      exact congrArg (fun d ↦ U * Matrix.diagonal d * Uᴴ) <|
        funext fun i ↦ by rw [← Complex.ofReal_mul, hs_sq i]
    rw [show ((U * D₁) * (U * D₁)ᴴ)ᴴ = (U * D₁) * (U * D₁)ᴴ by simp [Matrix.conjTranspose_mul], hPP]
    have hsq : (U * D_sq * Uᴴ) * (U * D_sq * Uᴴ) = X * Xᴴ := by
      calc _ = U * (D_sq * (Uᴴ * U) * D_sq) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * D_ev * Uᴴ := by rw [hU'U, Matrix.mul_one, hDsq]
        _ = X * Xᴴ := hspec.symm
    rw [hsq]
  · refine Complex.ofReal_injective ?_
    rw [← trace_mul_conjTranspose_eq_sum_norm_sq, ← trace_mul_conjTranspose_eq_sum_norm_sq]
    have hD2H : D₂ᴴ = D₂ := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : ev i = 0 <;> simp [D₂, hi]
      · simp [D₂, hij, Ne.symm hij]
    have hQQ : (D₂ * Y) * (D₂ * Y)ᴴ = D_sq := by
      rw [Matrix.conjTranspose_mul, hD2H, ← Matrix.mul_assoc, Matrix.mul_assoc D₂ Y Yᴴ, hYY,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; by_cases hi : ev i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, ← Complex.ofReal_mul]; congr 1
        have h4 : ev i = Real.sqrt (ev i) * (s i * s i) := by
          rw [hs_sq i, Real.mul_self_sqrt (hev i)]
        have hne := hs_ne i hi; conv_lhs => rw [h4]; field_simp [hne]
    rw [show ((D₂ * Y)ᴴ * (D₂ * Y))ᴴ = (D₂ * Y)ᴴ * (D₂ * Y) by simp [Matrix.conjTranspose_mul]]
    calc ((D₂ * Y)ᴴ * (D₂ * Y) * ((D₂ * Y)ᴴ * (D₂ * Y))).trace
        = (((D₂ * Y) * (D₂ * Y)ᴴ) * ((D₂ * Y) * (D₂ * Y)ᴴ)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = D_ev.trace := by rw [hQQ, hDsq]
      _ = (U * D_ev * Uᴴ).trace := by rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
      _ = (X * Xᴴ).trace := by rw [← hspec]

section OHPisier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Quadratic-form upper bound connecting bilinear combinations of entries of `ζ` with
`ohMatrixNorm ζ ^ 2`. -/
private lemma sum_norm_sq_bilinear_le_ohMatrixNorm_sq
    {m p k l : ℕ} (ζ : Matrix (Fin m) (Fin p) H)
    (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin p) (Fin l) ℂ)
    (hA : ∑ i, ∑ i', ‖(A * Aᴴ) i i'‖ ^ 2 ≤ 1) (hB : ∑ j, ∑ j', ‖(B * Bᴴ) j j'‖ ^ 2 ≤ 1) :
    ∑ a : Fin k, ∑ b : Fin l,
      ‖∑ i : Fin m, ∑ j : Fin p, (star (A i a) * B j b) • ζ i j‖ ^ 2 ≤ ohMatrixNorm ζ ^ 2 := by
  let S : ℝ := ∑ a : Fin k, ∑ b : Fin l,
    ‖∑ i : Fin m, ∑ j : Fin p, (star (A i a) * B j b) • ζ i j‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let y₀ : EuclideanSpace ℂ (Fin m × Fin m) := WithLp.toLp 2 fun r ↦ (A * Aᴴ) r.1 r.2
  let x₀ : EuclideanSpace ℂ (Fin p × Fin p) := WithLp.toLp 2 fun c ↦ (B * Bᴴ) c.1 c.2
  let T := Matrix.toEuclideanRectCLM (matrixPairingProd hilbertPairing ζ (ζ.map toConj))
  have hT_apply : ∀ r : Fin m × Fin m,
      (T x₀).ofLp r = (matrixPairingProd hilbertPairing ζ (ζ.map toConj) *ᵥ x₀.ofLp) r :=
    fun _ ↦ rfl
  have hinner : ((S : ℝ) : ℂ) = ⟪y₀, T x₀⟫_ℂ := by
    have hL : ((S : ℝ) : ℂ) = ∑ a : Fin k, ∑ b : Fin l,
        ⟪∑ i' : Fin m, ∑ j' : Fin p, (star (A i' a) * B j' b) • ζ i' j',
          ∑ i : Fin m, ∑ j : Fin p, (star (A i a) * B j b) • ζ i j⟫_ℂ := by
      simp only [S, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := H) _).symm
    have hR : ⟪y₀, T x₀⟫_ℂ = ∑ i : Fin m, ∑ i' : Fin m, ∑ j : Fin p, ∑ j' : Fin p,
        star ((A * Aᴴ) i i') * ⟪ζ i' j', ζ i j⟫_ℂ * (B * Bᴴ) j j' := by
      rw [PiLp.inner_apply]
      simp only [hT_apply, Matrix.mulVec, dotProduct, matrixPairingProd_apply, hilbertPairing_apply,
        Matrix.map_apply, ofConj_toConj, Fintype.sum_prod_type, RCLike.inner_apply,
        starRingEnd_apply, y₀, x₀]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [hL, hR]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.star_def,
      Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, starRingEnd_self_apply]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    simp only [← Fintype.sum_prod_type']
    let e : Fin k × Fin l × Fin m × Fin p × Fin m × Fin p ≃
        Fin m × Fin m × Fin p × Fin p × Fin k × Fin l :=
      { toFun := fun ⟨a, b, i, j, i', j'⟩ ↦ ⟨i, i', j, j', a, b⟩
        invFun := fun ⟨i, i', j, j', a, b⟩ ↦ ⟨a, b, i, j, i', j'⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨a, b, i, j, i', j'⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk]; ring
  have hy₀ : ‖y₀‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg y₀), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Real.sqrt_le_one.mpr hA
  have hx₀ : ‖x₀‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg x₀), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Real.sqrt_le_one.mpr hB
  have hnorm : S ≤ ‖y₀‖ * (ohMatrixNorm ζ ^ 2 * ‖x₀‖) := by
    rw [show S = ‖((S : ℝ) : ℂ)‖ by rw [Complex.norm_real, Real.norm_of_nonneg hS_nonneg], hinner,
      ohMatrixNorm_sq]
    exact (norm_inner_le_norm y₀ (T x₀)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm x₀) (norm_nonneg y₀))
  calc S ≤ ‖y₀‖ * (ohMatrixNorm ζ ^ 2 * ‖x₀‖) := hnorm
    _ ≤ 1 * (ohMatrixNorm ζ ^ 2 * 1) := mul_le_mul hy₀
        (mul_le_mul_of_nonneg_left hx₀ (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
        zero_le_one
    _ = ohMatrixNorm ζ ^ 2 := by ring

/-- Factorization identity rewriting the bilinear form of `⟪ζ, \overline{η}⟫` on `X = P₁ * Q₁`,
`Y = P₂ * Q₂` as a sum of Hilbert-space inner products. -/
private lemma pairing_sum_eq_sum_inner
    {m p n q k l : ℕ} (ζ : Matrix (Fin m) (Fin p) H) (η : Matrix (Fin n) (Fin q) H)
    (P₁ : Matrix (Fin p) (Fin l) ℂ) (Q₁ : Matrix (Fin l) (Fin q) ℂ)
    (P₂ : Matrix (Fin m) (Fin k) ℂ) (Q₂ : Matrix (Fin k) (Fin n) ℂ) :
    ∑ i : Fin m, ∑ s : Fin n, ∑ j : Fin p, ∑ t : Fin q,
      star ((P₂ * Q₂) i s) * hilbertPairing (ζ i j) ((η.map toConj) s t) * (P₁ * Q₁) j t =
    ∑ a : Fin k, ∑ b : Fin l,
      ⟪∑ s : Fin n, ∑ t : Fin q, (star (Q₂ᴴ s a) * Q₁ᴴ t b) • η s t,
        ∑ i : Fin m, ∑ j : Fin p, (star (P₂ i a) * P₁ j b) • ζ i j⟫_ℂ := by
  simp only [Matrix.mul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Matrix.conjTranspose_apply, hilbertPairing_apply, Matrix.map_apply, ofConj_toConj,
    RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  let e : Fin m × Fin n × Fin p × Fin q × Fin k × Fin l ≃
      Fin k × Fin l × Fin m × Fin p × Fin n × Fin q :=
    { toFun := fun ⟨i, s, j, t, a, b⟩ ↦ ⟨a, b, i, j, s, t⟩
      invFun := fun ⟨a, b, i, j, s, t⟩ ↦ ⟨i, s, j, t, a, b⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun ⟨i, s, j, t, a, b⟩ ↦ ?_
  simp only [e, Equiv.coe_fn_mk]; ring

/-- Cauchy–Schwarz bound on a double sum of inner products. -/
private lemma norm_sum_inner_le_sqrt_mul_sqrt {k l : ℕ} (u v : Fin k → Fin l → H) :
    ‖∑ a : Fin k, ∑ b : Fin l, ⟪u a b, v a b⟫_ℂ‖ ≤
      Real.sqrt (∑ a, ∑ b, ‖v a b‖ ^ 2) * Real.sqrt (∑ a, ∑ b, ‖u a b‖ ^ 2) := by
  have htri : ‖∑ a : Fin k, ∑ b : Fin l, ⟪u a b, v a b⟫_ℂ‖ ≤
      ∑ a : Fin k, ∑ b : Fin l, ‖v a b‖ * ‖u a b‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b _ ↦
        (norm_inner_le_norm (u a b) (v a b)).trans_eq (mul_comm _ _)
  refine htri.trans ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **Pisier's Matrix Schwarz Inequality** (Effros–Ruan 3.5.1):
`‖⟪ζ, \overline{η}⟫‖ ≤ ‖ζ‖_o * ‖η‖_o` for all rectangular matrices `ζ ∈ M_{m,p}(H)`,
`η ∈ M_{n,q}(H)`. -/
theorem pisier_matrix_schwarz {m p n q : ℕ} (ζ : Matrix (Fin m) (Fin p) H)
    (η : Matrix (Fin n) (Fin q) H) :
    Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ (η.map toConj)) ≤
      ohMatrixNorm ζ * ohMatrixNorm η := by
  rw [l2OpNorm_matrixPairingProd_le_iff _ _ _ (mul_nonneg (ohMatrixNorm_nonneg ζ)
    (ohMatrixNorm_nonneg η))]
  intro ξ y hξ hη
  let X : Matrix (Fin p) (Fin q) ℂ := Matrix.of fun j t ↦ ξ (j, t)
  let Y : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i s ↦ y (i, s)
  have hX : ∑ j, ∑ t, ‖X j t‖ ^ 2 ≤ 1 := by
    simpa [X, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using
      (sq_le_sq₀ (norm_nonneg ξ) zero_le_one).mpr hξ
  have hY : ∑ i, ∑ s, ‖Y i s‖ ^ 2 ≤ 1 := by
    simpa [Y, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using
      (sq_le_sq₀ (norm_nonneg y) zero_le_one).mpr hη
  obtain ⟨P₁, Q₁, hXeq, hP₁, hQ₁⟩ := exists_sq_factor_hs X
  obtain ⟨P₂, Q₂, hYeq, hP₂, hQ₂⟩ := exists_sq_factor_hs Y
  have hsum : ∑ i, ∑ s, ∑ j, ∑ t,
      star (y (i, s)) * hilbertPairing (ζ i j) ((η.map toConj) s t) * ξ (j, t) =
      ∑ a : Fin m, ∑ b : Fin p,
        ⟪∑ s, ∑ t, (star (Q₂ᴴ s a) * Q₁ᴴ t b) • η s t,
          ∑ i, ∑ j, (star (P₂ i a) * P₁ j b) • ζ i j⟫_ℂ := by
    rw [← pairing_sum_eq_sum_inner ζ η P₁ Q₁ P₂ Q₂]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [← hXeq, ← hYeq]; rfl
  rw [hsum]
  have hv_le := sum_norm_sq_bilinear_le_ohMatrixNorm_sq ζ P₂ P₁ (hP₂.trans_le hY) (hP₁.trans_le hX)
  have hu_le := sum_norm_sq_bilinear_le_ohMatrixNorm_sq η Q₂ᴴ Q₁ᴴ
    (by rwa [Matrix.conjTranspose_conjTranspose, hQ₂])
    (by rwa [Matrix.conjTranspose_conjTranspose, hQ₁])
  refine (norm_sum_inner_le_sqrt_mul_sqrt _ _).trans ?_
  calc _ ≤ Real.sqrt (ohMatrixNorm ζ ^ 2) * Real.sqrt (ohMatrixNorm η ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hv_le) (Real.sqrt_le_sqrt hu_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ohMatrixNorm ζ * ohMatrixNorm η := by
        rw [Real.sqrt_sq (ohMatrixNorm_nonneg ζ), Real.sqrt_sq (ohMatrixNorm_nonneg η)]

/-- Orthogonal splitting monotonicity for `ohMatrixNorm`: if every entry of `ζ₁` is orthogonal to
every entry of `ζ₂`, then `‖ζ₁‖_o ≤ ‖ζ₁ + ζ₂‖_o`. -/
theorem ohMatrixNorm_le_add_of_orthogonal {m p : ℕ} (ζ₁ ζ₂ : Matrix (Fin m) (Fin p) H)
    (horth : ∀ i j i' j', ⟪ζ₁ i j, ζ₂ i' j'⟫_ℂ = 0) :
    ohMatrixNorm ζ₁ ≤ ohMatrixNorm (ζ₁ + ζ₂) := by
  refine (sq_le_sq₀ (ohMatrixNorm_nonneg _) (ohMatrixNorm_nonneg _)).mp ?_
  rw [ohMatrixNorm_sq, l2OpNorm_matrixPairingProd_le_iff _ _ _ (sq_nonneg _)]
  intro ξ y hξ hη
  let X : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun j t ↦ ξ (j, t)
  let Y : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i s ↦ y (i, s)
  have hX : ∑ j, ∑ t, ‖X j t‖ ^ 2 ≤ 1 := by
    simpa [X, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using
      (sq_le_sq₀ (norm_nonneg ξ) zero_le_one).mpr hξ
  have hY : ∑ i, ∑ s, ‖Y i s‖ ^ 2 ≤ 1 := by
    simpa [Y, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using
      (sq_le_sq₀ (norm_nonneg y) zero_le_one).mpr hη
  obtain ⟨P₁, Q₁, hXeq, hP₁, hQ₁⟩ := exists_sq_factor_hs X
  obtain ⟨P₂, Q₂, hYeq, hP₂, hQ₂⟩ := exists_sq_factor_hs Y
  have hsum : ∑ i, ∑ s, ∑ j, ∑ t,
      star (y (i, s)) * hilbertPairing (ζ₁ i j) ((ζ₁.map toConj) s t) * ξ (j, t) =
      ∑ a : Fin m, ∑ b : Fin p,
        ⟪∑ s, ∑ t, (star (Q₂ᴴ s a) * Q₁ᴴ t b) • ζ₁ s t,
          ∑ i, ∑ j, (star (P₂ i a) * P₁ j b) • ζ₁ i j⟫_ℂ := by
    rw [← pairing_sum_eq_sum_inner ζ₁ ζ₁ P₁ Q₁ P₂ Q₂]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [← hXeq, ← hYeq]; rfl
  rw [hsum]
  have hpyth : ∀ {k l : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin p) (Fin l) ℂ)
      (a : Fin k) (b : Fin l),
      ‖∑ i, ∑ j, (star (A i a) * B j b) • ζ₁ i j‖ ^ 2 ≤
      ‖∑ i, ∑ j, (star (A i a) * B j b) • (ζ₁ + ζ₂) i j‖ ^ 2 := fun A B a b ↦ by
    have hsplit : ∑ i, ∑ j, (star (A i a) * B j b) • (ζ₁ + ζ₂) i j =
        (∑ i, ∑ j, (star (A i a) * B j b) • ζ₁ i j) +
        (∑ i, ∑ j, (star (A i a) * B j b) • ζ₂ i j) := by simp [smul_add, Finset.sum_add_distrib]
    have ho : ⟪∑ i, ∑ j, (star (A i a) * B j b) • ζ₁ i j,
        ∑ i, ∑ j, (star (A i a) * B j b) • ζ₂ i j⟫_ℂ = 0 := by
      simp [sum_inner, inner_sum, inner_smul_left, inner_smul_right, horth]
    rw [hsplit, @norm_add_sq ℂ, RCLike.re_to_complex, ho]
    simp only [Complex.zero_re, mul_zero, add_zero]
    linarith [sq_nonneg ‖∑ i, ∑ j, (star (A i a) * B j b) • ζ₂ i j‖]
  have hv_le : ∑ a, ∑ b, ‖∑ i, ∑ j, (star (P₂ i a) * P₁ j b) • ζ₁ i j‖ ^ 2 ≤
      ohMatrixNorm (ζ₁ + ζ₂) ^ 2 :=
    (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpyth P₂ P₁ a b).trans <|
      sum_norm_sq_bilinear_le_ohMatrixNorm_sq (ζ₁ + ζ₂) P₂ P₁ (hP₂.trans_le hY) (hP₁.trans_le hX)
  have hu_le : ∑ a, ∑ b, ‖∑ s, ∑ t, (star (Q₂ᴴ s a) * Q₁ᴴ t b) • ζ₁ s t‖ ^ 2 ≤
      ohMatrixNorm (ζ₁ + ζ₂) ^ 2 :=
    (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpyth Q₂ᴴ Q₁ᴴ a b).trans <|
      sum_norm_sq_bilinear_le_ohMatrixNorm_sq (ζ₁ + ζ₂) Q₂ᴴ Q₁ᴴ
        (by rwa [Matrix.conjTranspose_conjTranspose, hQ₂])
        (by rwa [Matrix.conjTranspose_conjTranspose, hQ₁])
  refine (norm_sum_inner_le_sqrt_mul_sqrt _ _).trans ?_
  calc _ ≤ Real.sqrt (ohMatrixNorm (ζ₁ + ζ₂) ^ 2) * Real.sqrt (ohMatrixNorm (ζ₁ + ζ₂) ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hv_le) (Real.sqrt_le_sqrt hu_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ohMatrixNorm (ζ₁ + ζ₂) ^ 2 := by rw [Real.sqrt_sq (ohMatrixNorm_nonneg _), sq]

/-- Complete contractivity of orthogonal projection onto any closed subspace `K ≤ H` in `H_o`. -/
theorem ohMatrixNorm_starProjection_le (K : Submodule ℂ H) [K.HasOrthogonalProjection] {m p : ℕ}
    (ζ : Matrix (Fin m) (Fin p) H) :
    ohMatrixNorm (ζ.map K.starProjection) ≤ ohMatrixNorm ζ := by
  let ζ₁ : Matrix (Fin m) (Fin p) H := ζ.map K.starProjection
  let ζ₂ : Matrix (Fin m) (Fin p) H := ζ.map fun x ↦ x - K.starProjection x
  have hadd : ζ₁ + ζ₂ = ζ := by ext i j; simp [ζ₁, ζ₂]
  conv_rhs => rw [← hadd]
  refine ohMatrixNorm_le_add_of_orthogonal ζ₁ ζ₂ fun i j i' j' ↦ ?_
  exact (Submodule.mem_orthogonal K (ζ₂ i' j')).mp
    (Submodule.sub_starProjection_mem_orthogonal (ζ i' j')) (ζ₁ i j)
    (Submodule.starProjection_apply_mem K (ζ i j))

/-- Rank-one orthogonal projection `ϕ_e(ζ) = ⟪e, ζ⟫_ℂ • e` along a unit vector `e`. -/
def projAlong (e : H) : H →ₗ[ℂ] H where
  toFun ζ := ⟪e, ζ⟫_ℂ • e
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' c x := by rw [inner_smul_right, mul_smul]; rfl

/-- Orthogonal complement projection `φ_e(ζ) = ζ - ⟪e, ζ⟫_ℂ • e` onto `{e}ᗮ`. -/
def projPerp (e : H) : H →ₗ[ℂ] H := LinearMap.id - projAlong e

@[simp] theorem projAlong_apply (e ζ : H) : projAlong e ζ = ⟪e, ζ⟫_ℂ • e := rfl
@[simp] theorem projPerp_apply (e ζ : H) : projPerp e ζ = ζ - ⟪e, ζ⟫_ℂ • e := rfl

/-- Complete contractivity `‖ϕ_e^{(n)}(ζ)‖_o ≤ ‖ζ‖_o` for the rank-one projection along `e`. -/
theorem ohMatrixNorm_projAlong_le {e : H} (he : ‖e‖ = 1) {m p : ℕ}
    (ζ : Matrix (Fin m) (Fin p) H) :
    ohMatrixNorm (ζ.map (projAlong e)) ≤ ohMatrixNorm ζ := by
  have hadd : ζ.map (projAlong e) + ζ.map (projPerp e) = ζ := by ext i j; simp
  conv_rhs => rw [← hadd]
  refine ohMatrixNorm_le_add_of_orthogonal _ _ fun i j i' j' ↦ ?_
  simp only [Matrix.map_apply, projAlong_apply, projPerp_apply, inner_smul_left, inner_sub_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he]
  simp; ring

/-- Complete contractivity `‖φ_e^{(n)}(ζ)‖_o ≤ ‖ζ‖_o` for the projection onto `{e}ᗮ`. -/
theorem ohMatrixNorm_projPerp_le {e : H} (he : ‖e‖ = 1) {m p : ℕ}
    (ζ : Matrix (Fin m) (Fin p) H) :
    ohMatrixNorm (ζ.map (projPerp e)) ≤ ohMatrixNorm ζ := by
  have hadd : ζ.map (projPerp e) + ζ.map (projAlong e) = ζ := by ext i j; simp
  conv_rhs => rw [← hadd]
  refine ohMatrixNorm_le_add_of_orthogonal _ _ fun i j i' j' ↦ ?_
  simp only [Matrix.map_apply, projAlong_apply, projPerp_apply, inner_smul_right, inner_sub_left,
    inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he, ← inner_conj_symm (ζ i j) e]
  simp

/-- Triangle inequality for `ohMatrixNorm`, derived from Pisier's Matrix Schwarz Inequality. -/
theorem ohMatrixNorm_add_le {m n : ℕ} (ζ₁ ζ₂ : Matrix (Fin m) (Fin n) H) :
    ohMatrixNorm (ζ₁ + ζ₂) ≤ ohMatrixNorm ζ₁ + ohMatrixNorm ζ₂ := by
  refine (sq_le_sq₀ (ohMatrixNorm_nonneg _)
    (add_nonneg (ohMatrixNorm_nonneg ζ₁) (ohMatrixNorm_nonneg ζ₂))).mp ?_
  let M : Matrix (Fin m) (Fin n) H → Matrix (Fin m) (Fin n) H →
      Matrix (Fin m × Fin m) (Fin n × Fin n) ℂ :=
    fun a b ↦ matrixPairingProd hilbertPairing a (b.map toConj)
  have hsplit : M (ζ₁ + ζ₂) (ζ₁ + ζ₂) = M ζ₁ ζ₁ + M ζ₁ ζ₂ + M ζ₂ ζ₁ + M ζ₂ ζ₂ := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [M, matrixPairingProd_apply, Matrix.add_apply, Matrix.map_apply, toConj_add,
      hilbertPairing_apply, ofConj_add, ofConj_toConj, inner_add_left, inner_add_right]; ring
  rw [ohMatrixNorm_sq, show matrixPairingProd hilbertPairing (ζ₁ + ζ₂) ((ζ₁ + ζ₂).map toConj) =
    M (ζ₁ + ζ₂) (ζ₁ + ζ₂) from rfl, hsplit]
  have h1 := Matrix.l2OpNorm_add_le (M ζ₁ ζ₁ + M ζ₁ ζ₂ + M ζ₂ ζ₁) (M ζ₂ ζ₂)
  have h2 := Matrix.l2OpNorm_add_le (M ζ₁ ζ₁ + M ζ₁ ζ₂) (M ζ₂ ζ₁)
  have h3 := Matrix.l2OpNorm_add_le (M ζ₁ ζ₁) (M ζ₁ ζ₂)
  have hs12 : Matrix.l2OpNorm (M ζ₁ ζ₂) ≤ ohMatrixNorm ζ₁ * ohMatrixNorm ζ₂ :=
    pisier_matrix_schwarz ζ₁ ζ₂
  have hs21 : Matrix.l2OpNorm (M ζ₂ ζ₁) ≤ ohMatrixNorm ζ₂ * ohMatrixNorm ζ₁ :=
    pisier_matrix_schwarz ζ₂ ζ₁
  rw [show Matrix.l2OpNorm (M ζ₂ ζ₂) = ohMatrixNorm ζ₂ ^ 2 from (ohMatrixNorm_sq ζ₂).symm] at h1
  rw [show Matrix.l2OpNorm (M ζ₁ ζ₁) = ohMatrixNorm ζ₁ ^ 2 from (ohMatrixNorm_sq ζ₁).symm] at h3
  nlinarith

/-- Ruan's axiom `(R₂)` for `ohMatrixNorm`: block-diagonal `L∞` identity. -/
theorem ohMatrixNorm_finBlockDiag {m₁ m₂ n₁ n₂ : ℕ} (ζ : Matrix (Fin m₁) (Fin n₁) H)
    (η : Matrix (Fin m₂) (Fin n₂) H) :
    ohMatrixNorm (Matrix.finBlockDiag ζ η) = max (ohMatrixNorm ζ) (ohMatrixNorm η) := by
  let eRow : Fin (m₁ + m₂) × Fin (m₁ + m₂) ≃
      ((Fin m₁ × Fin m₁) ⊕ (Fin m₁ × Fin m₂)) ⊕ ((Fin m₂ × Fin m₁) ⊕ (Fin m₂ × Fin m₂)) :=
    (Equiv.prodCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      ((Equiv.sumProdDistrib _ _ _).trans
        (Equiv.sumCongr (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)))
  let eCol : Fin (n₁ + n₂) × Fin (n₁ + n₂) ≃
      ((Fin n₁ × Fin n₁) ⊕ (Fin n₁ × Fin n₂)) ⊕ ((Fin n₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)) :=
    (Equiv.prodCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      ((Equiv.sumProdDistrib _ _ _).trans
        (Equiv.sumCongr (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)))
  let M₁₁ := matrixPairingProd hilbertPairing ζ (ζ.map toConj)
  let M₁₂ := matrixPairingProd hilbertPairing ζ (η.map toConj)
  let M₂₁ := matrixPairingProd hilbertPairing η (ζ.map toConj)
  let M₂₂ := matrixPairingProd hilbertPairing η (η.map toConj)
  have hbd : matrixPairingProd hilbertPairing (Matrix.finBlockDiag ζ η)
      ((Matrix.finBlockDiag ζ η).map toConj) =
      Matrix.reindex eRow.symm eCol.symm
        (Matrix.fromBlocks (Matrix.fromBlocks M₁₁ 0 0 M₁₂) 0 0
          (Matrix.fromBlocks M₂₁ 0 0 M₂₂)) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hs : finSumFinEquiv.symm s with s₁ | s₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      rcases ht : finSumFinEquiv.symm t with t₁ | t₂ <;>
      simp [eRow, eCol, M₁₁, M₁₂, M₂₁, M₂₂, hi, hs, hj, ht, Matrix.finBlockDiag_def,
        Equiv.prodSumDistrib]
  have hnorm : Matrix.l2OpNorm (matrixPairingProd hilbertPairing (Matrix.finBlockDiag ζ η)
      ((Matrix.finBlockDiag ζ η).map toConj)) =
      max (Matrix.l2OpNorm M₁₁) (Matrix.l2OpNorm M₂₂) := by
    rw [hbd, Matrix.l2OpNorm_reindex, Matrix.l2OpNorm_fromBlocks_zero,
      Matrix.l2OpNorm_fromBlocks_zero, Matrix.l2OpNorm_fromBlocks_zero]
    have hprod_le : ohMatrixNorm ζ * ohMatrixNorm η ≤
        max (Matrix.l2OpNorm M₁₁) (Matrix.l2OpNorm M₂₂) := by
      rw [← ohMatrixNorm_sq ζ, ← ohMatrixNorm_sq η]
      rcases le_total (ohMatrixNorm ζ) (ohMatrixNorm η) with h | h
      · exact le_max_of_le_right <| by nlinarith [ohMatrixNorm_nonneg ζ, ohMatrixNorm_nonneg η]
      · exact le_max_of_le_left <| by nlinarith [ohMatrixNorm_nonneg ζ, ohMatrixNorm_nonneg η]
    have h12 : Matrix.l2OpNorm M₁₂ ≤ max (Matrix.l2OpNorm M₁₁) (Matrix.l2OpNorm M₂₂) :=
      (pisier_matrix_schwarz ζ η).trans hprod_le
    have h21 : Matrix.l2OpNorm M₂₁ ≤ max (Matrix.l2OpNorm M₁₁) (Matrix.l2OpNorm M₂₂) :=
      (pisier_matrix_schwarz η ζ).trans (by rw [mul_comm]; exact hprod_le)
    exact le_antisymm (max_le (max_le (le_max_left _ _) h12) (max_le h21 (le_max_right _ _)))
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  rw [ohMatrixNorm, hnorm, Monotone.map_max (f := Real.sqrt) (fun _ _ h ↦ Real.sqrt_le_sqrt h)]
  rfl

end OHPisier

/-- Wrapper equipping a complex Hilbert space `H` with Pisier's operator Hilbert space structure
`H_o` (`OperatorSpace ℂ (OpHilbert H)`). -/
@[ext] structure OpHilbert (H : Type*) where
  /-- Unwrap a vector in `OpHilbert H` back to `H`. -/
  ofOpHilbert : H

/-- Canonical equivalence `H ≃ OpHilbert H`. -/
def toOpHilbert {H : Type*} : H ≃ OpHilbert H := ⟨OpHilbert.mk, OpHilbert.ofOpHilbert,
  fun _ ↦ rfl, fun _ ↦ rfl⟩

section OpHilbertInstances

variable {H : Type*}

instance instAddCommGroupOpHilbert [AddCommGroup H] : AddCommGroup (OpHilbert H) where
  add x y := ⟨x.ofOpHilbert + y.ofOpHilbert⟩
  add_assoc x y z := OpHilbert.ext (add_assoc x.ofOpHilbert y.ofOpHilbert z.ofOpHilbert)
  zero := ⟨0⟩
  zero_add x := OpHilbert.ext (zero_add x.ofOpHilbert)
  add_zero x := OpHilbert.ext (add_zero x.ofOpHilbert)
  nsmul n x := ⟨n • x.ofOpHilbert⟩
  nsmul_zero x := OpHilbert.ext (zero_nsmul x.ofOpHilbert)
  nsmul_succ n x := OpHilbert.ext (succ_nsmul x.ofOpHilbert n)
  neg x := ⟨-x.ofOpHilbert⟩
  sub x y := ⟨x.ofOpHilbert - y.ofOpHilbert⟩
  sub_eq_add_neg x y := OpHilbert.ext (sub_eq_add_neg x.ofOpHilbert y.ofOpHilbert)
  zsmul n x := ⟨n • x.ofOpHilbert⟩
  zsmul_zero' x := OpHilbert.ext (zero_zsmul x.ofOpHilbert)
  zsmul_succ' n x := OpHilbert.ext (SubNegMonoid.zsmul_succ' n x.ofOpHilbert)
  zsmul_neg' n x := OpHilbert.ext (SubNegMonoid.zsmul_neg' n x.ofOpHilbert)
  neg_add_cancel x := OpHilbert.ext (neg_add_cancel x.ofOpHilbert)
  add_comm x y := OpHilbert.ext (add_comm x.ofOpHilbert y.ofOpHilbert)

instance instSMulComplexOpHilbert [SMul ℂ H] : SMul ℂ (OpHilbert H) where
  smul c x := ⟨c • x.ofOpHilbert⟩

instance instModuleComplexOpHilbert [AddCommGroup H] [Module ℂ H] : Module ℂ (OpHilbert H) where
  one_smul x := OpHilbert.ext (one_smul ℂ x.ofOpHilbert)
  mul_smul c₁ c₂ x := OpHilbert.ext (mul_smul c₁ c₂ x.ofOpHilbert)
  smul_zero c := OpHilbert.ext (smul_zero c)
  smul_add c x y := OpHilbert.ext (smul_add c x.ofOpHilbert y.ofOpHilbert)
  add_smul c₁ c₂ x := OpHilbert.ext (add_smul c₁ c₂ x.ofOpHilbert)
  zero_smul x := OpHilbert.ext (zero_smul ℂ x.ofOpHilbert)

instance instNormedAddCommGroupOpHilbert [NormedAddCommGroup H] :
    NormedAddCommGroup (OpHilbert H) :=
  NormedAddCommGroup.induced (OpHilbert H) H
    (AddMonoidHom.mk' OpHilbert.ofOpHilbert fun _ _ ↦ rfl) fun _ _ h ↦ OpHilbert.ext h

instance instInnerComplexOpHilbert [Inner ℂ H] : Inner ℂ (OpHilbert H) where
  inner x y := ⟪x.ofOpHilbert, y.ofOpHilbert⟫_ℂ

instance instInnerProductSpaceComplexOpHilbert [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : InnerProductSpace ℂ (OpHilbert H) where
  norm_smul_le c x := norm_smul_le c x.ofOpHilbert
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x.ofOpHilbert
  conj_inner_symm x y := inner_conj_symm x.ofOpHilbert y.ofOpHilbert
  add_left x y z := inner_add_left x.ofOpHilbert y.ofOpHilbert z.ofOpHilbert
  smul_left x y c := inner_smul_left x.ofOpHilbert y.ofOpHilbert c

instance instCompleteSpaceOpHilbert [NormedAddCommGroup H] [CompleteSpace H] :
    CompleteSpace (OpHilbert H) :=
  (IsUniformInducing.completeSpace_congr (f := OpHilbert.ofOpHilbert) ⟨rfl⟩
    fun x ↦ ⟨toOpHilbert x, rfl⟩).2 ‹_›

instance instStarOpHilbert [Star H] : Star (OpHilbert H) where star x := ⟨star x.ofOpHilbert⟩

instance instStarAddMonoidOpHilbert [AddCommGroup H] [StarAddMonoid H] :
    StarAddMonoid (OpHilbert H) where
  star_involutive x := OpHilbert.ext (star_star x.ofOpHilbert)
  star_add x y := OpHilbert.ext (star_add x.ofOpHilbert y.ofOpHilbert)

instance instStarModuleComplexOpHilbert [AddCommGroup H] [Module ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] : StarModule ℂ (OpHilbert H) where
  star_smul c x := OpHilbert.ext (star_smul c x.ofOpHilbert)

instance instIsHilbertStarSpaceOpHilbert [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] :
    IsHilbertStarSpace (OpHilbert H) where
  inner_star_star x y := inner_star_star x.ofOpHilbert y.ofOpHilbert

/-- Canonical `OperatorSpace ℂ` structure on Pisier's operator Hilbert space `OpHilbert H`. -/
instance instOperatorSpaceOpHilbert [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    OperatorSpace ℂ (OpHilbert H) where
  matrixNorm _ _ ζ := ohMatrixNorm (ζ.map OpHilbert.ofOpHilbert)
  matrixNorm_one_one v := ohMatrixNorm_one_one v.ofOpHilbert
  matrixNorm_add_le x y := ohMatrixNorm_add_le _ _
  matrixNorm_smul c x := ohMatrixNorm_smul c _
  ruan_bimodule_le α x β := by
    let f : OpHilbert H →ₗ[ℂ] H := ⟨⟨OpHilbert.ofOpHilbert, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    change ohMatrixNorm ((Matrix.opBimodule α x β).map f) ≤ _
    rw [Matrix.map_opBimodule f α x β]; exact ohMatrixNorm_opBimodule_le α _ β
  ruan_blockDiag x y := by
    let f : ZeroHom (OpHilbert H) H := ⟨OpHilbert.ofOpHilbert, rfl⟩
    change ohMatrixNorm ((Matrix.finBlockDiag x y).map f) = _
    rw [Matrix.map_finBlockDiag f x y]; exact ohMatrixNorm_finBlockDiag _ _

end OpHilbertInstances

section OHSelfDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The matrix unit ball `\mathfrak{B} = ball ‖·‖_o` of the operator Hilbert space `H_o`
as a quantum set. -/
def ohBall : QuantumSet H := fun _ ↦ {ζ | ohMatrixNorm ζ ≤ 1}

@[simp] theorem mem_ohBall_iff {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ζ ∈ ohBall n ↔ ohMatrixNorm ζ ≤ 1 := Iff.rfl

/-- `ohBall` is an absolutely matrix convex quantum set in `M(H)`. -/
theorem isAbsMatrixConvex_ohBall : (ohBall (H := H)).IsAbsMatrixConvex :=
  ⟨fun {m n x y} hx hy ↦ by rw [mem_ohBall_iff, ohMatrixNorm_finBlockDiag]; exact max_le hx hy,
   fun {m n α x β} hα hβ hx ↦ (ohMatrixNorm_opBimodule_le α x β).trans <|
     (mul_le_mul (mul_le_mul hα hx (ohMatrixNorm_nonneg _) zero_le_one) hβ
       (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one zero_le_one)).trans_eq (by ring)⟩

/-- **Self-duality of the operator Hilbert space** (Effros–Ruan 3.5.2, Section 3.2 line 1120):
`\mathfrak{B}^⊙ = \overline{\mathfrak{B}}` with respect to the duality `(H, \overline{H})`. -/
theorem absMatrixPolar_ohBall :
    QuantumSet.absMatrixPolar hilbertPairing (ohBall (H := H)) = QuantumSet.map toConj ohBall := by
  ext n w
  let η : Matrix (Fin n) (Fin n) H := w.map ConjHilbert.ofConj
  have hw : w = η.map toConj := by ext i j; rfl
  constructor
  · intro hpol; refine ⟨η, ?_, hw.symm⟩; rw [mem_ohBall_iff]
    by_cases h0 : ohMatrixNorm η = 0
    · linarith
    · have hpos : 0 < ohMatrixNorm η := lt_of_le_of_ne (ohMatrixNorm_nonneg η) (Ne.symm h0)
      have hζ : (((ohMatrixNorm η)⁻¹ : ℂ) • η) ∈ ohBall n := by
        rw [mem_ohBall_iff, ohMatrixNorm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
      have hle := hpol n _ hζ
      have hpair : matrixPairingProd hilbertPairing (((ohMatrixNorm η)⁻¹ : ℂ) • η) w =
          ((ohMatrixNorm η)⁻¹ : ℂ) • matrixPairingProd hilbertPairing η (η.map toConj) := by
        rw [hw]; ext ⟨i, s⟩ ⟨j, t⟩; simp [matrixPairingProd_apply, hilbertPairing_apply]
      rw [hpair, Matrix.l2OpNorm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, ← ohMatrixNorm_sq η, sq,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hle
      exact hle
  · rintro ⟨η', hη', rfl⟩ m ζ hζ
    exact (pisier_matrix_schwarz ζ η').trans <|
      (mul_le_mul hζ hη' (ohMatrixNorm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Dual characterization of `ohMatrixNorm` via `sSup` over `\overline{\mathfrak{B}}_n`
(Section 3.2 line 1122). -/
theorem ohMatrixNorm_eq_sSup_matrixPairingProd {n : ℕ} (ζ : Matrix (Fin n) (Fin n) H) :
    ohMatrixNorm ζ =
      sSup {Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ w) |
        w ∈ QuantumSet.map toConj (ohBall (H := H)) n} := by
  let S : Set ℝ := {Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ w) |
    w ∈ QuantumSet.map toConj (ohBall (H := H)) n}
  have hne : S.Nonempty :=
    ⟨_, (0 : Matrix (Fin n) (Fin n) H).map toConj, ⟨0, by simp [mem_ohBall_iff], rfl⟩, rfl⟩
  have hbdd : BddAbove S := ⟨ohMatrixNorm ζ, by
    rintro _ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
    exact (pisier_matrix_schwarz ζ η).trans (mul_le_of_le_one_right (ohMatrixNorm_nonneg ζ) hη)⟩
  refine le_antisymm ?_ (csSup_le hne fun r ⟨_, ⟨η, hη, rfl⟩, hr⟩ ↦
    hr ▸ (pisier_matrix_schwarz ζ η).trans (mul_le_of_le_one_right (ohMatrixNorm_nonneg ζ) hη))
  by_cases h0 : ohMatrixNorm ζ = 0
  · rw [h0]
    exact (Matrix.l2OpNorm_nonneg _).trans
      (le_csSup hbdd ⟨(0 : Matrix (Fin n) (Fin n) H).map toConj,
        ⟨0, by simp [mem_ohBall_iff], rfl⟩, rfl⟩)
  · have hpos : 0 < ohMatrixNorm ζ := lt_of_le_of_ne (ohMatrixNorm_nonneg ζ) (Ne.symm h0)
    let η : Matrix (Fin n) (Fin n) H := ((ohMatrixNorm ζ)⁻¹ : ℂ) • ζ
    have hη : η ∈ ohBall n := by
      rw [mem_ohBall_iff, ohMatrixNorm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    have hpair : matrixPairingProd hilbertPairing ζ (η.map toConj) =
        ((ohMatrixNorm ζ)⁻¹ : ℂ) • matrixPairingProd hilbertPairing ζ (ζ.map toConj) := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp [η, matrixPairingProd_apply, hilbertPairing_apply]
    have hval : Matrix.l2OpNorm (matrixPairingProd hilbertPairing ζ (η.map toConj)) =
        ohMatrixNorm ζ := by
      rw [hpair, Matrix.l2OpNorm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, ← ohMatrixNorm_sq ζ, sq,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    rw [← hval]; exact le_csSup hbdd ⟨η.map toConj, ⟨η, hη, rfl⟩, rfl⟩

end OHSelfDuality

end OperatorHilbertSpace

end

end Papers.arxiv_1811_01170
