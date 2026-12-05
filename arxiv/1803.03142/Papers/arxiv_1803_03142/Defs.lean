module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shavkat Ayupov, Karimbergen Kudaybergenov,
   "Local automorphisms on finite-dimensional Lie and Leibniz algebras", arXiv:1803.03142,
   https://arxiv.org/abs/1803.03142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.DynkinIndex
public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Lie.Killing.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Definitions and Algebraic Infrastructure for arXiv:1803.03142

Shared definitions (`IsLocalAssocAut`, `IsAssocAntiAut`, `IsLieAntiAut`), matrix transpose
similarity (`matrix_isSimilar_transpose`, `exists_gl_conj_eq_transpose`), Killing and simplicity
properties of `sl ι K`, and strongly regular diagonal elements of `sl (Fin n) K` used across the
formalization of Ayupov and Kudaybergenov, *Local automorphisms on finite-dimensional Lie and
Leibniz algebras* (`arXiv:1803.03142`, standard Lean axioms).
-/

public section

namespace Papers.arxiv_1803_03142

/-! ### 1. Local automorphisms and anti-automorphisms -/

section LocalAndAntiAuts

open Matrix

/-- A linear endomorphism `Δ : A →ₗ[R] A` of an associative `R`-algebra `A` is a *local
automorphism* if at every element `x : A` it agrees with some global `R`-algebra automorphism. -/
def IsLocalAssocAut {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (Δ : A →ₗ[R] A) : Prop :=
  ∀ x : A, ∃ φ : A ≃ₐ[R] A, Δ x = φ x

/-- Definitional unfolding of `IsLocalAssocAut`. -/
theorem isLocalAssocAut_def {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (Δ : A →ₗ[R] A) :
    IsLocalAssocAut Δ = ∀ x : A, ∃ φ : A ≃ₐ[R] A, Δ x = φ x := by
  rfl

/-- Characterization of `IsLocalAssocAut`. -/
@[simp]
theorem isLocalAssocAut_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {Δ : A →ₗ[R] A} :
    IsLocalAssocAut Δ ↔ ∀ x : A, ∃ φ : A ≃ₐ[R] A, Δ x = φ x := by
  rfl

/-- Every global `R`-algebra automorphism is a local associative automorphism. -/
theorem isLocalAssocAut_toLinearMap {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : A ≃ₐ[R] A) : IsLocalAssocAut φ.toLinearMap :=
  fun _ ↦ ⟨φ, rfl⟩

/-- Every local associative automorphism is injective. -/
theorem IsLocalAssocAut.injective {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {Δ : A →ₗ[R] A} (hΔ : IsLocalAssocAut Δ) : Function.Injective Δ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨φ, hφ⟩ := hΔ x
  rw [hx, ← map_zero φ] at hφ
  exact φ.injective hφ.symm

/-- Over a field, every local associative automorphism of a finite-dimensional algebra is
bijective. -/
theorem IsLocalAssocAut.bijective {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] {Δ : A →ₗ[K] A} (hΔ : IsLocalAssocAut Δ) : Function.Bijective Δ :=
  ⟨hΔ.injective, LinearMap.injective_iff_surjective.mp hΔ.injective⟩

/-- Precomposing a local associative automorphism with an algebra automorphism yields a local
associative automorphism. -/
theorem IsLocalAssocAut.comp_algEquiv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {Δ : A →ₗ[R] A} (hΔ : IsLocalAssocAut Δ) (ψ : A ≃ₐ[R] A) :
    IsLocalAssocAut (Δ.comp ψ.toLinearMap) := fun x ↦ by
  obtain ⟨φ, hφ⟩ := hΔ (ψ x)
  exact ⟨ψ.trans φ, by simpa using hφ⟩

/-- Postcomposing a local associative automorphism with an algebra automorphism yields a local
associative automorphism. -/
theorem IsLocalAssocAut.algEquiv_comp {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {Δ : A →ₗ[R] A} (hΔ : IsLocalAssocAut Δ) (ψ : A ≃ₐ[R] A) :
    IsLocalAssocAut (ψ.toLinearMap.comp Δ) := fun x ↦ by
  obtain ⟨φ, hφ⟩ := hΔ x
  exact ⟨φ.trans ψ, by simpa using congrArg ψ hφ⟩

/-- A linear endomorphism `φ : A →ₗ[R] A` of an associative `R`-algebra `A` is an
*anti-automorphism* if it is bijective and reverses multiplication. -/
def IsAssocAntiAut {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : A →ₗ[R] A) : Prop :=
  Function.Bijective φ ∧ ∀ x y : A, φ (x * y) = φ y * φ x

/-- Definitional unfolding of `IsAssocAntiAut`. -/
theorem isAssocAntiAut_def {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : A →ₗ[R] A) :
    IsAssocAntiAut φ = (Function.Bijective φ ∧ ∀ x y : A, φ (x * y) = φ y * φ x) := by
  rfl

/-- Characterization of `IsAssocAntiAut`. -/
@[simp]
theorem isAssocAntiAut_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] A} :
    IsAssocAntiAut φ ↔ Function.Bijective φ ∧ ∀ x y : A, φ (x * y) = φ y * φ x := by
  rfl

/-- Bijectivity of an associative algebra anti-automorphism. -/
theorem IsAssocAntiAut.bijective {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] A} (hφ : IsAssocAntiAut φ) : Function.Bijective φ :=
  (isAssocAntiAut_iff.mp hφ).1

/-- An associative algebra anti-automorphism reverses products. -/
theorem IsAssocAntiAut.map_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] A} (hφ : IsAssocAntiAut φ) (x y : A) : φ (x * y) = φ y * φ x :=
  (isAssocAntiAut_iff.mp hφ).2 x y

/-- An associative algebra anti-automorphism fixes `1`. -/
theorem IsAssocAntiAut.map_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] A} (hφ : IsAssocAntiAut φ) : φ 1 = 1 := by
  obtain ⟨x, hx⟩ := hφ.bijective.surjective 1
  calc
    φ 1 = φ 1 * 1 := (mul_one _).symm
    _ = φ 1 * φ x := by rw [hx]
    _ = φ (x * 1) := (hφ.map_mul x 1).symm
    _ = φ x := by rw [mul_one]
    _ = 1 := hx

/-- Promotes an associative algebra anti-automorphism to a linear equivalence. -/
noncomputable def IsAssocAntiAut.toLinearEquiv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] A} (hφ : IsAssocAntiAut φ) : A ≃ₗ[R] A :=
  LinearEquiv.ofBijective φ hφ.bijective

/-- Underlying map of `IsAssocAntiAut.toLinearEquiv`. -/
@[simp]
theorem IsAssocAntiAut.coe_toLinearEquiv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] A} (hφ : IsAssocAntiAut φ) :
    (hφ.toLinearEquiv : A →ₗ[R] A) = φ := by
  rfl

/-- Matrix transposition as an `R`-linear endomorphism of `Matrix n n R`. -/
def transposeLinearMap (n R : Type*) [CommRing R] : Matrix n n R →ₗ[R] Matrix n n R where
  toFun A := Aᵀ
  map_add' A B := Matrix.transpose_add A B
  map_smul' r A := Matrix.transpose_smul r A

/-- Evaluation of `transposeLinearMap`. -/
@[simp]
theorem transposeLinearMap_apply {n R : Type*} [CommRing R] (A : Matrix n n R) :
    transposeLinearMap n R A = Aᵀ := by
  rfl

/-- Matrix transposition is an associative algebra anti-automorphism of `Matrix n n R`. -/
theorem isAssocAntiAut_transposeLinearMap (n R : Type*) [Fintype n] [DecidableEq n]
    [CommRing R] : IsAssocAntiAut (transposeLinearMap n R) := by
  rw [isAssocAntiAut_iff]
  refine ⟨⟨fun _ _ h ↦ ?_, fun A ↦ ⟨Aᵀ, Matrix.transpose_transpose A⟩⟩,
    fun A B ↦ Matrix.transpose_mul A B⟩
  simpa using congrArg Matrix.transpose h

/-- A linear endomorphism `φ : L →ₗ[R] L` of a Lie `R`-algebra `L` is a *Lie anti-automorphism*
if it is bijective and reverses Lie brackets. -/
def IsLieAntiAut {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (φ : L →ₗ[R] L) : Prop :=
  Function.Bijective φ ∧ ∀ x y : L, φ ⁅x, y⁆ = ⁅φ y, φ x⁆

/-- Definitional unfolding of `IsLieAntiAut`. -/
theorem isLieAntiAut_def {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (φ : L →ₗ[R] L) :
    IsLieAntiAut φ = (Function.Bijective φ ∧ ∀ x y : L, φ ⁅x, y⁆ = ⁅φ y, φ x⁆) := by
  rfl

/-- Characterization of `IsLieAntiAut`. -/
@[simp]
theorem isLieAntiAut_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {φ : L →ₗ[R] L} :
    IsLieAntiAut φ ↔ Function.Bijective φ ∧ ∀ x y : L, φ ⁅x, y⁆ = ⁅φ y, φ x⁆ := by
  rfl

/-- Bijectivity of a Lie anti-automorphism. -/
theorem IsLieAntiAut.bijective {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {φ : L →ₗ[R] L} (hφ : IsLieAntiAut φ) : Function.Bijective φ :=
  (isLieAntiAut_iff.mp hφ).1

/-- A Lie anti-automorphism reverses Lie brackets. -/
theorem IsLieAntiAut.map_lie {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {φ : L →ₗ[R] L} (hφ : IsLieAntiAut φ) (x y : L) : φ ⁅x, y⁆ = ⁅φ y, φ x⁆ :=
  (isLieAntiAut_iff.mp hφ).2 x y

/-- Given a Lie anti-automorphism `φ`, `-φ` is a Lie algebra automorphism. -/
noncomputable def IsLieAntiAut.negLieEquiv {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {φ : L →ₗ[R] L} (hφ : IsLieAntiAut φ) : L ≃ₗ⁅R⁆ L where
  __ := LinearEquiv.ofBijective (-φ) (neg_involutive.bijective.comp hφ.bijective)
  map_lie' {x y} := by
    change -(φ ⁅x, y⁆) = ⁅-(φ x), -(φ y)⁆
    rw [hφ.map_lie x y, neg_lie, lie_neg, neg_neg, lie_skew]

/-- Evaluation of `IsLieAntiAut.negLieEquiv`. -/
@[simp]
theorem IsLieAntiAut.negLieEquiv_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {φ : L →ₗ[R] L} (hφ : IsLieAntiAut φ) (x : L) :
    hφ.negLieEquiv x = -φ x := by
  rfl

/-- The negation of any Lie algebra automorphism is a Lie anti-automorphism. -/
theorem IsLieAntiAut.of_neg_lieEquiv {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (ψ : L ≃ₗ⁅R⁆ L) : IsLieAntiAut (-ψ.toLinearEquiv.toLinearMap) := by
  rw [isLieAntiAut_iff]
  refine ⟨neg_involutive.bijective.comp ψ.bijective, fun x y ↦ ?_⟩
  change -(ψ ⁅x, y⁆) = ⁅-(ψ y), -(ψ x)⁆
  rw [ψ.map_lie, neg_lie, lie_neg, neg_neg, lie_skew]

/-- A linear endomorphism `φ` is a Lie anti-automorphism if and only if `-φ` is a Lie
automorphism. -/
theorem isLieAntiAut_iff_neg_lieEquiv {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {φ : L →ₗ[R] L} :
    IsLieAntiAut φ ↔ ∃ ψ : L ≃ₗ⁅R⁆ L, ψ.toLinearEquiv.toLinearMap = -φ := by
  refine ⟨fun h ↦ ⟨h.negLieEquiv, by ext x; simp⟩, ?_⟩
  rintro ⟨ψ, hψ⟩
  have h : -ψ.toLinearEquiv.toLinearMap = φ := by rw [hψ, neg_neg]
  rw [← h]
  exact IsLieAntiAut.of_neg_lieEquiv ψ

end LocalAndAntiAuts

/-! ### 2. Matrix transpose similarity over algebraically closed fields -/

section MatrixTransposeSimilarity

open Matrix

/-- Over a commutative ring, taking transposes preserves matrix similarity. -/
theorem matrix_isSimilar_transpose_of_isSimilar {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι R} (h : Matrix.IsSimilar A B) :
    Matrix.IsSimilar Aᵀ Bᵀ := by
  rw [Matrix.isSimilar_iff] at h ⊢
  obtain ⟨P, rfl⟩ := h
  refine ⟨⟨P.invᵀ, P.valᵀ, ?_, ?_⟩, ?_⟩
  · rw [← Matrix.transpose_mul, P.val_inv, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, P.inv_val, Matrix.transpose_one]
  · simp only [Matrix.transpose_mul, mul_assoc]

/-- Every upper Jordan block is similar to its transpose via the reversal matrix. -/
theorem upperJordanBlock_isSimilar_transpose {R : Type*} [Semiring R] (r : ℕ) (μ : R) :
    Matrix.IsSimilar (Matrix.upperJordanBlock r μ) (Matrix.upperJordanBlock r μ)ᵀ := by
  rw [Matrix.isSimilar_iff]
  refine ⟨⟨PaperLib.Matrix.reversal r R, PaperLib.Matrix.reversal r R,
    PaperLib.Matrix.reversal_mul_self r R, PaperLib.Matrix.reversal_mul_self r R⟩, ?_⟩
  rw [Matrix.upperJordanBlock_def, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
    PaperLib.Matrix.reversal_mul_superdiagonalShift_mul_reversal]
  have hscalar : PaperLib.Matrix.reversal r R * Matrix.scalar (Fin r) μ *
      PaperLib.Matrix.reversal r R = (Matrix.scalar (Fin r) μ)ᵀ := by
    rw [PaperLib.Matrix.reversal_mul_mul_reversal]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Fin.rev_inj, eq_comm]
  rw [hscalar]

/-- Transposition distributes across `Matrix.sigmaBlockDiag`. -/
theorem transpose_sigmaBlockDiag {R : Type*} [Zero R] {p n : ℕ} (r : Fin p → ℕ)
    (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    (Matrix.sigmaBlockDiag r hsum B)ᵀ = Matrix.sigmaBlockDiag r hsum (fun i ↦ (B i)ᵀ) := by
  rw [Matrix.sigmaBlockDiag_def, Matrix.sigmaBlockDiag_def]
  have hreindex : ∀ M : Matrix ((i : Fin p) × Fin (r i)) ((i : Fin p) × Fin (r i)) R,
      (Matrix.reindex (finSigmaFinEquiv.trans (finCongr hsum))
        (finSigmaFinEquiv.trans (finCongr hsum)) M)ᵀ =
        Matrix.reindex (finSigmaFinEquiv.trans (finCongr hsum))
          (finSigmaFinEquiv.trans (finCongr hsum)) Mᵀ :=
    fun _ ↦ rfl
  rw [hreindex]
  congr 1
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  by_cases hk : k₁ = k₂
  · subst hk
    simp [Matrix.blockDiagonal'_apply]
  · simp [Matrix.blockDiagonal'_apply, hk, Ne.symm hk]

/-- Every Jordan normal form matrix is similar to its transpose. -/
theorem jordanNormalMatrix_isSimilar_transpose {R : Type*} [Semiring R] {p n : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = n) :
    Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
      (Matrix.jordanNormalMatrix r μ hsum)ᵀ := by
  rw [Matrix.jordanNormalMatrix_def, transpose_sigmaBlockDiag]
  exact Matrix.isSimilar_sigmaBlockDiag r hsum fun i ↦
    upperJordanBlock_isSimilar_transpose (r i) (μ i)

/-- Over an algebraically closed field, every square matrix is similar to its transpose. -/
theorem matrix_isSimilar_transpose {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Matrix.IsSimilar A Aᵀ := by
  obtain ⟨p, r, μ, hsum, _, hAJ⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  exact hAJ.trans ((jordanNormalMatrix_isSimilar_transpose r μ hsum).trans
    (matrix_isSimilar_transpose_of_isSimilar hAJ).symm)

/-- Over an algebraically closed field, every square matrix is `GL`-conjugate to its transpose. -/
theorem exists_gl_conj_eq_transpose {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) K,
      (g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K) = Aᵀ :=
  Matrix.isSimilar_iff.mp (matrix_isSimilar_transpose A)

end MatrixTransposeSimilarity

/-! ### 3. Killing and simplicity API for `sl ι K` in characteristic zero -/

section SpecialLinearAPI

open LieAlgebra.SpecialLinear

/-- Over a field of characteristic zero, `sl ι K` has nondegenerate Killing form. -/
theorem sl_isKilling {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] :
    LieAlgebra.IsKilling K (sl ι K) := by
  by_cases hne : IsEmpty ι
  · constructor
    ext X
    have hsub : Subsingleton (sl ι K) := ⟨fun A B ↦ Subtype.ext <| Matrix.ext fun i ↦
      isEmptyElim i⟩
    simp [Subsingleton.elim X 0]
  · rw [not_isEmpty_iff] at hne
    have hcard_ne : (Fintype.card ι : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htrace : (traceBilinForm ι K).Nondegenerate :=
      traceBilinForm_nondegenerate ι K (IsUnit.mk0 _ hcard_ne)
    have hkill : (killingForm K (sl ι K)).Nondegenerate := by
      rw [killingForm_eq_smul_traceBilinForm]
      have hc : (2 * (Fintype.card ι : K)) ≠ 0 := mul_ne_zero two_ne_zero hcard_ne
      refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx ↦ htrace.1 x fun z ↦ ?_
      have hxz := hx z
      simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or] at hxz
      exact hxz
    exact TauCeti.isKilling_of_killingForm_nondegenerate K (sl ι K) hkill

private theorem sl_lie_single_single_eq {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅single i j hij (1 : K), single j k hjk (1 : K)⁆ = single i k hik (1 : K) := by
  apply Subtype.ext
  ext a b
  have hk : (single i j hij (1 : K)).val k b = 0 := by simp [val_single, hik]
  rw [lie_single_right_apply, hk, mul_zero, ite_self, sub_zero, val_single, val_single,
    Matrix.single_apply, Matrix.single_apply]
  rcases eq_or_ne i a with rfl | ha <;> rcases eq_or_ne k b with rfl | hb <;> simp_all

private theorem sl_lie_single_single_swap {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    ⁅single i j hij (1 : K), single j i hij.symm (1 : K)⁆ = singleSubSingle i j (1 : K) := by
  apply Subtype.ext
  ext a b
  rw [lie_single_right_apply]
  simp only [val_single, val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
    true_and, and_true, mul_one, one_mul]
  by_cases hai : i = a <;> by_cases hbi : i = b <;>
    by_cases haj : j = a <;> by_cases hbj : j = b <;>
    simp [hai, hbi, haj, hbj]

private theorem sl_lie_single_self_double {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (X : sl ι K) :
    ⁅single b a hab.symm (1 : K), ⁅single b a hab.symm (1 : K), X⁆⁆ =
      (-2 * X.val a b) • single b a hab.symm (1 : K) := by
  rw [← lie_skew (single b a hab.symm (1 : K)) X, lie_neg, ← lie_skew, neg_neg]
  apply Subtype.ext
  ext i j
  rw [lie_single_right_apply, SetLike.val_smul, val_single, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  have hY1 : ⁅X, single b a hab.symm (1 : K)⁆.val i b =
      if b = i then -X.val a b else 0 := by
    rw [lie_single_right_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hab, one_mul, zero_sub]
    split_ifs <;> simp
  have hY2 : ⁅X, single b a hab.symm (1 : K)⁆.val a j =
      if a = j then X.val a b else 0 := by
    rw [lie_single_right_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hab.symm, mul_one, sub_zero]
  rw [hY1, hY2]
  by_cases hbi : b = i <;> by_cases haj : a = j <;> simp [hbi, haj]; ring

private theorem sl_val_sum {K ι α : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → sl ι K) :
    (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sl_ideal_eq_top_of_forall_single_mem {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (hne : Nonempty ι) (I : LieIdeal K (sl ι K))
    (hsingle : ∀ (a b : ι) (hab : a ≠ b), single a b hab (1 : K) ∈ I) :
    I = ⊤ := by
  rw [eq_top_iff]
  intro Y _
  obtain ⟨i₀⟩ := hne
  have hdiag : diagPart Y = ∑ a : ι, Y.val a a • singleSubSingle a i₀ (1 : K) := by
    apply Subtype.ext
    ext r c
    rw [diagPart_val, Matrix.diagonal_apply, sl_val_sum, Matrix.sum_apply]
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_singleSubSingle,
      Matrix.sub_apply, Matrix.single_apply]
    by_cases hrc : r = c
    · subst hrc
      simp only [and_self, ↓reduceIte, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      by_cases hri : i₀ = r
      · subst hri
        have htrace : ∑ a : ι, Y.val a a = 0 := mem_sl_iff.mp Y.2
        simp [htrace]
      · simp [hri]
    · simp only [hrc, ↓reduceIte]
      have h1 : ∀ x : ι, (if x = r ∧ x = c then (1 : K) else 0) = 0 :=
        fun _ ↦ ite_eq_right_iff.mpr fun ⟨hx1, hx2⟩ ↦ absurd (hx1.symm.trans hx2) hrc
      simp [h1]
  have hoff : offDiagPart Y ∈ I := by
    rw [offDiagPart_eq_sum_single]
    refine I.sum_mem fun a _ ↦ I.sum_mem fun b _ ↦ ?_
    split_ifs with hab
    · have hs : single a b hab (Y.val a b) = Y.val a b • single a b hab (1 : K) := by
        apply Subtype.ext; ext u v; simp [val_single, Matrix.single_apply]
      rw [hs]
      exact I.smul_mem _ (hsingle a b hab)
    · exact I.zero_mem
  have hdiag_mem : diagPart Y ∈ I := by
    rw [hdiag]
    refine I.sum_mem fun a _ ↦ I.smul_mem _ ?_
    by_cases hai : a = i₀
    · subst hai
      have h0 : singleSubSingle a a (1 : K) = 0 := by apply Subtype.ext; simp
      rw [h0]
      exact I.zero_mem
    · rw [← sl_lie_single_single_swap hai, ← lie_skew]
      exact I.neg_mem (I.lie_mem (hsingle a i₀ hai))
  rw [← diagPart_add_offDiagPart Y]
  exact I.add_mem hdiag_mem hoff

private theorem sl_ideal_forall_single_mem_of_exists_single_mem {K ι : Type*} [Field K]
    [CharZero K] [Fintype ι] [DecidableEq ι] (I : LieIdeal K (sl ι K))
    {u v : ι} (huv : u ≠ v) (hmem : single u v huv (1 : K) ∈ I) :
    ∀ (a b : ι) (hab : a ≠ b), single a b hab (1 : K) ∈ I := by
  have hswap : ∀ {x y : ι} (hxy : x ≠ y),
      single x y hxy (1 : K) ∈ I → single y x hxy.symm (1 : K) ∈ I := by
    intro x y hxy hxymem
    have hdiag : singleSubSingle x y (1 : K) ∈ I := by
      rw [← sl_lie_single_single_swap hxy, ← lie_skew]
      exact I.neg_mem (I.lie_mem hxymem)
    have hbr : ⁅singleSubSingle x y (1 : K), single y x hxy.symm (1 : K)⁆ =
        (-2 : K) • single y x hxy.symm (1 : K) := by
      rw [lie_single_of_mem_diagonalCartan (singleSubSingle_mem_diagonalCartan x y (1 : K))]
      simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
        and_self, ↓reduceIte, hxy, hxy.symm, sub_zero, zero_sub]
      congr 1
      ring
    have hbr_mem : (-2 : K) • single y x hxy.symm (1 : K) ∈ I := by
      rw [← hbr, ← lie_skew]
      exact I.neg_mem (I.lie_mem hdiag)
    have h2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr two_ne_zero
    have hres := I.smul_mem (-2 : K)⁻¹ hbr_mem
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hres
  have hu_row : ∀ (w : ι) (huw : u ≠ w), single u w huw (1 : K) ∈ I := by
    intro w huw
    by_cases hwv : w = v
    · subst hwv; exact hmem
    · rw [← sl_lie_single_single_eq huv (Ne.symm hwv) huw, ← lie_skew]
      exact I.neg_mem (I.lie_mem hmem)
  have hu_col : ∀ (w : ι) (hwu : w ≠ u), single w u hwu (1 : K) ∈ I :=
    fun w hwu ↦ hswap hwu.symm (hu_row w hwu.symm)
  intro a b hab
  by_cases hau : a = u
  · subst hau; exact hu_row b hab
  · by_cases hbu : b = u
    · subst hbu; exact hu_col a hau
    · rw [← sl_lie_single_single_eq hau (Ne.symm hbu) hab, ← lie_skew]
      exact I.neg_mem (I.lie_mem (hu_col a hau))

/-- Over a field of characteristic zero, `sl ι K` is a simple Lie algebra whenever
`2 ≤ Fintype.card ι`. -/
theorem sl_isSimple {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) :
    LieAlgebra.IsSimple K (sl ι K) := by
  refine ⟨fun I ↦ ?_, sl_non_abelian ι K (by omega : 1 < Fintype.card ι)⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hnz : ∃ X ∈ I, X ≠ 0 := by
      by_contra! h
      apply hbot
      rw [eq_bot_iff]
      intro X hX
      exact h X hX
    obtain ⟨X, hXI, hX0⟩ := hnz
    have hex : ∃ (a b : ι) (hab : a ≠ b), single a b hab (1 : K) ∈ I := by
      by_cases hoff : ∃ a b : ι, a ≠ b ∧ X.val a b ≠ 0
      · obtain ⟨a, b, hab, hval⟩ := hoff
        have hbr : (-2 * X.val a b) • single b a hab.symm (1 : K) ∈ I := by
          rw [← sl_lie_single_self_double hab X]
          exact I.lie_mem (I.lie_mem hXI)
        have hcoeff : -2 * X.val a b ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hval
        have hres := I.smul_mem (-2 * X.val a b)⁻¹ hbr
        rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hres
        exact ⟨b, a, hab.symm, hres⟩
      · push Not at hoff
        have hXdiag : X ∈ diagonalCartan ι K := mem_diagonalCartan_iff_apply.mpr hoff
        have ha : ∃ a : ι, X.val a a ≠ 0 := by
          by_contra! hdiag0
          apply hX0
          apply Subtype.ext
          ext i j
          by_cases hij : i = j
          · subst hij; exact hdiag0 i
          · exact hoff i j hij
        obtain ⟨a, ha0⟩ := ha
        have hb : ∃ b : ι, X.val a a ≠ X.val b b := by
          by_contra! hconst
          have htrace : X.val.trace = (Fintype.card ι : K) * X.val a a := by
            simp only [Matrix.trace, Matrix.diag_apply]
            have : (∑ i : ι, X.val i i) = ∑ _i : ι, X.val a a :=
              Finset.sum_congr rfl fun i _ ↦ (hconst i).symm
            rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h0 : X.val.trace = 0 := mem_sl_iff.mp X.2
          rw [h0] at htrace
          have hcard0 : (Fintype.card ι : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by omega)
          rcases mul_eq_zero.mp htrace.symm with h | h
          · exact hcard0 h
          · exact ha0 h
        obtain ⟨b, hab_val⟩ := hb
        have hab : a ≠ b := fun h ↦ hab_val (congrArg (fun k ↦ X.val k k) h)
        have hbr : -(X.val a a - X.val b b) • single a b hab (1 : K) ∈ I := by
          have h1 : ⁅single a b hab (1 : K), X⁆ ∈ I := I.lie_mem hXI
          rw [← lie_skew, lie_single_of_mem_diagonalCartan hXdiag hab (1 : K), ← neg_smul] at h1
          exact h1
        have hcoeff : -(X.val a a - X.val b b) ≠ 0 :=
          neg_ne_zero.mpr (sub_ne_zero.mpr hab_val)
        have hres := I.smul_mem (-(X.val a a - X.val b b))⁻¹ hbr
        rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hres
        exact ⟨a, b, hab, hres⟩
    obtain ⟨a, b, hab, hmem⟩ := hex
    exact sl_ideal_eq_top_of_forall_single_mem hne I
      (sl_ideal_forall_single_mem_of_exists_single_mem I hab hmem)

end SpecialLinearAPI

/-! ### 4. Strongly regular diagonal elements of `sl (Fin n) K` -/

section StronglyRegular

open LieAlgebra.SpecialLinear

/-- An element `h₀ ∈ sl (Fin n) K` is *strongly regular* if it lies in the diagonal Cartan
subalgebra and all nonzero roots take distinct values on `h₀`. -/
def IsStronglyRegular {n : ℕ} {K : Type*} [Field K] (h₀ : sl (Fin n) K) : Prop :=
  h₀ ∈ diagonalCartan (Fin n) K ∧
    ∀ {i j a b : Fin n}, i ≠ j → a ≠ b → (i, j) ≠ (a, b) →
      h₀.val i i - h₀.val j j ≠ h₀.val a a - h₀.val b b

/-- Definitional unfolding of `IsStronglyRegular`. -/
theorem isStronglyRegular_def {n : ℕ} {K : Type*} [Field K] (h₀ : sl (Fin n) K) :
    IsStronglyRegular h₀ =
      (h₀ ∈ diagonalCartan (Fin n) K ∧
        ∀ {i j a b : Fin n}, i ≠ j → a ≠ b → (i, j) ≠ (a, b) →
          h₀.val i i - h₀.val j j ≠ h₀.val a a - h₀.val b b) := by
  rfl

/-- Characterization of `IsStronglyRegular`. -/
@[simp]
theorem isStronglyRegular_iff {n : ℕ} {K : Type*} [Field K] {h₀ : sl (Fin n) K} :
    IsStronglyRegular h₀ ↔
      h₀ ∈ diagonalCartan (Fin n) K ∧
        ∀ {i j a b : Fin n}, i ≠ j → a ≠ b → (i, j) ≠ (a, b) →
          h₀.val i i - h₀.val j j ≠ h₀.val a a - h₀.val b b := by
  rfl

theorem IsStronglyRegular.mem_diagonalCartan {n : ℕ} {K : Type*} [Field K] {h₀ : sl (Fin n) K}
    (hh₀ : IsStronglyRegular h₀) : h₀ ∈ diagonalCartan (Fin n) K :=
  hh₀.1

theorem IsStronglyRegular.diag_sub_ne {n : ℕ} {K : Type*} [Field K] {h₀ : sl (Fin n) K}
    (hh₀ : IsStronglyRegular h₀) {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    (hne : (i, j) ≠ (a, b)) :
    h₀.val i i - h₀.val j j ≠ h₀.val a a - h₀.val b b :=
  hh₀.2 hij hab hne

theorem IsStronglyRegular.diag_sub_ne_zero {n : ℕ} {K : Type*} [Field K] {h₀ : sl (Fin n) K}
    (hh₀ : IsStronglyRegular h₀) {i j : Fin n} (hij : i ≠ j) :
    h₀.val i i - h₀.val j j ≠ 0 := by
  intro heq
  have hrev : h₀.val j j - h₀.val i i = 0 := by rw [← neg_sub, heq, neg_zero]
  have hne : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
  exact hh₀.diag_sub_ne hij hij.symm hne (heq.trans hrev.symm)

theorem IsStronglyRegular.root_distinct {n : ℕ} {K : Type*} [Field K] {h₀ : sl (Fin n) K}
    (hh₀ : IsStronglyRegular h₀) {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    (hne : (i, j) ≠ (a, b)) :
    rootWeight (R := K) i j ⟨h₀, hh₀.mem_diagonalCartan⟩ ≠
      rootWeight (R := K) a b ⟨h₀, hh₀.mem_diagonalCartan⟩ := by
  simpa [rootWeight_apply] using hh₀.diag_sub_ne hij hab hne

/-- Every strongly regular element of `sl (Fin n) K` is regular semisimple, i.e., its centralizer
in `sl (Fin n) K` is precisely `diagonalCartan (Fin n) K`. -/
theorem IsStronglyRegular.centralizer_eq_diagonalCartan {n : ℕ} {K : Type*} [Field K]
    {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀) (X : sl (Fin n) K) :
    ⁅h₀, X⁆ = 0 ↔ X ∈ diagonalCartan (Fin n) K := by
  refine ⟨fun h ↦ mem_diagonalCartan_iff_apply.mpr fun i j hij ↦ ?_,
    fun h ↦ lie_eq_zero_of_mem_diagonalCartan hh₀.mem_diagonalCartan h⟩
  have h0 := congrArg (fun M : sl (Fin n) K ↦ M.val i j) h
  rw [lie_apply_of_mem_diagonalCartan hh₀.mem_diagonalCartan X i j, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_left (hh₀.diag_sub_ne_zero hij)

/-- The strongly regular diagonal element `h₀ ∈ sl (Fin n) K` with diagonal entries
`4^i - n⁻¹ * ∑ j, 4^j`. -/
noncomputable def stronglyRegularElement (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    sl (Fin n) K :=
  ⟨Matrix.diagonal fun i : Fin n ↦
      (4 : K) ^ (i : ℕ) - (n : K)⁻¹ * ∑ j : Fin n, (4 : K) ^ (j : ℕ), by
    rw [mem_sl_iff, Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    by_cases hn : n = 0
    · subst hn; simp
    · have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul, sub_self]⟩

/-- Underlying matrix of `stronglyRegularElement n K`. -/
theorem stronglyRegularElement_val (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (stronglyRegularElement n K).val =
      Matrix.diagonal fun i : Fin n ↦
        (4 : K) ^ (i : ℕ) - (n : K)⁻¹ * ∑ j : Fin n, (4 : K) ^ (j : ℕ) := by
  rfl

/-- Diagonal entries of `stronglyRegularElement n K`. -/
@[simp]
theorem stronglyRegularElement_apply_diag (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (i : Fin n) :
    (stronglyRegularElement n K).val i i =
      (4 : K) ^ (i : ℕ) - (n : K)⁻¹ * ∑ j : Fin n, (4 : K) ^ (j : ℕ) := by
  rw [stronglyRegularElement_val, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `stronglyRegularElement n K` vanish. -/
@[simp]
theorem stronglyRegularElement_apply_of_ne (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {i j : Fin n} (hij : i ≠ j) :
    (stronglyRegularElement n K).val i j = 0 := by
  rw [stronglyRegularElement_val, Matrix.diagonal_apply_ne _ hij]

/-- `stronglyRegularElement n K` belongs to the diagonal Cartan subalgebra of `sl (Fin n) K`. -/
theorem stronglyRegularElement_mem_diagonalCartan (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    stronglyRegularElement n K ∈ diagonalCartan (Fin n) K :=
  mem_diagonalCartan_iff_apply.mpr fun _ _ hij ↦ stronglyRegularElement_apply_of_ne n K hij

/-- Difference of two diagonal entries of `stronglyRegularElement n K`. -/
theorem stronglyRegularElement_diag_sub (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (i j : Fin n) :
    (stronglyRegularElement n K).val i i - (stronglyRegularElement n K).val j j =
      (4 : K) ^ (i : ℕ) - (4 : K) ^ (j : ℕ) := by
  rw [stronglyRegularElement_apply_diag, stronglyRegularElement_apply_diag]
  ring

private lemma nat_pow_four_add_inj_lt {j i b a : ℕ} (hji : j < i) (hba : b < a)
    (h : 4 ^ i + 4 ^ b = 4 ^ a + 4 ^ j) : i = a ∧ j = b := by
  have hmono : StrictMono (fun k : ℕ ↦ (4 : ℕ) ^ k) := fun m n hmn ↦
    Nat.pow_lt_pow_right (by decide) hmn
  rcases lt_trichotomy i a with hia | rfl | hai
  · have hle1 : 4 ^ i ≤ 4 ^ (a - 1) := hmono.monotone (Nat.le_pred_of_lt hia)
    have hle2 : 4 ^ b ≤ 4 ^ (a - 1) := hmono.monotone (Nat.le_pred_of_lt hba)
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le b) hba
    have hpow : 4 ^ a = 4 * 4 ^ (a - 1) := by
      have : a = (a - 1) + 1 := (Nat.sub_add_cancel ha_pos).symm
      conv_lhs => rw [this, pow_succ']
    have h4pos : 0 < 4 ^ (a - 1) := Nat.pow_pos (by decide)
    exfalso
    linarith [Nat.zero_le (4 ^ j)]
  · have hbj : 4 ^ b = 4 ^ j := by omega
    exact ⟨rfl, (hmono.injective hbj).symm⟩
  · have hle1 : 4 ^ a ≤ 4 ^ (i - 1) := hmono.monotone (Nat.le_pred_of_lt hai)
    have hle2 : 4 ^ j ≤ 4 ^ (i - 1) := hmono.monotone (Nat.le_pred_of_lt hji)
    have hi_pos : 0 < i := lt_of_le_of_lt (Nat.zero_le j) hji
    have hpow : 4 ^ i = 4 * 4 ^ (i - 1) := by
      have : i = (i - 1) + 1 := (Nat.sub_add_cancel hi_pos).symm
      conv_lhs => rw [this, pow_succ']
    have h4pos : 0 < 4 ^ (i - 1) := Nat.pow_pos (by decide)
    exfalso
    linarith [Nat.zero_le (4 ^ b)]

/-- Uniqueness of differences of powers of `4` for distinct exponents. -/
theorem nat_pow_four_sub_inj {i j a b : ℕ} (hij : i ≠ j) (_hab : a ≠ b)
    (h : (4 : ℤ) ^ i - (4 : ℤ) ^ j = (4 : ℤ) ^ a - (4 : ℤ) ^ b) :
    i = a ∧ j = b := by
  have hmono : StrictMono (fun k : ℕ ↦ (4 : ℤ) ^ k) := fun m n hmn ↦
    pow_lt_pow_right₀ (by decide) hmn
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · have hneg : (4 : ℤ) ^ i - (4 : ℤ) ^ j < 0 := sub_neg.mpr (hmono hij')
    rw [h] at hneg
    have hab' : a < b := hmono.lt_iff_lt.mp (sub_neg.mp hneg)
    have hnat : 4 ^ j + 4 ^ a = 4 ^ b + 4 ^ i := by zify; linarith
    have hres := nat_pow_four_add_inj_lt hij' hab' hnat
    exact ⟨hres.2, hres.1⟩
  · have hpos : 0 < (4 : ℤ) ^ i - (4 : ℤ) ^ j := sub_pos.mpr (hmono hji')
    rw [h] at hpos
    have hba' : b < a := hmono.lt_iff_lt.mp (sub_pos.mp hpos)
    have hnat : 4 ^ i + 4 ^ b = 4 ^ a + 4 ^ j := by zify; linarith
    exact nat_pow_four_add_inj_lt hji' hba' hnat

/-- Distinct off-diagonal pairs have distinct root evaluations at `stronglyRegularElement n K`. -/
theorem stronglyRegularElement_diag_sub_ne {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) (hne : (i, j) ≠ (a, b)) :
    (stronglyRegularElement n K).val i i - (stronglyRegularElement n K).val j j ≠
      (stronglyRegularElement n K).val a a - (stronglyRegularElement n K).val b b := by
  rw [stronglyRegularElement_diag_sub, stronglyRegularElement_diag_sub]
  intro heq
  have hz : ((4 : ℤ) ^ (i : ℕ) - (4 : ℤ) ^ (j : ℕ) : ℤ) =
      (4 : ℤ) ^ (a : ℕ) - (4 : ℤ) ^ (b : ℕ) := by
    apply Int.cast_injective (α := K)
    simpa using heq
  have hijN : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  have habN : (a : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne hab
  obtain ⟨hia, hjb⟩ := nat_pow_four_sub_inj hijN habN hz
  exact hne (Prod.ext (Fin.ext hia) (Fin.ext hjb))

/-- `stronglyRegularElement n K` is strongly regular. -/
theorem stronglyRegularElement_isStronglyRegular (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsStronglyRegular (stronglyRegularElement n K) :=
  ⟨stronglyRegularElement_mem_diagonalCartan n K,
    fun hij hab hne ↦ stronglyRegularElement_diag_sub_ne hij hab hne⟩

/-- Over a field of characteristic zero, `sl (Fin n) K` contains a strongly regular element. -/
theorem exists_isStronglyRegular (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    ∃ h₀ : sl (Fin n) K, IsStronglyRegular h₀ :=
  ⟨stronglyRegularElement n K, stronglyRegularElement_isStronglyRegular n K⟩

/-- Distinct root evaluations at `stronglyRegularElement n K` are never negatives unless the
ordered pairs are swapped. -/
theorem stronglyRegularElement_diag_sub_ne_neg {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) (hne : (i, j) ≠ (b, a)) :
    (stronglyRegularElement n K).val i i - (stronglyRegularElement n K).val j j ≠
      -((stronglyRegularElement n K).val a a - (stronglyRegularElement n K).val b b) := by
  rw [neg_sub]
  exact stronglyRegularElement_diag_sub_ne hij hab.symm hne

/-- Nonzero roots evaluate nontrivially on `stronglyRegularElement n K`. -/
theorem stronglyRegularElement_diag_sub_ne_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {i j : Fin n} (hij : i ≠ j) :
    (stronglyRegularElement n K).val i i - (stronglyRegularElement n K).val j j ≠ 0 :=
  (stronglyRegularElement_isStronglyRegular n K).diag_sub_ne_zero hij

/-- The centralizer of `stronglyRegularElement n K` in `sl (Fin n) K` is precisely the diagonal
Cartan subalgebra. -/
theorem centralizer_stronglyRegularElement_eq_diagonalCartan (n : ℕ) (K : Type*) [Field K]
    [CharZero K] (X : sl (Fin n) K) :
    ⁅stronglyRegularElement n K, X⁆ = 0 ↔ X ∈ diagonalCartan (Fin n) K :=
  (stronglyRegularElement_isStronglyRegular n K).centralizer_eq_diagonalCartan X

/-- All roots of `sl (Fin n) K` take distinct values on `stronglyRegularElement n K`. -/
theorem stronglyRegularElement_root_distinct {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) (hne : (i, j) ≠ (a, b)) :
    rootWeight (R := K) i j
        ⟨stronglyRegularElement n K, stronglyRegularElement_mem_diagonalCartan n K⟩ ≠
      rootWeight (R := K) a b
        ⟨stronglyRegularElement n K, stronglyRegularElement_mem_diagonalCartan n K⟩ :=
  (stronglyRegularElement_isStronglyRegular n K).root_distinct hij hab hne

end StronglyRegular

end Papers.arxiv_1803_03142
