module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parinaz Farajiparvar, Ahmad Beirami,
   Matthew Nokleby, "Information Bottleneck Methods for Distributed Learning", arXiv:1810.11499
   (v1), https://arxiv.org/abs/1810.11499. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_11499.SequentialModel

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gaussian Sequential Data: Unified Conditioning Formulation

Unified conditioning formulation for arbitrary conditioned round index sets `sel : S → Fin K`
(covering both online conditioning `T^{<m}` and two-pass conditioning `(T^{-(k-1)}, T_k)`),
Schur-complement covariance differences, conditional Gaussian IB bridges, and reindexing
invariance.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped BigOperators Matrix MatrixOrder Kronecker

/-! ### Private Matrix Helpers -/

section PrivateHelpers

private lemma isHermitian_transpose_eq {m : Type*} {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq

private lemma posDef_mul_transpose_add_one {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    {S : Matrix m m ℝ} (hS : S.PosSemidef) (A : Matrix n m ℝ) : (A * S * Aᵀ + 1).PosDef := by
  let _ := Fintype.ofFinite n; rw [add_comm]
  exact Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A)

private lemma posDef_conj_of_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {K D : Matrix m m ℝ} (hK : K.det ≠ 0) (hD : D.PosDef) : (K * D * Kᵀ).PosDef := by
  have hu := isUnit_iff_ne_zero.mpr hK
  have hinj : Function.Injective (fun v : m → ℝ ↦ v ᵥ* K) := fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv K hu] using
      congrArg (fun w ↦ w ᵥ* K⁻¹) hxy
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same hinj

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, by simp, by simp, hD.isHermitian⟩)
    fun v hv ↦ ?_
  let v₁ : m → ℝ := fun a ↦ v (Sum.inl a); let v₂ : n → ℝ := fun b ↦ v (Sum.inr b)
  have hq : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ v) =
      star v₁ ⬝ᵥ (A *ᵥ v₁) + star v₂ ⬝ᵥ (D *ᵥ v₂) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v₁, v₂]
  have h1 := hA.posSemidef.dotProduct_mulVec_nonneg v₁
  have h2 := hD.posSemidef.dotProduct_mulVec_nonneg v₂
  rw [hq]; by_cases hv₁ : v₁ = 0
  · linarith [hD.dotProduct_mulVec_pos fun h ↦ hv (funext fun x ↦ by
      cases x with | inl a => exact congrFun hv₁ a | inr b => exact congrFun h b)]
  · linarith [hA.dotProduct_mulVec_pos hv₁]

private lemma posDef_fromBlocks_lower {m n : Type*} [Fintype m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) (B : Matrix n m ℝ) :
    (Matrix.fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ + D)).PosDef := by
  let _ := Fintype.ofFinite n
  classical
  let U : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 1 0 B 1
  have hUV : U * Matrix.fromBlocks 1 0 (-B) 1 = 1 := by
    rw [Matrix.fromBlocks_multiply]; ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  have hU : U.det ≠ 0 := fun h0 ↦ by
    have h := congrArg Matrix.det hUV
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h; exact zero_ne_one h
  have hU_eq : U * Matrix.fromBlocks A 0 0 D * Uᵀ =
      Matrix.fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ + D) := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  rw [← hU_eq]; exact posDef_conj_of_det_ne_zero hU (posDef_fromBlocks_diag hA hD)

private def seqCondBlockEquiv (A B C : Type*) : A ⊕ (B ⊕ C) ≃ (B ⊕ A) ⊕ C where
  toFun x := match x with
    | Sum.inl a => Sum.inl (Sum.inr a)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inl b)
    | Sum.inr (Sum.inr c) => Sum.inr c
  invFun x := match x with
    | Sum.inl (Sum.inl b) => Sum.inr (Sum.inl b)
    | Sum.inl (Sum.inr a) => Sum.inl a
    | Sum.inr c => Sum.inr (Sum.inr c)
  left_inv x := by rcases x with _ | (_ | _) <;> rfl
  right_inv x := by rcases x with (_ | _) | _ <;> rfl

private lemma submatrix_equiv_inv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) {M : Matrix n n ℝ} (hM : M.det ≠ 0) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  refine Matrix.inv_eq_right_inv ?_; ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [e.sum_comp (fun k ↦ M (e i) k * M⁻¹ k (e j))]
  have := congrFun (congrFun (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)) (e i)) (e j)
  simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using this

end PrivateHelpers

/-! ### 2. Unified Conditioning Formulation and Spectral Separation -/

section GeneralConditioning

section CondDefs

variable {ι κ S : Type*}

/-- Marginal covariance `covS` of conditioned outputs `(T_{sel s})_{s : S}`. -/
def seqSubCov [Fintype ι] [DecidableEq S] [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) : Matrix (S × κ) (S × κ) ℝ :=
  Matrix.of (fun (s₁, r₁) (s₂, r₂) ↦
    (A (sel s₁) * (covTheta + ((max (sel s₁).1 (sel s₂).1 + 1 : ℕ) : ℝ)⁻¹ • covX) *
      (A (sel s₂))ᵀ) r₁ r₂) + 1

theorem seqSubCov_def [Fintype ι] [DecidableEq S] [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    seqSubCov covTheta covX A sel = Matrix.of (fun (s₁, r₁) (s₂, r₂) ↦
      (A (sel s₁) * (covTheta + ((max (sel s₁).1 (sel s₂).1 + 1 : ℕ) : ℝ)⁻¹ • covX) *
        (A (sel s₂))ᵀ) r₁ r₂) + 1 := by dsimp [seqSubCov]

@[simp, grind =] theorem seqSubCov_apply [Fintype ι] [DecidableEq S] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K)
    (s₁ s₂ : S) (r₁ r₂ : κ) :
    seqSubCov covTheta covX A sel (s₁, r₁) (s₂, r₂) =
      (A (sel s₁) * (covTheta + ((max (sel s₁).1 (sel s₂).1 + 1 : ℕ) : ℝ)⁻¹ • covX) *
        (A (sel s₂))ᵀ) r₁ r₂ + (1 : Matrix (S × κ) (S × κ) ℝ) (s₁, r₁) (s₂, r₂) := by
  dsimp [seqSubCov]

/-- Cross-covariance `Cov(X̄_{l+1}, T_S)`. -/
def seqCrossMeanSubCov [Fintype ι] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) : Matrix ι (S × κ) ℝ :=
  Matrix.of fun a (s, r) ↦
    ((covTheta + ((max l.1 (sel s).1 + 1 : ℕ) : ℝ)⁻¹ • covX) * (A (sel s))ᵀ) a r

theorem seqCrossMeanSubCov_def [Fintype ι] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    seqCrossMeanSubCov covTheta covX l A sel = Matrix.of fun a (s, r) ↦
      ((covTheta + ((max l.1 (sel s).1 + 1 : ℕ) : ℝ)⁻¹ • covX) * (A (sel s))ᵀ) a r := by
  dsimp [seqCrossMeanSubCov]

@[simp, grind =] theorem seqCrossMeanSubCov_apply [Fintype ι] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (a : ι) (s : S)
    (r : κ) : seqCrossMeanSubCov covTheta covX l A sel a (s, r) =
      ((covTheta + ((max l.1 (sel s).1 + 1 : ℕ) : ℝ)⁻¹ • covX) * (A (sel s))ᵀ) a r := by
  dsimp [seqCrossMeanSubCov]

/-- Cross-covariance `Cov(X, T_S)`. -/
def seqCrossTestSubCov [Fintype ι] (covTheta : Matrix ι ι ℝ) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) : Matrix ι (S × κ) ℝ :=
  Matrix.of fun a (s, r) ↦ (covTheta * (A (sel s))ᵀ) a r

theorem seqCrossTestSubCov_def [Fintype ι] (covTheta : Matrix ι ι ℝ) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    seqCrossTestSubCov covTheta A sel =
      Matrix.of fun a (s, r) ↦ (covTheta * (A (sel s))ᵀ) a r := by dsimp [seqCrossTestSubCov]

@[simp, grind =] theorem seqCrossTestSubCov_apply [Fintype ι] (covTheta : Matrix ι ι ℝ) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (a : ι) (s : S) (r : κ) :
    seqCrossTestSubCov covTheta A sel a (s, r) = (covTheta * (A (sel s))ᵀ) a r := by
  dsimp [seqCrossTestSubCov]

/-- Conditional sample-mean covariance `Σ_{X̄_{l+1} | T_S}`. -/
def seqCondMeanCov [Fintype ι] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) : Matrix ι ι ℝ :=
  gaussianSampleMeanCov covTheta covX (l.1 + 1) -
    seqCrossMeanSubCov covTheta covX l A sel * (seqSubCov covTheta covX A sel)⁻¹ *
      (seqCrossMeanSubCov covTheta covX l A sel)ᵀ

theorem seqCondMeanCov_def [Fintype ι] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) : seqCondMeanCov covTheta covX l A sel =
      gaussianSampleMeanCov covTheta covX (l.1 + 1) -
        seqCrossMeanSubCov covTheta covX l A sel * (seqSubCov covTheta covX A sel)⁻¹ *
          (seqCrossMeanSubCov covTheta covX l A sel)ᵀ := by dsimp [seqCondMeanCov]

/-- Joint covariance of `(X, T_S)`. -/
def seqTestSubJointCov [Fintype ι] [DecidableEq S] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    Matrix (ι ⊕ (S × κ)) (ι ⊕ (S × κ)) ℝ :=
  Matrix.fromBlocks (gaussianTestCov covTheta covX) (seqCrossTestSubCov covTheta A sel)
    (seqCrossTestSubCov covTheta A sel)ᵀ (seqSubCov covTheta covX A sel)

theorem seqTestSubJointCov_def [Fintype ι] [DecidableEq S] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    seqTestSubJointCov covTheta covX A sel =
      Matrix.fromBlocks (gaussianTestCov covTheta covX) (seqCrossTestSubCov covTheta A sel)
        (seqCrossTestSubCov covTheta A sel)ᵀ (seqSubCov covTheta covX A sel) := by
  dsimp [seqTestSubJointCov]

/-- Joint covariance of `(X̄_{l+1}, (X, T_S))`. -/
def seqCondMeanTestJointCov [Fintype ι] [DecidableEq S] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) : Matrix (ι ⊕ (ι ⊕ (S × κ))) (ι ⊕ (ι ⊕ (S × κ))) ℝ :=
  Matrix.fromBlocks (gaussianSampleMeanCov covTheta covX (l.1 + 1))
    (Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel))
    (Matrix.fromRows covTheta (seqCrossMeanSubCov covTheta covX l A sel)ᵀ)
    (seqTestSubJointCov covTheta covX A sel)

theorem seqCondMeanTestJointCov_def [Fintype ι] [DecidableEq S] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) : seqCondMeanTestJointCov covTheta covX l A sel =
      Matrix.fromBlocks (gaussianSampleMeanCov covTheta covX (l.1 + 1))
        (Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel))
        (Matrix.fromRows covTheta (seqCrossMeanSubCov covTheta covX l A sel)ᵀ)
        (seqTestSubJointCov covTheta covX A sel) := by dsimp [seqCondMeanTestJointCov]

/-- Conditional sample-mean covariance `Σ_{X̄_{l+1} | X, T_S}`. -/
def seqCondMeanGivenTestSubCov [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) : Matrix ι ι ℝ :=
  gaussianSampleMeanCov covTheta covX (l.1 + 1) -
    Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel) *
      (seqTestSubJointCov covTheta covX A sel)⁻¹ *
      (Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel))ᵀ

theorem seqCondMeanGivenTestSubCov_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    seqCondMeanGivenTestSubCov covTheta covX l A sel =
      gaussianSampleMeanCov covTheta covX (l.1 + 1) -
        Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel) *
          (seqTestSubJointCov covTheta covX A sel)⁻¹ *
          (Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel))ᵀ := by
  dsimp [seqCondMeanGivenTestSubCov]

/-- Joint covariance of `(T_S, (X̄_{l+1}, T_l))` for round encoder `A_l : Matrix κ' ι ℝ`. -/
def seqCondRateCov {κ' : Type*} [Fintype ι] [DecidableEq S] [DecidableEq κ] [DecidableEq κ']
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    Matrix ((S × κ) ⊕ (ι ⊕ κ')) ((S × κ) ⊕ (ι ⊕ κ')) ℝ :=
  let covU := gaussianSampleMeanCov covTheta covX (l.1 + 1)
  let C := seqCrossMeanSubCov covTheta covX l A sel
  Matrix.fromBlocks (seqSubCov covTheta covX A sel) (Matrix.fromCols Cᵀ (Cᵀ * A_lᵀ))
    (Matrix.fromRows C (A_l * C))
    (Matrix.fromBlocks covU (covU * A_lᵀ) (A_l * covU) (A_l * covU * A_lᵀ + 1))

theorem seqCondRateCov_def {κ' : Type*} [Fintype ι] [DecidableEq S] [DecidableEq κ]
    [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) : seqCondRateCov covTheta covX l A sel A_l =
      Matrix.fromBlocks (seqSubCov covTheta covX A sel)
        (Matrix.fromCols (seqCrossMeanSubCov covTheta covX l A sel)ᵀ
          ((seqCrossMeanSubCov covTheta covX l A sel)ᵀ * A_lᵀ))
        (Matrix.fromRows (seqCrossMeanSubCov covTheta covX l A sel)
          (A_l * seqCrossMeanSubCov covTheta covX l A sel))
        (Matrix.fromBlocks (gaussianSampleMeanCov covTheta covX (l.1 + 1))
          (gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ)
          (A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1))
          (A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ + 1)) := by
  dsimp [seqCondRateCov]

/-- Joint covariance of `(T_S, (X, T_l))` for round encoder `A_l : Matrix κ' ι ℝ`. -/
def seqCondRelInfoCov {κ' : Type*} [Fintype ι] [DecidableEq S] [DecidableEq κ] [DecidableEq κ']
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    Matrix ((S × κ) ⊕ (ι ⊕ κ')) ((S × κ) ⊕ (ι ⊕ κ')) ℝ :=
  let covU := gaussianSampleMeanCov covTheta covX (l.1 + 1)
  let C_US := seqCrossMeanSubCov covTheta covX l A sel
  let C_XS := seqCrossTestSubCov covTheta A sel
  Matrix.fromBlocks (seqSubCov covTheta covX A sel) (Matrix.fromCols C_XSᵀ (C_USᵀ * A_lᵀ))
    (Matrix.fromRows C_XS (A_l * C_US))
    (Matrix.fromBlocks (gaussianTestCov covTheta covX) (covTheta * A_lᵀ) (A_l * covTheta)
      (A_l * covU * A_lᵀ + 1))

theorem seqCondRelInfoCov_def {κ' : Type*} [Fintype ι] [DecidableEq S] [DecidableEq κ]
    [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    seqCondRelInfoCov covTheta covX l A sel A_l =
      Matrix.fromBlocks (seqSubCov covTheta covX A sel)
        (Matrix.fromCols (seqCrossTestSubCov covTheta A sel)ᵀ
          ((seqCrossMeanSubCov covTheta covX l A sel)ᵀ * A_lᵀ))
        (Matrix.fromRows (seqCrossTestSubCov covTheta A sel)
          (A_l * seqCrossMeanSubCov covTheta covX l A sel))
        (Matrix.fromBlocks (gaussianTestCov covTheta covX) (covTheta * A_lᵀ) (A_l * covTheta)
          (A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ + 1)) := by
  dsimp [seqCondRelInfoCov]

/-- Conditional rate `I(X̄_{l+1}; T_l | T_S)`. -/
def seqCondRate {κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    ℝ := gaussianCondMutualInfo (seqCondRateCov covTheta covX l A sel A_l)

theorem seqCondRate_def {κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    seqCondRate covTheta covX l A sel A_l =
      gaussianCondMutualInfo (seqCondRateCov covTheta covX l A sel A_l) := by dsimp [seqCondRate]

/-- Conditional relevant mutual information `I(X; T_l | T_S)`. -/
def seqCondRelInfo {κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    ℝ := gaussianCondMutualInfo (seqCondRelInfoCov covTheta covX l A sel A_l)

theorem seqCondRelInfo_def {κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    seqCondRelInfo covTheta covX l A sel A_l =
      gaussianCondMutualInfo (seqCondRelInfoCov covTheta covX l A sel A_l) := by
  dsimp [seqCondRelInfo]

/-- Conditional IB Lagrangian `I(X̄_{l+1}; T_l | T_S) - β I(X; T_l | T_S)`. -/
def seqCondObjective {κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (β : ℝ)
    (A_l : Matrix κ' ι ℝ) : ℝ :=
  seqCondRate covTheta covX l A sel A_l - β * seqCondRelInfo covTheta covX l A sel A_l

theorem seqCondObjective_def {κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (β : ℝ)
    (A_l : Matrix κ' ι ℝ) : seqCondObjective covTheta covX l A sel β A_l =
      seqCondRate covTheta covX l A sel A_l - β * seqCondRelInfo covTheta covX l A sel A_l := by
  dsimp [seqCondObjective]

end CondDefs

section CondTheorems

variable {ι κ S : Type*}

theorem posDef_seqCondMeanTestJointCov [Fintype ι] [Finite S] [DecidableEq S] [Finite κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    (seqCondMeanTestJointCov covTheta covX l A sel).PosDef := by
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite κ
  classical
  have hD : ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX).PosDef := Matrix.PosDef.one.kronecker hx
  let C1 : Matrix (S × κ) ι ℝ := Matrix.of fun (s, r) c ↦ A (sel s) r c
  let C2 : Matrix ι (Fin K × ι) ℝ :=
    (seqPrefixSampleKernel (fun _ : Unit ↦ l) (fun _ ↦ (1 : Matrix ι ι ℝ))).submatrix
      (fun a ↦ ((), a)) id
  let C3 : Matrix (S × κ) (Fin K × ι) ℝ := seqPrefixSampleKernel sel (fun s ↦ A (sel s))
  let L3 : Matrix (ι ⊕ (ι ⊕ (S × κ))) (Fin K × ι) ℝ := Matrix.fromRows C2 (Matrix.fromRows 0 C3)
  have h22 : C2 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * C2ᵀ =
      ((l.1 + 1 : ℝ)⁻¹) • covX := by
    have hmul := seqPrefixSampleKernel_mul_kronecker_mul_transpose covX (fun _ : Unit ↦ l)
      (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ : Unit ↦ l) (fun _ ↦ (1 : Matrix ι ι ℝ))
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hmul
    ext a b
    simpa [C2, Matrix.mul_apply, Fintype.sum_prod_type] using
      congrFun (congrFun hmul ((), a)) ((), b)
  have h23 : C2 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * C3ᵀ =
      Matrix.of fun a (s, r) ↦
        ((((max l.1 (sel s).1 + 1 : ℕ) : ℝ)⁻¹ • covX) * (A (sel s))ᵀ) a r := by
    have hmul := seqPrefixSampleKernel_mul_kronecker_mul_transpose covX (fun _ : Unit ↦ l)
      (fun _ ↦ (1 : Matrix ι ι ℝ)) sel (fun s ↦ A (sel s))
    rw [Matrix.one_mul] at hmul
    ext a ⟨s, r⟩
    simpa [C2, C3, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Finset.mul_sum, mul_assoc] using congrFun (congrFun hmul ((), a)) (s, r)
  have h33 : C3 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * C3ᵀ =
      Matrix.of fun (s₁, r₁) (s₂, r₂) ↦
        (A (sel s₁) * (((max (sel s₁).1 (sel s₂).1 + 1 : ℕ) : ℝ)⁻¹ • covX) *
          (A (sel s₂))ᵀ) r₁ r₂ := by
    have hmul := seqPrefixSampleKernel_mul_kronecker_mul_transpose covX sel (fun s ↦ A (sel s))
      sel (fun s ↦ A (sel s))
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    simpa [C3, Matrix.smul_mul, Matrix.mul_smul] using
      congrFun (congrFun hmul (s₁, r₁)) (s₂, r₂)
  have hθsym := isHermitian_transpose_eq hθ.isHermitian
  have hsymD := isHermitian_transpose_eq hD.isHermitian
  have h32 : C3 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * C2ᵀ =
      (C2 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * C3ᵀ)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsymD, Matrix.mul_assoc]
  have hbase := posDef_fromBlocks_lower hθ (posDef_fromBlocks_diag hx Matrix.PosDef.one)
    (Matrix.fromRows (1 : Matrix ι ι ℝ) C1)
  have hres_psd : (L3 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * L3ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.posSemidef.mul_mul_conjTranspose_same L3
  have h12 : covTheta * C1ᵀ + C2 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * C3ᵀ =
      seqCrossMeanSubCov covTheta covX l A sel := by
    ext a ⟨s, r⟩; rw [h23]; simp [C1, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
  have h21 : C1 * covTheta + C3 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * C2ᵀ =
      (seqCrossMeanSubCov covTheta covX l A sel)ᵀ := by
    have ht := congrArg Matrix.transpose h12
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hθsym, ← h32] at ht
    exact ht
  have hC1cov : C1 * covTheta * C1ᵀ + 1 +
      C3 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * C3ᵀ = seqSubCov covTheta covX A sel := by
    have hC1t : (C1 * covTheta * C1ᵀ) = Matrix.of fun (s₁, r₁) (s₂, r₂) ↦
        (A (sel s₁) * covTheta * (A (sel s₂))ᵀ) r₁ r₂ := by
      ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩; simp [C1, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hC1t, h33]; ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    simp only [seqSubCov_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    ring
  have heq : Matrix.fromBlocks covTheta (covTheta * (Matrix.fromRows 1 C1)ᵀ)
        (Matrix.fromRows 1 C1 * covTheta)
        (Matrix.fromRows 1 C1 * covTheta * (Matrix.fromRows 1 C1)ᵀ +
          Matrix.fromBlocks covX 0 0 1) +
        L3 * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) * L3ᵀ =
      seqCondMeanTestJointCov covTheta covX l A sel := by
    let D0 := (1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX
    have hL3 : L3 * D0 * L3ᵀ =
        Matrix.fromBlocks (C2 * D0 * C2ᵀ) (Matrix.fromCols 0 (C2 * D0 * C3ᵀ))
          (Matrix.fromRows 0 (C3 * D0 * C2ᵀ)) (Matrix.fromBlocks 0 0 0 (C3 * D0 * C3ᵀ)) := by
      dsimp only [L3]
      rw [Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
        Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.mul_fromCols, Matrix.fromRows_mul,
        Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_assoc]
    have hL_blk : Matrix.fromBlocks covTheta (covTheta * (Matrix.fromRows 1 C1)ᵀ)
          (Matrix.fromRows 1 C1 * covTheta)
          (Matrix.fromRows 1 C1 * covTheta * (Matrix.fromRows 1 C1)ᵀ +
            Matrix.fromBlocks covX 0 0 1) =
        Matrix.fromBlocks covTheta (Matrix.fromCols covTheta (covTheta * C1ᵀ))
          (Matrix.fromRows covTheta (C1 * covTheta))
          (Matrix.fromBlocks (covTheta + covX) (covTheta * C1ᵀ) (C1 * covTheta)
            (C1 * covTheta * C1ᵀ + 1)) := by
      rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.mul_fromCols, Matrix.mul_one,
        Matrix.fromRows_mul, Matrix.one_mul, Matrix.fromRows_mul_fromCols, Matrix.mul_one,
        Matrix.fromBlocks_add]
      simp [Matrix.mul_assoc, add_comm covTheta covX]
    have hC1X : covTheta * C1ᵀ = seqCrossTestSubCov covTheta A sel := by
      ext a ⟨s, r⟩; simp [C1, Matrix.mul_apply]
    have hXC1 : C1 * covTheta = (seqCrossTestSubCov covTheta A sel)ᵀ := by
      rw [← hC1X, Matrix.transpose_mul, Matrix.transpose_transpose, hθsym]
    have h11_eq : covTheta + C2 * D0 * C2ᵀ = gaussianSampleMeanCov covTheta covX (l.1 + 1) := by
      rw [h22, gaussianSampleMeanCov_def]; push_cast; rfl
    have h12_eq : Matrix.fromCols covTheta (covTheta * C1ᵀ) + Matrix.fromCols 0 (C2 * D0 * C3ᵀ) =
        Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel) := by
      ext a (b | q)
      · simp
      · simp only [Matrix.add_apply, Matrix.fromCols_apply_inr]; rw [← h12]; rfl
    have h21_eq : Matrix.fromRows covTheta (C1 * covTheta) + Matrix.fromRows 0 (C3 * D0 * C2ᵀ) =
        Matrix.fromRows covTheta (seqCrossMeanSubCov covTheta covX l A sel)ᵀ := by
      ext (a | p) b
      · simp
      · simp only [Matrix.add_apply, Matrix.fromRows_apply_inr]; rw [← h21]; rfl
    have h22_eq : Matrix.fromBlocks (covTheta + covX) (covTheta * C1ᵀ) (C1 * covTheta)
          (C1 * covTheta * C1ᵀ + 1) + Matrix.fromBlocks 0 0 0 (C3 * D0 * C3ᵀ) =
        seqTestSubJointCov covTheta covX A sel := by
      rw [Matrix.fromBlocks_add, add_zero, add_zero, add_zero]
      have hbr : C1 * covTheta * C1ᵀ + 1 + C3 * D0 * C3ᵀ = seqSubCov covTheta covX A sel := hC1cov
      rw [hbr, hC1X, hXC1, seqTestSubJointCov_def, gaussianTestCov_def]
    rw [hL_blk, hL3, Matrix.fromBlocks_add, h11_eq, h12_eq, h21_eq, h22_eq,
      seqCondMeanTestJointCov_def]
  rw [← heq]; exact hbase.add_posSemidef hres_psd

theorem posDef_seqTestSubJointCov [Fintype ι] [Finite S] [DecidableEq S] [Finite κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    [Nonempty (Fin K)] (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    (seqTestSubJointCov covTheta covX A sel).PosDef := by
  obtain ⟨l⟩ := ‹Nonempty (Fin K)›
  have h : (seqCondMeanTestJointCov covTheta covX l A sel).submatrix Sum.inr Sum.inr =
      seqTestSubJointCov covTheta covX A sel := by ext (a | p) (b | q) <;> rfl
  rw [← h]; exact (posDef_seqCondMeanTestJointCov hθ hx l A sel).submatrix Sum.inr_injective

theorem posDef_seqSubCov [Fintype ι] [Finite S] [DecidableEq S] [Finite κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    [Nonempty (Fin K)] (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    (seqSubCov covTheta covX A sel).PosDef := by
  have h : (seqTestSubJointCov covTheta covX A sel).submatrix Sum.inr Sum.inr =
      seqSubCov covTheta covX A sel := by ext p q; rfl
  rw [← h]; exact (posDef_seqTestSubJointCov hθ hx A sel).submatrix Sum.inr_injective

theorem posDef_seqCondMeanCov [Fintype ι] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    (seqCondMeanCov covTheta covX l A sel).PosDef := by
  let _ : Nonempty (Fin K) := ⟨l⟩
  have hJ := (posDef_covBlocks (posDef_seqCondMeanTestJointCov hθ hx l A sel)).2.2
  have h22 : ((covBlockYZ (seqCondMeanTestJointCov covTheta covX l A sel)).submatrix
      Sum.inr Sum.inr).PosDef := by
    have h : (covBlockYZ (seqCondMeanTestJointCov covTheta covX l A sel)).submatrix
        Sum.inr Sum.inr = seqSubCov covTheta covX A sel := by ext p q; rfl
    rw [h]; exact posDef_seqSubCov hθ hx A sel
  have heq : (covBlockYZ (seqCondMeanTestJointCov covTheta covX l A sel)).gaussianCondCov =
      seqCondMeanCov covTheta covX l A sel := by
    rw [Matrix.gaussianCondCov_of_posDef h22, seqCondMeanCov_def]; rfl
  rw [← heq]; exact hJ.gaussianCondCov

theorem posDef_seqCondMeanGivenTestSubCov [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    (seqCondMeanGivenTestSubCov covTheta covX l A sel).PosDef := by
  let _ : Nonempty (Fin K) := ⟨l⟩
  have hJ := posDef_seqCondMeanTestJointCov hθ hx l A sel
  have h22 : ((seqCondMeanTestJointCov covTheta covX l A sel).submatrix
      Sum.inr Sum.inr).PosDef := by
    have h : (seqCondMeanTestJointCov covTheta covX l A sel).submatrix Sum.inr Sum.inr =
        seqTestSubJointCov covTheta covX A sel := by ext (a | p) (b | q) <;> rfl
    rw [h]; exact posDef_seqTestSubJointCov hθ hx A sel
  have h11 : (seqCondMeanTestJointCov covTheta covX l A sel).submatrix Sum.inl Sum.inl =
      gaussianSampleMeanCov covTheta covX (l.1 + 1) := by ext a b; rfl
  have h12 : (seqCondMeanTestJointCov covTheta covX l A sel).submatrix Sum.inl Sum.inr =
      Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel) := by
    ext a (b | p) <;> rfl
  have h21 : (seqCondMeanTestJointCov covTheta covX l A sel).submatrix Sum.inr Sum.inl =
      (Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel))ᵀ := by
    rw [seqCondMeanTestJointCov_def, Matrix.transpose_fromCols,
      isHermitian_transpose_eq hθ.isHermitian]
    ext (a | p) b <;> rfl
  have h22' : (seqCondMeanTestJointCov covTheta covX l A sel).submatrix Sum.inr Sum.inr =
      seqTestSubJointCov covTheta covX A sel := by ext (a | p) (b | q) <;> rfl
  have heq : (seqCondMeanTestJointCov covTheta covX l A sel).gaussianCondCov =
      seqCondMeanGivenTestSubCov covTheta covX l A sel := by
    rw [Matrix.gaussianCondCov_of_posDef h22, seqCondMeanGivenTestSubCov_def, h11, h12, h21, h22']
  rw [← heq]; exact hJ.gaussianCondCov

theorem seqCondMeanCov_sub_condTestCov_eq [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    let D := (seqTestSubJointCov covTheta covX A sel).gaussianCondCov
    let Kmat := covTheta - seqCrossMeanSubCov covTheta covX l A sel *
      (seqSubCov covTheta covX A sel)⁻¹ * (seqCrossTestSubCov covTheta A sel)ᵀ
    seqCondMeanCov covTheta covX l A sel - seqCondMeanGivenTestSubCov covTheta covX l A sel =
      Kmat * D⁻¹ * Kmatᵀ := by
  intro D Kmat
  let _ : Nonempty (Fin K) := ⟨l⟩
  set M_XS := seqTestSubJointCov covTheta covX A sel
  set covS := seqSubCov covTheta covX A sel
  set C_US := seqCrossMeanSubCov covTheta covX l A sel
  set C_XS := seqCrossTestSubCov covTheta A sel
  have hMXS := posDef_seqTestSubJointCov hθ hx A sel
  have hS := posDef_seqSubCov hθ hx A sel
  have hD : D.PosDef := hMXS.gaussianCondCov
  have hS22 : (M_XS.submatrix Sum.inr Sum.inr).PosDef := by
    have h : M_XS.submatrix Sum.inr Sum.inr = covS := by ext p q; rfl
    rw [h]; exact hS
  have hD_eq : D = gaussianTestCov covTheta covX - C_XS * covS⁻¹ * C_XSᵀ := by
    dsimp only [D]; rw [Matrix.gaussianCondCov_of_posDef hS22]; rfl
  have huS := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have huD := isUnit_iff_ne_zero.mpr hD.det_pos.ne'
  let L : Matrix (ι ⊕ (S × κ)) ι ℝ := Matrix.fromRows (1 : Matrix ι ι ℝ) (-(covS⁻¹ * C_XSᵀ))
  have hMXS_L : M_XS * L = Matrix.fromRows D 0 := by
    dsimp only [M_XS, L]
    rw [seqTestSubJointCov_def, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_neg,
      ← Matrix.mul_assoc, ← sub_eq_add_neg, ← hD_eq, Matrix.mul_one, Matrix.mul_neg,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huS, Matrix.one_mul, add_neg_cancel]
  have hSinvsym : covS⁻¹ᵀ = covS⁻¹ := isHermitian_transpose_eq hS.inv.isHermitian
  have hθsym := isHermitian_transpose_eq hθ.isHermitian
  have hLt : Lᵀ = Matrix.fromCols (1 : Matrix ι ι ℝ) (-(C_XS * covS⁻¹)) := by
    dsimp only [L]; rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, hSinvsym]
  have hinv_eq : M_XS⁻¹ = Matrix.fromBlocks (0 : Matrix ι ι ℝ) 0 0 covS⁻¹ + L * D⁻¹ * Lᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_add, ← Matrix.mul_assoc M_XS, ← Matrix.mul_assoc M_XS L D⁻¹, hMXS_L, hLt,
      Matrix.fromRows_mul, Matrix.zero_mul, Matrix.fromRows_mul_fromCols]
    have h1 : M_XS * Matrix.fromBlocks (0 : Matrix ι ι ℝ) 0 0 covS⁻¹ =
        Matrix.fromBlocks 0 (C_XS * covS⁻¹) 0 1 := by
      dsimp only [M_XS, C_XS, covS]
      rw [seqTestSubJointCov_def, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv _ huS]
    rw [h1, Matrix.mul_nonsing_inv _ huD]
    ext (a | p) (b | q) <;> simp [Matrix.one_apply]
  have hmid1 : Matrix.fromCols covTheta C_US * Matrix.fromBlocks (0 : Matrix ι ι ℝ) 0 0 covS⁻¹ *
      (Matrix.fromCols covTheta C_US)ᵀ = C_US * covS⁻¹ * C_USᵀ := by
    rw [Matrix.transpose_fromCols, hθsym, Matrix.fromCols_mul_fromBlocks]
    simp [Matrix.mul_zero, zero_add, Matrix.fromCols_mul_fromRows, Matrix.mul_assoc]
  have hmid2 : Matrix.fromCols covTheta C_US * L = Kmat := by
    dsimp only [L, Kmat]
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← sub_eq_add_neg]
  have hmid2t : Lᵀ * (Matrix.fromCols covTheta C_US)ᵀ = Kmatᵀ := by
    rw [← Matrix.transpose_mul, hmid2]
  rw [seqCondMeanCov_def, seqCondMeanGivenTestSubCov_def, hinv_eq, Matrix.mul_add, Matrix.add_mul,
    hmid1]
  have hterm : Matrix.fromCols covTheta C_US * (L * D⁻¹ * Lᵀ) * (Matrix.fromCols covTheta C_US)ᵀ =
      Kmat * D⁻¹ * Kmatᵀ := by
    calc Matrix.fromCols covTheta C_US * (L * D⁻¹ * Lᵀ) * (Matrix.fromCols covTheta C_US)ᵀ
        = (Matrix.fromCols covTheta C_US * L) * D⁻¹ *
            (Lᵀ * (Matrix.fromCols covTheta C_US)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Kmat * D⁻¹ * Kmatᵀ := by rw [hmid2, hmid2t]
  rw [hterm]; abel

theorem posSemidef_seqCondMeanCov_sub_condTestCov [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) :
    (seqCondMeanCov covTheta covX l A sel -
      seqCondMeanGivenTestSubCov covTheta covX l A sel).PosSemidef := by
  let _ : Nonempty (Fin K) := ⟨l⟩
  have hD : (seqTestSubJointCov covTheta covX A sel).gaussianCondCov.PosDef :=
    (posDef_seqTestSubJointCov hθ hx A sel).gaussianCondCov
  rw [seqCondMeanCov_sub_condTestCov_eq hθ hx l A sel]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.inv.posSemidef.mul_mul_conjTranspose_same _

private lemma posDef_seqCondRateCov {κ' : Type*} [Fintype ι] [Finite S] [DecidableEq S]
    [Finite κ] [DecidableEq κ] [Finite κ'] [DecidableEq κ'] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    (seqCondRateCov covTheta covX l A sel A_l).PosDef := by
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite κ'
  classical
  let _ : Nonempty (Fin K) := ⟨l⟩
  set J := covBlockYZ (seqCondMeanTestJointCov covTheta covX l A sel)
  have hJ : J.PosDef := (posDef_covBlocks (posDef_seqCondMeanTestJointCov hθ hx l A sel)).2.2
  let e := seqCondBlockEquiv (S × κ) ι κ'
  have hpd := posDef_fromBlocks_lower hJ Matrix.PosDef.one (Matrix.fromCols A_l 0)
  have hJsym := isHermitian_transpose_eq hJ.isHermitian
  have hUsym := isHermitian_transpose_eq
    (posDef_gaussianSampleMeanCov hθ hx (Nat.succ_pos l.1)).isHermitian
  have heq : (Matrix.fromBlocks J (J * (Matrix.fromCols A_l 0)ᵀ) (Matrix.fromCols A_l 0 * J)
        (Matrix.fromCols A_l 0 * J * (Matrix.fromCols A_l 0)ᵀ + 1)).submatrix e e =
      seqCondRateCov covTheta covX l A sel A_l := by
    have hAJ : Matrix.fromCols A_l (0 : Matrix κ' (S × κ) ℝ) * J =
        Matrix.fromCols (A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1))
          (A_l * seqCrossMeanSubCov covTheta covX l A sel) := by
      ext r (b | q) <;>
        simp [J, Matrix.mul_apply, Fintype.sum_sum_type, seqCondMeanTestJointCov_def]
    have hJAt : J * (Matrix.fromCols A_l (0 : Matrix κ' (S × κ) ℝ))ᵀ =
        Matrix.fromRows (gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ)
          ((seqCrossMeanSubCov covTheta covX l A sel)ᵀ * A_lᵀ) := by
      have ht := congrArg Matrix.transpose hAJ
      simp only [Matrix.transpose_mul, Matrix.transpose_fromCols, Matrix.transpose_zero, hJsym,
        hUsym] at ht
      rw [Matrix.transpose_fromCols, Matrix.transpose_zero]; exact ht
    have hAJA : Matrix.fromCols A_l (0 : Matrix κ' (S × κ) ℝ) * J *
          (Matrix.fromCols A_l (0 : Matrix κ' (S × κ) ℝ))ᵀ + 1 =
        A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ + 1 := by
      rw [hAJ, Matrix.transpose_fromCols, Matrix.transpose_zero, Matrix.fromCols_mul_fromRows,
        Matrix.mul_zero, add_zero]
    rw [hAJA, hJAt, hAJ, seqCondRateCov_def]
    ext (p | (a | r)) (q | (b | s)) <;> rfl
  rw [← heq]; exact hpd.submatrix e.injective

private lemma posDef_seqCondRelInfoCov {κ' : Type*} [Fintype ι] [Finite S] [DecidableEq S]
    [Finite κ] [DecidableEq κ] [Finite κ'] [DecidableEq κ'] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    (seqCondRelInfoCov covTheta covX l A sel A_l).PosDef := by
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite κ; let _ := Fintype.ofFinite κ'
  classical
  let _ : Nonempty (Fin K) := ⟨l⟩
  set M_XS := seqTestSubJointCov covTheta covX A sel
  set U_X := seqCondMeanGivenTestSubCov covTheta covX l A sel
  set C_US := seqCrossMeanSubCov covTheta covX l A sel
  have hMXS := posDef_seqTestSubJointCov hθ hx A sel
  have hUX := posDef_seqCondMeanGivenTestSubCov hθ hx l A sel
  have hAUX1 := posDef_mul_transpose_add_one hUX.posSemidef A_l
  set F : Matrix κ' (ι ⊕ (S × κ)) ℝ := A_l * Matrix.fromCols covTheta C_US
  have hpd := posDef_fromBlocks_lower hMXS hAUX1 (F * M_XS⁻¹)
  let e := seqCondBlockEquiv (S × κ) ι κ'
  have huMXS := isUnit_iff_ne_zero.mpr hMXS.det_pos.ne'
  have hMInvsym := isHermitian_transpose_eq hMXS.inv.isHermitian
  have hθsym := isHermitian_transpose_eq hθ.isHermitian
  have heq : (Matrix.fromBlocks M_XS (M_XS * (F * M_XS⁻¹)ᵀ) (F * M_XS⁻¹ * M_XS)
        (F * M_XS⁻¹ * M_XS * (F * M_XS⁻¹)ᵀ + (A_l * U_X * A_lᵀ + 1))).submatrix e e =
      seqCondRelInfoCov covTheta covX l A sel A_l := by
    have h21 : F * M_XS⁻¹ * M_XS = F := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huMXS, Matrix.mul_one]
    have h12 : M_XS * (F * M_XS⁻¹)ᵀ = Fᵀ := by
      rw [Matrix.transpose_mul, hMInvsym, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huMXS,
        Matrix.one_mul]
    have h22 : F * M_XS⁻¹ * M_XS * (F * M_XS⁻¹)ᵀ + (A_l * U_X * A_lᵀ + 1) =
        A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ + 1 := by
      rw [h21, Matrix.transpose_mul, hMInvsym]
      have hsub : Matrix.fromCols covTheta C_US * M_XS⁻¹ * (Matrix.fromCols covTheta C_US)ᵀ +
          U_X = gaussianSampleMeanCov covTheta covX (l.1 + 1) := by
        dsimp only [U_X]; rw [seqCondMeanGivenTestSubCov_def]; abel
      calc F * (M_XS⁻¹ * Fᵀ) + (A_l * U_X * A_lᵀ + 1)
          = A_l * (Matrix.fromCols covTheta C_US * M_XS⁻¹ * (Matrix.fromCols covTheta C_US)ᵀ +
              U_X) * A_lᵀ + 1 := by
            dsimp only [F]; simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_assoc]; abel
        _ = A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ + 1 := by rw [hsub]
    have hF : F = Matrix.fromCols (A_l * covTheta) (A_l * C_US) := by
      dsimp only [F]; rw [Matrix.mul_fromCols]
    have hFt : Fᵀ = Matrix.fromRows (covTheta * A_lᵀ) (C_USᵀ * A_lᵀ) := by
      rw [hF, Matrix.transpose_fromCols, Matrix.transpose_mul, hθsym, Matrix.transpose_mul]
    rw [h22, h21, h12, hFt, hF, seqCondRelInfoCov_def]
    dsimp only [C_US]
    ext (p | (a | r)) (q | (b | s)) <;>
      simp [e, seqCondBlockEquiv, M_XS, seqTestSubJointCov_def]
  rw [← heq]; exact hpd.submatrix e.injective

theorem seqCondRate_eq_gaussianLinearRate {κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    seqCondRate covTheta covX l A sel A_l =
      gaussianLinearRate (seqCondMeanCov covTheta covX l A sel) A_l := by
  let _ : Nonempty (Fin K) := ⟨l⟩
  set R := seqCondRateCov covTheta covX l A sel A_l
  have hR := posDef_seqCondRateCov hθ hx l A sel A_l
  have hU := posDef_seqCondMeanCov hθ hx l A sel
  have hY : covBlockY R = seqSubCov covTheta covX A sel := by ext p q; rfl
  set U := seqCondMeanCov covTheta covX l A sel
  set C := seqCrossMeanSubCov covTheta covX l A sel
  have hschur : R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂ =
      Matrix.fromBlocks U (U * A_lᵀ) (A_l * U) (A_l * U * A_lᵀ + 1) := by
    have h12 : R.toBlocks₁₂ = Matrix.fromCols Cᵀ (Cᵀ * A_lᵀ) := by ext p (a | r) <;> rfl
    have h21 : R.toBlocks₂₁ = Matrix.fromRows C (A_l * C) := by ext (a | r) q <;> rfl
    have h22 : R.toBlocks₂₂ = Matrix.fromBlocks (gaussianSampleMeanCov covTheta covX (l.1 + 1))
        (gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ)
        (A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1))
        (A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ + 1) := by
      ext (a | r) (b | s) <;> rfl
    rw [hY, h22, h21, h12, Matrix.mul_assoc _ (seqSubCov covTheta covX A sel)⁻¹,
      Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]
    dsimp only [U, C]
    ext (a | r) (b | s) <;>
      simp [seqCondMeanCov_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; ring
  rw [seqCondRate_def, gaussianCondMutualInfo_eq_schur hR, hschur,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  let _ := hU.isUnit.invertible
  have huU := isUnit_iff_ne_zero.mpr hU.det_pos.ne'
  have hdet : (Matrix.fromBlocks U (U * A_lᵀ) (A_l * U) (A_l * U * A_lᵀ + 1)).det = U.det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    have hcancel : (A_l * U * A_lᵀ + 1) - (A_l * U) * U⁻¹ * (U * A_lᵀ) = 1 := by
      rw [Matrix.mul_assoc (A_l * U) U⁻¹ (U * A_lᵀ), ← Matrix.mul_assoc U⁻¹ U A_lᵀ,
        Matrix.nonsing_inv_mul _ huU, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel_left]
    rw [hcancel, Matrix.det_one, mul_one]
  rw [hdet, gaussianLinearRate_def]; ring

theorem seqCondRelInfo_eq_gaussianLinearRelInfo {κ' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (A_l : Matrix κ' ι ℝ) :
    seqCondRelInfo covTheta covX l A sel A_l =
      gaussianLinearRelInfo (seqCondMeanCov covTheta covX l A sel)
        (seqCondMeanGivenTestSubCov covTheta covX l A sel) A_l := by
  let _ : Nonempty (Fin K) := ⟨l⟩
  set R := seqCondRelInfoCov covTheta covX l A sel A_l
  have hR := posDef_seqCondRelInfoCov hθ hx l A sel A_l
  have hMXS := posDef_seqTestSubJointCov hθ hx A sel
  have hS := posDef_seqSubCov hθ hx A sel
  set D := (seqTestSubJointCov covTheta covX A sel).gaussianCondCov
  have hD : D.PosDef := hMXS.gaussianCondCov
  have hS22 : ((seqTestSubJointCov covTheta covX A sel).submatrix Sum.inr Sum.inr).PosDef := by
    have h : (seqTestSubJointCov covTheta covX A sel).submatrix Sum.inr Sum.inr =
        seqSubCov covTheta covX A sel := by ext p q; rfl
    rw [h]; exact hS
  have hD_eq : D = gaussianTestCov covTheta covX -
      seqCrossTestSubCov covTheta A sel * (seqSubCov covTheta covX A sel)⁻¹ *
        (seqCrossTestSubCov covTheta A sel)ᵀ := by
    dsimp only [D]; rw [Matrix.gaussianCondCov_of_posDef hS22]; rfl
  set U := seqCondMeanCov covTheta covX l A sel
  set U_X := seqCondMeanGivenTestSubCov covTheta covX l A sel
  set Kmat := covTheta - seqCrossMeanSubCov covTheta covX l A sel *
    (seqSubCov covTheta covX A sel)⁻¹ * (seqCrossTestSubCov covTheta A sel)ᵀ
  have hdiff := seqCondMeanCov_sub_condTestCov_eq hθ hx l A sel
  have hY : covBlockY R = seqSubCov covTheta covX A sel := by ext p q; rfl
  have hθsym := isHermitian_transpose_eq hθ.isHermitian
  have hSinvsym : (seqSubCov covTheta covX A sel)⁻¹ᵀ = (seqSubCov covTheta covX A sel)⁻¹ :=
    isHermitian_transpose_eq hS.inv.isHermitian
  have hKmat_t : Kmatᵀ = covTheta - seqCrossTestSubCov covTheta A sel *
      (seqSubCov covTheta covX A sel)⁻¹ * (seqCrossMeanSubCov covTheta covX l A sel)ᵀ := by
    dsimp only [Kmat]
    rw [Matrix.transpose_sub, hθsym, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSinvsym, Matrix.mul_assoc]
  have hschur : R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂ =
      Matrix.fromBlocks D (Kmatᵀ * A_lᵀ) (A_l * Kmat) (A_l * U * A_lᵀ + 1) := by
    set C_US := seqCrossMeanSubCov covTheta covX l A sel
    set C_XS := seqCrossTestSubCov covTheta A sel
    have h12 : R.toBlocks₁₂ = Matrix.fromCols C_XSᵀ (C_USᵀ * A_lᵀ) := by ext p (a | r) <;> rfl
    have h21 : R.toBlocks₂₁ = Matrix.fromRows C_XS (A_l * C_US) := by ext (a | r) q <;> rfl
    have h22 : R.toBlocks₂₂ = Matrix.fromBlocks (gaussianTestCov covTheta covX) (covTheta * A_lᵀ)
        (A_l * covTheta) (A_l * gaussianSampleMeanCov covTheta covX (l.1 + 1) * A_lᵀ + 1) := by
      ext (a | r) (b | s) <;> rfl
    rw [hY, h22, h21, h12, Matrix.mul_assoc _ (seqSubCov covTheta covX A sel)⁻¹,
      Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]
    ext (a | r) (b | s) <;>
      simp [hD_eq, Kmat, U, seqCondMeanCov_def, hθsym, hSinvsym, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc] <;> ring
  rw [seqCondRelInfo_def, gaussianCondMutualInfo_eq_schur hR, hschur,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  let _ := hD.isUnit.invertible
  have hdet : (Matrix.fromBlocks D (Kmatᵀ * A_lᵀ) (A_l * Kmat) (A_l * U * A_lᵀ + 1)).det =
      D.det * (A_l * U_X * A_lᵀ + 1).det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    congr 2
    have hUX : U_X = U - Kmat * D⁻¹ * Kmatᵀ := by
      calc U_X = U - (U - U_X) := by abel
        _ = U - Kmat * D⁻¹ * Kmatᵀ := by rw [hdiff]
    rw [hUX]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hAUX1 := posDef_mul_transpose_add_one
    (posDef_seqCondMeanGivenTestSubCov hθ hx l A sel).posSemidef A_l
  rw [hdet, Real.log_mul hD.det_pos.ne' hAUX1.det_pos.ne', gaussianLinearRelInfo_def,
    gaussianLinearRate_def, gaussianLinearRate_def]; ring

theorem seqCondObjective_eq_gaussianIBObjective {κ' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (β : ℝ) (A_l : Matrix κ' ι ℝ) :
    seqCondObjective covTheta covX l A sel β A_l =
      gaussianIBObjective (seqCondMeanCov covTheta covX l A sel)
        (seqCondMeanGivenTestSubCov covTheta covX l A sel) β A_l := by
  rw [seqCondObjective_def, gaussianIBObjective_def,
    seqCondRate_eq_gaussianLinearRate hθ hx l A sel A_l,
    seqCondRelInfo_eq_gaussianLinearRelInfo hθ hx l A sel A_l]

theorem seqCondMeanCov_reindex {S₁ S₂ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S₂ → Fin K) (e : S₁ ≃ S₂) :
    seqCondMeanCov covTheta covX l A (sel ∘ e) = seqCondMeanCov covTheta covX l A sel := by
  let _ : Nonempty (Fin K) := ⟨l⟩
  let E : S₁ × κ ≃ S₂ × κ := Equiv.prodCongr e (Equiv.refl κ)
  have hS : seqSubCov covTheta covX A (sel ∘ e) =
      (seqSubCov covTheta covX A sel).submatrix E E := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    simp [seqSubCov_apply, E, Matrix.one_apply, e.injective.eq_iff]
  have hSinv : (seqSubCov covTheta covX A (sel ∘ e))⁻¹ =
      (seqSubCov covTheta covX A sel)⁻¹.submatrix E E := by
    rw [hS]; exact submatrix_equiv_inv E (posDef_seqSubCov hθ hx A sel).det_pos.ne'
  rw [seqCondMeanCov_def, seqCondMeanCov_def, hSinv]; congr 1; ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [← E.sum_comp (fun p ↦ (∑ j : S₂ × κ,
    seqCrossMeanSubCov covTheta covX l A sel a j *
      (seqSubCov covTheta covX A sel)⁻¹ j p) *
    seqCrossMeanSubCov covTheta covX l A sel b p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rw [← E.sum_comp (fun j ↦ seqCrossMeanSubCov covTheta covX l A sel a j *
    (seqSubCov covTheta covX A sel)⁻¹ j (E p))]
  refine Finset.sum_congr rfl fun j _ ↦ rfl

theorem seqCondMeanGivenTestSubCov_reindex {S₁ S₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S₂ → Fin K) (e : S₁ ≃ S₂) :
    seqCondMeanGivenTestSubCov covTheta covX l A (sel ∘ e) =
      seqCondMeanGivenTestSubCov covTheta covX l A sel := by
  let _ : Nonempty (Fin K) := ⟨l⟩
  let E : S₁ × κ ≃ S₂ × κ := Equiv.prodCongr e (Equiv.refl κ)
  let E' : ι ⊕ (S₁ × κ) ≃ ι ⊕ (S₂ × κ) := Equiv.sumCongr (Equiv.refl ι) E
  have hJ : seqTestSubJointCov covTheta covX A (sel ∘ e) =
      (seqTestSubJointCov covTheta covX A sel).submatrix E' E' := by
    ext (a | ⟨s₁, r₁⟩) (b | ⟨s₂, r₂⟩) <;>
      simp [seqTestSubJointCov_def, seqSubCov_apply, E, E', Matrix.one_apply, e.injective.eq_iff]
  have hJinv : (seqTestSubJointCov covTheta covX A (sel ∘ e))⁻¹ =
      (seqTestSubJointCov covTheta covX A sel)⁻¹.submatrix E' E' := by
    rw [hJ]; exact submatrix_equiv_inv E' (posDef_seqTestSubJointCov hθ hx A sel).det_pos.ne'
  rw [seqCondMeanGivenTestSubCov_def, seqCondMeanGivenTestSubCov_def, hJinv]; congr 1; ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [← E'.sum_comp (fun p ↦ (∑ j : ι ⊕ (S₂ × κ),
    Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel) a j *
      (seqTestSubJointCov covTheta covX A sel)⁻¹ j p) *
    Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel) b p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hbp : Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A (sel ∘ e)) b p =
      Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel) b (E' p) := by
    rcases p with _ | ⟨_, _⟩ <;> rfl
  rw [hbp]; congr 1
  rw [← E'.sum_comp (fun j ↦
    Matrix.fromCols covTheta (seqCrossMeanSubCov covTheta covX l A sel) a j *
      (seqTestSubJointCov covTheta covX A sel)⁻¹ j (E' p))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases j with _ | ⟨_, _⟩ <;> rfl

theorem seqCondObjective_reindex {S₁ S₂ κ' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S₂ → Fin K)
    (e : S₁ ≃ S₂) (β : ℝ) (A_l : Matrix κ' ι ℝ) :
    seqCondObjective covTheta covX l A (sel ∘ e) β A_l =
      seqCondObjective covTheta covX l A sel β A_l := by
  rw [seqCondObjective_eq_gaussianIBObjective hθ hx,
    seqCondObjective_eq_gaussianIBObjective hθ hx,
    seqCondMeanCov_reindex hθ hx l A sel e,
    seqCondMeanGivenTestSubCov_reindex hθ hx l A sel e]

theorem seqCondMeanCov_congr_sel [Fintype ι] [Fintype S] [DecidableEq S] [Fintype κ]
    [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K₁ K₂ : ℕ} {l₁ : Fin K₁} {l₂ : Fin K₂}
    (hl : l₁.1 = l₂.1) (A₁ : Fin K₁ → Matrix κ ι ℝ) (A₂ : Fin K₂ → Matrix κ ι ℝ)
    (sel₁ : S → Fin K₁) (sel₂ : S → Fin K₂) (hsel : ∀ s, (sel₁ s).1 = (sel₂ s).1)
    (hA : ∀ s, A₁ (sel₁ s) = A₂ (sel₂ s)) :
    seqCondMeanCov covTheta covX l₁ A₁ sel₁ = seqCondMeanCov covTheta covX l₂ A₂ sel₂ := by
  have hS : seqSubCov covTheta covX A₁ sel₁ = seqSubCov covTheta covX A₂ sel₂ := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩; simp [seqSubCov_apply, hsel, hA]
  have hC : seqCrossMeanSubCov covTheta covX l₁ A₁ sel₁ =
      seqCrossMeanSubCov covTheta covX l₂ A₂ sel₂ := by
    ext a ⟨s, r⟩; simp [seqCrossMeanSubCov_apply, hl, hsel, hA]
  rw [seqCondMeanCov_def, seqCondMeanCov_def, hl, hS, hC]

theorem seqCondMeanGivenTestSubCov_congr_sel [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [Fintype κ] [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K₁ K₂ : ℕ}
    {l₁ : Fin K₁} {l₂ : Fin K₂} (hl : l₁.1 = l₂.1) (A₁ : Fin K₁ → Matrix κ ι ℝ)
    (A₂ : Fin K₂ → Matrix κ ι ℝ) (sel₁ : S → Fin K₁) (sel₂ : S → Fin K₂)
    (hsel : ∀ s, (sel₁ s).1 = (sel₂ s).1) (hA : ∀ s, A₁ (sel₁ s) = A₂ (sel₂ s)) :
    seqCondMeanGivenTestSubCov covTheta covX l₁ A₁ sel₁ =
      seqCondMeanGivenTestSubCov covTheta covX l₂ A₂ sel₂ := by
  have hS : seqSubCov covTheta covX A₁ sel₁ = seqSubCov covTheta covX A₂ sel₂ := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩; simp [seqSubCov_apply, hsel, hA]
  have hCX : seqCrossTestSubCov covTheta A₁ sel₁ = seqCrossTestSubCov covTheta A₂ sel₂ := by
    ext a ⟨s, r⟩; simp [seqCrossTestSubCov_apply, hA]
  have hCU : seqCrossMeanSubCov covTheta covX l₁ A₁ sel₁ =
      seqCrossMeanSubCov covTheta covX l₂ A₂ sel₂ := by
    ext a ⟨s, r⟩; simp [seqCrossMeanSubCov_apply, hl, hsel, hA]
  have hJ : seqTestSubJointCov covTheta covX A₁ sel₁ =
      seqTestSubJointCov covTheta covX A₂ sel₂ := by
    rw [seqTestSubJointCov_def, seqTestSubJointCov_def, hCX, hS]
  rw [seqCondMeanGivenTestSubCov_def, seqCondMeanGivenTestSubCov_def, hl, hCU, hJ]

end CondTheorems

end GeneralConditioning

end Papers.arxiv_1810_11499
