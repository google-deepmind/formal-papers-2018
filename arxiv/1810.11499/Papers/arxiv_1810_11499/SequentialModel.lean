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

public import Papers.arxiv_1810_11499.BatchGaussian

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Gaussian Sequential Data: Causal Model, Covariance Algebra, and Sufficiency

Formalization of the sequential Gaussian observation model (`problem_setting.tex:48-99`),
the causal prefix averaging map, prefix sample-mean covariance algebra, Markov sufficiency
`X - θ - X̄_k - T^k`, and Gaussian data-processing chain (`results_sequantioal.tex:1-10`) of
Farajiparvar, Beirami, and Nokleby, *Information Bottleneck Methods for Distributed Learning*
(`arXiv:1810.11499v1`), proved under standard Lean axioms.

## Main declarations

- **Causal prefix & encoder model**: `seqMeanMap`, `seqPrefixMeanCov`, `IsCausalLinearMap`,
  `seqMeanEncoder`, `seqSufficiencyJointCov`, `seqTestCondOutputCov`.
- **Covariance, sufficiency & DPI**: `seqMeanMap_mul_batchSampleCov_mul_transpose`,
  `seqMeanMap_det_ne_zero`, `posDef_seqPrefixMeanCov`,
  `isCausalLinearMap_seqMeanEncoder_mul_seqMeanMap`, `posDef_seqSufficiencyJointCov`,
  `seq_gaussian_markov_sufficiency`, `posDef_seqTestCondOutputCov`,
  `seq_gaussian_data_processing_cov`, `seq_gaussian_data_processing_entropy`.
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
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A)

private lemma posDef_conj_of_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {K D : Matrix m m ℝ} (hK : K.det ≠ 0) (hD : D.PosDef) : (K * D * Kᵀ).PosDef := by
  have hu := isUnit_iff_ne_zero.mpr hK
  have hinj : Function.Injective (fun v : m → ℝ ↦ v ᵥ* K) := fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv K hu] using
      congrArg (fun w ↦ w ᵥ* K⁻¹) hxy
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same hinj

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

private lemma card_fin_le_min (k : ℕ) (l j : Fin k) :
    ((Finset.univ : Finset (Fin k)).filter fun r ↦ r.1 ≤ l.1 ∧ r.1 ≤ j.1).card =
      min l.1 j.1 + 1 := by
  have hle : ∀ m : Fin k,
      ((Finset.univ : Finset (Fin k)).filter fun r ↦ r.1 ≤ m.1).card = m.1 + 1 := fun m ↦ by
    have heq : (Finset.univ.filter fun r : Fin k ↦ r.1 ≤ m.1) =
        (Finset.range (m.1 + 1)).attach.map
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) m.2⟩,
            fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach]
      exact ⟨fun hr ↦ ⟨⟨r.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hr)⟩, rfl⟩,
        by rintro ⟨x, rfl⟩; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2)⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  rcases le_total l.1 j.1 with h | h
  · rw [min_eq_left h, show (Finset.univ.filter fun r : Fin k ↦ r.1 ≤ l.1 ∧ r.1 ≤ j.1) =
      Finset.univ.filter fun r : Fin k ↦ r.1 ≤ l.1 from
        Finset.filter_congr fun (r : Fin k) _ ↦ ⟨fun hr ↦ hr.1, fun hr ↦ ⟨hr, hr.trans h⟩⟩,
      hle l]
  · rw [min_eq_right h, show (Finset.univ.filter fun r : Fin k ↦ r.1 ≤ l.1 ∧ r.1 ≤ j.1) =
      Finset.univ.filter fun r : Fin k ↦ r.1 ≤ j.1 from
        Finset.filter_congr fun (r : Fin k) _ ↦ ⟨fun hr ↦ hr.2, fun hr ↦ ⟨hr.trans h, hr⟩⟩,
      hle j]

end PrivateHelpers

/-! ### 1. Causal Prefix Averaging Kernel and Sequential Gaussian Model -/

section SequentialModel

section ModelDefs

variable {ι κ : Type*}

/-- Prefix-averaging linear kernel mapping `K` i.i.d. observations through weighted prefixes
`f i : Fin K` with row weights `W i : Matrix q ι ℝ`. -/
def seqPrefixSampleKernel {p q : Type*} {K : ℕ} (f : p → Fin K)
    (W : p → Matrix q ι ℝ) : Matrix (p × q) (Fin K × ι) ℝ :=
  Matrix.of fun (i, r) (j, b) ↦ if j.1 ≤ (f i).1 then ((f i).1 + 1 : ℝ)⁻¹ * W i r b else 0

theorem seqPrefixSampleKernel_def {p q : Type*} {K : ℕ} (f : p → Fin K)
    (W : p → Matrix q ι ℝ) :
    seqPrefixSampleKernel f W =
      Matrix.of fun (i, r) (j, b) ↦
        if j.1 ≤ (f i).1 then ((f i).1 + 1 : ℝ)⁻¹ * W i r b else 0 := by
  dsimp [seqPrefixSampleKernel]

@[simp, grind =] theorem seqPrefixSampleKernel_apply {p q : Type*} {K : ℕ} (f : p → Fin K)
    (W : p → Matrix q ι ℝ) (i : p) (r : q) (j : Fin K) (b : ι) :
    seqPrefixSampleKernel f W (i, r) (j, b) =
      if j.1 ≤ (f i).1 then ((f i).1 + 1 : ℝ)⁻¹ * W i r b else 0 := by
  dsimp [seqPrefixSampleKernel]

/-- Causal sample-mean prefix map `(X_1, ..., X_k) ↦ (X̄_1, ..., X̄_k)`. -/
def seqMeanMap [DecidableEq ι] (k : ℕ) : Matrix (Fin k × ι) (Fin k × ι) ℝ :=
  Matrix.of fun (l, a) (j, b) ↦ if j.1 ≤ l.1 ∧ a = b then (l.1 + 1 : ℝ)⁻¹ else 0

theorem seqMeanMap_def [DecidableEq ι] (k : ℕ) :
    seqMeanMap (ι := ι) k =
      Matrix.of fun (l, a) (j, b) ↦ if j.1 ≤ l.1 ∧ a = b then (l.1 + 1 : ℝ)⁻¹ else 0 := by
  dsimp [seqMeanMap]

@[simp, grind =] theorem seqMeanMap_apply [DecidableEq ι] (k : ℕ) (l j : Fin k) (a b : ι) :
    seqMeanMap (ι := ι) k (l, a) (j, b) =
      if j.1 ≤ l.1 ∧ a = b then (l.1 + 1 : ℝ)⁻¹ else 0 := by dsimp [seqMeanMap]

/-- Covariance matrix of the prefix sample means `(X̄_1, ..., X̄_k)`. -/
def seqPrefixMeanCov (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    Matrix (Fin k × ι) (Fin k × ι) ℝ :=
  Matrix.of fun (l, a) (j, b) ↦ covTheta a b + ((max l.1 j.1 + 1 : ℕ) : ℝ)⁻¹ * covX a b

theorem seqPrefixMeanCov_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    seqPrefixMeanCov covTheta covX k = Matrix.of fun (l, a) (j, b) ↦
      covTheta a b + ((max l.1 j.1 + 1 : ℕ) : ℝ)⁻¹ * covX a b := by dsimp [seqPrefixMeanCov]

@[simp, grind =] theorem seqPrefixMeanCov_apply (covTheta covX : Matrix ι ι ℝ) (k : ℕ)
    (l j : Fin k) (a b : ι) :
    seqPrefixMeanCov covTheta covX k (l, a) (j, b) =
      covTheta a b + ((max l.1 j.1 + 1 : ℕ) : ℝ)⁻¹ * covX a b := by dsimp [seqPrefixMeanCov]

/-- Causality predicate on linear maps `(Fin k × ι) → (Fin k × κ)`: output `l` depends only on
inputs `j ≤ l`. -/
def IsCausalLinearMap {k : ℕ} (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) : Prop :=
  ∀ l j : Fin k, ∀ (r : κ) (c : ι), l.1 < j.1 → B (l, r) (j, c) = 0

/-- Block-diagonal round encoder `diag(A_0, ..., A_{k-1})` applied to `(X̄_1, ..., X̄_k)`. -/
def seqMeanEncoder {k : ℕ} (A : Fin k → Matrix κ ι ℝ) : Matrix (Fin k × κ) (Fin k × ι) ℝ :=
  Matrix.of fun (l, r) (j, c) ↦ if l = j then A l r c else 0

theorem seqMeanEncoder_def {k : ℕ} (A : Fin k → Matrix κ ι ℝ) :
    seqMeanEncoder A = Matrix.of fun (l, r) (j, c) ↦ if l = j then A l r c else 0 := by
  dsimp [seqMeanEncoder]

@[simp, grind =] theorem seqMeanEncoder_apply {k : ℕ} (A : Fin k → Matrix κ ι ℝ)
    (l j : Fin k) (r : κ) (c : ι) :
    seqMeanEncoder A (l, r) (j, c) = if l = j then A l r c else 0 := by dsimp [seqMeanEncoder]

theorem seqMeanEncoder_eq_blockDiagonal_submatrix {k : ℕ} (A : Fin k → Matrix κ ι ℝ) :
    seqMeanEncoder A = (Matrix.blockDiagonal A).submatrix Prod.swap Prod.swap := by
  ext ⟨l, r⟩ ⟨j, c⟩; simp [seqMeanEncoder_apply, Matrix.blockDiagonal_apply]

/-- Joint covariance of `(X̄_k, X, T^k)` where `T^k = B X^k + Z_noise` with `Z_noise ~ N(0, I)`. -/
def seqSufficiencyJointCov [Fintype ι] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) (k : ℕ) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    Matrix (ι ⊕ (ι ⊕ (Fin k × κ))) (ι ⊕ (ι ⊕ (Fin k × κ))) ℝ :=
  let covMean := gaussianSampleMeanCov covTheta covX k
  let covB := B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1
  let covXB := Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ
  let covMeanB := Matrix.of (fun a (q : Fin k × ι) ↦ covMean a q.2) * Bᵀ
  Matrix.fromBlocks covMean (Matrix.fromCols covTheta covMeanB)
    (Matrix.fromRows covTheta covMeanBᵀ)
    (Matrix.fromBlocks (gaussianTestCov covTheta covX) covXB covXBᵀ covB)

theorem seqSufficiencyJointCov_def [Fintype ι] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) (k : ℕ) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    seqSufficiencyJointCov covTheta covX k B =
      Matrix.fromBlocks (gaussianSampleMeanCov covTheta covX k)
        (Matrix.fromCols covTheta
          (Matrix.of (fun a (q : Fin k × ι) ↦
            gaussianSampleMeanCov covTheta covX k a q.2) * Bᵀ))
        (Matrix.fromRows covTheta
          (Matrix.of (fun a (q : Fin k × ι) ↦
            gaussianSampleMeanCov covTheta covX k a q.2) * Bᵀ)ᵀ)
        (Matrix.fromBlocks (gaussianTestCov covTheta covX)
          (Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ)
          (Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ)ᵀ
          (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)) := by
  dsimp [seqSufficiencyJointCov]

/-- Conditional test covariance `Cov(X | T^k)` for `T^k = B X^k + Z_noise`. -/
def seqTestCondOutputCov [Fintype ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) (k : ℕ) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    Matrix ι ι ℝ :=
  gaussianTestCov covTheta covX -
    (Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ) *
      (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)⁻¹ *
      (Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ)ᵀ

theorem seqTestCondOutputCov_def [Fintype ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) (k : ℕ) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    seqTestCondOutputCov covTheta covX k B = gaussianTestCov covTheta covX -
      (Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ) *
        (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)⁻¹ *
        (Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ)ᵀ := by
  dsimp [seqTestCondOutputCov]

end ModelDefs

section ModelTheorems

variable {ι κ : Type*}

theorem seqPrefixSampleKernel_mul_kronecker_mul_transpose
    {p₁ p₂ q₁ q₂ ι : Type*} [Fintype ι] {K : ℕ} (covX : Matrix ι ι ℝ)
    (f₁ : p₁ → Fin K) (W₁ : p₁ → Matrix q₁ ι ℝ) (f₂ : p₂ → Fin K) (W₂ : p₂ → Matrix q₂ ι ℝ) :
    seqPrefixSampleKernel f₁ W₁ * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) *
        (seqPrefixSampleKernel f₂ W₂)ᵀ =
      Matrix.of fun (i₁, r₁) (i₂, r₂) ↦
        ((max (f₁ i₁).1 (f₂ i₂).1 + 1 : ℕ) : ℝ)⁻¹ * (W₁ i₁ * covX * (W₂ i₂)ᵀ) r₁ r₂ := by
  classical
  ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
  rw [Matrix.of_apply]
  have hinner : ∀ j₂ : Fin K, ∀ b₂ : ι, (∑ j₁ : Fin K, ∑ b₁ : ι,
      seqPrefixSampleKernel f₁ W₁ (i₁, r₁) (j₁, b₁) *
        (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) (j₁, b₁) (j₂, b₂))) =
      if j₂.1 ≤ (f₁ i₁).1 then
        ((f₁ i₁).1 + 1 : ℝ)⁻¹ * ∑ b₁ : ι, W₁ i₁ r₁ b₁ * covX b₁ b₂ else 0 := fun j₂ b₂ ↦ by
    rw [Finset.sum_comm]
    have hs : ∀ b₁ : ι, (∑ j₁ : Fin K, seqPrefixSampleKernel f₁ W₁ (i₁, r₁) (j₁, b₁) *
        (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) (j₁, b₁) (j₂, b₂))) =
        if j₂.1 ≤ (f₁ i₁).1 then ((f₁ i₁).1 + 1 : ℝ)⁻¹ * (W₁ i₁ r₁ b₁ * covX b₁ b₂) else 0 :=
      fun b₁ ↦ by
        simp only [seqPrefixSampleKernel_apply, Matrix.kronecker_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single j₂
          (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ j₂) h),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        split_ifs <;> ring
    simp_rw [hs]; split_ifs <;> simp [Finset.mul_sum]
  have hstep : ∀ j₂ : Fin K, ∑ b₂ : ι,
      (∑ j₁ : Fin K, ∑ b₁ : ι, seqPrefixSampleKernel f₁ W₁ (i₁, r₁) (j₁, b₁) *
        (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) (j₁, b₁) (j₂, b₂))) *
        (seqPrefixSampleKernel f₂ W₂)ᵀ (j₂, b₂) (i₂, r₂) =
      if j₂.1 ≤ (f₁ i₁).1 ∧ j₂.1 ≤ (f₂ i₂).1 then
        (((f₁ i₁).1 + 1 : ℝ)⁻¹ * ((f₂ i₂).1 + 1 : ℝ)⁻¹) *
          (W₁ i₁ * covX * (W₂ i₂)ᵀ) r₁ r₂ else 0 := fun j₂ ↦ by
    simp_rw [hinner, Matrix.transpose_apply, seqPrefixSampleKernel_apply]
    by_cases h1 : j₂.1 ≤ (f₁ i₁).1 <;> by_cases h2 : j₂.1 ≤ (f₂ i₂).1
    · simp only [h1, h2, and_self, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
      conv_lhs => arg 2; ext b₂; rw [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.mul_sum]; arg 2; ext b₂; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ by ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  calc (seqPrefixSampleKernel f₁ W₁ * ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) *
        (seqPrefixSampleKernel f₂ W₂)ᵀ) (i₁, r₁) (i₂, r₂)
      = ∑ j₂ : Fin K, ∑ b₂ : ι,
          (∑ j₁ : Fin K, ∑ b₁ : ι, seqPrefixSampleKernel f₁ W₁ (i₁, r₁) (j₁, b₁) *
            (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX) (j₁, b₁) (j₂, b₂))) *
            (seqPrefixSampleKernel f₂ W₂)ᵀ (j₂, b₂) (i₂, r₂) := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    _ = ∑ j₂ : Fin K, if j₂.1 ≤ (f₁ i₁).1 ∧ j₂.1 ≤ (f₂ i₂).1 then
          (((f₁ i₁).1 + 1 : ℝ)⁻¹ * ((f₂ i₂).1 + 1 : ℝ)⁻¹) *
            (W₁ i₁ * covX * (W₂ i₂)ᵀ) r₁ r₂ else 0 := Finset.sum_congr rfl fun j₂ _ ↦ hstep j₂
    _ = ((min (f₁ i₁).1 (f₂ i₂).1 + 1 : ℕ) : ℝ) *
          (((f₁ i₁).1 + 1 : ℝ)⁻¹ * ((f₂ i₂).1 + 1 : ℝ)⁻¹ *
            (W₁ i₁ * covX * (W₂ i₂)ᵀ) r₁ r₂) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_le_min]
    _ = ((max (f₁ i₁).1 (f₂ i₂).1 + 1 : ℕ) : ℝ)⁻¹ * (W₁ i₁ * covX * (W₂ i₂)ᵀ) r₁ r₂ := by
          rw [← mul_assoc]; congr 1
          have h10 : ((f₁ i₁).1 : ℝ) + 1 ≠ 0 := by positivity
          have h20 : ((f₂ i₂).1 : ℝ) + 1 ≠ 0 := by positivity
          have hm0 : ((max (f₁ i₁).1 (f₂ i₂).1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hnat : (min (f₁ i₁).1 (f₂ i₂).1 + 1) * (max (f₁ i₁).1 (f₂ i₂).1 + 1) =
              ((f₁ i₁).1 + 1) * ((f₂ i₂).1 + 1) := by
            rcases le_total (f₁ i₁).1 (f₂ i₂).1 with h | h <;> simp [h, mul_comm]
          have hreal : ((min (f₁ i₁).1 (f₂ i₂).1 + 1 : ℕ) : ℝ) *
              ((max (f₁ i₁).1 (f₂ i₂).1 + 1 : ℕ) : ℝ) =
              (((f₁ i₁).1 : ℝ) + 1) * (((f₂ i₂).1 : ℝ) + 1) := by exact_mod_cast hnat
          push_cast at hreal ⊢; field_simp [h10, h20, hm0]; linarith [hreal]

private def seqCopyMat (ι : Type*) [DecidableEq ι] (k : ℕ) : Matrix ι (Fin k × ι) ℝ :=
  Matrix.of fun a (_, b) ↦ if a = b then 1 else 0

private lemma mul_seqCopyMat_eq [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ℕ) :
    M * seqCopyMat ι k = Matrix.of fun a (q : Fin k × ι) ↦ M a q.2 := by
  ext a ⟨i, b⟩; simp [Matrix.mul_apply, seqCopyMat]

private lemma seqMeanMap_mul_copyMat [Fintype ι] [DecidableEq ι] (k : ℕ) :
    seqMeanMap (ι := ι) k * (seqCopyMat ι k)ᵀ = (seqCopyMat ι k)ᵀ := by
  ext ⟨l, a⟩ b
  simp only [seqMeanMap_apply, seqCopyMat, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  have hsum : ∑ i : Fin k, ∑ c : ι, (if i.1 ≤ l.1 ∧ a = c then (l.1 + 1 : ℝ)⁻¹ else 0) *
      (if b = c then (1 : ℝ) else 0) =
      ∑ i : Fin k, if i.1 ≤ l.1 ∧ a = b then (l.1 + 1 : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [Ne.symm hc])
        (fun h ↦ absurd (Finset.mem_univ b) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        mul_one]
  rw [hsum]; by_cases hab : a = b
  · subst hab
    have hcard := card_fin_le_min k l l; simp only [min_self] at hcard
    simp only [and_true, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ l.1) =
        Finset.univ.filter fun i : Fin k ↦ i.1 ≤ l.1 ∧ i.1 ≤ l.1 :=
      Finset.filter_congr fun (i : Fin k) _ ↦ ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩
    rw [hfilt, hcard]; push_cast; field_simp [(by positivity : (l.1 : ℝ) + 1 ≠ 0)]
  · simp [hab, Ne.symm hab]

theorem seqMeanMap_mul_batchSampleCov_mul_transpose [Fintype ι] [DecidableEq ι]
    (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    seqMeanMap (ι := ι) k * gaussianBatchSampleCov covTheta covX k * (seqMeanMap (ι := ι) k)ᵀ =
      seqPrefixMeanCov covTheta covX k := by
  have hbatch : gaussianBatchSampleCov covTheta covX k =
      (seqCopyMat ι k)ᵀ * covTheta * seqCopyMat ι k +
        (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [gaussianBatchSampleCov_apply, Matrix.mul_assoc, Matrix.mul_apply, seqCopyMat,
      Matrix.one_apply]
  have hmc := seqMeanMap_mul_copyMat (ι := ι) k
  have h1 : seqMeanMap (ι := ι) k * ((seqCopyMat ι k)ᵀ * covTheta * seqCopyMat ι k) *
      (seqMeanMap (ι := ι) k)ᵀ = Matrix.of fun (_, a) (_, b) ↦ covTheta a b := by
    calc seqMeanMap (ι := ι) k * ((seqCopyMat ι k)ᵀ * covTheta * seqCopyMat ι k) *
          (seqMeanMap (ι := ι) k)ᵀ
        = (seqMeanMap (ι := ι) k * (seqCopyMat ι k)ᵀ) * covTheta *
            (seqMeanMap (ι := ι) k * (seqCopyMat ι k)ᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (seqCopyMat ι k)ᵀ * covTheta * seqCopyMat ι k := by rw [hmc, Matrix.transpose_transpose]
      _ = Matrix.of fun (_, a) (_, b) ↦ covTheta a b := by
          ext ⟨l, a⟩ ⟨j, b⟩; simp [Matrix.mul_apply, seqCopyMat]
  have hker : seqMeanMap (ι := ι) k = seqPrefixSampleKernel (id : Fin k → Fin k)
      (fun _ ↦ (1 : Matrix ι ι ℝ)) := by
    ext ⟨l, a⟩ ⟨j, b⟩
    simp only [seqMeanMap_apply, seqPrefixSampleKernel_apply, Matrix.one_apply, id]
    split_ifs with h1 h2 h3 <;> simp_all
  have h2 := seqPrefixSampleKernel_mul_kronecker_mul_transpose covX (id : Fin k → Fin k)
    (fun _ ↦ (1 : Matrix ι ι ℝ)) id (fun _ ↦ (1 : Matrix ι ι ℝ))
  rw [← hker, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h2
  rw [hbatch, Matrix.mul_add, Matrix.add_mul, h1, h2]
  ext ⟨l, a⟩ ⟨j, b⟩; simp [seqPrefixMeanCov_apply]

theorem seqMeanMap_det_ne_zero [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (seqMeanMap (ι := ι) k).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have hzero : ∀ u : Fin k × ι → ℝ, seqMeanMap (ι := ι) k *ᵥ u = 0 → u = 0 := fun u hu ↦ by
    have hrec : ∀ n : ℕ, ∀ (l : Fin k), l.1 ≤ n → ∀ a : ι, u (l, a) = 0 := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro l hln a
        have heq := congrFun hu (l, a)
        simp only [Matrix.mulVec, dotProduct, seqMeanMap_apply, Fintype.sum_prod_type,
          Pi.zero_apply] at heq
        have hs : ∀ x : Fin k, ∑ b : ι,
            (if x.1 ≤ l.1 ∧ a = b then (l.1 + 1 : ℝ)⁻¹ else 0) * u (x, b) =
            if x.1 ≤ l.1 then (l.1 + 1 : ℝ)⁻¹ * u (x, a) else 0 := fun x ↦ by
          by_cases hx : x.1 ≤ l.1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Finset.sum_eq_single a
              (fun b _ hb ↦ by simp [Ne.symm hb]) (fun h ↦ absurd (Finset.mem_univ a) h)]
            simp [hx]
          · simp [hx]
        simp_rw [hs, ← Finset.sum_filter, ← Finset.mul_sum] at heq
        have hpart : ∑ x ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ l.1), u (x, a) =
            u (l, a) :=
          Finset.sum_eq_single l (fun x hx hxl ↦ ih x.1 (lt_of_lt_of_le (Nat.lt_of_le_of_ne
            (Finset.mem_filter.mp hx).2 (fun h ↦ hxl (Fin.ext h))) hln) x le_rfl a)
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l, (le_rfl : l.1 ≤ l.1)⟩) h)
        rw [hpart, mul_eq_zero] at heq
        exact heq.resolve_left (inv_ne_zero (by positivity))
    ext ⟨l, a⟩; exact hrec l.1 l le_rfl a
  intro v w hvw; rw [← sub_eq_zero]
  exact hzero (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self])

theorem posDef_seqPrefixMeanCov [Finite ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (k : ℕ) :
    (seqPrefixMeanCov covTheta covX k).PosDef := by
  let _ := Fintype.ofFinite ι; classical
  rw [← seqMeanMap_mul_batchSampleCov_mul_transpose covTheta covX k]
  exact posDef_conj_of_det_ne_zero (seqMeanMap_det_ne_zero (ι := ι) k)
    (posDef_gaussianBatchSampleCov hθ hx k)

theorem isCausalLinearMap_seqMeanEncoder_mul_seqMeanMap [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Fin k → Matrix κ ι ℝ) :
    IsCausalLinearMap (seqMeanEncoder A * seqMeanMap (ι := ι) k) := by
  intro l j r c hlt
  simp only [Matrix.mul_apply, seqMeanEncoder_apply, seqMeanMap_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hlp : l = p
  · subst hlp; simp [not_le.mpr hlt]
  · simp [hlp]

theorem posDef_seqSufficiencyJointCov [Fintype ι] [Finite κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    (seqSufficiencyJointCov covTheta covX k B).PosDef := by
  classical
  let _ := Fintype.ofFinite κ
  have hkX : ((k : ℝ)⁻¹ • covX).PosDef := hx.smul (inv_pos.mpr (Nat.cast_pos.mpr hk))
  let Bbar : Matrix (Fin k × κ) ι ℝ := gaussianBatchBlockSum B
  have hBbar_eq : Bbar = B * (seqCopyMat ι k)ᵀ := by
    ext r c
    simp [Bbar, gaussianBatchBlockSum_apply, Matrix.mul_apply, seqCopyMat, Fintype.sum_prod_type]
  have hθsym := isHermitian_transpose_eq hθ.isHermitian
  have hxsym := isHermitian_transpose_eq hx.isHermitian
  have hbase := posDef_fromBlocks_lower hθ (posDef_fromBlocks_diag hx Matrix.PosDef.one)
    (Matrix.fromRows (1 : Matrix ι ι ℝ) Bbar)
  let L3 : Matrix (ι ⊕ (ι ⊕ (Fin k × κ))) ι ℝ :=
    Matrix.fromRows (1 : Matrix ι ι ℝ) (Matrix.fromRows 0 Bbar)
  let Lres : Matrix (ι ⊕ (ι ⊕ (Fin k × κ))) (Fin k × κ) ℝ :=
    Matrix.fromRows 0 (Matrix.fromRows 0 (1 : Matrix (Fin k × κ) (Fin k × κ) ℝ))
  have h3_psd : (L3 * ((k : ℝ)⁻¹ • covX) * L3ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hkX.posSemidef.mul_mul_conjTranspose_same L3
  have hres_psd : (Lres * gaussianBatchResidualCov B covX * Lresᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_gaussianBatchResidualCov B hx.posSemidef hk).mul_mul_conjTranspose_same Lres
  have hcovXB : Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ = covTheta * Bbarᵀ := by
    rw [← mul_seqCopyMat_eq, hBbar_eq, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hcovMeanB : Matrix.of (fun a (q : Fin k × ι) ↦
      gaussianSampleMeanCov covTheta covX k a q.2) * Bᵀ =
      gaussianSampleMeanCov covTheta covX k * Bbarᵀ := by
    rw [← mul_seqCopyMat_eq, hBbar_eq, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hbatch_B : B * gaussianBatchSampleCov covTheta covX k * Bᵀ =
      Bbar * covTheta * Bbarᵀ + Bbar * ((k : ℝ)⁻¹ • covX) * Bbarᵀ +
        gaussianBatchResidualCov B covX := by
    rw [gaussianBatchSampleCov_conj_eq covTheta covX B, gaussianSampleMeanCov_def]
    simp only [Bbar, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have heq : Matrix.fromBlocks covTheta (covTheta * (Matrix.fromRows 1 Bbar)ᵀ)
        (Matrix.fromRows 1 Bbar * covTheta)
        (Matrix.fromRows 1 Bbar * covTheta * (Matrix.fromRows 1 Bbar)ᵀ +
          Matrix.fromBlocks covX 0 0 1) +
        L3 * ((k : ℝ)⁻¹ • covX) * L3ᵀ +
        Lres * gaussianBatchResidualCov B covX * Lresᵀ =
      seqSufficiencyJointCov covTheta covX k B := by
    rw [seqSufficiencyJointCov_def, hcovXB, hcovMeanB]
    have hD : L3 * ((k : ℝ)⁻¹ • covX) * L3ᵀ = Matrix.fromBlocks ((k : ℝ)⁻¹ • covX)
        (Matrix.fromCols 0 (((k : ℝ)⁻¹ • covX) * Bbarᵀ))
        (Matrix.fromRows 0 (Bbar * ((k : ℝ)⁻¹ • covX)))
        (Matrix.fromBlocks 0 0 0 (Bbar * ((k : ℝ)⁻¹ • covX) * Bbarᵀ)) := by
      dsimp only [L3]
      rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.transpose_fromRows, Matrix.transpose_one,
        Matrix.fromRows_mul_fromCols, Matrix.mul_one, Matrix.transpose_fromRows,
        Matrix.transpose_zero, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.fromRows_mul,
        Matrix.zero_mul, Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_one]; simp
    have hR : Lres * gaussianBatchResidualCov B covX * Lresᵀ =
        Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 0 0 (gaussianBatchResidualCov B covX)) := by
      dsimp only [Lres]
      rw [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.transpose_fromRows, Matrix.transpose_zero,
        Matrix.fromRows_mul_fromCols, Matrix.mul_zero, Matrix.zero_mul, Matrix.fromRows_mul,
        Matrix.one_mul, Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.fromRows_mul_fromCols, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one]; simp
    have hB : Matrix.fromBlocks covTheta (covTheta * (Matrix.fromRows 1 Bbar)ᵀ)
        (Matrix.fromRows 1 Bbar * covTheta)
        (Matrix.fromRows 1 Bbar * covTheta * (Matrix.fromRows 1 Bbar)ᵀ +
          Matrix.fromBlocks covX 0 0 1) =
        Matrix.fromBlocks covTheta (Matrix.fromCols covTheta (covTheta * Bbarᵀ))
          (Matrix.fromRows covTheta (Bbar * covTheta))
          (Matrix.fromBlocks (covTheta + covX) (covTheta * Bbarᵀ) (Bbar * covTheta)
            (Bbar * covTheta * Bbarᵀ + 1)) := by
      rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.mul_fromCols, Matrix.mul_one,
        Matrix.fromRows_mul, Matrix.one_mul, Matrix.fromRows_mul_fromCols, Matrix.mul_one,
        Matrix.fromBlocks_add]
      simp [Matrix.mul_assoc, add_comm covTheta covX]
    rw [hB, hD, hR]
    ext (a | (a | p)) (b | (b | q)) <;>
      simp [gaussianSampleMeanCov_def, gaussianTestCov_def, hbatch_B, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, hθsym, hxsym,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]; ring
  rw [← heq]; exact (hbase.add_posSemidef h3_psd).add_posSemidef hres_psd

theorem seq_gaussian_markov_sufficiency [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    gaussianCondMutualInfo (seqSufficiencyJointCov covTheta covX k B) = 0 := by
  have hJ := posDef_seqSufficiencyJointCov hθ hx hk B
  rw [gaussianCondMutualInfo_eq_zero_iff_schur_offdiag_zero hJ]
  set M := gaussianSampleMeanCov covTheta covX k
  have huM := isUnit_iff_ne_zero.mpr (posDef_gaussianSampleMeanCov hθ hx hk).det_pos.ne'
  have hY : covBlockY (seqSufficiencyJointCov covTheta covX k B) = M := by ext a b; rfl
  have h12 : (seqSufficiencyJointCov covTheta covX k B).toBlocks₁₂ =
      Matrix.fromCols covTheta (M * seqCopyMat ι k * Bᵀ) := by
    rw [seqSufficiencyJointCov_def, ← mul_seqCopyMat_eq]; ext a (b | q) <;> rfl
  have h21 : (seqSufficiencyJointCov covTheta covX k B).toBlocks₂₁ =
      Matrix.fromRows covTheta (M * seqCopyMat ι k * Bᵀ)ᵀ := by
    rw [seqSufficiencyJointCov_def, ← mul_seqCopyMat_eq]; ext (a | p) b <;> rfl
  have h22_12 : (seqSufficiencyJointCov covTheta covX k B).toBlocks₂₂.toBlocks₁₂ =
      covTheta * seqCopyMat ι k * Bᵀ := by
    rw [seqSufficiencyJointCov_def, Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₁₂,
      ← mul_seqCopyMat_eq]
  rw [hY, Matrix.mul_assoc _ M⁻¹, h21, h12, Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols]
  ext a q
  change (seqSufficiencyJointCov covTheta covX k B).toBlocks₂₂.toBlocks₁₂ a q -
      (covTheta * (M⁻¹ * (M * seqCopyMat ι k * Bᵀ))) a q = 0
  rw [h22_12]
  have hcancel : covTheta * (M⁻¹ * (M * seqCopyMat ι k * Bᵀ)) = covTheta * seqCopyMat ι k * Bᵀ := by
    calc covTheta * (M⁻¹ * (M * seqCopyMat ι k * Bᵀ))
        = covTheta * ((M⁻¹ * M) * seqCopyMat ι k * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = covTheta * seqCopyMat ι k * Bᵀ := by
          rw [Matrix.nonsing_inv_mul _ huM, Matrix.one_mul, Matrix.mul_assoc]
  rw [hcancel, sub_self]

theorem posDef_seqTestCondOutputCov [Fintype ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    (seqTestCondOutputCov covTheta covX k B).PosDef := by
  classical
  have hJ := (posDef_seqSufficiencyJointCov hθ hx hk B).submatrix Sum.inr_injective
  have hsub22 : ((seqSufficiencyJointCov covTheta covX k B).submatrix Sum.inr Sum.inr |>.submatrix
      Sum.inr Sum.inr).PosDef := by
    have hB : ((seqSufficiencyJointCov covTheta covX k B).submatrix Sum.inr Sum.inr).submatrix
        Sum.inr Sum.inr = B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1 := by
      rw [seqSufficiencyJointCov_def]; ext p q; rfl
    rw [hB]
    exact posDef_mul_transpose_add_one (posDef_gaussianBatchSampleCov hθ hx k).posSemidef B
  have heq : ((seqSufficiencyJointCov covTheta covX k B).submatrix Sum.inr Sum.inr).gaussianCondCov
      = seqTestCondOutputCov covTheta covX k B := by
    rw [Matrix.gaussianCondCov_of_posDef hsub22, seqTestCondOutputCov_def,
      seqSufficiencyJointCov_def]; rfl
  rw [← heq]; exact hJ.gaussianCondCov

theorem seq_gaussian_data_processing_cov [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    covX ≤ gaussianTestCondSampleMeanCov covTheta covX k ∧
      gaussianTestCondSampleMeanCov covTheta covX k ≤ seqTestCondOutputCov covTheta covX k B ∧
      seqTestCondOutputCov covTheta covX k B ≤ gaussianTestCov covTheta covX := by
  set M := gaussianSampleMeanCov covTheta covX k
  have hM := posDef_gaussianSampleMeanCov hθ hx hk
  have huM := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hθsym := isHermitian_transpose_eq hθ.isHermitian
  have hMsym := isHermitian_transpose_eq hM.isHermitian
  have hMinvsym := isHermitian_transpose_eq hM.inv.isHermitian
  refine ⟨?_, ?_, ?_⟩
  · have hkX : ((k : ℝ)⁻¹ • covX).PosDef := hx.smul (inv_pos.mpr (Nat.cast_pos.mpr hk))
    let J0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks covTheta covTheta covTheta M
    have hJ0 : J0.PosDef := by
      simpa [J0, M, gaussianSampleMeanCov_def] using
        posDef_fromBlocks_lower hθ hkX (1 : Matrix ι ι ℝ)
    have hJ22 : (J0.submatrix Sum.inr Sum.inr).PosDef := by
      have : J0.submatrix Sum.inr Sum.inr = M := by ext a b; rfl
      rw [this]; exact hM
    have hdiff : gaussianTestCondSampleMeanCov covTheta covX k - covX = J0.gaussianCondCov := by
      rw [Matrix.gaussianCondCov_of_posDef hJ22, gaussianTestCondSampleMeanCov_def,
        gaussianTestCov_def]
      have ha : J0.submatrix Sum.inl Sum.inl = covTheta := by ext a b; rfl
      have hb : J0.submatrix Sum.inl Sum.inr = covTheta := by ext a b; rfl
      have hc : J0.submatrix Sum.inr Sum.inl = covTheta := by ext a b; rfl
      have hd : J0.submatrix Sum.inr Sum.inr = M := by ext a b; rfl
      rw [ha, hb, hc, hd]; abel
    rw [Matrix.le_iff, hdiff]; exact hJ0.gaussianCondCov.posSemidef
  · have hJ := posDef_seqSufficiencyJointCov hθ hx hk B
    have hYZ : (covBlockYZ (seqSufficiencyJointCov covTheta covX k B)).PosDef :=
      (posDef_covBlocks hJ).2.2
    have hS22 : ((covBlockYZ (seqSufficiencyJointCov covTheta covX k B)).submatrix
        Sum.inr Sum.inr).PosDef := by
      have hB : (covBlockYZ (seqSufficiencyJointCov covTheta covX k B)).submatrix Sum.inr Sum.inr =
          B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1 := by
        rw [seqSufficiencyJointCov_def]; ext p q; rfl
      rw [hB]
      exact posDef_mul_transpose_add_one (posDef_gaussianBatchSampleCov hθ hx k).posSemidef B
    have hcond := hYZ.gaussianCondCov
    rw [Matrix.gaussianCondCov_of_posDef hS22] at hcond
    have hdet : (covTheta * M⁻¹).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero hθ.det_pos.ne' (by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hM.det_pos.ne')
    have hconj := posDef_conj_of_det_ne_zero hdet hcond
    have h11 : (covBlockYZ (seqSufficiencyJointCov covTheta covX k B)).submatrix Sum.inl Sum.inl =
        M := by ext a b; rfl
    have h12 : (covBlockYZ (seqSufficiencyJointCov covTheta covX k B)).submatrix Sum.inl Sum.inr =
        M * seqCopyMat ι k * Bᵀ := by
      rw [seqSufficiencyJointCov_def, ← mul_seqCopyMat_eq]; ext a q; rfl
    have h21 : (covBlockYZ (seqSufficiencyJointCov covTheta covX k B)).submatrix Sum.inr Sum.inl =
        (M * seqCopyMat ι k * Bᵀ)ᵀ := by
      rw [seqSufficiencyJointCov_def, ← mul_seqCopyMat_eq]; ext p b; rfl
    have h22 : (covBlockYZ (seqSufficiencyJointCov covTheta covX k B)).submatrix Sum.inr Sum.inr =
        B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1 := by
      rw [seqSufficiencyJointCov_def]; ext p q; rfl
    have hCMt : (covTheta * M⁻¹)ᵀ = M⁻¹ * covTheta := by
      rw [Matrix.transpose_mul, hMinvsym, hθsym]
    have hR : (M * seqCopyMat ι k * Bᵀ)ᵀ * (M⁻¹ * covTheta) =
        (covTheta * seqCopyMat ι k * Bᵀ)ᵀ := by
      have hMt : Mᵀ = M := hMsym
      calc (M * seqCopyMat ι k * Bᵀ)ᵀ * (M⁻¹ * covTheta)
          = B * (seqCopyMat ι k)ᵀ * ((M * M⁻¹) * covTheta) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMt, Matrix.mul_assoc]
        _ = (covTheta * seqCopyMat ι k * Bᵀ)ᵀ := by
            rw [Matrix.mul_nonsing_inv _ huM, Matrix.one_mul]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hθsym, Matrix.mul_assoc]
    have heq : covTheta * M⁻¹ * (M - M * seqCopyMat ι k * Bᵀ *
          (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)⁻¹ *
          (M * seqCopyMat ι k * Bᵀ)ᵀ) * (covTheta * M⁻¹)ᵀ =
        seqTestCondOutputCov covTheta covX k B - gaussianTestCondSampleMeanCov covTheta covX k := by
      rw [seqTestCondOutputCov_def, gaussianTestCondSampleMeanCov_def, ← mul_seqCopyMat_eq, hCMt]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      have h1 : covTheta * M⁻¹ * M * (M⁻¹ * covTheta) = covTheta * M⁻¹ * covTheta := by
        rw [Matrix.mul_assoc covTheta M⁻¹ M, Matrix.nonsing_inv_mul _ huM, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      have hmid : covTheta * M⁻¹ * (M * seqCopyMat ι k * Bᵀ *
          (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)⁻¹ *
          (M * seqCopyMat ι k * Bᵀ)ᵀ) * (M⁻¹ * covTheta) =
          covTheta * seqCopyMat ι k * Bᵀ *
            (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)⁻¹ *
            (covTheta * seqCopyMat ι k * Bᵀ)ᵀ := by
        calc covTheta * M⁻¹ * (M * seqCopyMat ι k * Bᵀ *
              (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)⁻¹ *
              (M * seqCopyMat ι k * Bᵀ)ᵀ) * (M⁻¹ * covTheta)
            = covTheta * (M⁻¹ * M) * seqCopyMat ι k * Bᵀ *
                (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)⁻¹ *
                ((M * seqCopyMat ι k * Bᵀ)ᵀ * (M⁻¹ * covTheta)) := by
              simp only [Matrix.mul_assoc]
          _ = covTheta * seqCopyMat ι k * Bᵀ *
                (B * gaussianBatchSampleCov covTheta covX k * Bᵀ + 1)⁻¹ *
                (covTheta * seqCopyMat ι k * Bᵀ)ᵀ := by
              rw [Matrix.nonsing_inv_mul _ huM, Matrix.mul_one, hR]
      rw [h1, hmid]; abel
    rw [h11, h12, h21, h22, heq] at hconj; exact Matrix.le_iff.mpr hconj.posSemidef
  · rw [Matrix.le_iff, seqTestCondOutputCov_def, sub_sub_cancel]
    have hS := posDef_mul_transpose_add_one
      (posDef_gaussianBatchSampleCov hθ hx k).posSemidef B
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.inv.posSemidef.mul_mul_conjTranspose_same
        (Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) * Bᵀ)

theorem seq_gaussian_data_processing_entropy [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) (B : Matrix (Fin k × κ) (Fin k × ι) ℝ) :
    multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι) covX) ≤
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (gaussianTestCondSampleMeanCov covTheta covX k)) ∧
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (gaussianTestCondSampleMeanCov covTheta covX k)) ≤
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (seqTestCondOutputCov covTheta covX k B)) ∧
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (seqTestCondOutputCov covTheta covX k B)) ≤
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (gaussianTestCov covTheta covX)) := by
  obtain ⟨h1, h2, h3⟩ := seq_gaussian_data_processing_cov hθ hx hk B
  have hxBar := posDef_gaussianTestCondSampleMeanCov hθ hx hk
  have hT := posDef_seqTestCondOutputCov hθ hx hk B
  have hX := posDef_gaussianTestCov hθ hx
  have helper : ∀ {A B : Matrix ι ι ℝ}, A.PosDef → B.PosDef → A ≤ B →
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι) A) ≤
        multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι) B) := by
    intro A B hA hB hAB
    rw [multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hA,
      multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hB, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log
      (mul_pos (pow_pos (by positivity) _) hA.det_pos)
      (mul_le_mul_of_nonneg_left (hA.posSemidef.det_le_det hAB) (by positivity))) (by norm_num)
  exact ⟨helper hx hxBar h1, helper hxBar hT h2, helper hT hX h3⟩

end ModelTheorems

end SequentialModel

end Papers.arxiv_1810_11499
