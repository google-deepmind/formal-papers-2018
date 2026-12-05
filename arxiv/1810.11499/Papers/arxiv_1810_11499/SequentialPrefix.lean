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

public import Papers.arxiv_1810_11499.BatchGaussianTradeoff
public import Papers.arxiv_1810_11499.Sequential

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Gaussian Sequential Data: Prefix Conditioning, Test Entropies, and Chain Rules

Formalization of the sequential prefix conditional covariances, differential test entropies
`h(X | T^{≤ m})`, cumulative relevant information `I(X; T^{≤ m})`, round-rate identity
`I(X^{m+1}; T_m | T^{<m}) = I(X̄_{m+1}; T_m | T^{<m})`, and chain-rule telescoping
(`problem_setting.tex:62-85`, `results_sequantioal.tex:6-25`) of Farajiparvar, Beirami, and
Nokleby, *Information Bottleneck Methods for Distributed Learning* (`arXiv:1810.11499v1`), proved
under standard Lean axioms.

## Main declarations

- **Prefix selection & conditional test covariance**: `seqPrefixSel`, `seqStrictlyBeforeSel`,
  `seqSubTestCondCov`, `seqPrefixTestCondCov`, `seqSubTestCondCov_eq_gaussianCondCov`,
  `posDef_seqSubTestCondCov`, `seqSubTestCondCov_id_eq_seqTestCondOutputCov`,
  `seqPrefixTestCondCov_last_eq_seqTestCondOutputCov`.
- **Sequential entropies, round rates, and chain rules**: `seqSubTestEntropy`,
  `seqPrefixTestEntropy`, `seqPrefixTestRelInfo`, `seqRoundRate`, `seqRoundRelInfo`,
  `seqRoundSampleJointCov`, `seqRoundRate_eq_half_log_det_div`, `seqRoundRelInfo_eq_sub_entropy`,
  `seqPrefixTestEntropy_antitone`, `seqPrefixTestRelInfo_monotone`,
  `seqPrefixTestRelInfo_eq_sum_roundRelInfo`, `seqPrefixTestEntropy_ge_condSampleMeanEntropy`,
  `seqRoundSampleRate_eq_seqRoundRate`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped BigOperators Matrix MatrixOrder Kronecker

/-! ### Private Helpers -/

section PrivateHelpers

private lemma isHermitian_transpose_eq {m : Type*} {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq

private lemma submatrix_equiv_inv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) {M : Matrix n n ℝ} (hM : M.det ≠ 0) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  refine Matrix.inv_eq_right_inv ?_; ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [e.sum_comp (fun k ↦ M (e i) k * M⁻¹ k (e j))]
  have := congrFun (congrFun (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)) (e i)) (e j)
  simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using this

private lemma half_log_mul_sub_half_log_mul {c a b : ℝ} (hc : c ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    2⁻¹ * Real.log (c * a) - 2⁻¹ * Real.log (c * b) = 2⁻¹ * Real.log (a / b) := by
  rw [Real.log_mul hc ha.ne', Real.log_mul hc hb.ne', Real.log_div ha.ne' hb.ne']; ring

private lemma card_fin_le_const (k m : ℕ) (hm : m < k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ m).card = m + 1 := by
  have heq : (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ m) =
      (Finset.range (m + 1)).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp x.2)) hm⟩,
          fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach]
    exact ⟨fun hq ↦ ⟨⟨q.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hq)⟩, rfl⟩,
      by rintro ⟨x, rfl⟩; exact Nat.le_of_lt_succ (Finset.mem_range.mp x.2)⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

private def prefixSplitEquiv (m : ℕ) : Fin (m + 1) ≃ Fin m ⊕ Fin 1 where
  toFun j := if hj : j.1 < m then Sum.inl ⟨j.1, hj⟩ else Sum.inr 0
  invFun x := match x with
    | Sum.inl i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    | Sum.inr _ => ⟨m, Nat.lt_succ_self m⟩
  left_inv j := by
    by_cases hj : j.1 < m
    · simp [hj]
    · simp only [hj, ↓reduceDIte]; ext; dsimp only; have := j.2; omega
  right_inv x := by
    rcases x with i | z
    · simp [i.2]
    · have hz : z = 0 := Fin.ext (by omega); simp [hz]

private def prefixProdEquiv (m : ℕ) (κ : Type*) : Fin (m + 1) × κ ≃ (Fin m × κ) ⊕ κ where
  toFun p := if h : p.1.1 < m then Sum.inl (⟨p.1.1, h⟩, p.2) else Sum.inr p.2
  invFun x := match x with
    | Sum.inl (i, r) => (⟨i.1, Nat.lt_succ_of_lt i.2⟩, r)
    | Sum.inr r => (⟨m, Nat.lt_succ_self m⟩, r)
  left_inv p := by
    rcases p with ⟨j, r⟩; dsimp only
    split_ifs with h
    · rfl
    · ext
      · dsimp only; have := j.2; omega
      · rfl
  right_inv x := by
    rcases x with ⟨i, r⟩ | r <;> simp [Fin.is_lt]

private def relInfoFullEquiv (m : ℕ) (ι κ : Type*) :
    ι ⊕ (Fin (m + 1) × κ) ≃ (Fin m × κ) ⊕ (ι ⊕ κ) where
  toFun x := match x with
    | Sum.inl a => Sum.inr (Sum.inl a)
    | Sum.inr (j, r) =>
        match prefixSplitEquiv m j with
        | Sum.inl i => Sum.inl (i, r)
        | Sum.inr _ => Sum.inr (Sum.inr r)
  invFun y := match y with
    | Sum.inl (i, r) => Sum.inr ((prefixSplitEquiv m).symm (Sum.inl i), r)
    | Sum.inr (Sum.inl a) => Sum.inl a
    | Sum.inr (Sum.inr r) => Sum.inr ((prefixSplitEquiv m).symm (Sum.inr 0), r)
  left_inv x := by
    rcases x with a | ⟨j, r⟩
    · rfl
    · dsimp only
      cases h : prefixSplitEquiv m j with
      | inl i => simp [← h]
      | inr z =>
          have hz : z = 0 := Fin.ext (by omega)
          subst hz; simp [← h]
  right_inv y := by
    rcases y with ⟨i, r⟩ | (a | r)
    · simp
    · rfl
    · simp

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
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

private lemma posDef_fromBlocks_lower_aux {m n : Type*} [Fintype m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) (B : Matrix n m ℝ) :
    (Matrix.fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ + D)).PosDef := by
  let _ := Fintype.ofFinite n; classical
  let U : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 1 0 B 1
  have hUV : U * Matrix.fromBlocks 1 0 (-B) 1 = 1 := by
    rw [Matrix.fromBlocks_multiply]; ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  have hU : U.det ≠ 0 := fun h0 ↦ by
    have h := congrArg Matrix.det hUV
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h; exact zero_ne_one h
  have hu := isUnit_iff_ne_zero.mpr hU
  have hinj : Function.Injective (fun v : m ⊕ n → ℝ ↦ v ᵥ* U) := fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv U hu] using
      congrArg (fun w ↦ w ᵥ* U⁻¹) hxy
  have hU_eq : U * Matrix.fromBlocks A 0 0 D * Uᵀ =
      Matrix.fromBlocks A (A * Bᵀ) (B * A) (B * A * Bᵀ + D) := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  rw [← hU_eq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_fromBlocks_diag hA hD).mul_mul_conjTranspose_same hinj

private lemma posSemidef_fromBlocks_one_zero {m n : Type*} [Finite m] [DecidableEq m]
    [Finite n] :
    (Matrix.fromBlocks (1 : Matrix m m ℝ) 0 0 (0 : Matrix n n ℝ)).PosSemidef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
  let E : Matrix (m ⊕ n) m ℝ := Matrix.fromRows 1 0
  have hE : E * (1 : Matrix m m ℝ) * Eᵀ =
      Matrix.fromBlocks (1 : Matrix m m ℝ) 0 0 (0 : Matrix n n ℝ) := by
    dsimp only [E]
    rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.mul_one, Matrix.fromRows_mul_fromCols]
    simp
  rw [← hE]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.one (R := ℝ) (n := m)).mul_mul_conjTranspose_same E

end PrivateHelpers

/-! ### 1. Prefix Conditioning, Test Entropies, and Chain Rules -/

section SequentialPrefixTheory

section PrefixDefs

variable {ι κ S : Type*}

/-- Prefix selection embedding `Fin (m.1 + 1) → Fin K` covering rounds `0, ..., m`. -/
def seqPrefixSel {K : ℕ} (m : Fin K) : Fin (m.1 + 1) → Fin K :=
  fun j ↦ ⟨j.1, by have := j.2; have := m.2; omega⟩

theorem seqPrefixSel_def {K : ℕ} (m : Fin K) :
    seqPrefixSel m = fun j ↦ ⟨j.1, by have := j.2; have := m.2; omega⟩ := by
  rfl

@[simp, grind =] theorem seqPrefixSel_apply {K : ℕ} (m : Fin K) (j : Fin (m.1 + 1)) :
    (seqPrefixSel m j).1 = j.1 := by dsimp [seqPrefixSel]

/-- Strictly-before selection embedding `Fin m.1 → Fin K` covering rounds `0, ..., m - 1`. -/
def seqStrictlyBeforeSel {K : ℕ} (m : Fin K) : Fin m.1 → Fin K :=
  fun j ↦ ⟨j.1, lt_trans j.2 m.2⟩

theorem seqStrictlyBeforeSel_def {K : ℕ} (m : Fin K) :
    seqStrictlyBeforeSel m = fun j ↦ ⟨j.1, lt_trans j.2 m.2⟩ := by
  rfl

@[simp, grind =] theorem seqStrictlyBeforeSel_apply {K : ℕ} (m : Fin K) (j : Fin m.1) :
    (seqStrictlyBeforeSel m j).1 = j.1 := by dsimp [seqStrictlyBeforeSel]

/-- Conditional test covariance `Σ_{X | T_S}` given selected representations `T_S`. -/
def seqSubTestCondCov [Fintype ι] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    Matrix ι ι ℝ :=
  gaussianTestCov covTheta covX -
    seqCrossTestSubCov covTheta A sel * (seqSubCov covTheta covX A sel)⁻¹ *
      (seqCrossTestSubCov covTheta A sel)ᵀ

theorem seqSubTestCondCov_def [Fintype ι] [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    seqSubTestCondCov covTheta covX A sel =
      gaussianTestCov covTheta covX -
        seqCrossTestSubCov covTheta A sel * (seqSubCov covTheta covX A sel)⁻¹ *
          (seqCrossTestSubCov covTheta A sel)ᵀ := by dsimp [seqSubTestCondCov]

/-- Conditional test covariance `Σ_{X | T^{≤ m}}` given rounds `0, ..., m`. -/
def seqPrefixTestCondCov [Fintype ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    Matrix ι ι ℝ :=
  seqSubTestCondCov covTheta covX A (seqPrefixSel m)

theorem seqPrefixTestCondCov_def [Fintype ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqPrefixTestCondCov covTheta covX A m =
      seqSubTestCondCov covTheta covX A (seqPrefixSel m) := by dsimp [seqPrefixTestCondCov]

/-- Conditional differential entropy `h(X | T_S)` for any conditioned subset `T_S`. -/
def seqSubTestEntropy [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
    [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) : ℝ :=
  2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι *
    (seqSubTestCondCov covTheta covX A sel).det)

theorem seqSubTestEntropy_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype κ]
    [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) :
    seqSubTestEntropy covTheta covX A sel = 2⁻¹ * Real.log
      ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι *
        (seqSubTestCondCov covTheta covX A sel).det) := by dsimp [seqSubTestEntropy]

/-- Conditional differential entropy `h(X | T^{≤ m})` after round `m`. -/
def seqPrefixTestEntropy [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) : ℝ :=
  seqSubTestEntropy covTheta covX A (seqPrefixSel m)

theorem seqPrefixTestEntropy_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqPrefixTestEntropy covTheta covX A m =
      seqSubTestEntropy covTheta covX A (seqPrefixSel m) := by dsimp [seqPrefixTestEntropy]

/-- Prefix test relevant mutual information `I(X; T^{≤ m}) = h(X) - h(X | T^{≤ m})`. -/
def seqPrefixTestRelInfo [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) : ℝ :=
  gaussianBatchTestEntropy covTheta covX - seqPrefixTestEntropy covTheta covX A m

theorem seqPrefixTestRelInfo_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqPrefixTestRelInfo covTheta covX A m =
      gaussianBatchTestEntropy covTheta covX - seqPrefixTestEntropy covTheta covX A m := by
  dsimp [seqPrefixTestRelInfo]

/-- Round-`m` causal compression rate `I(X̄_{m+1}; T_m | T^{<m})`. -/
def seqRoundRate [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) : ℝ :=
  seqCondRate covTheta covX m A (seqStrictlyBeforeSel m) (A m)

theorem seqRoundRate_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqRoundRate covTheta covX A m =
      seqCondRate covTheta covX m A (seqStrictlyBeforeSel m) (A m) := by dsimp [seqRoundRate]

/-- Round-`m` causal relevant information `I(X; T_m | T^{<m})`. -/
def seqRoundRelInfo [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) : ℝ :=
  seqCondRelInfo covTheta covX m A (seqStrictlyBeforeSel m) (A m)

theorem seqRoundRelInfo_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqRoundRelInfo covTheta covX A m =
      seqCondRelInfo covTheta covX m A (seqStrictlyBeforeSel m) (A m) := by dsimp [seqRoundRelInfo]

/-- Joint covariance of `(T^{<m}, (X^{m+1}, T_m))` for the raw-sample causal rate
`I(X^{m+1}; T_m | T^{<m})`. -/
def seqRoundSampleJointCov [Fintype ι] [DecidableEq S] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (m : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) :
    Matrix ((S × κ) ⊕ ((Fin (m.1 + 1) × ι) ⊕ κ)) ((S × κ) ⊕ ((Fin (m.1 + 1) × ι) ⊕ κ)) ℝ :=
  let B_m : Matrix κ (Fin (m.1 + 1) × ι) ℝ := gaussianBatchLiftProj (m.1 + 1) (A m)
  let covX_m : Matrix (Fin (m.1 + 1) × ι) (Fin (m.1 + 1) × ι) ℝ :=
    gaussianBatchSampleCov covTheta covX (m.1 + 1)
  let C_XT : Matrix (Fin (m.1 + 1) × ι) (S × κ) ℝ :=
    Matrix.of fun (i, a) (s, r) ↦
      ((covTheta + (if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) • covX) *
        (A (sel s))ᵀ) a r
  let C_TS : Matrix (S × κ) κ ℝ := (seqCrossMeanSubCov covTheta covX m A sel)ᵀ * (A m)ᵀ
  let C_Xm : Matrix (Fin (m.1 + 1) × ι) κ ℝ := covX_m * B_mᵀ
  let covT_m : Matrix κ κ ℝ := B_m * covX_m * B_mᵀ + 1
  Matrix.fromBlocks (seqSubCov covTheta covX A sel) (Matrix.fromCols C_XTᵀ C_TS)
    (Matrix.fromRows C_XT C_TSᵀ) (Matrix.fromBlocks covX_m C_Xm C_Xmᵀ covT_m)

theorem seqRoundSampleJointCov_def [Fintype ι] [DecidableEq S] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (m : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) :
    seqRoundSampleJointCov covTheta covX m A sel =
      Matrix.fromBlocks (seqSubCov covTheta covX A sel)
        (Matrix.fromCols
          (Matrix.of fun (i, a) (s, r) ↦
            ((covTheta + (if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) • covX) *
              (A (sel s))ᵀ) a r)ᵀ
          ((seqCrossMeanSubCov covTheta covX m A sel)ᵀ * (A m)ᵀ))
        (Matrix.fromRows
          (Matrix.of fun (i, a) (s, r) ↦
            ((covTheta + (if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) • covX) *
              (A (sel s))ᵀ) a r)
          ((seqCrossMeanSubCov covTheta covX m A sel)ᵀ * (A m)ᵀ)ᵀ)
        (Matrix.fromBlocks (gaussianBatchSampleCov covTheta covX (m.1 + 1))
          (gaussianBatchSampleCov covTheta covX (m.1 + 1) *
            (gaussianBatchLiftProj (m.1 + 1) (A m))ᵀ)
          ((gaussianBatchSampleCov covTheta covX (m.1 + 1) *
            (gaussianBatchLiftProj (m.1 + 1) (A m))ᵀ)ᵀ)
          (gaussianBatchLiftProj (m.1 + 1) (A m) *
            gaussianBatchSampleCov covTheta covX (m.1 + 1) *
            (gaussianBatchLiftProj (m.1 + 1) (A m))ᵀ + 1)) := by
  dsimp [seqRoundSampleJointCov]

end PrefixDefs

section PrefixTheorems

variable {ι κ S : Type*}

private lemma gaussianBatchLiftProj_mul_crossXT [Fintype ι] [Finite S] [Finite κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (m : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) :
    gaussianBatchLiftProj (m.1 + 1) (A m) *
        Matrix.of (fun (q : Fin (m.1 + 1) × ι) (p : S × κ) ↦
          ((covTheta + (if q.1.1 ≤ (sel p.1).1 then ((sel p.1).1 + 1 : ℝ)⁻¹ else 0) • covX) *
            (A (sel p.1))ᵀ) q.2 p.2) =
      A m * seqCrossMeanSubCov covTheta covX m A sel := by
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite κ
  ext r ⟨s, r'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [gaussianBatchLiftProj_apply, Matrix.of_apply, seqCrossMeanSubCov_apply]
  have hm1 : ((m.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum_θ : ∀ a : ι, (∑ _i : Fin (m.1 + 1), ((m.1 + 1 : ℕ) : ℝ)⁻¹ * A m r a *
      (covTheta * (A (sel s))ᵀ) a r') =
      A m r a * (covTheta * (A (sel s))ᵀ) a r' := fun a ↦ by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      show ((m.1 + 1 : ℕ) : ℝ) * (((m.1 + 1 : ℕ) : ℝ)⁻¹ * A m r a *
        (covTheta * (A (sel s))ᵀ) a r') = A m r a * (covTheta * (A (sel s))ᵀ) a r' by
        field_simp [hm1]]
  have hsum_X : ∀ a : ι, (∑ i : Fin (m.1 + 1), ((m.1 + 1 : ℕ) : ℝ)⁻¹ * A m r a *
      (((if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) • covX) *
        (A (sel s))ᵀ) a r') =
      A m r a * ((((max m.1 (sel s).1 + 1 : ℕ) : ℝ)⁻¹ • covX) * (A (sel s))ᵀ) a r' := fun a ↦ by
    have hif : ∑ i : Fin (m.1 + 1),
        (if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) =
        ((m.1 + 1 : ℕ) : ℝ) * ((max m.1 (sel s).1 + 1 : ℕ) : ℝ)⁻¹ := by
      by_cases hms : (sel s).1 ≤ m.1
      · have hmax : max m.1 (sel s).1 = m.1 := max_eq_left hms
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_fin_le_const (m.1 + 1) (sel s).1 (Nat.lt_succ_of_le hms), hmax]
        push_cast; field_simp [hm1, (by positivity : ((sel s).1 : ℝ) + 1 ≠ 0)]
      · have hsm : m.1 ≤ (sel s).1 := le_of_not_ge hms
        have hmax : max m.1 (sel s).1 = (sel s).1 := max_eq_right hsm
        have hconst : ∀ i : Fin (m.1 + 1),
            (if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) =
              ((sel s).1 + 1 : ℝ)⁻¹ := fun i ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (le_trans (Nat.le_of_lt_succ i.2) hsm) h
        rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, nsmul_eq_mul,
          Finset.card_fin, hmax]
        push_cast; rfl
    have hfactor : ∀ (i : Fin (m.1 + 1)), ((m.1 + 1 : ℕ) : ℝ)⁻¹ * A m r a *
        (((if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) • covX) *
          (A (sel s))ᵀ) a r' =
        (((m.1 + 1 : ℕ) : ℝ)⁻¹ * A m r a * (covX * (A (sel s))ᵀ) a r') *
          (if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) := fun i ↦ by
      split_ifs
      · simp [Matrix.smul_mul]; ring
      · simp
    simp_rw [hfactor, ← Finset.mul_sum, hif]
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    field_simp [hm1]
  simp_rw [Matrix.add_mul, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ hsum_θ a
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ hsum_X a

theorem seqSubTestCondCov_eq_gaussianCondCov [Fintype ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} [Nonempty (Fin K)]
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    seqSubTestCondCov covTheta covX A sel =
      (seqTestSubJointCov covTheta covX A sel).gaussianCondCov := by
  classical
  have hS22 : ((seqTestSubJointCov covTheta covX A sel).submatrix Sum.inr Sum.inr).PosDef := by
    have h : (seqTestSubJointCov covTheta covX A sel).submatrix Sum.inr Sum.inr =
        seqSubCov covTheta covX A sel := by
      rw [seqTestSubJointCov_def]; ext p q; rfl
    rw [h]; exact posDef_seqSubCov hθ hx A sel
  rw [Matrix.gaussianCondCov_of_posDef hS22, seqSubTestCondCov_def, seqTestSubJointCov_def]
  rfl

theorem posDef_seqSubTestCondCov [Fintype ι] [Fintype S] [DecidableEq S] [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {K : ℕ} [Nonempty (Fin K)] (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    (seqSubTestCondCov covTheta covX A sel).PosDef := by
  classical
  rw [seqSubTestCondCov_eq_gaussianCondCov hθ hx]
  exact (posDef_seqTestSubJointCov hθ hx A sel).gaussianCondCov

theorem posDef_seqPrefixTestCondCov [Fintype ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (m : Fin K)
    (A : Fin K → Matrix κ ι ℝ) : (seqPrefixTestCondCov covTheta covX A m).PosDef := by
  let _ : Nonempty (Fin K) := ⟨m⟩
  rw [seqPrefixTestCondCov_def]; exact posDef_seqSubTestCondCov hθ hx A (seqPrefixSel m)

theorem seqSubTestCondCov_reindex {S₁ S₂ : Type*} [Fintype ι] [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    [Nonempty (Fin K)] (A : Fin K → Matrix κ ι ℝ) (sel : S₂ → Fin K) (e : S₁ ≃ S₂) :
    seqSubTestCondCov covTheta covX A (sel ∘ e) = seqSubTestCondCov covTheta covX A sel := by
  let E : S₁ × κ ≃ S₂ × κ := Equiv.prodCongr e (Equiv.refl κ)
  have hS : seqSubCov covTheta covX A (sel ∘ e) =
      (seqSubCov covTheta covX A sel).submatrix E E := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    simp [seqSubCov_apply, E, Matrix.one_apply, e.injective.eq_iff]
  have hSinv : (seqSubCov covTheta covX A (sel ∘ e))⁻¹ =
      (seqSubCov covTheta covX A sel)⁻¹.submatrix E E := by
    rw [hS]; exact submatrix_equiv_inv E (posDef_seqSubCov hθ hx A sel).det_pos.ne'
  rw [seqSubTestCondCov_def, seqSubTestCondCov_def, hSinv]; congr 1; ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [← E.sum_comp (fun p ↦ (∑ j : S₂ × κ,
    seqCrossTestSubCov covTheta A sel a j * (seqSubCov covTheta covX A sel)⁻¹ j p) *
    seqCrossTestSubCov covTheta A sel b p)]
  refine Finset.sum_congr rfl fun p _ ↦
    congrArg₂ (· * ·) ?_ (by rw [seqCrossTestSubCov_apply, seqCrossTestSubCov_apply]; rfl)
  rw [← E.sum_comp (fun j ↦ seqCrossTestSubCov covTheta A sel a j *
    (seqSubCov covTheta covX A sel)⁻¹ j (E p))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seqCrossTestSubCov_apply, seqCrossTestSubCov_apply]; rfl

theorem seqSubTestCondCov_congr_sel [Fintype ι] [Fintype S] [DecidableEq S] [Fintype κ]
    [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K₁ K₂ : ℕ} (A₁ : Fin K₁ → Matrix κ ι ℝ)
    (A₂ : Fin K₂ → Matrix κ ι ℝ) (sel₁ : S → Fin K₁) (sel₂ : S → Fin K₂)
    (hsel : ∀ s, (sel₁ s).1 = (sel₂ s).1) (hA : ∀ s, A₁ (sel₁ s) = A₂ (sel₂ s)) :
    seqSubTestCondCov covTheta covX A₁ sel₁ = seqSubTestCondCov covTheta covX A₂ sel₂ := by
  have hS : seqSubCov covTheta covX A₁ sel₁ = seqSubCov covTheta covX A₂ sel₂ := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩; simp [seqSubCov_apply, hsel, hA]
  have hC : seqCrossTestSubCov covTheta A₁ sel₁ = seqCrossTestSubCov covTheta A₂ sel₂ := by
    ext a ⟨s, r⟩; simp [seqCrossTestSubCov_apply, hA]
  rw [seqSubTestCondCov_def, seqSubTestCondCov_def, hS, hC]

theorem seqSubTestCondCov_finZero [Fintype ι] [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : Fin 0 → Fin K) :
    seqSubTestCondCov covTheta covX A sel = gaussianTestCov covTheta covX := by
  rw [seqSubTestCondCov_def]
  have hz : seqCrossTestSubCov covTheta A sel * (seqSubCov covTheta covX A sel)⁻¹ *
      (seqCrossTestSubCov covTheta A sel)ᵀ = 0 := by
    ext a b; simp [Matrix.mul_apply]
  rw [hz, sub_zero]

private lemma seqSubCov_id_eq_seqMeanEncoder [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) (K : ℕ) (A : Fin K → Matrix κ ι ℝ) :
    (seqMeanEncoder A * seqMeanMap (ι := ι) K) * gaussianBatchSampleCov covTheta covX K *
        (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ + 1 = seqSubCov covTheta covX A id := by
  let _ := Fintype.ofFinite κ
  have h1 : (seqMeanEncoder A * seqMeanMap (ι := ι) K) * gaussianBatchSampleCov covTheta covX K *
      (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ =
      seqMeanEncoder A * seqPrefixMeanCov covTheta covX K * (seqMeanEncoder A)ᵀ := by
    calc (seqMeanEncoder A * seqMeanMap (ι := ι) K) * gaussianBatchSampleCov covTheta covX K *
          (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ
        = seqMeanEncoder A * (seqMeanMap (ι := ι) K * gaussianBatchSampleCov covTheta covX K *
            (seqMeanMap (ι := ι) K)ᵀ) * (seqMeanEncoder A)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = seqMeanEncoder A * seqPrefixMeanCov covTheta covX K * (seqMeanEncoder A)ᵀ := by
          rw [seqMeanMap_mul_batchSampleCov_mul_transpose]
  rw [h1]
  ext ⟨l, r₁⟩ ⟨j, r₂⟩
  rw [Matrix.add_apply, seqSubCov_apply]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hL : ∀ (x : Fin K) (b : ι),
      (seqMeanEncoder A * seqPrefixMeanCov covTheta covX K) (l, r₁) (x, b) =
        ∑ a : ι, A l r₁ a * (covTheta a b + ((max l.1 x.1 + 1 : ℕ) : ℝ)⁻¹ * covX a b) :=
    fun x b ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [seqMeanEncoder_apply, seqPrefixMeanCov_apply]
      rw [Finset.sum_eq_single l (fun y _ hy ↦ Finset.sum_eq_zero fun a _ ↦ by
          simp [Ne.symm hy]) (fun h ↦ absurd (Finset.mem_univ l) h)]
      simp
  have hL' : ∑ x : Fin K, ∑ b : ι,
      (seqMeanEncoder A * seqPrefixMeanCov covTheta covX K) (l, r₁) (x, b) *
        (seqMeanEncoder A)ᵀ (x, b) (j, r₂) =
      ∑ x : Fin K, ∑ b : ι,
        (∑ a : ι, A l r₁ a * (covTheta a b + ((max l.1 x.1 + 1 : ℕ) : ℝ)⁻¹ * covX a b)) *
          (if j = x then A j r₂ b else 0) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hL x b]; simp [Matrix.transpose_apply, seqMeanEncoder_apply]
  rw [hL', Finset.sum_eq_single j (fun x _ hx ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [Ne.symm hx]) (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [Matrix.mul_apply, Matrix.transpose_apply]

private lemma seqCrossTestSubCov_id_eq_seqMeanEncoder [Fintype ι] [DecidableEq ι]
    (covTheta : Matrix ι ι ℝ) (K : ℕ) (A : Fin K → Matrix κ ι ℝ) :
    Matrix.of (fun a (q : Fin K × ι) ↦ covTheta a q.2) *
        (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ =
      seqCrossTestSubCov covTheta A id := by
  ext a ⟨j, r⟩
  have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hM : ∀ l : Fin K, ∀ b : ι,
      (seqMeanEncoder A * seqMeanMap (ι := ι) K) (j, r) (l, b) =
        if l.1 ≤ j.1 then A j r b * ((j.1 + 1 : ℕ) : ℝ)⁻¹ else 0 := fun l b ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [seqMeanEncoder_apply, seqMeanMap_apply]
    rw [Finset.sum_eq_single j (fun x _ hx ↦ Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hx])
      (fun h ↦ absurd (Finset.mem_univ j) h),
      Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp only [↓reduceIte, and_true, Nat.cast_add, Nat.cast_one]
    split_ifs <;> ring
  rw [Matrix.mul_apply, Fintype.sum_prod_type, seqCrossTestSubCov_apply]
  have hrew : ∑ l : Fin K, ∑ b : ι,
      Matrix.of (fun a (q : Fin K × ι) ↦ covTheta a q.2) a (l, b) *
        (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ (l, b) (j, r) =
      ∑ l : Fin K, if l.1 ≤ j.1 then
        ((j.1 + 1 : ℕ) : ℝ)⁻¹ * ∑ b : ι, covTheta a b * A j r b else 0 :=
    Finset.sum_congr rfl fun l _ ↦ by
      have hterm : ∑ b : ι, Matrix.of (fun a (q : Fin K × ι) ↦ covTheta a q.2) a (l, b) *
          (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ (l, b) (j, r) =
          ∑ b : ι, covTheta a b * (if l.1 ≤ j.1 then A j r b * ((j.1 + 1 : ℕ) : ℝ)⁻¹ else 0) :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [Matrix.of_apply, Matrix.transpose_apply, hM l b]
      rw [hterm]
      split_ifs with hl
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      · simp
  rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_le_const K j.1 j.2,
    ← mul_assoc, mul_inv_cancel₀ hj1, one_mul]
  simp [Matrix.mul_apply, Matrix.transpose_apply]

theorem seqSubTestCondCov_id_eq_seqTestCondOutputCov [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) (K : ℕ) (A : Fin K → Matrix κ ι ℝ) :
    seqSubTestCondCov covTheta covX A id =
      seqTestCondOutputCov covTheta covX K (seqMeanEncoder A * seqMeanMap (ι := ι) K) := by
  rw [seqSubTestCondCov_def, seqTestCondOutputCov_def, seqSubCov_id_eq_seqMeanEncoder,
    seqCrossTestSubCov_id_eq_seqMeanEncoder]

theorem seqPrefixTestCondCov_last_eq_seqTestCondOutputCov [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) (k : ℕ) (A : Fin (k + 1) → Matrix κ ι ℝ) :
    seqPrefixTestCondCov covTheta covX A (Fin.last k) = seqTestCondOutputCov covTheta covX (k + 1)
      (seqMeanEncoder A * seqMeanMap (ι := ι) (k + 1)) := by
  rw [seqPrefixTestCondCov_def, ← seqSubTestCondCov_id_eq_seqTestCondOutputCov]
  exact seqSubTestCondCov_congr_sel covTheta covX A A (seqPrefixSel (Fin.last k)) id
    (fun j ↦ rfl) (fun j ↦ congrArg A (Fin.ext rfl))

theorem seqSubTestEntropy_eq_multivariateDiffEntropy [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} [Nonempty (Fin K)]
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (t : EuclideanSpace ℝ (S × κ)) :
    ((seqSubTestEntropy covTheta covX A sel : ℝ) : EReal) =
      multivariateDiffEntropy (EuclideanSpace.gaussianCondKernel
        (0 : EuclideanSpace ℝ (ι ⊕ (S × κ))) (seqTestSubJointCov covTheta covX A sel) t) := by
  rw [EuclideanSpace.gaussianCondKernel_apply, ← seqSubTestCondCov_eq_gaussianCondCov hθ hx,
    multivariateDiffEntropy_multivariateGaussian_eq_half_log _
      (posDef_seqSubTestCondCov hθ hx A sel), seqSubTestEntropy_def]

theorem seqPrefixTestRelInfo_eq_half_log_det_div [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqPrefixTestRelInfo covTheta covX A m =
      2⁻¹ * Real.log ((gaussianTestCov covTheta covX).det /
        (seqPrefixTestCondCov covTheta covX A m).det) := by
  rw [seqPrefixTestRelInfo_def, gaussianBatchTestEntropy_def, seqPrefixTestEntropy_def,
    seqSubTestEntropy_def]
  exact half_log_mul_sub_half_log_mul (pow_ne_zero _ (by positivity))
    (posDef_gaussianTestCov hθ hx).det_pos (posDef_seqPrefixTestCondCov hθ hx m A).det_pos

private lemma seqSubCov_prefix_submatrix [Fintype ι] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    (seqSubCov covTheta covX A (seqPrefixSel m)).submatrix
        (prefixProdEquiv m.1 κ).symm (prefixProdEquiv m.1 κ).symm =
      Matrix.fromBlocks (seqSubCov covTheta covX A (seqStrictlyBeforeSel m))
        ((seqCrossMeanSubCov covTheta covX m A (seqStrictlyBeforeSel m))ᵀ * (A m)ᵀ)
        (A m * seqCrossMeanSubCov covTheta covX m A (seqStrictlyBeforeSel m))
        (A m * gaussianSampleMeanCov covTheta covX (m.1 + 1) * (A m)ᵀ + 1) := by
  classical
  let selB := seqStrictlyBeforeSel m
  let selP := seqPrefixSel m
  set C := seqCrossMeanSubCov covTheta covX m A selB
  set A_m := A m
  set M_m := gaussianSampleMeanCov covTheta covX (m.1 + 1)
  have hMm : M_mᵀ = M_m :=
    isHermitian_transpose_eq (posDef_gaussianSampleMeanCov hθ hx (Nat.succ_pos m.1)).isHermitian
  have hMm_eq : covTheta + ((m.1 + 1 : ℕ) : ℝ)⁻¹ • covX = M_m :=
    (gaussianSampleMeanCov_def covTheta covX (m.1 + 1)).symm
  ext (⟨i, r₁⟩ | r₁) (⟨j, r₂⟩ | r₂)
  · simp only [Matrix.submatrix_apply, prefixProdEquiv, Equiv.coe_fn_symm_mk,
      Matrix.fromBlocks_apply₁₁, seqSubCov_apply]
    have hi : seqPrefixSel m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = seqStrictlyBeforeSel m i := Fin.ext rfl
    have hj : seqPrefixSel m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = seqStrictlyBeforeSel m j := Fin.ext rfl
    have h1 : (1 : Matrix (Fin (m.1 + 1) × κ) (Fin (m.1 + 1) × κ) ℝ)
        (⟨i.1, Nat.lt_succ_of_lt i.2⟩, r₁) (⟨j.1, Nat.lt_succ_of_lt j.2⟩, r₂) =
        (1 : Matrix (Fin m.1 × κ) (Fin m.1 × κ) ℝ) (i, r₁) (j, r₂) := by
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hi, hj, h1]
  · have hm1 : (seqStrictlyBeforeSel m i).1 < m.1 := i.2
    have hi : seqPrefixSel m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = seqStrictlyBeforeSel m i := Fin.ext rfl
    have hm : seqPrefixSel m ⟨m.1, Nat.lt_succ_self m.1⟩ = m := Fin.ext rfl
    simp only [Matrix.submatrix_apply, prefixProdEquiv, Equiv.coe_fn_symm_mk,
      Matrix.fromBlocks_apply₁₂, seqSubCov_apply]
    have h1 : (1 : Matrix (Fin (m.1 + 1) × κ) (Fin (m.1 + 1) × κ) ℝ)
        (⟨i.1, Nat.lt_succ_of_lt i.2⟩, r₁) (⟨m.1, Nat.lt_succ_self m.1⟩, r₂) = 0 := by
      simp [show i.1 ≠ m.1 from hm1.ne]
    rw [hi, hm, h1, add_zero, max_eq_right hm1.le, hMm_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, C, seqCrossMeanSubCov_apply, selB]
    refine Finset.sum_congr rfl fun c _ ↦ congrArg (· * A_m r₂ c) ?_
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hMcd : M_m d c = M_m c d := congrFun (congrFun hMm c) d
    rw [hMcd, mul_comm, max_eq_left hm1.le, ← hMm_eq]
  · have hm2 : (seqStrictlyBeforeSel m j).1 < m.1 := j.2
    have hm : seqPrefixSel m ⟨m.1, Nat.lt_succ_self m.1⟩ = m := Fin.ext rfl
    have hj : seqPrefixSel m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = seqStrictlyBeforeSel m j := Fin.ext rfl
    simp only [Matrix.submatrix_apply, prefixProdEquiv, Equiv.coe_fn_symm_mk,
      Matrix.fromBlocks_apply₂₁, seqSubCov_apply]
    have h1 : (1 : Matrix (Fin (m.1 + 1) × κ) (Fin (m.1 + 1) × κ) ℝ)
        (⟨m.1, Nat.lt_succ_self m.1⟩, r₁) (⟨j.1, Nat.lt_succ_of_lt j.2⟩, r₂) = 0 := by
      simp [show m.1 ≠ j.1 from hm2.ne']
    rw [hm, hj, h1, add_zero, max_eq_left hm2.le, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, C, seqCrossMeanSubCov_apply, selB, A_m, max_eq_left hm2.le]
  · have hm : seqPrefixSel m ⟨m.1, Nat.lt_succ_self m.1⟩ = m := Fin.ext rfl
    simp only [Matrix.submatrix_apply, prefixProdEquiv, Equiv.coe_fn_symm_mk,
      Matrix.fromBlocks_apply₂₂, seqSubCov_apply]
    have h1 : (1 : Matrix (Fin (m.1 + 1) × κ) (Fin (m.1 + 1) × κ) ℝ)
        (⟨m.1, Nat.lt_succ_self m.1⟩, r₁) (⟨m.1, Nat.lt_succ_self m.1⟩, r₂) =
        (1 : Matrix κ κ ℝ) r₁ r₂ := by
      simp [Matrix.one_apply]
    rw [hm, h1, max_self, hMm_eq]
    simp [Matrix.add_apply, A_m]

theorem seqRoundRate_eq_half_log_det_div [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqRoundRate covTheta covX A m =
      2⁻¹ * Real.log ((seqSubCov covTheta covX A (seqPrefixSel m)).det /
        (seqSubCov covTheta covX A (seqStrictlyBeforeSel m)).det) := by
  let _ : Nonempty (Fin K) := ⟨m⟩
  let selB := seqStrictlyBeforeSel m
  let selP := seqPrefixSel m
  have hSB := posDef_seqSubCov hθ hx A selB
  let _ := hSB.isUnit.invertible
  set U := seqCondMeanCov covTheta covX m A selB
  have hdet : (seqSubCov covTheta covX A selP).det =
      (seqSubCov covTheta covX A selB).det * (A m * U * (A m)ᵀ + 1).det := by
    rw [← Matrix.det_submatrix_equiv_self (prefixProdEquiv m.1 κ).symm,
      seqSubCov_prefix_submatrix hθ hx A m, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    congr 2; rw [show U = seqCondMeanCov covTheta covX m A selB from rfl, seqCondMeanCov_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hdet, mul_div_cancel_left₀ _ hSB.det_pos.ne', seqRoundRate_def,
    seqCondRate_eq_gaussianLinearRate hθ hx m A selB (A m), gaussianLinearRate_def]

theorem det_seqTestSubJointCov [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} [Nonempty (Fin K)] (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    (seqTestSubJointCov covTheta covX A sel).det =
      (seqSubCov covTheta covX A sel).det * (seqSubTestCondCov covTheta covX A sel).det := by
  let _ := (posDef_seqSubCov hθ hx A sel).isUnit.invertible
  rw [seqTestSubJointCov_def, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv,
    seqSubTestCondCov_def]

theorem seqRoundRelInfo_eq_sub_entropy [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqRoundRelInfo covTheta covX A m =
      seqSubTestEntropy covTheta covX A (seqStrictlyBeforeSel m) -
        seqPrefixTestEntropy covTheta covX A m := by
  let _ : Nonempty (Fin K) := ⟨m⟩
  let selB := seqStrictlyBeforeSel m
  let selP := seqPrefixSel m
  set R := seqCondRelInfoCov covTheta covX m A selB (A m)
  have hSB := posDef_seqSubCov hθ hx A selB
  have hSP := posDef_seqSubCov hθ hx A selP
  have hTB := posDef_seqSubTestCondCov hθ hx A selB
  have hTP := posDef_seqSubTestCondCov hθ hx A selP
  have hY : covBlockY R = seqSubCov covTheta covX A selB := by
    rw [covBlockY_def]; dsimp only [R]; rw [seqCondRelInfoCov_def]; ext p q; rfl
  have hYX : covBlockYX R =
      (seqTestSubJointCov covTheta covX A selB).submatrix
        (Equiv.sumComm (Fin m.1 × κ) ι) (Equiv.sumComm (Fin m.1 × κ) ι) := by
    rw [covBlockYX_def, seqTestSubJointCov_def]; dsimp only [R]; rw [seqCondRelInfoCov_def]
    ext (p | a) (q | b) <;> rfl
  have hYZ : covBlockYZ R =
      (seqSubCov covTheta covX A selP).submatrix
        (prefixProdEquiv m.1 κ).symm (prefixProdEquiv m.1 κ).symm := by
    rw [covBlockYZ_def, seqSubCov_prefix_submatrix hθ hx A m]; dsimp only [R]
    rw [seqCondRelInfoCov_def]; ext (p | r₁) (q | r₂) <;> rfl
  have hFull : seqTestSubJointCov covTheta covX A selP =
      R.submatrix (relInfoFullEquiv m.1 ι κ) (relInfoFullEquiv m.1 ι κ) := by
    rw [seqTestSubJointCov_def]; dsimp only [R]; rw [seqCondRelInfoCov_def]
    ext (a | ⟨i, r₁⟩) (b | ⟨j, r₂⟩)
    · rfl
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply]
      dsimp only [relInfoFullEquiv, Equiv.coe_fn_mk]
      cases hpi : prefixSplitEquiv m.1 j with
      | inl s =>
          have hs : (selB s).1 = j.1 := by
            have := congrArg (prefixSplitEquiv m.1).symm hpi
            rw [Equiv.symm_apply_apply] at this
            simp only [prefixSplitEquiv, Equiv.coe_fn_symm_mk] at this
            rw [this]; rfl
          have hsel : selP j = selB s := Fin.ext hs.symm
          simp [seqCrossTestSubCov_apply, hsel]
      | inr z =>
          have hz : j.1 = m.1 := by
            have := congrArg (prefixSplitEquiv m.1).symm hpi
            rw [Equiv.symm_apply_apply] at this
            simp only [prefixSplitEquiv, Equiv.coe_fn_symm_mk] at this
            rw [this]
          have hsel : selP j = m := Fin.ext hz
          simp [Matrix.fromBlocks_apply₁₂, seqCrossTestSubCov_apply, hsel]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.submatrix_apply]
      dsimp only [relInfoFullEquiv, Equiv.coe_fn_mk]
      cases hpi : prefixSplitEquiv m.1 i with
      | inl s =>
          have hs : (selB s).1 = i.1 := by
            have := congrArg (prefixSplitEquiv m.1).symm hpi
            rw [Equiv.symm_apply_apply] at this
            simp only [prefixSplitEquiv, Equiv.coe_fn_symm_mk] at this
            rw [this]; rfl
          have hsel : selP i = selB s := Fin.ext hs.symm
          simp [seqCrossTestSubCov_apply, hsel]
      | inr z =>
          have hz : i.1 = m.1 := by
            have := congrArg (prefixSplitEquiv m.1).symm hpi
            rw [Equiv.symm_apply_apply] at this
            simp only [prefixSplitEquiv, Equiv.coe_fn_symm_mk] at this
            rw [this]
          have hsel : selP i = m := Fin.ext hz
          have hθsym := isHermitian_transpose_eq hθ.isHermitian
          simp only [Matrix.transpose_apply, seqCrossTestSubCov_apply, hsel]
          have ht : (covTheta * (A m)ᵀ)ᵀ = A m * covTheta := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, hθsym]
          exact congrFun (congrFun ht r₁) b
    · have hmap : ∀ (p : Fin (m.1 + 1) × κ),
          relInfoFullEquiv m.1 ι κ (Sum.inr p) =
            Sum.map id Sum.inr (prefixProdEquiv m.1 κ p) := fun ⟨k, r⟩ ↦ by
        dsimp only [relInfoFullEquiv, prefixSplitEquiv, prefixProdEquiv, Equiv.coe_fn_mk,
          Sum.map, id_eq]
        split_ifs with hk <;> simp [hk]
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, hmap]
      have hsub := congrFun (congrFun hYZ (prefixProdEquiv m.1 κ (i, r₁)))
        (prefixProdEquiv m.1 κ (j, r₂))
      rw [covBlockYZ_def, Matrix.submatrix_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hsub
      simpa [R, seqCondRelInfoCov_def] using hsub.symm
  have hdY : (covBlockY R).det = (seqSubCov covTheta covX A selB).det := by rw [hY]
  have hdYX : (covBlockYX R).det =
      (seqSubCov covTheta covX A selB).det * (seqSubTestCondCov covTheta covX A selB).det := by
    rw [hYX, Matrix.det_submatrix_equiv_self, det_seqTestSubJointCov hθ hx A selB]
  have hdYZ : (covBlockYZ R).det = (seqSubCov covTheta covX A selP).det := by
    rw [hYZ, Matrix.det_submatrix_equiv_self]
  have hdR : R.det =
      (seqSubCov covTheta covX A selP).det * (seqSubTestCondCov covTheta covX A selP).det := by
    have h := congrArg Matrix.det hFull
    rw [Matrix.det_submatrix_equiv_self] at h
    rw [← h, det_seqTestSubJointCov hθ hx A selP]
  rw [seqRoundRelInfo_def, seqCondRelInfo_def, gaussianCondMutualInfo_def, hdY, hdYX, hdYZ, hdR,
    Real.log_mul hSB.det_pos.ne' hTB.det_pos.ne',
    Real.log_mul hSP.det_pos.ne' hTP.det_pos.ne', seqSubTestEntropy_def, seqPrefixTestEntropy_def,
    seqSubTestEntropy_def,
    half_log_mul_sub_half_log_mul (pow_ne_zero _ (by positivity)) hTB.det_pos hTP.det_pos,
    Real.log_div hTB.det_pos.ne' hTP.det_pos.ne']
  ring

theorem seqRoundRate_nonneg [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    0 ≤ seqRoundRate covTheta covX A m := by
  rw [seqRoundRate_def, seqCondRate_eq_gaussianLinearRate hθ hx m A (seqStrictlyBeforeSel m) (A m)]
  exact gaussianLinearRate_nonneg
    (posDef_seqCondMeanCov hθ hx m A (seqStrictlyBeforeSel m)).posSemidef (A m)

theorem seqRoundRelInfo_nonneg [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    0 ≤ seqRoundRelInfo covTheta covX A m := by
  rw [seqRoundRelInfo_def,
    seqCondRelInfo_eq_gaussianLinearRelInfo hθ hx m A (seqStrictlyBeforeSel m) (A m)]
  exact gaussianLinearRelInfo_nonneg
    (posDef_seqCondMeanGivenTestSubCov hθ hx m A (seqStrictlyBeforeSel m)).posSemidef
    (posSemidef_seqCondMeanCov_sub_condTestCov hθ hx m A (seqStrictlyBeforeSel m)) (A m)

theorem seqSubTestEntropy_strictlyBefore_zero [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ)
    {m : Fin K} (hm : m.1 = 0) :
    seqSubTestEntropy covTheta covX A (seqStrictlyBeforeSel m) =
      gaussianBatchTestEntropy covTheta covX := by
  have : IsEmpty (Fin m.1) := ⟨fun i ↦ by have := i.2; omega⟩
  rw [seqSubTestEntropy_def, seqSubTestCondCov_def]
  have hz : seqCrossTestSubCov covTheta A (seqStrictlyBeforeSel m) *
      (seqSubCov covTheta covX A (seqStrictlyBeforeSel m))⁻¹ *
      (seqCrossTestSubCov covTheta A (seqStrictlyBeforeSel m))ᵀ = 0 := by
    ext a b; simp [Matrix.mul_apply]
  rw [hz, sub_zero, gaussianBatchTestEntropy_def]

theorem seqSubTestEntropy_strictlyBefore_succ [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) {j : ℕ}
    (hj : j + 1 < K) :
    seqSubTestEntropy covTheta covX A (seqStrictlyBeforeSel ⟨j + 1, hj⟩) =
      seqPrefixTestEntropy covTheta covX A ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  have hcov : seqSubTestCondCov covTheta covX A (seqStrictlyBeforeSel ⟨j + 1, hj⟩) =
      seqSubTestCondCov covTheta covX A (seqPrefixSel ⟨j, Nat.lt_of_succ_lt hj⟩) :=
    seqSubTestCondCov_congr_sel covTheta covX A A _ _ (fun _ ↦ rfl)
      (fun s ↦ congrArg A (Fin.ext rfl))
  rw [seqSubTestEntropy_def, seqPrefixTestEntropy_def, seqSubTestEntropy_def, hcov]

theorem seqPrefixTestEntropy_step_le [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) {j : ℕ} (hj : j + 1 < K) :
    seqPrefixTestEntropy covTheta covX A ⟨j + 1, hj⟩ ≤
      seqPrefixTestEntropy covTheta covX A ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  have h := seqRoundRelInfo_eq_sub_entropy hθ hx A ⟨j + 1, hj⟩
  rw [seqSubTestEntropy_strictlyBefore_succ covTheta covX A hj] at h
  linarith [seqRoundRelInfo_nonneg hθ hx A ⟨j + 1, hj⟩]

theorem seqPrefixTestEntropy_zero_le_testEntropy [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {K : ℕ} (hK : 0 < K) (A : Fin K → Matrix κ ι ℝ) :
    seqPrefixTestEntropy covTheta covX A ⟨0, hK⟩ ≤ gaussianBatchTestEntropy covTheta covX := by
  have h := seqRoundRelInfo_eq_sub_entropy hθ hx A ⟨0, hK⟩
  rw [seqSubTestEntropy_strictlyBefore_zero covTheta covX A rfl] at h
  linarith [seqRoundRelInfo_nonneg hθ hx A ⟨0, hK⟩]

theorem seqPrefixTestEntropy_antitone [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) :
    Antitone (seqPrefixTestEntropy covTheta covX A) := by
  intro a b hab
  have hrec : ∀ d : ℕ, ∀ (a b : Fin K), b.1 = a.1 + d →
      seqPrefixTestEntropy covTheta covX A b ≤ seqPrefixTestEntropy covTheta covX A a := by
    intro d; induction d with
    | zero =>
        intro a b hba; have : a = b := Fin.ext (by omega)
        subst this; exact le_rfl
    | succ d ih =>
        intro a b hba
        have hj : a.1 + d + 1 < K := by omega
        exact (seqPrefixTestEntropy_step_le hθ hx A hj).trans_eq'
          (congrArg (seqPrefixTestEntropy covTheta covX A) (Fin.ext (by dsimp; omega))) |>.trans
          (ih a ⟨a.1 + d, Nat.lt_of_succ_lt hj⟩ rfl)
  exact hrec (b.1 - a.1) a b (Nat.add_sub_of_le hab).symm

theorem seqPrefixTestRelInfo_monotone [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) :
    Monotone (seqPrefixTestRelInfo covTheta covX A) := fun a b hab ↦ by
  rw [seqPrefixTestRelInfo_def, seqPrefixTestRelInfo_def]
  exact sub_le_sub_left (seqPrefixTestEntropy_antitone hθ hx A hab) _

theorem seqPrefixTestRelInfo_nonneg [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    0 ≤ seqPrefixTestRelInfo covTheta covX A m := by
  rw [seqPrefixTestRelInfo_def, sub_nonneg]
  exact (seqPrefixTestEntropy_antitone hθ hx A (show (⟨0, Nat.zero_lt_of_lt m.2⟩ : Fin K) ≤ m from
    Nat.zero_le m.1)).trans
    (seqPrefixTestEntropy_zero_le_testEntropy hθ hx (Nat.zero_lt_of_lt m.2) A)

theorem seqPrefixTestRelInfo_eq_sum_roundRelInfo [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    seqPrefixTestRelInfo covTheta covX A m =
      ∑ j : Fin (m.1 + 1), seqRoundRelInfo covTheta covX A (seqPrefixSel m j) := by
  have hrec : ∀ n : ℕ, ∀ (hn : n < K),
      seqPrefixTestRelInfo covTheta covX A ⟨n, hn⟩ =
        ∑ j : Fin (n + 1), seqRoundRelInfo covTheta covX A ⟨j.1, by omega⟩ := by
    intro n; induction n with
    | zero =>
        intro hn
        rw [Fin.sum_univ_one, seqPrefixTestRelInfo_def, seqRoundRelInfo_eq_sub_entropy hθ hx A,
          seqSubTestEntropy_strictlyBefore_zero covTheta covX A rfl]
        rfl
    | succ n ih =>
        intro hn
        have hn' : n < K := Nat.lt_of_succ_lt hn
        have hstep := seqRoundRelInfo_eq_sub_entropy hθ hx A ⟨n + 1, hn⟩
        have hsb : seqSubTestEntropy covTheta covX A (seqStrictlyBeforeSel ⟨n + 1, hn⟩) =
            seqPrefixTestEntropy covTheta covX A ⟨n, hn'⟩ :=
          seqSubTestEntropy_strictlyBefore_succ covTheta covX A hn
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih hn', seqPrefixTestRelInfo_def, seqPrefixTestRelInfo_def, hstep, hsb]
        ring
  rw [show m = ⟨m.1, m.2⟩ from rfl, hrec m.1 m.2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show seqPrefixSel m j = ⟨j.1, by omega⟩ from Fin.ext rfl]

theorem seqPrefixTestEntropy_ge_condSampleMeanEntropy [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (m : Fin K) :
    gaussianTestCondSampleMeanEntropy covTheta covX (m.1 + 1) ≤
      seqPrefixTestEntropy covTheta covX A m := by
  let A' : Fin (m.1 + 1) → Matrix κ ι ℝ := fun j ↦ A (seqPrefixSel m j)
  have hcov : seqPrefixTestCondCov covTheta covX A m =
      seqTestCondOutputCov covTheta covX (m.1 + 1) (seqMeanEncoder A' * seqMeanMap (m.1 + 1)) := by
    rw [seqPrefixTestCondCov_def, ← seqSubTestCondCov_id_eq_seqTestCondOutputCov]
    exact seqSubTestCondCov_congr_sel covTheta covX A A' (seqPrefixSel m) id
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hdp := (seq_gaussian_data_processing_entropy hθ hx (Nat.succ_pos m.1)
    (seqMeanEncoder A' * seqMeanMap (m.1 + 1))).2.1
  rw [multivariateDiffEntropy_multivariateGaussian_eq_half_log _
      (posDef_gaussianTestCondSampleMeanCov hθ hx (Nat.succ_pos m.1)),
    multivariateDiffEntropy_multivariateGaussian_eq_half_log _
      (posDef_seqTestCondOutputCov hθ hx (Nat.succ_pos m.1) _),
    EReal.coe_le_coe_iff, ← gaussianTestCondSampleMeanEntropy_def, ← hcov] at hdp
  rwa [seqPrefixTestEntropy_def, seqSubTestEntropy_def, ← seqPrefixTestCondCov_def]

theorem posDef_seqRoundSampleJointCov [Fintype ι] [Finite S] [DecidableEq S]
    [Finite κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (m : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    (seqRoundSampleJointCov covTheta covX m A sel).PosDef := by
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite κ; classical
  let B_m : Matrix κ (Fin (m.1 + 1) × ι) ℝ := gaussianBatchLiftProj (m.1 + 1) (A m)
  let covX_m : Matrix (Fin (m.1 + 1) × ι) (Fin (m.1 + 1) × ι) ℝ :=
    gaussianBatchSampleCov covTheta covX (m.1 + 1)
  let C_XT : Matrix (Fin (m.1 + 1) × ι) (S × κ) ℝ :=
    Matrix.of fun (i, a) (s, r) ↦
      ((covTheta + (if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) • covX) *
        (A (sel s))ᵀ) a r
  let J0 : Matrix ((S × κ) ⊕ (Fin (m.1 + 1) × ι)) ((S × κ) ⊕ (Fin (m.1 + 1) × ι)) ℝ :=
    Matrix.fromBlocks (seqSubCov covTheta covX A sel) C_XTᵀ C_XT covX_m
  let C1 : Matrix (S × κ) ι ℝ := Matrix.of fun (s, r) c ↦ A (sel s) r c
  let C2 : Matrix (Fin (m.1 + 1) × ι) ι ℝ := Matrix.of fun (_, a) c ↦ if a = c then 1 else 0
  let Lθ : Matrix ((S × κ) ⊕ (Fin (m.1 + 1) × ι)) ι ℝ := Matrix.fromRows C1 C2
  let C3 : Matrix (S × κ) (Fin K × ι) ℝ := seqPrefixSampleKernel sel (fun s ↦ A (sel s))
  let EX : Matrix (Fin (m.1 + 1) × ι) (Fin K × ι) ℝ :=
    Matrix.of fun (i, a) (j, b) ↦ if i.1 = j.1 ∧ a = b then 1 else 0
  let LX : Matrix ((S × κ) ⊕ (Fin (m.1 + 1) × ι)) (Fin K × ι) ℝ := Matrix.fromRows C3 EX
  let DX : Matrix (Fin K × ι) (Fin K × ι) ℝ := (1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ covX
  have hDX : DX.PosDef := Matrix.PosDef.one.kronecker hx
  have hθsym := isHermitian_transpose_eq hθ.isHermitian
  have hxsym := isHermitian_transpose_eq hx.isHermitian
  have hDXsym := isHermitian_transpose_eq hDX.isHermitian
  have hDX_EX : ∀ (j : Fin K) (b : ι) (i : Fin (m.1 + 1)) (a : ι),
      (DX * EXᵀ) (j, b) (i, a) = if j.1 = i.1 then covX b a else 0 := fun j b i a ↦ by
    simp only [DX, EX, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
    let iK : Fin K := ⟨i.1, lt_of_le_of_lt (Nat.le_of_lt_succ i.2) m.2⟩
    rw [Finset.sum_eq_single iK
      (fun j' _ hj' ↦ Finset.sum_eq_zero fun b' _ ↦ by
        have hne : i.1 ≠ j'.1 := fun h ↦ hj' (Fin.ext h.symm)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ iK) h)]
    rw [Finset.sum_eq_single a (fun b' _ hb' ↦ by simp [Ne.symm hb'])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp [iK, Fin.ext_iff]
  have h3X : C3 * DX * EXᵀ = Matrix.of fun (s, r) (i, a) ↦
      if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ * (A (sel s) * covX) r a else 0 := by
    ext ⟨s, r⟩ ⟨i, a⟩
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum : ∑ x : Fin K, ∑ x_1 : ι, C3 (s, r) (x, x_1) * (DX * EXᵀ) (x, x_1) (i, a) =
        ∑ x : Fin K, ∑ x_1 : ι,
          C3 (s, r) (x, x_1) * (if x.1 = i.1 then covX x_1 a else 0) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ by
        rw [hDX_EX x x_1 i a]
    rw [hsum]
    let iK : Fin K := ⟨i.1, lt_of_le_of_lt (Nat.le_of_lt_succ i.2) m.2⟩
    rw [Finset.sum_eq_single iK
      (fun x _ hxK ↦ Finset.sum_eq_zero fun x_1 _ ↦ by
        have hne : x.1 ≠ i.1 := fun h ↦ hxK (Fin.ext h)
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ iK) h)]
    simp only [C3, seqPrefixSampleKernel_apply, iK, ↓reduceIte, Matrix.of_apply]
    split_ifs with hi
    · simp only [Matrix.mul_apply, mul_assoc, ← Finset.mul_sum]
    · simp
  have hJ0_eq : J0 = Lθ * covTheta * Lθᵀ + LX * DX * LXᵀ +
      Matrix.fromBlocks (1 : Matrix (S × κ) (S × κ) ℝ) 0 0 0 := by
    have h11_X := seqPrefixSampleKernel_mul_kronecker_mul_transpose covX sel (fun s ↦ A (sel s))
      sel (fun s ↦ A (sel s))
    have hX3 : EX * DX * C3ᵀ = (C3 * DX * EXᵀ)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDXsym, Matrix.mul_assoc]
    rw [show Lθ * covTheta * Lθᵀ = Matrix.fromBlocks (C1 * covTheta * C1ᵀ) (C1 * covTheta * C2ᵀ)
        (C2 * covTheta * C1ᵀ) (C2 * covTheta * C2ᵀ) by
      dsimp only [Lθ]; rw [Matrix.fromRows_mul, Matrix.transpose_fromRows,
        Matrix.fromRows_mul_fromCols]]
    rw [show LX * DX * LXᵀ = Matrix.fromBlocks (C3 * DX * C3ᵀ) (C3 * DX * EXᵀ)
        (EX * DX * C3ᵀ) (EX * DX * EXᵀ) by
      dsimp only [LX]; rw [Matrix.fromRows_mul, Matrix.transpose_fromRows,
        Matrix.fromRows_mul_fromCols]]
    rw [Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    ext (⟨s₁, r₁⟩ | ⟨i₁, a₁⟩) (⟨s₂, r₂⟩ | ⟨i₂, a₂⟩)
    · have hX := congrFun (congrFun h11_X (s₁, r₁)) (s₂, r₂)
      simp only [J0, Matrix.fromBlocks_apply₁₁, seqSubCov_apply, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hX]; simp only [C1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    · simp only [J0, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Matrix.add_apply, add_zero]
      rw [h3X]
      have hθ_12 : (C1 * covTheta * C2ᵀ) (s₁, r₁) (i₂, a₂) = (covTheta * (A (sel s₁))ᵀ) a₂ r₁ := by
        simp only [C1, C2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single a₂ (fun c _ hc ↦ by simp [Ne.symm hc])
          (fun h ↦ absurd (Finset.mem_univ a₂) h)]
        simp only [↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hba : covTheta b a₂ = covTheta a₂ b := congrFun (congrFun hθsym a₂) b
        rw [hba, mul_comm]
      have hx_12 : (Matrix.of fun (s, r) (i, a) ↦
          if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ * (A (sel s) * covX) r a else 0)
          (s₁, r₁) (i₂, a₂) =
          (((if i₂.1 ≤ (sel s₁).1 then ((sel s₁).1 + 1 : ℝ)⁻¹ else 0) • covX) *
            (A (sel s₁))ᵀ) a₂ r₁ := by
        simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul]
        split_ifs with hi
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hba : covX b a₂ = covX a₂ b := congrFun (congrFun hxsym a₂) b
          rw [hba]; ring
        · simp
      rw [hθ_12, hx_12]; simp only [C_XT, Matrix.of_apply, Matrix.add_mul, Matrix.add_apply]
    · simp only [J0, Matrix.fromBlocks_apply₂₁, Matrix.add_apply, add_zero]
      rw [hX3, h3X]
      have hθ_21 : (C2 * covTheta * C1ᵀ) (i₁, a₁) (s₂, r₂) = (covTheta * (A (sel s₂))ᵀ) a₁ r₂ := by
        simp only [C1, C2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul,
          one_mul, zero_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single a₁ (fun c _ hc ↦ by simp [Ne.symm hc])
          (fun h ↦ absurd (Finset.mem_univ a₁) h)]
        simp
      have hx_21 : (Matrix.of fun (s, r) (i, a) ↦
          if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ * (A (sel s) * covX) r a else 0)ᵀ
          (i₁, a₁) (s₂, r₂) =
          (((if i₁.1 ≤ (sel s₂).1 then ((sel s₂).1 + 1 : ℝ)⁻¹ else 0) • covX) *
            (A (sel s₂))ᵀ) a₁ r₂ := by
        simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply,
          smul_eq_mul]
        split_ifs with hi
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hba : covX b a₁ = covX a₁ b := congrFun (congrFun hxsym a₁) b
          rw [hba]; ring
        · simp
      rw [hθ_21, hx_21]; simp only [C_XT, Matrix.of_apply, Matrix.add_mul, Matrix.add_apply]
    · simp only [J0, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, add_zero]
      have hθ_22 : (C2 * covTheta * C2ᵀ) (i₁, a₁) (i₂, a₂) = covTheta a₁ a₂ := by
        simp only [C2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
          zero_mul]
        rw [Finset.sum_eq_single a₂ (fun c _ hc ↦ by simp [Ne.symm hc])
          (fun h ↦ absurd (Finset.mem_univ a₂) h),
          Finset.sum_eq_single a₁ (fun c _ hc ↦ by simp [Ne.symm hc])
            (fun h ↦ absurd (Finset.mem_univ a₁) h)]
        simp
      have hx_22 : (EX * DX * EXᵀ) (i₁, a₁) (i₂, a₂) =
          if i₁ = i₂ then covX a₁ a₂ else 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
        have hsum : ∑ x : Fin K, ∑ x_1 : ι, EX (i₁, a₁) (x, x_1) *
            (DX * EXᵀ) (x, x_1) (i₂, a₂) =
            ∑ x : Fin K, ∑ x_1 : ι, EX (i₁, a₁) (x, x_1) *
              (if x.1 = i₂.1 then covX x_1 a₂ else 0) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ by
            rw [hDX_EX x x_1 i₂ a₂]
        rw [hsum]
        let iK : Fin K := ⟨i₁.1, lt_of_le_of_lt (Nat.le_of_lt_succ i₁.2) m.2⟩
        rw [Finset.sum_eq_single iK
          (fun x _ hxK ↦ Finset.sum_eq_zero fun x_1 _ ↦ by
            have hne : i₁.1 ≠ x.1 := fun h ↦ hxK (Fin.ext h.symm)
            simp [EX, hne])
          (fun h ↦ absurd (Finset.mem_univ iK) h),
          Finset.sum_eq_single a₁ (fun b' _ hb' ↦ by simp [EX, Ne.symm hb'])
            (fun h ↦ absurd (Finset.mem_univ a₁) h)]
        simp [EX, iK, Fin.ext_iff]
      rw [hθ_22, hx_22]; simp [covX_m, gaussianBatchSampleCov_apply]
  have hJ0_pd : J0.PosDef := by
    have hθp : (Lθ * covTheta * Lθᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hθ.posSemidef.mul_mul_conjTranspose_same Lθ
    have hXp : (LX * DX * LXᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hDX.posSemidef.mul_mul_conjTranspose_same LX
    have hnoise : (Matrix.fromBlocks (1 : Matrix (S × κ) (S × κ) ℝ) 0 0
        (0 : Matrix (Fin (m.1 + 1) × ι) (Fin (m.1 + 1) × ι) ℝ)).PosSemidef :=
      posSemidef_fromBlocks_one_zero
    have hJ0_herm : J0.IsHermitian := by
      rw [hJ0_eq]; exact (hθp.isHermitian.add hXp.isHermitian).add hnoise.isHermitian
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hJ0_herm fun v hv ↦ ?_
    rw [hJ0_eq]
    simp only [Matrix.add_mulVec, dotProduct_add]
    have ht1 : 0 ≤ star v ⬝ᵥ ((Lθ * covTheta * Lθᵀ) *ᵥ v) := hθp.dotProduct_mulVec_nonneg v
    have ht2 : 0 ≤ star v ⬝ᵥ ((LX * DX * LXᵀ) *ᵥ v) := hXp.dotProduct_mulVec_nonneg v
    have ht3 : 0 ≤ star v ⬝ᵥ
        (Matrix.fromBlocks (1 : Matrix (S × κ) (S × κ) ℝ) 0 0 0 *ᵥ v) :=
      hnoise.dotProduct_mulVec_nonneg v
    let vS : S × κ → ℝ := fun p ↦ v (Sum.inl p)
    let vX : Fin (m.1 + 1) × ι → ℝ := fun q ↦ v (Sum.inr q)
    by_cases hvS : vS = 0
    · have hvX : vX ≠ 0 := fun h ↦ hv (funext fun x ↦ by
        cases x with | inl p => exact congrFun hvS p | inr q => exact congrFun h q)
      have hLXt : LXᵀ *ᵥ v = EXᵀ *ᵥ vX := by
        ext ⟨j, b⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          LX, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
        have hz : ∑ p : S × κ, C3 p (j, b) * v (Sum.inl p) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            have := congrFun hvS p; change v (Sum.inl p) = 0 at this; rw [this, mul_zero]
        rw [hz, zero_add]
      have hEXt_nz : EXᵀ *ᵥ vX ≠ 0 := fun h0 ↦ hvX (funext fun ⟨i, a⟩ ↦ by
        let iK : Fin K := ⟨i.1, lt_of_le_of_lt (Nat.le_of_lt_succ i.2) m.2⟩
        have hval := congrFun h0 (iK, a)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, EX, Matrix.of_apply,
          Fintype.sum_prod_type, Pi.zero_apply] at hval
        rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun a' _ ↦ by
            have hne : i'.1 ≠ iK.1 := fun h ↦ hi' (Fin.ext h)
            simp [hne]) (fun h ↦ absurd (Finset.mem_univ i) h),
          Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
            (fun h ↦ absurd (Finset.mem_univ a) h)] at hval
        simpa [iK] using hval)
      have hqt : star v ⬝ᵥ ((LX * DX * LXᵀ) *ᵥ v) =
          star (LXᵀ *ᵥ v) ⬝ᵥ (DX *ᵥ (LXᵀ *ᵥ v)) := by
        simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.mulVec_transpose]
      have hpos : 0 < star v ⬝ᵥ ((LX * DX * LXᵀ) *ᵥ v) := by
        rw [hqt, hLXt]; exact hDX.dotProduct_mulVec_pos hEXt_nz
      linarith
    · have h3 : star v ⬝ᵥ
          (Matrix.fromBlocks (1 : Matrix (S × κ) (S × κ) ℝ) 0 0 0 *ᵥ v) =
          star vS ⬝ᵥ ((1 : Matrix (S × κ) (S × κ) ℝ) *ᵥ vS) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, vS]
      have hpos : 0 < star v ⬝ᵥ
          (Matrix.fromBlocks (1 : Matrix (S × κ) (S × κ) ℝ) 0 0 0 *ᵥ v) := by
        rw [h3]; exact Matrix.PosDef.one.dotProduct_mulVec_pos hvS
      linarith
  let P : Matrix κ ((S × κ) ⊕ (Fin (m.1 + 1) × ι)) ℝ := Matrix.fromCols 0 B_m
  have hfull := posDef_fromBlocks_lower_aux hJ0_pd Matrix.PosDef.one P
  have hPJ0 : P * J0 = Matrix.fromCols (B_m * C_XT) (B_m * covX_m) := by
    dsimp only [P, J0]; rw [Matrix.fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.zero_mul,
      zero_add, zero_add]
  have hBC : B_m * C_XT = A m * seqCrossMeanSubCov covTheta covX m A sel :=
    gaussianBatchLiftProj_mul_crossXT covTheta covX m A sel
  have hcovXm_t : covX_mᵀ = covX_m :=
    isHermitian_transpose_eq (posDef_gaussianBatchSampleCov hθ hx (m.1 + 1)).isHermitian
  have hTS_t : ((seqCrossMeanSubCov covTheta covX m A sel)ᵀ * (A m)ᵀ)ᵀ =
      A m * seqCrossMeanSubCov covTheta covX m A sel := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hBX_t : (covX_m * B_mᵀ)ᵀ = B_m * covX_m := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hcovXm_t]
  have hsub : seqRoundSampleJointCov covTheta covX m A sel =
      (Matrix.fromBlocks J0 (J0 * Pᵀ) (P * J0) (P * J0 * Pᵀ + 1)).submatrix
        (Equiv.sumAssoc (S × κ) (Fin (m.1 + 1) × ι) κ).symm
        (Equiv.sumAssoc (S × κ) (Fin (m.1 + 1) × ι) κ).symm := by
    have hJ0t : J0ᵀ = J0 := isHermitian_transpose_eq hJ0_pd.isHermitian
    have hJ0P : J0 * Pᵀ = (P * J0)ᵀ := by rw [Matrix.transpose_mul, hJ0t]
    have hPJP : P * J0 * Pᵀ + 1 = B_m * covX_m * B_mᵀ + 1 := by
      rw [hPJ0]; dsimp only [P]; rw [Matrix.transpose_fromCols, Matrix.transpose_zero,
        Matrix.fromCols_mul_fromRows, Matrix.mul_zero, zero_add]
    rw [hJ0P, hPJP, hPJ0, hBC, seqRoundSampleJointCov_def]
    ext (p | (q | r)) (p' | (q' | r'))
    · rfl
    · rfl
    · simp only [Matrix.submatrix_apply, Equiv.sumAssoc_symm_apply_inl,
        Equiv.sumAssoc_symm_apply_inr_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inr,
        Matrix.transpose_fromCols, Matrix.fromRows_apply_inl, Matrix.transpose_apply]
      rw [← hTS_t, Matrix.transpose_apply]
    · rfl
    · rfl
    · simp only [Matrix.submatrix_apply, Equiv.sumAssoc_symm_apply_inr_inl,
        Equiv.sumAssoc_symm_apply_inr_inr, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
        Matrix.transpose_fromCols, Matrix.fromRows_apply_inr, Matrix.transpose_apply]
      rw [← hBX_t, Matrix.transpose_apply]
    · simp only [Matrix.submatrix_apply, Equiv.sumAssoc_symm_apply_inr_inr,
        Equiv.sumAssoc_symm_apply_inl, Matrix.fromBlocks_apply₂₁, Matrix.fromRows_apply_inr,
        Matrix.fromCols_apply_inl]
      exact congrFun (congrFun hTS_t r) p'
    · simp only [Matrix.submatrix_apply, Equiv.sumAssoc_symm_apply_inr_inr,
        Equiv.sumAssoc_symm_apply_inr_inl, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromCols_apply_inr]
      exact congrFun (congrFun hBX_t r) q'
    · rfl
  rw [hsub]; exact hfull.submatrix (Equiv.sumAssoc _ _ _).symm.injective

theorem gaussianCondMutualInfo_seqRoundSampleJointCov_eq_seqCondRate [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (m : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) :
    gaussianCondMutualInfo (seqRoundSampleJointCov covTheta covX m A sel) =
      seqCondRate covTheta covX m A sel (A m) := by
  let _ : Nonempty (Fin K) := ⟨m⟩
  set R := seqRoundSampleJointCov covTheta covX m A sel
  have hR := posDef_seqRoundSampleJointCov hθ hx m A sel
  set S_cov := seqSubCov covTheta covX A sel
  have hS := posDef_seqSubCov hθ hx A sel
  set B_m : Matrix κ (Fin (m.1 + 1) × ι) ℝ := gaussianBatchLiftProj (m.1 + 1) (A m)
  set covX_m : Matrix (Fin (m.1 + 1) × ι) (Fin (m.1 + 1) × ι) ℝ :=
    gaussianBatchSampleCov covTheta covX (m.1 + 1)
  set C_XT : Matrix (Fin (m.1 + 1) × ι) (S × κ) ℝ :=
    Matrix.of fun (i, a) (s, r) ↦
      ((covTheta + (if i.1 ≤ (sel s).1 then ((sel s).1 + 1 : ℝ)⁻¹ else 0) • covX) *
        (A (sel s))ᵀ) a r
  set C_TS : Matrix (S × κ) κ ℝ := (seqCrossMeanSubCov covTheta covX m A sel)ᵀ * (A m)ᵀ
  have hC_TS : C_TSᵀ = A m * seqCrossMeanSubCov covTheta covX m A sel := by
    dsimp only [C_TS]; rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  have hBC : B_m * C_XT = C_TSᵀ := by
    rw [hC_TS]; exact gaussianBatchLiftProj_mul_crossXT covTheta covX m A sel
  have hCBt : C_XTᵀ * B_mᵀ = C_TS := by rw [← Matrix.transpose_mul, hBC, Matrix.transpose_transpose]
  have hY : covBlockY R = S_cov := by
    rw [covBlockY_def]; dsimp only [R]; rw [seqRoundSampleJointCov_def]; ext p q; rfl
  set U_X : Matrix (Fin (m.1 + 1) × ι) (Fin (m.1 + 1) × ι) ℝ :=
    covX_m - C_XT * S_cov⁻¹ * C_XTᵀ
  have hcovXm_t : covX_mᵀ = covX_m :=
    isHermitian_transpose_eq (posDef_gaussianBatchSampleCov hθ hx (m.1 + 1)).isHermitian
  have hBX_t : (covX_m * B_mᵀ)ᵀ = B_m * covX_m := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hcovXm_t]
  have hschur : R.toBlocks₂₂ - R.toBlocks₂₁ * (covBlockY R)⁻¹ * R.toBlocks₁₂ =
      Matrix.fromBlocks U_X (U_X * B_mᵀ) (B_m * U_X) (B_m * U_X * B_mᵀ + 1) := by
    have h12 : R.toBlocks₁₂ = Matrix.fromCols C_XTᵀ C_TS := by
      dsimp only [R]; rw [seqRoundSampleJointCov_def]; ext p (q | r) <;> rfl
    have h21 : R.toBlocks₂₁ = Matrix.fromRows C_XT C_TSᵀ := by
      dsimp only [R]; rw [seqRoundSampleJointCov_def]; ext (q | r) p <;> rfl
    have h22 : R.toBlocks₂₂ = Matrix.fromBlocks covX_m (covX_m * B_mᵀ) (B_m * covX_m)
        (B_m * covX_m * B_mᵀ + 1) := by
      dsimp only [R]; rw [seqRoundSampleJointCov_def]
      ext (p | r₁) (q | r₂)
      · rfl
      · rfl
      · exact congrFun (congrFun hBX_t r₁) q
      · rfl
    rw [hY, h22, h21, h12, Matrix.mul_assoc _ S_cov⁻¹, Matrix.mul_fromCols,
      Matrix.fromRows_mul_fromCols, ← hBC, ← hCBt]
    ext (p | r₁) (q | r₂)
    · simp [U_X, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    · simp [U_X, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    · simp [U_X, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    · simp [U_X, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; ring
  have hUX_pd : U_X.PosDef := by
    have hYX := (posDef_covBlocks hR).2.1
    have hYX_eq : covBlockYX R = Matrix.fromBlocks S_cov C_XTᵀ C_XT covX_m := by
      rw [covBlockYX_def]; dsimp only [R]; rw [seqRoundSampleJointCov_def]
      ext (p | q) (p' | q') <;> rfl
    have hS22 : ((covBlockYX R).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _)).submatrix
        Sum.inr Sum.inr = S_cov := by rw [hYX_eq]; ext p q; rfl
    have hUX_eq : ((covBlockYX R).submatrix (Equiv.sumComm _ _)
        (Equiv.sumComm _ _)).gaussianCondCov = U_X := by
      rw [Matrix.gaussianCondCov_of_posDef (hS22 ▸ hS), hYX_eq]; ext p q; rfl
    rw [← hUX_eq]
    exact (hYX.submatrix (Equiv.sumComm _ _).injective).gaussianCondCov
  let _ := hUX_pd.isUnit.invertible
  have huUX := isUnit_iff_ne_zero.mpr hUX_pd.det_pos.ne'
  have hdet_schur : (Matrix.fromBlocks U_X (U_X * B_mᵀ) (B_m * U_X)
      (B_m * U_X * B_mᵀ + 1)).det = U_X.det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    have hcancel : (B_m * U_X * B_mᵀ + 1) - (B_m * U_X) * U_X⁻¹ * (U_X * B_mᵀ) = 1 := by
      rw [Matrix.mul_assoc (B_m * U_X) U_X⁻¹ (U_X * B_mᵀ), ← Matrix.mul_assoc U_X⁻¹ U_X B_mᵀ,
        Matrix.nonsing_inv_mul _ huUX, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel_left]
    rw [hcancel, Matrix.det_one, mul_one]
  have hsub11 : (Matrix.fromBlocks U_X (U_X * B_mᵀ) (B_m * U_X)
      (B_m * U_X * B_mᵀ + 1)).toBlocks₁₁ = U_X := by ext p q; rfl
  have hsub22 : (Matrix.fromBlocks U_X (U_X * B_mᵀ) (B_m * U_X)
      (B_m * U_X * B_mᵀ + 1)).toBlocks₂₂ = B_m * U_X * B_mᵀ + 1 := by
    ext r₁ r₂; rfl
  have hBUX : B_m * U_X * B_mᵀ + 1 =
      A m * seqCondMeanCov covTheta covX m A sel * (A m)ᵀ + 1 := by
    have hconj := gaussianBatchSampleCov_conj_eq covTheta covX B_m
    rw [gaussianBatchLiftProj_blockSum (Nat.succ_pos m.1),
      gaussianBatchResidualCov_liftProj (Nat.succ_pos m.1), add_zero] at hconj
    rw [show U_X = covX_m - C_XT * S_cov⁻¹ * C_XTᵀ from rfl, Matrix.mul_sub, Matrix.sub_mul,
      show B_m * (C_XT * S_cov⁻¹ * C_XTᵀ) * B_mᵀ =
        (B_m * C_XT) * S_cov⁻¹ * (C_XTᵀ * B_mᵀ) by simp only [Matrix.mul_assoc],
      hBC, hC_TS, hconj, hCBt, seqCondMeanCov_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, C_TS]; abel
  rw [gaussianCondMutualInfo_eq_schur hR, hschur, hsub11, hsub22, hdet_schur, add_sub_cancel_left,
    hBUX, seqCondRate_eq_gaussianLinearRate hθ hx m A sel (A m), gaussianLinearRate_def]

theorem seqRoundSampleRate_eq_seqRoundRate [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    (m : Fin K) (A : Fin K → Matrix κ ι ℝ) :
    gaussianCondMutualInfo (seqRoundSampleJointCov covTheta covX m A (seqStrictlyBeforeSel m)) =
      seqRoundRate covTheta covX A m := by
  rw [gaussianCondMutualInfo_seqRoundSampleJointCov_eq_seqCondRate hθ hx, seqRoundRate_def]

end PrefixTheorems

end SequentialPrefixTheory

end Papers.arxiv_1810_11499
