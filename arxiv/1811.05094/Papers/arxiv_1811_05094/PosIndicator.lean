module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Dragomir Z. Djokovic, Ilias
   Kotsireas, Vijay Ganesh, "A SAT+CAS Approach to Finding Good Matrices: New Examples and
   Counterexamples", arXiv:1811.05094v1 (2018-11-13), https://arxiv.org/abs/1811.05094v1, DOI:
   https://doi.org/10.1609/aaai.v33i01.33011435. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_05094.DefiningRows
public import Mathlib.Data.ZMod.Basic

/-!
# Positive-Entry Incidence Matrices and the Awyzio–Seberry Identity

This module formalizes the `(X + J) / 2` positive-entry incidence transformation, the
Awyzio–Seberry integer matrix identity, oddness of the positive-entry row counts `p_B, p_C, p_D`,
and the modulo-`2` row-circulant squaring lemma from the Appendix proof of Theorem 7 in Bright,
Đoković, Kotsireas, and Ganesh (`arXiv:1811.05094v1`).

## Main declarations

- `allOnesMatrix`: the `n × n` all-ones integer matrix `J`.
- `posIndicatorSeq`, `posIndicatorMatrix`, `posEntryCount`: positive-entry indicator sequences
  `(x j + 1) / 2`, matrices `(X + J) / 2`, and row counts `p_X`.
- `IsPmOneSeq.posIndicatorSeq_eq_ite`, `IsPmOneSeq.two_mul_posIndicatorSeq`,
  `posIndicatorMatrix_rowCirculant`, `IsPmOneSeq.rowCirculant_eq_two_smul_sub_allOnes`,
  `IsPmOneSeq.two_mul_posEntryCount`: exact algebraic bridges between `{±1}`-sequences and their
  `{0, 1}`-indicators.
- `IsGoodDefiningRows.posIndicator_sq_identity`: the Awyzio–Seberry integer identity
  `-P_A ^ 2 + P_A + P_B ^ 2 + P_C ^ 2 + P_D ^ 2 = -(n - p_B - p_C - p_D) • J + n • 1`.
- `posEntryCount_odd_of_isSymmSeq`, `rowCirculant_sq_zmod2_apply_zero_two_mul`: oddness of `p_X`
  for normalized symmetric `{±1}`-sequences of odd length and `(rowCirculant q ^ 2) 0 (2 * k) =
  q k` over `ZMod 2`.

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`), Appendix (lines 1050–1060): `allOnesMatrix`,
  `posIndicatorSeq`, `posIndicatorMatrix`, `posEntryCount`,
  `IsGoodDefiningRows.posIndicator_sq_identity`, `posEntryCount_odd_of_isSymmSeq`,
  `rowCirculant_sq_zmod2_apply_zero_two_mul`.

## Formalization notes

No statement discrepancies in this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1811_05094

open Matrix
open scoped BigOperators

section PosIndicator

/-- The `n × n` integer all-ones matrix `J` with every entry equal to `1`. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (n : ℕ) :
    allOnesMatrix n = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) :
    allOnesMatrix n i j = 1 := by rfl

/-- The all-ones matrix is symmetric. -/
theorem isSymm_allOnesMatrix (n : ℕ) : (allOnesMatrix n).IsSymm := by
  ext i j; simp

@[simp, grind =]
theorem transpose_allOnesMatrix (n : ℕ) : (allOnesMatrix n)ᵀ = allOnesMatrix n :=
  (isSymm_allOnesMatrix n).eq

/-- The all-ones matrix equals the row-circulant matrix of the constant-`1` sequence. -/
theorem allOnesMatrix_eq_rowCirculant (n : ℕ) :
    allOnesMatrix n = rowCirculant (fun _ : Fin n ↦ (1 : ℤ)) := by
  ext i j; simp

/-- Squaring the `n × n` all-ones matrix scales it by `n`. -/
theorem allOnesMatrix_sq (n : ℕ) :
    allOnesMatrix n ^ 2 = (n : ℤ) • allOnesMatrix n := by
  ext i j; simp [sq, Matrix.mul_apply]

/-- Positive-entry indicator sequence `j ↦ (x j + 1) / 2` associated to `x : Fin n → ℤ`. -/
def posIndicatorSeq {n : ℕ} (x : Fin n → ℤ) : Fin n → ℤ :=
  fun j ↦ (x j + 1) / 2

theorem posIndicatorSeq_def {n : ℕ} (x : Fin n → ℤ) :
    posIndicatorSeq x = fun j ↦ (x j + 1) / 2 := by rfl

@[simp, grind =]
theorem posIndicatorSeq_apply {n : ℕ} (x : Fin n → ℤ) (j : Fin n) :
    posIndicatorSeq x j = (x j + 1) / 2 := by rfl

/-- Positive-entry indicator matrix `(X + J) / 2` with `(i, j)`-entry `(X i j + 1) / 2`. -/
def posIndicatorMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (X i j + 1) / 2

theorem posIndicatorMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) :
    posIndicatorMatrix X = Matrix.of fun i j ↦ (X i j + 1) / 2 := by rfl

@[simp, grind =]
theorem posIndicatorMatrix_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    posIndicatorMatrix X i j = (X i j + 1) / 2 := by rfl

/-- Sum of the positive-entry indicator sequence of `x : Fin n → ℤ`, counting `+1` entries when
`x` is `{±1}`-valued. -/
def posEntryCount {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ j : Fin n, posIndicatorSeq x j

theorem posEntryCount_def {n : ℕ} (x : Fin n → ℤ) :
    posEntryCount x = ∑ j : Fin n, posIndicatorSeq x j := by rfl

/-- For a `{±1}`-sequence `x`, `posIndicatorSeq x j` equals `1` if `x j = 1` and `0` otherwise. -/
theorem IsPmOneSeq.posIndicatorSeq_eq_ite {n : ℕ} {x : Fin n → ℤ} (hx : IsPmOneSeq x)
    (j : Fin n) :
    posIndicatorSeq x j = if x j = 1 then 1 else 0 := by
  rcases isPmOneSeq_iff.mp hx j with h1 | h1 <;> simp [h1]

/-- For a `{±1}`-sequence `x`, `2 * posIndicatorSeq x j = x j + 1` holds without remainder. -/
theorem IsPmOneSeq.two_mul_posIndicatorSeq {n : ℕ} {x : Fin n → ℤ} (hx : IsPmOneSeq x)
    (j : Fin n) :
    2 * posIndicatorSeq x j = x j + 1 := by
  rcases isPmOneSeq_iff.mp hx j with h1 | h1 <;> simp [h1]

/-- Taking the positive-entry indicator matrix commutes with forming `rowCirculant`. -/
theorem posIndicatorMatrix_rowCirculant {n : ℕ} (x : Fin n → ℤ) :
    posIndicatorMatrix (rowCirculant x) = rowCirculant (posIndicatorSeq x) := by
  ext i j; simp

/-- For a `{±1}`-sequence `x`, `rowCirculant x = 2 • rowCirculant (posIndicatorSeq x) - J`. -/
theorem IsPmOneSeq.rowCirculant_eq_two_smul_sub_allOnes {n : ℕ} {x : Fin n → ℤ}
    (hx : IsPmOneSeq x) :
    rowCirculant x = (2 : ℤ) • rowCirculant (posIndicatorSeq x) - allOnesMatrix n := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, rowCirculant_apply, smul_eq_mul,
    allOnesMatrix_apply]
  linarith [hx.two_mul_posIndicatorSeq (j - i)]

/-- Twice `posEntryCount x` equals `seqRowSum x + n` for any `{±1}`-sequence `x : Fin n → ℤ`. -/
theorem IsPmOneSeq.two_mul_posEntryCount {n : ℕ} {x : Fin n → ℤ} (hx : IsPmOneSeq x) :
    2 * posEntryCount x = seqRowSum x + (n : ℤ) := by
  rw [posEntryCount_def, seqRowSum_def, Finset.mul_sum]
  calc
    ∑ j : Fin n, 2 * posIndicatorSeq x j = ∑ j : Fin n, (x j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ hx.two_mul_posIndicatorSeq j
    _ = (∑ j : Fin n, x j) + (n : ℤ) := by simp [Finset.sum_add_distrib]

private lemma rowCirculant_mul_allOnesMatrix {n : ℕ} (u : Fin n → ℤ) :
    rowCirculant u * allOnesMatrix n = (∑ k : Fin n, u k) • allOnesMatrix n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Matrix.ext fun i ↦ Fin.elim0 i
  · have : NeZero n := ⟨hn_pos.ne'⟩
    ext i j
    simp only [Matrix.mul_apply, rowCirculant_apply, allOnesMatrix_apply, mul_one,
      Matrix.smul_apply, smul_eq_mul]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl

private lemma allOnesMatrix_mul_rowCirculant {n : ℕ} (u : Fin n → ℤ) :
    allOnesMatrix n * rowCirculant u = (∑ k : Fin n, u k) • allOnesMatrix n := by
  rw [allOnesMatrix_eq_rowCirculant, rowCirculant_mul_comm, ← allOnesMatrix_eq_rowCirculant]
  exact rowCirculant_mul_allOnesMatrix u

private lemma allOnesMatrix_mul_transpose_rowCirculant {n : ℕ} (u : Fin n → ℤ) :
    allOnesMatrix n * (rowCirculant u)ᵀ = (∑ k : Fin n, u k) • allOnesMatrix n := by
  have htr := congrArg Matrix.transpose (rowCirculant_mul_allOnesMatrix u)
  rwa [transpose_mul, transpose_allOnesMatrix, transpose_smul, transpose_allOnesMatrix] at htr

private lemma isSkewSeq_posIndicator_add_transpose {n : ℕ} {a : Fin n → ℤ}
    (ha_pm : IsPmOneSeq a) (ha_sk : IsSkewSeq a) :
    rowCirculant (posIndicatorSeq a) + (rowCirculant (posIndicatorSeq a))ᵀ =
      allOnesMatrix n + (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hskew : rowCirculant a + (rowCirculant a)ᵀ =
      (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [isSkewSeq_def] at ha_sk
    exact ha_sk.add_transpose_eq_two
  ext i j
  have hij := congrFun (congrFun hskew i) j
  rw [ha_pm.rowCirculant_eq_two_smul_sub_allOnes, transpose_sub, transpose_smul,
    transpose_allOnesMatrix] at hij
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply] at hij ⊢
  linarith

private lemma isSkewSeq_rowCirculant_mul_transpose_eq {n : ℕ} (hn : Odd n) {a : Fin n → ℤ}
    (ha_pm : IsPmOneSeq a) (ha_sk : IsSkewSeq a) :
    rowCirculant a * (rowCirculant a)ᵀ =
      -(4 : ℤ) • rowCirculant (posIndicatorSeq a) ^ 2 +
        (4 : ℤ) • rowCirculant (posIndicatorSeq a) +
        (n : ℤ) • allOnesMatrix n := by
  set PA := rowCirculant (posIndicatorSeq a)
  set J := allOnesMatrix n
  have hPA_tr : PAᵀ = J + 1 - PA :=
    eq_sub_of_add_eq' (isSkewSeq_posIndicator_add_transpose ha_pm ha_sk)
  have h2pa : 2 * posEntryCount a = (n : ℤ) + 1 := by
    rw [ha_pm.two_mul_posEntryCount, ha_sk.seqRowSum_eq_one hn]; ring
  have hPAJ : PA * J = posEntryCount a • J := rowCirculant_mul_allOnesMatrix _
  have hJPAT : J * PAᵀ = posEntryCount a • J := allOnesMatrix_mul_transpose_rowCirculant _
  have hJJ : J * J = (n : ℤ) • J := by simpa only [sq] using allOnesMatrix_sq n
  have hA : rowCirculant a = (2 : ℤ) • PA - J := ha_pm.rowCirculant_eq_two_smul_sub_allOnes
  have hPAPA : PA * PAᵀ = PA * J + PA - PA ^ 2 := by
    rw [hPA_tr, mul_sub, mul_add, mul_one, sq]
  rw [hA, transpose_sub, transpose_smul, show Jᵀ = J from transpose_allOnesMatrix n]
  ext i j
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hPAPA, hPAJ, hJPAT, hJJ,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    J, allOnesMatrix_apply]
  linarith

private lemma isSymmSeq_rowCirculant_sq_eq {n : ℕ} {x : Fin n → ℤ}
    (hx_pm : IsPmOneSeq x) :
    rowCirculant x ^ 2 =
      (4 : ℤ) • rowCirculant (posIndicatorSeq x) ^ 2 +
        ((n : ℤ) - 4 * posEntryCount x) • allOnesMatrix n := by
  set PX := rowCirculant (posIndicatorSeq x)
  set J := allOnesMatrix n
  have hPXJ : PX * J = posEntryCount x • J := rowCirculant_mul_allOnesMatrix _
  have hJPX : J * PX = posEntryCount x • J := allOnesMatrix_mul_rowCirculant _
  have hJJ : J * J = (n : ℤ) • J := by simpa only [sq] using allOnesMatrix_sq n
  have hX : rowCirculant x = (2 : ℤ) • PX - J := hx_pm.rowCirculant_eq_two_smul_sub_allOnes
  rw [sq, hX, sq]
  ext i j
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hPXJ, hJPX, hJJ,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, allOnesMatrix_apply]
  linarith

/-- The Awyzio–Seberry positive-entry incidence matrix identity for circulant good defining rows:
`-P_A ^ 2 + P_A + P_B ^ 2 + P_C ^ 2 + P_D ^ 2 = -(n - p_B - p_C - p_D) • J + n • 1` over `ℤ`. -/
theorem IsGoodDefiningRows.posIndicator_sq_identity {n : ℕ} (hn : Odd n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) :
    -rowCirculant (posIndicatorSeq a) ^ 2 + rowCirculant (posIndicatorSeq a) +
        rowCirculant (posIndicatorSeq b) ^ 2 + rowCirculant (posIndicatorSeq c) ^ 2 +
        rowCirculant (posIndicatorSeq d) ^ 2 =
      -((n : ℤ) - posEntryCount b - posEntryCount c - posEntryCount d) • allOnesMatrix n +
        (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hsum := h.sum_sq_eq
  rw [isSkewSeq_rowCirculant_mul_transpose_eq hn h.isPmOneSeq_first h.isSkewSeq_first,
    isSymmSeq_rowCirculant_sq_eq h.isPmOneSeq_second,
    isSymmSeq_rowCirculant_sq_eq h.isPmOneSeq_third,
    isSymmSeq_rowCirculant_sq_eq h.isPmOneSeq_fourth] at hsum
  ext i j
  have hij := congrFun (congrFun hsum i) j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply] at hij ⊢
  linarith

/-- For any symmetric `{±1}`-sequence `x` of odd length `n` with `x 0 = 1`, `posEntryCount x` is
odd. -/
theorem posEntryCount_odd_of_isSymmSeq {n : ℕ} (hn : Odd n) {x : Fin n → ℤ}
    (hx_pm : IsPmOneSeq x) (hx_sym : IsSymmSeq x) (hx0 : x ⟨0, hn.pos⟩ = 1) :
    Odd (posEntryCount x) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hzero : (0 : Fin n) = ⟨0, hn.pos⟩ := rfl
  let u := posIndicatorSeq x
  have hu0 : u 0 = 1 := by
    change posIndicatorSeq x 0 = 1
    rw [hzero, hx_pm.posIndicatorSeq_eq_ite, ite_eq_left hx0]
  have husym : ∀ j : Fin n, u (-j) = u j := fun j ↦ by
    simp only [u, posIndicatorSeq_apply, isSymmSeq_iff.mp hx_sym j]
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 * j.val < n ∧ j ≠ 0
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ n < 2 * j.val
  have hdisj_ST : Disjoint S T :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have h0_not_ST : (0 : Fin n) ∉ S ∪ T := by
    simp [S, T]
  have huniv : (Finset.univ : Finset (Fin n)) = insert 0 (S ∪ T) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, S, T, true_iff]
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right
      have hne : 2 * j.val ≠ n := by obtain ⟨m, rfl⟩ := hn; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, hj0⟩
      · exact Or.inr hgt
  have hbij : ∑ j ∈ T, u j = ∑ j ∈ S, u j := by
    refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj1 : 1 ≤ j.val := by omega
      have hneg : (-j).val = n - j.val :=
        congrArg Fin.val (show -j = ⟨n - j.val, by omega⟩ by
          apply neg_eq_iff_add_eq_zero.mpr
          ext; rw [Fin.val_add, Fin.val_zero, show j.val + (n - j.val) = n by omega, Nat.mod_self])
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, fun h0 ↦ ?_⟩
      have : (-j).val = 0 := congrArg Fin.val h0
      have := j.isLt
      omega
    · intro j₁ _ j₂ _ heq
      exact neg_injective heq
    · intro k hk
      refine ⟨-k, ?_, neg_neg k⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk1 : 1 ≤ k.val := by
        have : k.val ≠ 0 := fun h0 ↦ hk.2 (Fin.ext h0)
        omega
      have hneg : (-k).val = n - k.val :=
        congrArg Fin.val (show -k = ⟨n - k.val, by omega⟩ by
          apply neg_eq_iff_add_eq_zero.mpr
          ext; rw [Fin.val_add, Fin.val_zero, show k.val + (n - k.val) = n by omega, Nat.mod_self])
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j _
      exact (husym j).symm
  refine ⟨∑ j ∈ S, u j, ?_⟩
  rw [posEntryCount_def]
  change ∑ j : Fin n, u j = 2 * ∑ j ∈ S, u j + 1
  rw [huniv, Finset.sum_insert h0_not_ST, Finset.sum_union hdisj_ST, hu0, hbij]
  ring

/-- Over `ZMod 2` in odd order `n`, `(rowCirculant q ^ 2) 0 (2 * k) = q k`. -/
theorem rowCirculant_sq_zmod2_apply_zero_two_mul {n : ℕ} [NeZero n] (hn : Odd n)
    (q : Fin n → ZMod 2) (k : Fin n) :
    (rowCirculant q ^ 2) 0 (2 * k) = q k := by
  rw [sq, Matrix.mul_apply]
  have hterm : ∀ j : Fin n,
      rowCirculant q 0 j * rowCirculant q j (2 * k) = q j * q (2 * k - j) := fun j ↦ by
    simp [rowCirculant_apply]
  simp_rw [hterm]
  let f : Fin n → Fin n := fun j ↦ 2 * k - j
  have hf_inv : ∀ j : Fin n, f (f j) = j := fun j ↦ by simp [f]
  have htwo : ∀ x : Fin n, (2 : Fin n) * x = x + x := fun x ↦ by
    rcases eq_or_ne n 1 with rfl | hn1
    · exact Subsingleton.elim _ _
    · have hn2 : 2 < n := by obtain ⟨m, rfl⟩ := hn; omega
      ext
      rw [Fin.val_mul, Fin.val_add]
      have h2val : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt hn2
      rw [h2val, Nat.two_mul]
  have hf_fix : ∀ j : Fin n, f j = j ↔ j = k := by
    intro j
    constructor
    · intro hfj
      have h2 : (2 : Fin n) * (j - k) = 0 := by
        have : 2 * k - j = j := hfj
        calc (2 : Fin n) * (j - k) = (j - k) + (j - k) := htwo (j - k)
          _ = j - ((k + k) - j) := by abel
          _ = j - (2 * k - j) := by rw [← htwo k]
          _ = 0 := sub_eq_zero.mpr this.symm
      have hval := congrArg Fin.val h2
      rw [Fin.val_zero] at hval
      let d := j - k
      change ((2 : Fin n) * d).val = 0 at hval
      have hd_zero : d = 0 := by
        rcases eq_or_ne n 1 with rfl | hn1
        · exact Subsingleton.elim _ _
        · have hn2 : 2 < n := by obtain ⟨m, rfl⟩ := hn; omega
          have h2val : (2 : Fin n).val = 2 := by
            change 2 % n = 2
            exact Nat.mod_eq_of_lt hn2
          rw [Fin.val_mul, h2val] at hval
          have hdvd : n ∣ 2 * d.val := Nat.dvd_of_mod_eq_zero hval
          have hcop : Nat.Coprime n 2 := hn.coprime_two_right
          have hdvd_d : n ∣ d.val := hcop.dvd_of_dvd_mul_left hdvd
          exact Fin.ext (by rw [Fin.val_zero]; exact Nat.eq_zero_of_dvd_of_lt hdvd_d d.isLt)
      exact sub_eq_zero.mp hd_zero
    · rintro rfl
      dsimp [f]
      rw [htwo, add_sub_cancel_right]
  let S : Finset (Fin n) := Finset.univ.erase k
  have hsum_split : (∑ j : Fin n, q j * q (f j)) =
      q k * q (f k) + ∑ j ∈ S, q j * q (f j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hsum_split, (hf_fix k).mpr rfl]
  have hS_zero : ∑ j ∈ S, q j * q (f j) = 0 := by
    let S₁ := S.filter fun j ↦ j.val < (f j).val
    let S₂ := S.filter fun j ↦ (f j).val < j.val
    have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2
    have hunion : S = S₁ ∪ S₂ := by
      ext j
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hj_ne_k : j ≠ k := (Finset.mem_erase.mp hj).1
      have hfj_ne : f j ≠ j := mt (hf_fix j).mp hj_ne_k
      have hval_ne : j.val ≠ (f j).val := fun hv ↦ hfj_ne (Fin.ext hv.symm)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact Or.inl ⟨hj, hlt⟩
      · exact Or.inr ⟨hj, hgt⟩
    have hbij : ∑ j ∈ S₂, q j * q (f j) = ∑ j ∈ S₁, q j * q (f j) := by
      refine Finset.sum_bij (fun j _ ↦ f j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [S₂, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
        simp only [S₁, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun hfk ↦ hj.1 ?_, by rw [hf_inv]; exact hj.2⟩
        calc j = f (f j) := (hf_inv j).symm
          _ = f k := congrArg f hfk
          _ = k := (hf_fix k).mpr rfl
      · intro j₁ _ j₂ _ heq
        calc j₁ = f (f j₁) := (hf_inv j₁).symm
          _ = f (f j₂) := congrArg f heq
          _ = j₂ := hf_inv j₂
      · intro j hj
        refine ⟨f j, ?_, hf_inv j⟩
        simp only [S₁, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
        simp only [S₂, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun hfk ↦ hj.1 ?_, by rw [hf_inv]; exact hj.2⟩
        calc j = f (f j) := (hf_inv j).symm
          _ = f k := congrArg f hfk
          _ = k := (hf_fix k).mpr rfl
      · intro j _
        rw [hf_inv, mul_comm]
    rw [hunion, Finset.sum_union hdisj, hbij, ← two_mul]
    have hchar : (2 : ZMod 2) = 0 := rfl
    rw [hchar, zero_mul]
  rw [hS_zero, add_zero]
  have hmul_self : ∀ z : ZMod 2, z * z = z := by decide
  exact hmul_self (q k)

end PosIndicator

end Papers.arxiv_1811_05094
