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

public import Papers.arxiv_1811_05094.MatrixDefs

/-!
# Defining Rows, Search-Space Cardinality, and Periodic Autocorrelation

This module formalizes defining-row sequences of circulant good matrices, their symmetry and
skew characterizations, the odd-order parity obstruction, normalized search-space counting, and
the periodic autocorrelation (`seqPAF`) characterization from Section 2 of Bright, Đoković,
Kotsireas, and Ganesh (`arXiv:1811.05094v1`).

## Main declarations

1. **Sequence predicates and defining rows**:
   - `IsPmOneSeq`, `IsSkewSeq`, `IsSymmSeq`, `IsGoodDefiningRows`, `seqRowSum`.
   - `isCirculantGood_rowCirculant_iff`, `IsGoodDefiningRows.isSkewHadamard_williamsonMatrix`.
   - Entrywise and half-range characterizations: `isSkewSeq_iff`, `isSymmSeq_iff`,
     `isSkewSeq_iff_half`, `isSymmSeq_iff_half`.
   - Odd-order parity obstruction and skew row-sum identity: `IsSkewSeq.odd_of_isPmOneSeq`,
     `IsGoodDefiningRows.odd`, `IsSkewSeq.seqRowSum_eq_one`.
   - Negation invariance on the symmetric defining rows: `IsGoodDefiningRows.neg_second`,
     `IsGoodDefiningRows.neg_third`, `IsGoodDefiningRows.neg_fourth`.
2. **Normalized search-space cardinality**:
   - `IsNormalizedSearchQuadruple`, `card_isNormalizedSearchQuadruple`,
     `card_isNormalizedSearchQuadruple_eq_four_pow` (`2 ^ (4 * (n / 2)) = 4 ^ (n - 1)`).
3. **Periodic autocorrelation (`seqPAF`)**:
   - `seqPAF`, `seqPAF_natCast`, `seqPAF_fin_val`, `seqPAF_zero`, `seqPAF_emod`,
     `seqPAF_neg_seq`, `seqPAF_neg`, `rowCirculant_mul_transpose_apply`,
     `IsSymmSeq.rowCirculant_sq_apply`, and `isGoodDefiningRows_iff_seqPAF`.

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`), Section 2:
  - Lines 243–253 (defining-row symmetries): `IsPmOneSeq`, `IsSkewSeq`,
    `IsSymmSeq`, `IsGoodDefiningRows`, `isCirculantGood_rowCirculant_iff`, `isSkewSeq_iff_half`,
    `isSymmSeq_iff_half`, `IsSkewSeq.odd_of_isPmOneSeq`, `IsGoodDefiningRows.odd`.
  - Lines 273–279 (search-space cardinality `2 ^ (4 * ⌊n / 2⌋) = 4 ^ (n - 1)`):
    `IsNormalizedSearchQuadruple`, `card_isNormalizedSearchQuadruple`,
    `card_isNormalizedSearchQuadruple_eq_four_pow`.
  - Lines 319, 841, 993, 1021 (`\row(X)` and `\PAF_X`): `seqRowSum`,
    `IsSkewSeq.seqRowSum_eq_one`, `seqPAF`, `seqPAF_natCast`, `rowCirculant_mul_transpose_apply`,
    `isGoodDefiningRows_iff_seqPAF`.

## Formalization notes

No statement discrepancies in this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1811_05094

open Matrix
open scoped BigOperators

/-! ### Defining-row predicates, symmetry characterizations, parity, and search space -/

section DefiningRows

/-- An integer sequence of length `n` is a `{±1}`-sequence if every entry is `1` or `-1`. -/
def IsPmOneSeq {n : ℕ} (x : Fin n → ℤ) : Prop := ∀ j : Fin n, x j = 1 ∨ x j = -1

theorem isPmOneSeq_def {n : ℕ} (x : Fin n → ℤ) :
    IsPmOneSeq x = ∀ j : Fin n, x j = 1 ∨ x j = -1 := by rfl

@[simp, grind =]
theorem isPmOneSeq_iff {n : ℕ} {x : Fin n → ℤ} :
    IsPmOneSeq x ↔ ∀ j : Fin n, x j = 1 ∨ x j = -1 := by rfl

theorem IsPmOneSeq.entry_mul_self {n : ℕ} {x : Fin n → ℤ} (h : IsPmOneSeq x) (j : Fin n) :
    x j * x j = 1 := by rcases h j with h1 | h1 <;> simp [h1]

theorem IsPmOneSeq.entry_sq {n : ℕ} {x : Fin n → ℤ} (h : IsPmOneSeq x) (j : Fin n) :
    x j ^ 2 = 1 := by rw [sq, h.entry_mul_self]

theorem IsPmOneSeq.neg {n : ℕ} {x : Fin n → ℤ} (h : IsPmOneSeq x) : IsPmOneSeq (-x) :=
  fun j ↦ by rcases h j with h1 | h1 <;> simp [h1]

theorem IsPmOneSeq.comp {m n : ℕ} {x : Fin n → ℤ} (h : IsPmOneSeq x) (f : Fin m → Fin n) :
    IsPmOneSeq (x ∘ f) := fun j ↦ h (f j)

/-- A row-circulant matrix is `{±1}`-valued iff its defining row is a `{±1}`-sequence. -/
theorem isPmOne_rowCirculant_iff {n : ℕ} {x : Fin n → ℤ} :
    (rowCirculant x).IsPmOne ↔ IsPmOneSeq x := by
  rw [isPmOne_iff, isPmOneSeq_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ j ↦ Fin.elim0 j, fun _ i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn.ne'⟩
    exact ⟨fun h j ↦ by simpa [rowCirculant_apply] using h 0 j, fun h i j ↦ h (j - i)⟩

/-- A sequence `a : Fin n → ℤ` is a skew sequence if `rowCirculant a` is of skew type. -/
def IsSkewSeq {n : ℕ} (a : Fin n → ℤ) : Prop := IsSkewType (rowCirculant a)

theorem isSkewSeq_def {n : ℕ} (a : Fin n → ℤ) : IsSkewSeq a = IsSkewType (rowCirculant a) := by
  rfl

theorem IsSkewSeq.isSkewType {n : ℕ} {a : Fin n → ℤ} (h : IsSkewSeq a) :
    IsSkewType (rowCirculant a) := by exact h

/-- A sequence `b : Fin n → ℤ` is a symmetric sequence if `rowCirculant b` is symmetric. -/
def IsSymmSeq {n : ℕ} (b : Fin n → ℤ) : Prop := (rowCirculant b).IsSymm

theorem isSymmSeq_def {n : ℕ} (b : Fin n → ℤ) : IsSymmSeq b = (rowCirculant b).IsSymm := by rfl

theorem IsSymmSeq.isSymm {n : ℕ} {b : Fin n → ℤ} (h : IsSymmSeq b) :
    (rowCirculant b).IsSymm := by exact h

/-- Four sequences `a, b, c, d : Fin n → ℤ` are the defining rows of a quadruple of circulant
good matrices if they are `{±1}`-sequences, `a` is skew, `b, c, d` are symmetric, and the sum of
Gram / square matrices of their row-circulants equals `(4 * n) • 1`. -/
def IsGoodDefiningRows {n : ℕ} (a b c d : Fin n → ℤ) : Prop :=
  IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d ∧
    IsSkewSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
    rowCirculant a * (rowCirculant a)ᵀ + rowCirculant b ^ 2 + rowCirculant c ^ 2 +
      rowCirculant d ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)

theorem isGoodDefiningRows_def {n : ℕ} (a b c d : Fin n → ℤ) :
    IsGoodDefiningRows a b c d =
      (IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d ∧
        IsSkewSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
        rowCirculant a * (rowCirculant a)ᵀ + rowCirculant b ^ 2 + rowCirculant c ^ 2 +
          rowCirculant d ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by rfl

theorem isGoodDefiningRows_iff {n : ℕ} {a b c d : Fin n → ℤ} :
    IsGoodDefiningRows a b c d ↔
      IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d ∧
        IsSkewSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
        rowCirculant a * (rowCirculant a)ᵀ + rowCirculant b ^ 2 + rowCirculant c ^ 2 +
          rowCirculant d ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by rfl

theorem IsGoodDefiningRows.isPmOneSeq_first {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsPmOneSeq a := by exact h.1
theorem IsGoodDefiningRows.isPmOneSeq_second {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsPmOneSeq b := by exact h.2.1
theorem IsGoodDefiningRows.isPmOneSeq_third {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsPmOneSeq c := by exact h.2.2.1
theorem IsGoodDefiningRows.isPmOneSeq_fourth {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsPmOneSeq d := by exact h.2.2.2.1
theorem IsGoodDefiningRows.isSkewSeq_first {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsSkewSeq a := by exact h.2.2.2.2.1
theorem IsGoodDefiningRows.isSymmSeq_second {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsSymmSeq b := by exact h.2.2.2.2.2.1
theorem IsGoodDefiningRows.isSymmSeq_third {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsSymmSeq c := by exact h.2.2.2.2.2.2.1
theorem IsGoodDefiningRows.isSymmSeq_fourth {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsSymmSeq d := by exact h.2.2.2.2.2.2.2.1
theorem IsGoodDefiningRows.sum_sq_eq {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) :
    rowCirculant a * (rowCirculant a)ᵀ + rowCirculant b ^ 2 + rowCirculant c ^ 2 +
      rowCirculant d ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  exact h.2.2.2.2.2.2.2.2

/-- Row-circulant matrices generated by `a, b, c, d` form a circulant good quadruple if and only
if `a, b, c, d` satisfy `IsGoodDefiningRows`. -/
@[simp, grind =]
theorem isCirculantGood_rowCirculant_iff {n : ℕ} {a b c d : Fin n → ℤ} :
    IsCirculantGood (rowCirculant a) (rowCirculant b) (rowCirculant c) (rowCirculant d) ↔
      IsGoodDefiningRows a b c d := by
  rw [isCirculantGood_iff, isGoodDefiningRows_iff, isPmOne_rowCirculant_iff,
    isPmOne_rowCirculant_iff, isPmOne_rowCirculant_iff, isPmOne_rowCirculant_iff,
    isSkewSeq_def, isSymmSeq_def, isSymmSeq_def, isSymmSeq_def]
  exact ⟨fun h ↦ h.2.2.2.2,
    fun h ↦ ⟨isRowCirculant_rowCirculant a, isRowCirculant_rowCirculant b,
      isRowCirculant_rowCirculant c, isRowCirculant_rowCirculant d, h⟩⟩

/-- Every quadruple of good defining rows generates a circulant good quadruple. -/
theorem IsGoodDefiningRows.isCirculantGood {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) :
    IsCirculantGood (rowCirculant a) (rowCirculant b) (rowCirculant c) (rowCirculant d) :=
  isCirculantGood_rowCirculant_iff.mpr h

/-- Every quadruple of good defining rows of order `n` produces a skew Hadamard matrix of order
`4 * n` via `williamsonMatrix`. -/
theorem IsGoodDefiningRows.isSkewHadamard_williamsonMatrix {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) :
    (williamsonMatrix (rowCirculant a) (reverseRows (rowCirculant b))
      (reverseRows (rowCirculant c)) (reverseRows (rowCirculant d))).IsSkewHadamard :=
  h.isCirculantGood.isSkewHadamard_williamsonMatrix

/-- Sum of entries (`\mathrm{sum}(X)`) of a sequence `x : Fin n → ℤ`. -/
@[expose] def seqRowSum {n : ℕ} (x : Fin n → ℤ) : ℤ := ∑ j : Fin n, x j

theorem seqRowSum_def {n : ℕ} (x : Fin n → ℤ) : seqRowSum x = ∑ j : Fin n, x j := rfl

@[simp, grind =]
theorem seqRowSum_neg {n : ℕ} (x : Fin n → ℤ) : seqRowSum (-x) = -seqRowSum x := by
  simp [seqRowSum_def, Finset.sum_neg_distrib]

/-- Entrywise characterization of skew sequences of positive length: `a 0 = 1` and
`a j = -a (-j)` for every nonzero index `j : Fin n`. -/
@[simp, grind =]
theorem isSkewSeq_iff {n : ℕ} [NeZero n] {a : Fin n → ℤ} :
    IsSkewSeq a ↔ a 0 = 1 ∧ ∀ j : Fin n, j ≠ 0 → a j = -a (-j) := by
  rw [isSkewSeq_def, isSkewType_iff]
  constructor
  · rintro ⟨hd, hoff⟩
    exact ⟨by simpa [rowCirculant_apply] using hd 0,
      fun j hj ↦ by simpa [rowCirculant_apply] using hoff 0 j hj.symm⟩
  · rintro ⟨h0, hoff⟩
    refine ⟨fun i ↦ by simp [rowCirculant_apply, h0], fun i j hij ↦ ?_⟩
    simpa [rowCirculant_apply, neg_sub] using hoff (j - i) (sub_ne_zero.mpr hij.symm)

/-- Entrywise characterization of symmetric sequences of positive length: `b (-j) = b j` for all
`j : Fin n`. -/
@[simp, grind =]
theorem isSymmSeq_iff {n : ℕ} [NeZero n] {b : Fin n → ℤ} :
    IsSymmSeq b ↔ ∀ j : Fin n, b (-j) = b j := by
  rw [isSymmSeq_def, IsSymm.ext_iff]
  exact ⟨fun h j ↦ by simpa [rowCirculant_apply] using h 0 j,
    fun h i j ↦ by simpa [rowCirculant_apply, neg_sub] using h (j - i)⟩

/-- Negating a symmetric sequence preserves symmetry. -/
theorem IsSymmSeq.neg {n : ℕ} {b : Fin n → ℤ} (h : IsSymmSeq b) : IsSymmSeq (-b) := by
  rw [isSymmSeq_def, rowCirculant_neg, IsSymm, transpose_neg, h.eq]

/-- Negating the second defining row preserves `IsGoodDefiningRows`. -/
theorem IsGoodDefiningRows.neg_second {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsGoodDefiningRows a (-b) c d := by
  rw [isGoodDefiningRows_iff] at h ⊢
  refine ⟨h.1, h.2.1.neg, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.neg,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_⟩
  rw [rowCirculant_neg, neg_sq]
  exact h.2.2.2.2.2.2.2.2

/-- Negating the third defining row preserves `IsGoodDefiningRows`. -/
theorem IsGoodDefiningRows.neg_third {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsGoodDefiningRows a b (-c) d := by
  rw [isGoodDefiningRows_iff] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1.neg, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1.neg, h.2.2.2.2.2.2.2.1, ?_⟩
  rw [rowCirculant_neg, neg_sq]
  exact h.2.2.2.2.2.2.2.2

/-- Negating the fourth defining row preserves `IsGoodDefiningRows`. -/
theorem IsGoodDefiningRows.neg_fourth {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : IsGoodDefiningRows a b c (-d) := by
  rw [isGoodDefiningRows_iff] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.neg, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1.neg, ?_⟩
  rw [rowCirculant_neg, neg_sq]
  exact h.2.2.2.2.2.2.2.2

private lemma fin_neg_mk_of_pos {n : ℕ} [NeZero n] {i : ℕ} (hi : i < n) (hi1 : 1 ≤ i) :
    -(⟨i, hi⟩ : Fin n) = ⟨n - i, by omega⟩ := by
  apply neg_eq_iff_add_eq_zero.mpr
  ext
  rw [Fin.val_add, Fin.val_zero, show i + (n - i) = n by omega, Nat.mod_self]

/-- Half-range characterization of skew sequences of odd length `n`: `a 0 = 1` and
`a i = -a (n - i)` for all `1 ≤ i < n / 2` (`2 * i < n`). -/
theorem isSkewSeq_iff_half {n : ℕ} (hn : Odd n) {a : Fin n → ℤ} :
    IsSkewSeq a ↔
      a ⟨0, hn.pos⟩ = 1 ∧
        ∀ (i : ℕ) (hi : i < n) (hi1 : 1 ≤ i), 2 * i < n →
          a ⟨i, hi⟩ = -a ⟨n - i, by omega⟩ := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hzero : (⟨0, hn.pos⟩ : Fin n) = 0 := rfl
  rw [isSkewSeq_iff, hzero]
  refine and_congr_right fun _ ↦ ⟨fun h i hi hi1 _ ↦ ?_, fun h j hj ↦ ?_⟩
  · have hne : (⟨i, hi⟩ : Fin n) ≠ 0 := fun heq ↦ by
      have hval : i = 0 := congrArg Fin.val heq
      omega
    rw [h ⟨i, hi⟩ hne, fin_neg_mk_of_pos hi hi1]
  · obtain ⟨i, hi⟩ := j
    have hi1 : 1 ≤ i := by
      have : i ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      omega
    rw [fin_neg_mk_of_pos hi hi1]
    have hnot : 2 * i ≠ n := by obtain ⟨m, rfl⟩ := hn; omega
    rcases lt_or_gt_of_ne hnot with hlt | hgt
    · exact h i hi hi1 hlt
    · have hsub := h (n - i) (by omega) (by omega) (by omega)
      have hni : (⟨n - (n - i), by omega⟩ : Fin n) = ⟨i, hi⟩ := by ext; dsimp; omega
      rw [hni] at hsub; omega

/-- Half-range characterization of symmetric sequences of odd length `n`: `b i = b (n - i)` for
all `1 ≤ i < n / 2` (`2 * i < n`). -/
theorem isSymmSeq_iff_half {n : ℕ} (hn : Odd n) {b : Fin n → ℤ} :
    IsSymmSeq b ↔
      ∀ (i : ℕ) (hi : i < n) (hi1 : 1 ≤ i), 2 * i < n →
        b ⟨i, hi⟩ = b ⟨n - i, by omega⟩ := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rw [isSymmSeq_iff]
  constructor
  · intro h i hi hi1 _
    rw [← fin_neg_mk_of_pos hi hi1, h]
  · intro h ⟨i, hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · have h0 : (⟨0, hi⟩ : Fin n) = 0 := rfl
      simp [h0]
    · rw [fin_neg_mk_of_pos hi hi_pos]
      have hnot : 2 * i ≠ n := by obtain ⟨m, rfl⟩ := hn; omega
      rcases lt_or_gt_of_ne hnot with hlt | hgt
      · exact (h i hi hi_pos hlt).symm
      · have hsub := h (n - i) (by omega) (by omega) (by omega)
        have hni : (⟨n - (n - i), by omega⟩ : Fin n) = ⟨i, hi⟩ := by ext; dsimp; omega
        rwa [hni] at hsub

/-- Parity obstruction: every skew `{±1}`-sequence of positive length `n` has odd length `n`. -/
theorem IsSkewSeq.odd_of_isPmOneSeq {n : ℕ} [NeZero n] {a : Fin n → ℤ}
    (hpm : IsPmOneSeq a) (hsk : IsSkewSeq a) : Odd n := by
  by_contra hnot
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
  have hn_pos : 0 < n := NeZero.pos n
  let k : Fin n := ⟨m, by omega⟩
  have hk_ne : k ≠ 0 := fun hk0 ↦ by have : m = 0 := congrArg Fin.val hk0; omega
  have hk_neg : -k = k := by
    apply neg_eq_iff_add_eq_zero.mpr
    ext; rw [Fin.val_add, Fin.val_zero]; dsimp [k]; rw [← hm, Nat.mod_self]
  have hak := (isSkewSeq_iff.mp hsk).2 k hk_ne
  rw [hk_neg] at hak
  rcases hpm k with h1 | h1 <;> omega

/-- Every quadruple of good defining rows of positive order `n` has odd order `n`. -/
theorem IsGoodDefiningRows.odd {n : ℕ} [NeZero n] {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) : Odd n :=
  h.isSkewSeq_first.odd_of_isPmOneSeq h.isPmOneSeq_first

/-- Every skew sequence of odd length `n` has entry sum equal to `1`. -/
theorem IsSkewSeq.seqRowSum_eq_one {n : ℕ} (hn : Odd n) {a : Fin n → ℤ}
    (hsk : IsSkewSeq a) : seqRowSum a = 1 := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨h0, hoff⟩ := isSkewSeq_iff.mp hsk
  have hneg : ∑ j : Fin n, a (-j) = seqRowSum a :=
    Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun _ ↦ rfl
  have htwo : 2 * seqRowSum a = ∑ j : Fin n, (a j + a (-j)) := by
    rw [Finset.sum_add_distrib, hneg, ← seqRowSum_def, two_mul]
  have hsum : ∑ j : Fin n, (a j + a (-j)) = 2 := by
    rw [Finset.sum_eq_single (0 : Fin n)]
    · simp [h0]
    · intro j _ hj; rw [hoff j hj, neg_add_cancel]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  omega

/-- Normalized search space of candidate defining-row quadruples of odd order `n`: `{±1}`-sequences
`(a, b, c, d)` with `a` skew, `b, c, d` symmetric, and `b 0 = c 0 = d 0 = 1`. -/
def IsNormalizedSearchQuadruple {n : ℕ} (hn : Odd n) (a b c d : Fin n → ℤ) : Prop :=
  IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d ∧
    IsSkewSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
    b ⟨0, hn.pos⟩ = 1 ∧ c ⟨0, hn.pos⟩ = 1 ∧ d ⟨0, hn.pos⟩ = 1

theorem isNormalizedSearchQuadruple_def {n : ℕ} (hn : Odd n) (a b c d : Fin n → ℤ) :
    IsNormalizedSearchQuadruple hn a b c d =
      (IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d ∧
        IsSkewSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
        b ⟨0, hn.pos⟩ = 1 ∧ c ⟨0, hn.pos⟩ = 1 ∧ d ⟨0, hn.pos⟩ = 1) := by rfl

@[simp, grind =]
theorem isNormalizedSearchQuadruple_iff {n : ℕ} {hn : Odd n} {a b c d : Fin n → ℤ} :
    IsNormalizedSearchQuadruple hn a b c d ↔
      IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d ∧
        IsSkewSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
        b ⟨0, hn.pos⟩ = 1 ∧ c ⟨0, hn.pos⟩ = 1 ∧ d ⟨0, hn.pos⟩ = 1 := by rfl

private def pmOneOfBool (b : Bool) : ℤ := if b then 1 else -1

private lemma pmOneOfBool_or (b : Bool) : pmOneOfBool b = 1 ∨ pmOneOfBool b = -1 := by
  cases b <;> simp [pmOneOfBool]

private lemma neg_pmOneOfBool_or (b : Bool) : -pmOneOfBool b = 1 ∨ -pmOneOfBool b = -1 := by
  cases b <;> simp [pmOneOfBool]

private lemma pmOneOfBool_decide {x : ℤ} (hx : x = 1 ∨ x = -1) :
    pmOneOfBool (decide (x = 1)) = x := by rcases hx with rfl | rfl <;> rfl

private lemma decide_pmOneOfBool (b : Bool) : decide (pmOneOfBool b = 1) = b := by
  cases b <;> rfl

private def skewSeqEquivBool {n : ℕ} (hn : Odd n) :
    { a : Fin n → ℤ // IsPmOneSeq a ∧ IsSkewSeq a } ≃ (Fin (n / 2) → Bool) where
  toFun a k := decide (a.1 ⟨k.val + 1, by obtain ⟨m, rfl⟩ := hn; omega⟩ = 1)
  invFun f := ⟨fun j ↦
      if hj0 : j.val = 0 then 1
      else if hj : j.val ≤ n / 2 then pmOneOfBool (f ⟨j.val - 1, by omega⟩)
      else -pmOneOfBool (f ⟨n - j.val - 1, by obtain ⟨m, rfl⟩ := hn; omega⟩), by
    have h2 : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
    refine ⟨fun j ↦ ?_, (isSkewSeq_iff_half hn).mpr ⟨by simp, fun i hi hi1 h2i ↦ ?_⟩⟩
    · dsimp only; split_ifs; exacts [Or.inl rfl, pmOneOfBool_or _, neg_pmOneOfBool_or _]
    · have hi_le : i ≤ n / 2 := by omega
      have hni_gt : ¬ (n - i ≤ n / 2) := by omega
      have hidx : (⟨n - (n - i) - 1, by omega⟩ : Fin (n / 2)) = ⟨i - 1, by omega⟩ := by
        ext; dsimp; omega
      simp [show i ≠ 0 by omega, hi_le, show n - i ≠ 0 by omega, hni_gt, hidx]⟩
  left_inv := by
    rintro ⟨a, hpm, hsk⟩
    have h2 : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
    obtain ⟨h0, hhalf⟩ := (isSkewSeq_iff_half hn).mp hsk
    ext ⟨j, hj⟩; dsimp only
    split_ifs with hj0 hjle
    · subst hj0; exact h0.symm
    · have hk : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, hj⟩ := by ext; dsimp; omega
      rw [hk, pmOneOfBool_decide (hpm ⟨j, hj⟩)]
    · have hk : (⟨n - j - 1 + 1, by omega⟩ : Fin n) = ⟨n - j, by omega⟩ := by
        ext; dsimp; omega
      rw [hk, pmOneOfBool_decide (hpm ⟨n - j, by omega⟩)]
      have hrel := hhalf (n - j) (by omega) (by omega) (by omega)
      have hnj : (⟨n - (n - j), by omega⟩ : Fin n) = ⟨j, hj⟩ := by ext; dsimp; omega
      rw [hnj] at hrel; omega
  right_inv f := by
    have h2 : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
    ext ⟨k, hk⟩; simp [show k + 1 ≤ n / 2 by omega, decide_pmOneOfBool]

private def symmSeqEquivBool {n : ℕ} (hn : Odd n) :
    { b : Fin n → ℤ // IsPmOneSeq b ∧ IsSymmSeq b ∧ b ⟨0, hn.pos⟩ = 1 } ≃
      (Fin (n / 2) → Bool) where
  toFun b k := decide (b.1 ⟨k.val + 1, by obtain ⟨m, rfl⟩ := hn; omega⟩ = 1)
  invFun f := ⟨fun j ↦
      if hj0 : j.val = 0 then 1
      else if hj : j.val ≤ n / 2 then pmOneOfBool (f ⟨j.val - 1, by omega⟩)
      else pmOneOfBool (f ⟨n - j.val - 1, by obtain ⟨m, rfl⟩ := hn; omega⟩), by
    have h2 : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
    refine ⟨fun j ↦ ?_, (isSymmSeq_iff_half hn).mpr fun i hi hi1 h2i ↦ ?_, by simp⟩
    · dsimp only; split_ifs; exacts [Or.inl rfl, pmOneOfBool_or _, pmOneOfBool_or _]
    · have hi_le : i ≤ n / 2 := by omega
      have hni_gt : ¬ (n - i ≤ n / 2) := by omega
      have hidx : (⟨n - (n - i) - 1, by omega⟩ : Fin (n / 2)) = ⟨i - 1, by omega⟩ := by
        ext; dsimp; omega
      simp [show i ≠ 0 by omega, hi_le, show n - i ≠ 0 by omega, hni_gt, hidx]⟩
  left_inv := by
    rintro ⟨b, hpm, hsym, hb0⟩
    have h2 : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
    have hhalf := (isSymmSeq_iff_half hn).mp hsym
    ext ⟨j, hj⟩; dsimp only
    split_ifs with hj0 hjle
    · subst hj0; exact hb0.symm
    · have hk : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, hj⟩ := by ext; dsimp; omega
      rw [hk, pmOneOfBool_decide (hpm ⟨j, hj⟩)]
    · have hk : (⟨n - j - 1 + 1, by omega⟩ : Fin n) = ⟨n - j, by omega⟩ := by
        ext; dsimp; omega
      rw [hk, pmOneOfBool_decide (hpm ⟨n - j, by omega⟩)]
      have hrel := hhalf (n - j) (by omega) (by omega) (by omega)
      have hnj : (⟨n - (n - j), by omega⟩ : Fin n) = ⟨j, hj⟩ := by ext; dsimp; omega
      rwa [hnj] at hrel
  right_inv f := by
    have h2 : 2 * (n / 2) + 1 = n := by obtain ⟨m, rfl⟩ := hn; omega
    ext ⟨k, hk⟩; simp [show k + 1 ≤ n / 2 by omega, decide_pmOneOfBool]

/-- For any odd order `n`, the normalized search space of candidate defining-row quadruples
`(a, b, c, d)` has exact cardinality `2 ^ (4 * (n / 2))`. -/
theorem card_isNormalizedSearchQuadruple {n : ℕ} (hn : Odd n) :
    Nat.card { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
      IsNormalizedSearchQuadruple hn q.1 q.2.1 q.2.2.1 q.2.2.2 } = 2 ^ (4 * (n / 2)) := by
  let eSplit :
      { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
        IsNormalizedSearchQuadruple hn q.1 q.2.1 q.2.2.1 q.2.2.2 } ≃
      { a : Fin n → ℤ // IsPmOneSeq a ∧ IsSkewSeq a } ×
        { b : Fin n → ℤ // IsPmOneSeq b ∧ IsSymmSeq b ∧ b ⟨0, hn.pos⟩ = 1 } ×
        { c : Fin n → ℤ // IsPmOneSeq c ∧ IsSymmSeq c ∧ c ⟨0, hn.pos⟩ = 1 } ×
        { d : Fin n → ℤ // IsPmOneSeq d ∧ IsSymmSeq d ∧ d ⟨0, hn.pos⟩ = 1 } :=
    { toFun := fun ⟨⟨a, b, c, d⟩, h⟩ ↦
        (⟨a, h.1, h.2.2.2.2.1⟩,
         ⟨b, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩,
         ⟨c, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩,
         ⟨d, h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩)
      invFun := fun ⟨a, b, c, d⟩ ↦
        ⟨(a.1, b.1, c.1, d.1), a.2.1, b.2.1, c.2.1, d.2.1,
          a.2.2, b.2.2.1, c.2.2.1, d.2.2.1, b.2.2.2, c.2.2.2, d.2.2.2⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hcard1 : Nat.card (Fin (n / 2) → Bool) = 2 ^ (n / 2) := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr eSplit]
  simp only [Nat.card_prod, Nat.card_congr (skewSeqEquivBool hn),
    Nat.card_congr (symmSeqEquivBool hn), hcard1, ← pow_add]
  ring_nf

/-- For any odd order `n`, the normalized search space of candidate defining-row quadruples has
cardinality `4 ^ (n - 1)`, agreeing with `2 ^ (4 * (n / 2))`. -/
theorem card_isNormalizedSearchQuadruple_eq_four_pow {n : ℕ} (hn : Odd n) :
    Nat.card { q : (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) //
      IsNormalizedSearchQuadruple hn q.1 q.2.1 q.2.2.1 q.2.2.2 } = 4 ^ (n - 1) := by
  rw [card_isNormalizedSearchQuadruple hn]
  obtain ⟨m, rfl⟩ := hn
  rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - 1 = 2 * m by omega,
    show 4 * m = 2 * (2 * m) by ring, pow_mul]
  rfl

end DefiningRows

/-! ### Periodic autocorrelation (`seqPAF`) -/

section PAF

/-- Periodic autocorrelation function (`\mathrm{PAF}_X(k)`) of an integer sequence
`x : Fin n → ℤ` of positive length `n` at integer lag `k`. -/
@[expose] def seqPAF {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) : ℤ :=
  ∑ j : Fin n, x j * x ⟨((j.val : ℤ) + k).natMod n, Int.natMod_lt (NeZero.ne n)⟩

theorem seqPAF_def {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    seqPAF x k =
      ∑ j : Fin n, x j * x ⟨((j.val : ℤ) + k).natMod n, Int.natMod_lt (NeZero.ne n)⟩ := rfl

/-- At a natural-number lag `k : ℕ`, `seqPAF x (k : ℤ)` reduces to the modular sum
`∑ j : Fin n, x j * x ((j + k) % n)`. -/
@[simp, grind =]
theorem seqPAF_natCast {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℕ) :
    seqPAF x (k : ℤ) =
      ∑ j : Fin n, x j * x ⟨(j.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rw [seqPAF_def]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun idx ↦ x j * x idx) (Fin.ext ?_)
  dsimp only
  rw [Int.natMod, ← Nat.cast_add, ← Int.natCast_emod, Int.toNat_natCast]

/-- At the lag `k.val` of `k : Fin n`, `seqPAF x k.val` equals `∑ j : Fin n, x j * x (j + k)`. -/
theorem seqPAF_fin_val {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : Fin n) :
    seqPAF x (k.val : ℤ) = ∑ j : Fin n, x j * x (j + k) := by
  rw [seqPAF_natCast]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (fun idx ↦ x j * x idx) (Fin.ext (Fin.val_add j k).symm)

/-- At lag `0`, `seqPAF x 0` equals the sum of squares of entries of `x`. -/
theorem seqPAF_zero {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    seqPAF x 0 = ∑ j : Fin n, x j ^ 2 := by
  simpa [sq, zero_add, Nat.mod_eq_of_lt] using seqPAF_fin_val x 0

/-- For any `{±1}`-sequence `x` of positive length `n`, `seqPAF x 0 = n`. -/
theorem IsPmOneSeq.seqPAF_zero {n : ℕ} [NeZero n] {x : Fin n → ℤ} (h : IsPmOneSeq x) :
    seqPAF x 0 = n := by
  rw [Papers.arxiv_1811_05094.seqPAF_zero]; simp [h.entry_sq]

/-- Periodicity of `seqPAF` modulo `n`: `seqPAF x (k % n) = seqPAF x k`. -/
theorem seqPAF_emod {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    seqPAF x (k % (n : ℤ)) = seqPAF x k := by
  rw [seqPAF_def, seqPAF_def]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun idx ↦ x j * x idx) (Fin.ext ?_)
  simp [Int.natMod, Int.add_emod]

/-- Negating a sequence leaves all `seqPAF` values unchanged. -/
@[simp, grind =]
theorem seqPAF_neg_seq {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    seqPAF (-x) k = seqPAF x k := by simp [seqPAF_def]

/-- Evenness of `seqPAF` in the lag argument: `seqPAF x (-k) = seqPAF x k`. -/
theorem seqPAF_neg {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    seqPAF x (-k) = seqPAF x k := by
  have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let r : Fin n := ⟨k.natMod n, Int.natMod_lt (NeZero.ne n)⟩
  let nr : Fin n := ⟨(-k).natMod n, Int.natMod_lt (NeZero.ne n)⟩
  have hk_mod : k % (n : ℤ) = (r.val : ℤ) := by
    simp [r, Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k hn_pos.ne')]
  have hnk_mod : (-k) % (n : ℤ) = (nr.val : ℤ) := by
    simp [nr, Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg (-k) hn_pos.ne')]
  have hr : seqPAF x k = ∑ j : Fin n, x j * x (j + r) := by
    rw [← seqPAF_emod, hk_mod, seqPAF_fin_val]
  have hnr : seqPAF x (-k) = ∑ j : Fin n, x j * x (j + nr) := by
    rw [← seqPAF_emod, hnk_mod, seqPAF_fin_val]
  have hsum0 : r + nr = 0 := by
    ext
    rw [Fin.val_add, Fin.val_zero]
    have hmod0 : ((r.val + nr.val : ℕ) : ℤ) % (n : ℤ) = 0 := by
      rw [Nat.cast_add, ← hk_mod, ← hnk_mod, ← Int.add_emod, add_neg_cancel, Int.zero_emod]
    exact_mod_cast hmod0
  rw [hnr, eq_neg_of_add_eq_zero_right hsum0, hr]
  refine Fintype.sum_equiv (Equiv.addRight (-r)) _ _ fun j ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [neg_add_cancel_right, mul_comm]

/-- Entry formula for the Gram matrix of a row-circulant matrix: the `(i, j)`-entry of
`rowCirculant x * (rowCirculant x)ᵀ` equals `seqPAF x ((j - i).val)`. -/
theorem rowCirculant_mul_transpose_apply {n : ℕ} [NeZero n] (x : Fin n → ℤ) (i j : Fin n) :
    (rowCirculant x * (rowCirculant x)ᵀ) i j = seqPAF x ((j - i : Fin n).val : ℤ) := by
  rw [Matrix.mul_apply, seqPAF_fin_val]
  refine Fintype.sum_equiv (Equiv.addRight (-j)) _ _ fun r ↦ ?_
  simp only [Equiv.coe_addRight, transpose_apply, rowCirculant_apply]
  rw [mul_comm]
  congr 1 <;> (congr 1; abel)

/-- For a symmetric sequence `b`, the `(i, j)`-entry of `rowCirculant b ^ 2` equals
`seqPAF b ((j - i).val)`. -/
theorem IsSymmSeq.rowCirculant_sq_apply {n : ℕ} [NeZero n] {b : Fin n → ℤ}
    (hb : IsSymmSeq b) (i j : Fin n) :
    (rowCirculant b ^ 2) i j = seqPAF b ((j - i : Fin n).val : ℤ) := by
  have hsq : rowCirculant b ^ 2 = rowCirculant b * (rowCirculant b)ᵀ := by rw [sq, hb.eq]
  rw [hsq, rowCirculant_mul_transpose_apply]

/-- PAF characterization of good defining rows of positive order `n`: four sequences `a, b, c, d`
form good defining rows if and only if they are `{±1}`-sequences with `a` skew and `b, c, d`
symmetric whose `seqPAF` sum equals `4 * n` at lag `0` and `0` at every nonzero lag `k : Fin n`. -/
theorem isGoodDefiningRows_iff_seqPAF {n : ℕ} [NeZero n] {a b c d : Fin n → ℤ} :
    IsGoodDefiningRows a b c d ↔
      IsPmOneSeq a ∧ IsPmOneSeq b ∧ IsPmOneSeq c ∧ IsPmOneSeq d ∧
        IsSkewSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
        ∀ k : Fin n, seqPAF a k.val + seqPAF b k.val + seqPAF c k.val + seqPAF d k.val =
          if k.val = 0 then 4 * (n : ℤ) else 0 := by
  rw [isGoodDefiningRows_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hb ↦
    and_congr_right fun hc ↦ and_congr_right fun hd ↦ ?_
  constructor
  · intro hmat k
    have hk := congrFun (congrFun hmat 0) k
    simp only [Matrix.add_apply, rowCirculant_mul_transpose_apply, hb.rowCirculant_sq_apply,
      hc.rowCirculant_sq_apply, hd.rowCirculant_sq_apply, sub_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hk
    have h0 : (0 = k) ↔ k.val = 0 := ⟨fun h ↦ by subst h; rfl, fun h ↦ (Fin.ext h).symm⟩
    simpa [h0] using hk
  · intro hpaf
    ext i j
    simp only [Matrix.add_apply, rowCirculant_mul_transpose_apply, hb.rowCirculant_sq_apply,
      hc.rowCirculant_sq_apply, hd.rowCirculant_sq_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hpaf (j - i)]
    have hij : ((j - i).val = 0) ↔ i = j :=
      ⟨fun h ↦ (sub_eq_zero.mp (Fin.ext h)).symm, fun h ↦ by subst h; simp⟩
    simp [hij]

end PAF

end Papers.arxiv_1811_05094
