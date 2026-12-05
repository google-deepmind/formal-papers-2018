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

public import Papers.arxiv_1811_05094.SpectralFiltering

/-!
# Compression of Good Sequences, Spectral Theorem 6, and Compressed PAF

This module formalizes `d`-compression and `3`-compression of defining-row sequences, the
bridge to `ZMod.cyclicPeriodize`, preservation of entry bounds (`{±1, ±3}`), row sums,
symmetry, and skew-type structure, **Theorem 6**, and the Section 4 (Optimizations) compressed
periodic autocorrelation (`seqPAF`) characterization from Bright, Đoković, Kotsireas, and Ganesh
(`arXiv:1811.05094v1`).

## Main declarations

1. **Sequence compression (`compressSeq`, `threeCompress`)**:
   - `compressSeq`, `threeCompress`: periodic stride sums of length `n / d` and `n / 3`.
   - `threeCompress_mem`: entries of `threeCompress x` lie in `{-3, -1, 1, 3}` for `{±1}`-inputs.
   - `seqRowSum_compressSeq`, `seqRowSum_threeCompress`: compression preserves row sums.
   - `isSymm_rowCirculant_compressSeq`, `isSkewType_rowCirculant_compressSeq`,
     `isSymm_rowCirculant_threeCompress`, `isSkewType_rowCirculant_threeCompress`: compression
     preserves symmetry (for any divisor `d ∣ n`, `0 < d`) and skew type (for odd `d ∣ n`).
2. **Spectral compression theorem (Theorem 6)**:
   - `toZModInt_compressSeq_eq_cyclicPeriodize`: identification with `ZMod.cyclicPeriodize`.
   - `seqPSD_compressSeq`, `seqPSD_threeCompress`: `seqPSD (compressSeq d x) k = seqPSD x (d * k)`
     proved via `ZMod.dft_cyclicPeriodize`.
   - `IsGoodDefiningRows.sum_seqPSD_compressSeq_eq` and
     `IsGoodDefiningRows.sum_seqPSD_threeCompress_eq` (**Theorem 6**):
     `seqPSD a' k + seqPSD b' k + seqPSD c' k + seqPSD d' k = 4 * n` for all `k : ℤ`.
   - `IsGoodDefiningRows.sum_seqPSD_threeCompress_le`: compressed subset PSD filtering bound.
3. **Section 4 (Optimizations) compressed PAF characterization**:
   - `IsGoodDefiningRows.sum_seqPAF_threeCompress_eq`: for `n = 3 * m` (`0 < m`), the sum of
     `seqPAF` of 3-compressed good defining rows is `4 * n` at lag `0` and `0` for `0 < k < m`.
   - `IsGoodDefiningRows.sum_seqPAF_threeCompress_mul_eq`: at lags `k = r * m` (such as `m` and
     `2 * m`), the compressed PAF sum equals `4 * n` (nonzero for `0 < n`).

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`), Section 2 and Section 4 (Optimizations):
  - Lines 358–364 (`3`-compression and `{±1, ±3}` entry range): `compressSeq`, `threeCompress`,
    `threeCompress_mem`.
  - Lines 369–375, Theorem 6: `seqPSD_compressSeq`, `seqPSD_threeCompress`,
    `IsGoodDefiningRows.sum_seqPSD_compressSeq_eq`,
    `IsGoodDefiningRows.sum_seqPSD_threeCompress_eq`.
  - Lines 833–838 (Section 4 compressed PAF relation):
    `IsGoodDefiningRows.sum_seqPAF_threeCompress_eq`,
    `IsGoodDefiningRows.sum_seqPAF_threeCompress_eq_zero_of_lt`,
    `IsGoodDefiningRows.sum_seqPAF_threeCompress_mul_eq`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Note 3) for the Section 4 (Optimizations) compressed
PAF lag range (`good.tex` lines 836–838): since the `3`-compressed sequences `X'` have length
`m = n / 3`, `seqPAF` is periodic modulo `m`, vanishing for `0 < k < m` and taking the value
`4 * n ≠ 0` at lags `k = r * m`.
-/

public section

namespace Papers.arxiv_1811_05094

open Matrix ZMod
open scoped BigOperators

/-! ### Sequence compression and structural invariants -/

section CompressBasic

/-- `d`-compression of an integer sequence `x : Fin n → ℤ`: sums entries in `d` equally spaced
blocks of stride `n / d`. -/
@[expose] def compressSeq {n : ℕ} (d : ℕ) (x : Fin n → ℤ) : Fin (n / d) → ℤ :=
  fun k ↦ ∑ t : Fin d, x ⟨(k.val + t.val * (n / d)) % n,
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun hn0 ↦ by
      have hk := k.isLt
      simp [hn0] at hk)⟩

theorem compressSeq_def {n : ℕ} (d : ℕ) (x : Fin n → ℤ) :
    compressSeq d x = fun k ↦ ∑ t : Fin d, x ⟨(k.val + t.val * (n / d)) % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun hn0 ↦ by
        have hk := k.isLt
        simp [hn0] at hk)⟩ := rfl

@[simp, grind =]
theorem compressSeq_apply {n : ℕ} (d : ℕ) (x : Fin n → ℤ) (k : Fin (n / d)) :
    compressSeq d x k = ∑ t : Fin d, x ⟨(k.val + t.val * (n / d)) % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun hn0 ↦ by
        have hk := k.isLt
        simp [hn0] at hk)⟩ := rfl

/-- When `d ∣ n`, `k.val + t.val * (n / d) < n`, so `compressSeq` drops `% n`. -/
theorem compressSeq_apply_dvd {n d : ℕ} (hd : d ∣ n) (x : Fin n → ℤ)
    (k : Fin (n / d)) :
    compressSeq d x k = ∑ t : Fin d, x ⟨k.val + t.val * (n / d), by
      have hmul : (t.val + 1) * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ t.isLt
      rw [Nat.mul_div_cancel' hd] at hmul
      have hk := k.isLt
      have hadd : t.val * (n / d) + (n / d) ≤ n := by simpa [Nat.add_mul] using hmul
      omega⟩ := by
  rw [compressSeq_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmul : (t.val + 1) * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ t.isLt
  rw [Nat.mul_div_cancel' hd] at hmul
  have hk := k.isLt
  have hlt : k.val + t.val * (n / d) < n := by
    have hadd : t.val * (n / d) + (n / d) ≤ n := by simpa [Nat.add_mul] using hmul
    omega
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hlt)

/-- `3`-compression of `x : Fin n → ℤ` of length `m = n / 3` with `k`-th entry
`x_k + x_{k + m} + x_{k + 2m}`. -/
@[expose] def threeCompress {n : ℕ} (x : Fin n → ℤ) : Fin (n / 3) → ℤ :=
  fun k ↦ x ⟨k.val, by have := k.isLt; omega⟩ +
    x ⟨k.val + n / 3, by have := k.isLt; omega⟩ +
    x ⟨k.val + 2 * (n / 3), by have := k.isLt; omega⟩

theorem threeCompress_def {n : ℕ} (x : Fin n → ℤ) :
    threeCompress x = fun k ↦ x ⟨k.val, by have := k.isLt; omega⟩ +
      x ⟨k.val + n / 3, by have := k.isLt; omega⟩ +
      x ⟨k.val + 2 * (n / 3), by have := k.isLt; omega⟩ := rfl

@[simp, grind =]
theorem threeCompress_apply {n : ℕ} (x : Fin n → ℤ) (k : Fin (n / 3)) :
    threeCompress x k = x ⟨k.val, by have := k.isLt; omega⟩ +
      x ⟨k.val + n / 3, by have := k.isLt; omega⟩ +
      x ⟨k.val + 2 * (n / 3), by have := k.isLt; omega⟩ := rfl

/-- When `3 ∣ n`, `threeCompress x` agrees with `compressSeq 3 x`. -/
theorem threeCompress_eq_compressSeq {n : ℕ} (hd : 3 ∣ n) (x : Fin n → ℤ) :
    threeCompress x = compressSeq 3 x := by
  ext k
  rw [threeCompress_apply, compressSeq_apply_dvd hd, Fin.sum_univ_three]
  simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul, Fin.val_two]

/-- Negating a sequence commutes with `threeCompress`. -/
@[simp, grind =]
theorem threeCompress_neg {n : ℕ} (x : Fin n → ℤ) :
    threeCompress (-x) = -threeCompress x := by
  ext k
  simp [threeCompress_apply]
  ring

/-- Negating a sequence commutes with `compressSeq d`. -/
@[simp, grind =]
theorem compressSeq_neg {n : ℕ} (d : ℕ) (x : Fin n → ℤ) :
    compressSeq d (-x) = -compressSeq d x := by
  ext k
  simp [compressSeq_apply, Finset.sum_neg_distrib]

/-- For any `{±1}`-sequence `x`, every entry of `threeCompress x` lies in `{-3, -1, 1, 3}`. -/
theorem threeCompress_mem {n : ℕ} {x : Fin n → ℤ} (hx : IsPmOneSeq x) (k : Fin (n / 3)) :
    threeCompress x k = 3 ∨ threeCompress x k = 1 ∨
      threeCompress x k = -1 ∨ threeCompress x k = -3 := by
  rw [threeCompress_apply]
  rcases isPmOneSeq_iff.mp hx ⟨k.val, by have := k.isLt; omega⟩ with h0 | h0 <;>
    rcases isPmOneSeq_iff.mp hx ⟨k.val + n / 3, by have := k.isLt; omega⟩ with h1 | h1 <;>
    rcases isPmOneSeq_iff.mp hx ⟨k.val + 2 * (n / 3), by have := k.isLt; omega⟩ with h2 | h2 <;>
    omega

/-- Compression by any divisor `d ∣ n` preserves the row sum `seqRowSum`. -/
theorem seqRowSum_compressSeq {n d : ℕ} (hd : d ∣ n) (x : Fin n → ℤ) :
    seqRowSum (compressSeq d x) = seqRowSum x := by
  rw [seqRowSum_def, seqRowSum_def]
  simp_rw [compressSeq_apply_dvd hd]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  let e : Fin d × Fin (n / d) ≃ Fin n :=
    finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' hd))
  refine Fintype.sum_equiv e _ _ fun ⟨t, k⟩ ↦ ?_
  congr 1
  apply Fin.ext
  simp [e, finProdFinEquiv, Nat.mul_comm]

/-- `3`-compression preserves the row sum `seqRowSum` whenever `3 ∣ n`. -/
theorem seqRowSum_threeCompress {n : ℕ} (hd : 3 ∣ n) (x : Fin n → ℤ) :
    seqRowSum (threeCompress x) = seqRowSum x := by
  rw [threeCompress_eq_compressSeq hd, seqRowSum_compressSeq hd]

private def strideIdx {n d : ℕ} (hd : d ∣ n) (k : Fin (n / d)) (t : Fin d) : Fin n :=
  ⟨k.val + t.val * (n / d), by
    have hmul : (t.val + 1) * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ t.isLt
    rw [Nat.mul_div_cancel' hd] at hmul
    have hk := k.isLt
    have hadd : t.val * (n / d) + (n / d) ≤ n := by simpa [Nat.add_mul] using hmul
    omega⟩

private lemma compressSeq_eq_sum_strideIdx {n d : ℕ} (hd : d ∣ n) (x : Fin n → ℤ)
    (k : Fin (n / d)) :
    compressSeq d x k = ∑ t : Fin d, x (strideIdx hd k t) :=
  compressSeq_apply_dvd hd x k

private lemma strideIdx_zero_zero {n d : ℕ} [NeZero n] [NeZero (n / d)] [NeZero d]
    (hd : d ∣ n) : strideIdx hd 0 0 = 0 := by
  ext; simp [strideIdx]

private lemma strideIdx_zero_ne_zero {n d : ℕ} [NeZero n] [NeZero (n / d)] [NeZero d]
    (hd : d ∣ n) {t : Fin d} (ht : t ≠ 0) : strideIdx hd 0 t ≠ 0 := by
  intro heq
  have hv : t.val * (n / d) = 0 := by simpa [strideIdx] using congrArg Fin.val heq
  have ht_ne : t.val ≠ 0 := fun h0 ↦ ht (Fin.ext h0)
  have hm_pos : 0 < n / d := NeZero.pos (n / d)
  rcases Nat.mul_eq_zero.mp hv with h1 | h2 <;> omega

private lemma neg_strideIdx_zero {n d : ℕ} [NeZero n] [NeZero (n / d)] [NeZero d]
    (hd : d ∣ n) {t : Fin d} (ht : t ≠ 0) :
    -(strideIdx hd 0 t) = strideIdx hd 0 (-t) := by
  have ht_pos : 1 ≤ t.val := by
    have : t.val ≠ 0 := fun h0 ↦ ht (Fin.ext h0)
    omega
  have hnt_val : (-t).val = d - t.val := by
    have hneg : -t = ⟨d - t.val, by have := t.isLt; omega⟩ := by
      apply neg_eq_iff_add_eq_zero.mpr
      ext
      rw [Fin.val_add, Fin.val_zero,
        show t.val + (d - t.val) = d by have := t.isLt; omega, Nat.mod_self]
    exact congrArg Fin.val hneg
  apply neg_eq_iff_add_eq_zero.mpr
  ext
  rw [Fin.val_add, Fin.val_zero]
  simp only [strideIdx, Fin.val_zero, zero_add, hnt_val]
  have hsum : t.val * (n / d) + (d - t.val) * (n / d) = n := by
    calc t.val * (n / d) + (d - t.val) * (n / d)
        = (t.val + (d - t.val)) * (n / d) := by ring
      _ = d * (n / d) := by rw [show t.val + (d - t.val) = d by have := t.isLt; omega]
      _ = n := Nat.mul_div_cancel' hd
  rw [hsum, Nat.mod_self]

private lemma strideIdx_ne_zero_of_ne_zero {n d : ℕ} [NeZero n] [NeZero (n / d)]
    (hd : d ∣ n) {k : Fin (n / d)} (hk : k ≠ 0) (t : Fin d) :
    strideIdx hd k t ≠ 0 := by
  intro heq
  have hv : k.val + t.val * (n / d) = 0 := congrArg Fin.val heq
  have hk_ne : k.val ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
  omega

private lemma neg_strideIdx_of_ne_zero {n d : ℕ} [NeZero n] [NeZero (n / d)]
    (hd : d ∣ n) {k : Fin (n / d)} (hk : k ≠ 0) (t : Fin d) :
    -(strideIdx hd k t) = strideIdx hd (-k) (Fin.rev t) := by
  have hk1 : 1 ≤ k.val := by
    have : k.val ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
    omega
  have hnk_val : (-k).val = n / d - k.val := by
    have hneg : -k = ⟨n / d - k.val, by have := k.isLt; omega⟩ := by
      apply neg_eq_iff_add_eq_zero.mpr
      ext
      rw [Fin.val_add, Fin.val_zero,
        show k.val + (n / d - k.val) = n / d by have := k.isLt; omega, Nat.mod_self]
    exact congrArg Fin.val hneg
  apply neg_eq_iff_add_eq_zero.mpr
  ext
  rw [Fin.val_add, Fin.val_zero]
  simp only [strideIdx, hnk_val, Fin.val_rev]
  have hd_split : t.val + 1 + (d - (t.val + 1)) = d := by have := t.isLt; omega
  have hk_split : k.val + (n / d - k.val) = n / d := by have := k.isLt; omega
  have hsum : (k.val + t.val * (n / d)) + ((n / d - k.val) + (d - (t.val + 1)) * (n / d)) = n := by
    calc (k.val + t.val * (n / d)) + ((n / d - k.val) + (d - (t.val + 1)) * (n / d))
        = (k.val + (n / d - k.val)) + (t.val + (d - (t.val + 1))) * (n / d) := by ring
      _ = (t.val + 1 + (d - (t.val + 1))) * (n / d) := by rw [hk_split]; ring
      _ = d * (n / d) := by rw [hd_split]
      _ = n := Nat.mul_div_cancel' hd
  rw [hsum, Nat.mod_self]

/-- Compression by a divisor `d ∣ n` preserves row-circulant symmetry. -/
theorem isSymm_rowCirculant_compressSeq {n d : ℕ} (hd : d ∣ n) {x : Fin n → ℤ}
    (hx : IsSymmSeq x) : (rowCirculant (compressSeq d x)).IsSymm := by
  rcases Nat.eq_zero_or_pos (n / d) with hm0 | hm_pos
  · exact Matrix.ext fun i ↦ (Nat.not_lt_zero i.val (hm0 ▸ i.isLt)).elim
  · have : NeZero (n / d) := ⟨hm_pos.ne'⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hm_pos
    have : NeZero n := ⟨hn_pos.ne'⟩
    rw [IsSymm.ext_iff]
    intro i j
    rw [rowCirculant_apply, rowCirculant_apply]
    set k := j - i
    have hij_eq : i - j = -k := (neg_sub j i).symm
    rw [hij_eq]
    rcases eq_or_ne k 0 with hk0 | hk0
    · simp [hk0]
    · rw [compressSeq_eq_sum_strideIdx hd, compressSeq_eq_sum_strideIdx hd]
      refine Finset.sum_bij (fun t _ ↦ Fin.rev t) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun t _ ↦ ⟨Fin.rev t, Finset.mem_univ _, Fin.rev_rev t⟩)
        fun t _ ↦ ?_
      have hneg := neg_strideIdx_of_ne_zero hd hk0 (Fin.rev t)
      rw [Fin.rev_rev] at hneg
      rw [← hneg, isSymmSeq_iff.mp hx]

/-- `3`-compression preserves row-circulant symmetry whenever `3 ∣ n`. -/
theorem isSymm_rowCirculant_threeCompress {n : ℕ} (hd : 3 ∣ n) {x : Fin n → ℤ}
    (hx : IsSymmSeq x) : (rowCirculant (threeCompress x)).IsSymm := by
  rw [threeCompress_eq_compressSeq hd]
  exact isSymm_rowCirculant_compressSeq hd hx

/-- Compression by an odd divisor `d ∣ n` preserves skew type (`IsSkewType`). -/
theorem isSkewType_rowCirculant_compressSeq {n d : ℕ} (hd : d ∣ n) (hd_odd : Odd d)
    {a : Fin n → ℤ} (ha : IsSkewSeq a) : IsSkewType (rowCirculant (compressSeq d a)) := by
  rcases Nat.eq_zero_or_pos (n / d) with hm0 | hm_pos
  · exact isSkewType_iff.mpr ⟨fun i ↦ (Nat.not_lt_zero i.val (hm0 ▸ i.isLt)).elim,
      fun i ↦ (Nat.not_lt_zero i.val (hm0 ▸ i.isLt)).elim⟩
  · have : NeZero (n / d) := ⟨hm_pos.ne'⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hm_pos
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hd_pos : 0 < d := hd_odd.pos
    have : NeZero d := ⟨hd_pos.ne'⟩
    have h0 : compressSeq d a 0 = 1 := by
      rw [compressSeq_eq_sum_strideIdx hd]
      have hneg_sum : (∑ t : Fin d, a (strideIdx hd 0 (-t))) =
          ∑ t : Fin d, a (strideIdx hd 0 t) :=
        Fintype.sum_equiv (Equiv.neg (Fin d)) _ _ fun _ ↦ rfl
      have hpair : 2 * ∑ t : Fin d, a (strideIdx hd 0 t) =
          ∑ t : Fin d, (a (strideIdx hd 0 t) + a (strideIdx hd 0 (-t))) := by
        rw [Finset.sum_add_distrib, hneg_sum, two_mul]
      have hval2 : (∑ t : Fin d, (a (strideIdx hd 0 t) + a (strideIdx hd 0 (-t)))) = 2 := by
        rw [Finset.sum_eq_single (0 : Fin d)]
        · rw [neg_zero, strideIdx_zero_zero hd, (isSkewSeq_iff.mp ha).1]
          norm_num
        · intro t _ ht0
          rw [(isSkewSeq_iff.mp ha).2 _ (strideIdx_zero_ne_zero hd ht0),
            neg_strideIdx_zero hd ht0, neg_add_cancel]
        · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
      omega
    rw [isSkewType_iff]
    refine ⟨fun i ↦ by simpa [rowCirculant_apply] using h0, fun i j hij ↦ ?_⟩
    rw [rowCirculant_apply, rowCirculant_apply]
    set k := j - i
    have hk0 : k ≠ 0 := sub_ne_zero.mpr hij.symm
    have hij_eq : i - j = -k := (neg_sub j i).symm
    rw [hij_eq, compressSeq_eq_sum_strideIdx hd, compressSeq_eq_sum_strideIdx hd,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun t _ ↦ Fin.rev t) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun t _ ↦ ⟨Fin.rev t, Finset.mem_univ _, Fin.rev_rev t⟩)
      fun t _ ↦ ?_
    rw [(isSkewSeq_iff.mp ha).2 _ (strideIdx_ne_zero_of_ne_zero hd hk0 t),
      neg_strideIdx_of_ne_zero hd hk0 t]

/-- `3`-compression preserves skew type (`IsSkewType`) whenever `3 ∣ n`. -/
theorem isSkewType_rowCirculant_threeCompress {n : ℕ} (hd : 3 ∣ n) {a : Fin n → ℤ}
    (ha : IsSkewSeq a) : IsSkewType (rowCirculant (threeCompress a)) := by
  rw [threeCompress_eq_compressSeq hd]
  exact isSkewType_rowCirculant_compressSeq hd (by decide) ha

end CompressBasic

/-! ### Spectral Compression Theorem (Theorem 6) and Compressed PAF -/

section CompressSpectral

/-- Identification of `toZModInt (compressSeq d x)` with `ZMod.cyclicPeriodize hd (toZModInt x)`. -/
theorem toZModInt_compressSeq_eq_cyclicPeriodize {n d : ℕ} [NeZero n] (hd : d ∣ n)
    [NeZero (n / d)] (x : Fin n → ℤ) :
    toZModInt (compressSeq d x) = ZMod.cyclicPeriodize hd (toZModInt x) := by
  ext m
  rw [toZModInt_apply, compressSeq_apply_dvd hd, ZMod.cyclicPeriodize_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [toZModInt_apply]
  have hlt : m.val + t.val * (n / d) < n := by
    have hmul : (t.val + 1) * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ t.isLt
    rw [Nat.mul_div_cancel' hd] at hmul
    have hm := ZMod.val_lt m
    have hadd : t.val * (n / d) + (n / d) ≤ n := by simpa [Nat.add_mul] using hmul
    omega
  have hval : ((m.val : ZMod n) + (t.val : ZMod n) * ((n / d : ℕ) : ZMod n)).val =
      m.val + t.val * (n / d) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_cast_of_lt hlt]
  congr 1
  exact Fin.ext hval.symm

/-- DFT frequency decimation for `seqPSD`: `seqPSD (compressSeq d x) k = seqPSD x (d * k)`
whenever `d ∣ n` and `0 < d`. -/
theorem seqPSD_compressSeq {n d : ℕ} (hd : d ∣ n) (hd0 : 0 < d) (x : Fin n → ℤ) (k : ℤ) :
    seqPSD (compressSeq d x) k = seqPSD x ((d : ℤ) * k) := by
  rcases Nat.eq_zero_or_pos (n / d) with hm0 | hm_pos
  · have hn0 : n = 0 := by
      by_contra hne
      have hm : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd) hd0
      omega
    subst hn0
    simp [seqPSD_def]
  · have : NeZero (n / d) := ⟨hm_pos.ne'⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hm_pos
    have : NeZero n := ⟨hn_pos.ne'⟩
    rw [seqPSD_eq_norm_sq_dft, seqPSD_eq_norm_sq_dft]
    have hper : (fun m : ZMod (n / d) ↦ (toZModInt (compressSeq d x) m : ℂ)) =
        ZMod.cyclicPeriodize hd (fun j : ZMod n ↦ (toZModInt x j : ℂ)) := by
      ext m
      rw [toZModInt_compressSeq_eq_cyclicPeriodize hd, ZMod.cyclicPeriodize_apply,
        ZMod.cyclicPeriodize_apply, Int.cast_sum]
    rw [hper, ZMod.dft_cyclicPeriodize]
    have hk_eq : (d : ZMod n) * (((k : ZMod (n / d)).val : ℕ) : ZMod n) =
        (((d : ℤ) * k : ℤ) : ZMod n) := by
      have hm_eq : (((k : ZMod (n / d)).val : ℤ) : ZMod (n / d)) = (k : ZMod (n / d)) := by
        simp
      have hmod_m : ((k : ZMod (n / d)).val : ℤ) ≡ k [ZMOD ((n / d : ℕ) : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ (n / d)).mp hm_eq
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod_m
      have hmod_n : (d : ℤ) * ((k : ZMod (n / d)).val : ℤ) ≡ (d : ℤ) * k [ZMOD (n : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨t, ?_⟩
        have hmul : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hd).symm
        calc (d : ℤ) * k - (d : ℤ) * ((k : ZMod (n / d)).val : ℤ)
            = (d : ℤ) * (k - ((k : ZMod (n / d)).val : ℤ)) := by ring
          _ = (d : ℤ) * (((n / d : ℕ) : ℤ) * t) := by rw [ht]
          _ = (n : ℤ) * t := by rw [← mul_assoc, ← hmul]
      have hcast := (ZMod.intCast_eq_intCast_iff _ _ n).mpr hmod_n
      simpa using hcast
    rw [hk_eq]

/-- `3`-compression frequency scaling: `seqPSD (threeCompress x) k = seqPSD x (3 * k)`. -/
theorem seqPSD_threeCompress {n : ℕ} (hd : 3 ∣ n) (x : Fin n → ℤ) (k : ℤ) :
    seqPSD (threeCompress x) k = seqPSD x (3 * k) := by
  rw [threeCompress_eq_compressSeq hd]
  exact_mod_cast seqPSD_compressSeq hd (by decide) x k

/-- **Theorem 6** (general divisor form): if `(a, b, c, d)` are good defining rows of order `n`
and `d₀ ∣ n` (`0 < d₀`), then their `d₀`-compressions satisfy `∑ PSD_{X'}(k) = 4 * n` for all
integers `k`. -/
theorem IsGoodDefiningRows.sum_seqPSD_compressSeq_eq {n d₀ : ℕ} (hd₀ : d₀ ∣ n) (hd₀_pos : 0 < d₀)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) (k : ℤ) :
    seqPSD (compressSeq d₀ a) k + seqPSD (compressSeq d₀ b) k +
      seqPSD (compressSeq d₀ c) k + seqPSD (compressSeq d₀ d) k = 4 * (n : ℝ) := by
  rw [seqPSD_compressSeq hd₀ hd₀_pos, seqPSD_compressSeq hd₀ hd₀_pos,
    seqPSD_compressSeq hd₀ hd₀_pos, seqPSD_compressSeq hd₀ hd₀_pos]
  exact (isGoodDefiningRows_iff_seqPSD h.isPmOneSeq_first h.isPmOneSeq_second
    h.isPmOneSeq_third h.isPmOneSeq_fourth h.isSkewSeq_first h.isSymmSeq_second
    h.isSymmSeq_third h.isSymmSeq_fourth).mp h ((d₀ : ℤ) * k)

/-- **Theorem 6** (`3`-compression): if `(a, b, c, d)` are good defining rows of order `n`
divisible by `3`, their `3`-compressions satisfy
`seqPSD (threeCompress a) k + ... + seqPSD (threeCompress d) k = 4 * n` for all `k : ℤ`. -/
theorem IsGoodDefiningRows.sum_seqPSD_threeCompress_eq {n : ℕ} (hd : 3 ∣ n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) (k : ℤ) :
    seqPSD (threeCompress a) k + seqPSD (threeCompress b) k +
      seqPSD (threeCompress c) k + seqPSD (threeCompress d) k = 4 * (n : ℝ) := by
  simp_rw [threeCompress_eq_compressSeq hd]
  exact h.sum_seqPSD_compressSeq_eq hd (by decide) k

/-- Filtering inequality for `3`-compressed subsets: for any `S : Finset (Fin 4)`, the sum of
compressed `seqPSD` values over `S` is at most `4 * n`. -/
theorem IsGoodDefiningRows.sum_seqPSD_threeCompress_le {n : ℕ} (hd : 3 ∣ n)
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) (S : Finset (Fin 4)) (k : ℤ) :
    ∑ r ∈ S, seqPSD (threeCompress (![a, b, c, d] r)) k ≤ 4 * (n : ℝ) := by
  have htot := h.sum_seqPSD_threeCompress_eq hd k
  calc ∑ r ∈ S, seqPSD (threeCompress (![a, b, c, d] r)) k
      ≤ ∑ r : Fin 4, seqPSD (threeCompress (![a, b, c, d] r)) k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun r _ _ ↦ seqPSD_nonneg _ _
    _ = seqPSD (threeCompress a) k + seqPSD (threeCompress b) k +
          seqPSD (threeCompress c) k + seqPSD (threeCompress d) k := by
        simp [Fin.sum_univ_four]
    _ = 4 * (n : ℝ) := htot

/-- Section 4.6 compressed PAF characterization: for good defining rows of order `n` divisible by
`3` (with `n / 3 > 0`), the sum of compressed `seqPAF` values at lag `k : Fin (n / 3)` equals
`4 * n` at `k = 0` and `0` for `k ≠ 0`. -/
theorem IsGoodDefiningRows.sum_seqPAF_threeCompress_eq {n : ℕ} (hd : 3 ∣ n) [NeZero (n / 3)]
    {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) (k : Fin (n / 3)) :
    seqPAF (threeCompress a) k.val + seqPAF (threeCompress b) k.val +
      seqPAF (threeCompress c) k.val + seqPAF (threeCompress d) k.val =
        if k.val = 0 then 4 * (n : ℤ) else 0 := by
  exact (sum_seqPAF_eq_const_iff_sum_seqPSD_eq (4 * (n : ℤ))
    (threeCompress a) (threeCompress b) (threeCompress c) (threeCompress d)).mpr
    (fun j ↦ by simpa using h.sum_seqPSD_threeCompress_eq hd j) k

/-- Sharp range for compressed PAF vanishing: for `0 < k < n / 3`, the sum of `seqPAF` of
`3`-compressed good defining rows equals `0`. -/
theorem IsGoodDefiningRows.sum_seqPAF_threeCompress_eq_zero_of_lt {n : ℕ} (hd : 3 ∣ n)
    [NeZero (n / 3)] {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d)
    {k : ℕ} (hk0 : 0 < k) (hkm : k < n / 3) :
    seqPAF (threeCompress a) k + seqPAF (threeCompress b) k +
      seqPAF (threeCompress c) k + seqPAF (threeCompress d) k = 0 := by
  have hk := h.sum_seqPAF_threeCompress_eq hd ⟨k, hkm⟩
  simp only [Nat.ne_of_gt hk0, ↓reduceIte] at hk
  exact hk

/-- Multiples of the compressed length `m = n / 3` (including `k = m` and `k = 2 * m` in
`(0, n)`) evaluate to `4 * n` rather than `0` under the compressed PAF sum. -/
theorem IsGoodDefiningRows.sum_seqPAF_threeCompress_mul_eq {n : ℕ} (hd : 3 ∣ n)
    [NeZero (n / 3)] {a b c d : Fin n → ℤ} (h : IsGoodDefiningRows a b c d) (r : ℕ) :
    seqPAF (threeCompress a) ((r * (n / 3) : ℕ) : ℤ) +
      seqPAF (threeCompress b) ((r * (n / 3) : ℕ) : ℤ) +
      seqPAF (threeCompress c) ((r * (n / 3) : ℕ) : ℤ) +
      seqPAF (threeCompress d) ((r * (n / 3) : ℕ) : ℤ) = 4 * (n : ℤ) := by
  have h0 := h.sum_seqPAF_threeCompress_eq hd 0
  simp only [Fin.val_zero, ↓reduceIte, Nat.cast_zero] at h0
  have hper : ∀ x : Fin (n / 3) → ℤ, seqPAF x ((r * (n / 3) : ℕ) : ℤ) = seqPAF x 0 := fun x ↦ by
    rw [← seqPAF_emod]
    simp [Nat.cast_mul, Int.mul_emod_left]
  rw [hper, hper, hper, hper]
  exact h0

end CompressSpectral

end Papers.arxiv_1811_05094
