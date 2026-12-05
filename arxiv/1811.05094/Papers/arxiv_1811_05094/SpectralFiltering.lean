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
public import PaperLib.Analysis.Fourier.CyclicDecimation
public import PaperLib.Combinatorics.Design.ComplementarySequence.Basic

import PaperLib.Analysis.Fourier.CyclicPlancherel

/-!
# Spectral Filtering, Power Spectral Density, Diophantine Sum, and Sign Lemma

This module formalizes the power spectral density (`seqPSD`), the Fourier bridges connecting
`seqPAF` and `seqPSD` to canonical `ZMod.paf`, `ZMod.psd`, and `ZMod.dft`, Theorem 2, Corollary 3,
Corollary 4, Lemma 5, and the half-range frequency symmetry optimization from Section 2, Section 4
(Optimizations), and the Appendix of Bright, Đoković, Kotsireas, and Ganesh (`arXiv:1811.05094v1`).

## Main declarations

1. **Sequence/ZMod bridges and Power Spectral Density**:
   - `toZModInt`, `ofZModInt`, `seqPAF_eq_zmod_paf`: canonical bridges between `Fin n → ℤ` and
     `ZMod n → ℤ` (`ZMod.paf`).
   - `seqPSD`: `‖∑ j : Fin n, (x j : ℂ) * exp(2πi / n) ^ (j * k)‖ ^ 2`, with `seqPSD_nonneg`,
     `seqPSD_zero`, `seqPSD_neg_seq`, `seqPSD_emod`, `seqPSD_neg`, `seqPSD_eq_norm_sq_dft`, and
     `seqPSD_eq_zmod_psd` (`ZMod.psd`).
   - Half-range PSD reduction (Section 4, Optimizations): `forall_seqPSD_le_iff_le_half` and
     `forall_seqPSD_le_iff_pos_half`.
2. **Spectral characterization and filtering theorems**:
   - `sum_seqPAF_eq_const_iff_sum_seqPSD_eq`, `sum_seqPAF_eq_iff_sum_seqPSD_eq`, and
     `isGoodDefiningRows_iff_seqPSD` (**Theorem 2**).
   - `IsGoodDefiningRows.sum_seqPSD_le`, `IsGoodDefiningRows.sum_seqPSD_subset_le`, and
     `IsGoodDefiningRows.seqPSD_le_four_mul` (**Corollary 3**).
   - `IsGoodDefiningRows.sum_seqRowSum_sq_eq` (**Corollary 4**):
     `seqRowSum b ^ 2 + seqRowSum c ^ 2 + seqRowSum d ^ 2 = 4 * n - 1`.
   - `IsSymmSeq.seqRowSum_modEq_four` and `IsGoodDefiningRows.seqRowSum_modEq_four` (**Lemma 5**):
     `seqRowSum x ≡ n [ZMOD 4]` when `x 0 = 1`, together with sign uniqueness modulo `4`
     (`neg_not_modEq_four_of_odd`).

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`), Section 2, Section 4 (Optimizations), and Appendix:
  - Lines 286–296 and 978–995, Theorem 2: `seqPSD`,
    `sum_seqPAF_eq_iff_sum_seqPSD_eq`, `isGoodDefiningRows_iff_seqPSD`.
  - Lines 300–306 and 998–1010, Corollary 3:
    `IsGoodDefiningRows.sum_seqPSD_le`, `IsGoodDefiningRows.sum_seqPSD_subset_le`.
  - Lines 314–320 and 1013–1023, Corollary 4:
    `IsGoodDefiningRows.sum_seqRowSum_sq_eq`.
  - Lines 335–339 and 1026–1038, Lemma 5:
    `IsSymmSeq.seqRowSum_modEq_four`, `IsGoodDefiningRows.seqRowSum_modEq_four`.
  - Lines 812–818 (Section 4 frequency symmetry and `k = 0` reduction):
    `forall_seqPSD_le_iff_le_half`, `forall_seqPSD_le_iff_pos_half`.

## Formalization notes

No statement discrepancies in this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1811_05094

open Matrix ZMod PaperLib
open scoped BigOperators

/-! ### Bridges between `Fin n → ℤ` and `ZMod n → ℤ` -/

section ZModBridge

/-- Convert a sequence `x : Fin n → ℤ` of positive length `n` into a function on `ZMod n`. -/
def toZModInt {n : ℕ} [NeZero n] (x : Fin n → ℤ) : ZMod n → ℤ :=
  fun m ↦ x ⟨m.val, ZMod.val_lt m⟩

theorem toZModInt_def {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    toZModInt x = fun m ↦ x ⟨m.val, ZMod.val_lt m⟩ := by rfl

@[simp, grind =]
theorem toZModInt_apply {n : ℕ} [NeZero n] (x : Fin n → ℤ) (m : ZMod n) :
    toZModInt x m = x ⟨m.val, ZMod.val_lt m⟩ := by rfl

/-- Evaluating `toZModInt x` at the cast of `j : Fin n` recovers `x j`. -/
theorem toZModInt_natCast_fin {n : ℕ} [NeZero n] (x : Fin n → ℤ) (j : Fin n) :
    toZModInt x (j.val : ZMod n) = x j := by
  rw [toZModInt_apply]
  congr 1
  exact Fin.ext (ZMod.val_cast_of_lt j.isLt)

/-- Convert a function `f : ZMod n → ℤ` back into a sequence `Fin n → ℤ`. -/
def ofZModInt {n : ℕ} (f : ZMod n → ℤ) : Fin n → ℤ :=
  fun j ↦ f (j.val : ZMod n)

theorem ofZModInt_def {n : ℕ} (f : ZMod n → ℤ) :
    ofZModInt f = fun j ↦ f (j.val : ZMod n) := by rfl

@[simp, grind =]
theorem ofZModInt_apply {n : ℕ} (f : ZMod n → ℤ) (j : Fin n) :
    ofZModInt f j = f (j.val : ZMod n) := by rfl

@[simp]
theorem ofZModInt_toZModInt {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    ofZModInt (toZModInt x) = x := by
  ext j; simp [Nat.mod_eq_of_lt j.isLt]

@[simp]
theorem toZModInt_ofZModInt {n : ℕ} [NeZero n] (f : ZMod n → ℤ) :
    toZModInt (ofZModInt f) = f := by
  ext m; simp

private def zmodEquivFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun m := ⟨m.val, ZMod.val_lt m⟩
  invFun j := (j.val : ZMod n)
  left_inv m := ZMod.natCast_zmod_val m
  right_inv j := Fin.ext (ZMod.val_cast_of_lt j.isLt)

@[simp]
private lemma zmodEquivFin_apply {n : ℕ} [NeZero n] (m : ZMod n) :
    zmodEquivFin n m = ⟨m.val, ZMod.val_lt m⟩ := rfl

end ZModBridge

/-! ### Power spectral density (`seqPSD`) and Fourier bridge -/

section PSD

/-- Power spectral density (`\mathrm{PSD}_X(k)`) of an integer sequence `x : Fin n → ℤ` at
integer frequency `k`: `‖∑ j : Fin n, (x j : ℂ) * exp(2πi / n) ^ (j * k)‖ ^ 2`. -/
noncomputable def seqPSD {n : ℕ} (x : Fin n → ℤ) (k : ℤ) : ℝ :=
  ‖∑ j : Fin n, (x j : ℂ) *
    (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ ((j.val : ℤ) * k)‖ ^ 2

theorem seqPSD_def {n : ℕ} (x : Fin n → ℤ) (k : ℤ) :
    seqPSD x k =
      ‖∑ j : Fin n, (x j : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ ((j.val : ℤ) * k)‖ ^ 2 := by rfl

/-- Power spectral density values are always nonnegative. -/
theorem seqPSD_nonneg {n : ℕ} (x : Fin n → ℤ) (k : ℤ) : 0 ≤ seqPSD x k := sq_nonneg _

/-- At frequency `0`, the power spectral density equals `(seqRowSum x) ^ 2`. -/
@[simp, grind =]
theorem seqPSD_zero {n : ℕ} (x : Fin n → ℤ) : seqPSD x 0 = (seqRowSum x : ℝ) ^ 2 := by
  have hsum : (∑ j : Fin n, (x j : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ ((j.val : ℤ) * 0)) =
      ((seqRowSum x : ℝ) : ℂ) := by simp [seqRowSum_def]
  rw [seqPSD_def, hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Negating a sequence leaves all power spectral density values unchanged. -/
@[simp, grind =]
theorem seqPSD_neg_seq {n : ℕ} (x : Fin n → ℤ) (k : ℤ) : seqPSD (-x) k = seqPSD x k := by
  simp only [seqPSD_def, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, norm_neg]

private lemma dft_toZModInt_neg {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    𝓕 (fun m : ZMod n ↦ (toZModInt x m : ℂ)) (-(k : ZMod n)) =
      ∑ j : Fin n, (x j : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ ((j.val : ℤ) * k) := by
  rw [ZMod.dft_apply]
  refine Fintype.sum_equiv (zmodEquivFin n) _ _ fun m ↦ ?_
  rw [zmodEquivFin_apply, smul_eq_mul, mul_comm, toZModInt_apply]
  congr 1
  have harg : -(m * -(k : ZMod n)) =
      ((((⟨m.val, ZMod.val_lt m⟩ : Fin n).val : ℤ) * k : ℤ) : ZMod n) := by
    simp
  rw [harg, ZMod.stdAddChar_coe, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- DFT norm-squared identity for `seqPSD`: for positive length `n`, `seqPSD x k` equals
`‖𝓕 (fun m : ZMod n ↦ (toZModInt x m : ℂ)) (k : ZMod n)‖ ^ 2`. -/
theorem seqPSD_eq_norm_sq_dft {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    seqPSD x k = ‖𝓕 (fun m : ZMod n ↦ (toZModInt x m : ℂ)) (k : ZMod n)‖ ^ 2 := by
  rw [seqPSD_def, ← dft_toZModInt_neg, ZMod.dft_intCast_neg, norm_star]

/-- Bridge between `seqPSD` and canonical `ZMod.psd` (`PaperLib`). -/
theorem seqPSD_eq_zmod_psd {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    seqPSD x k = ZMod.psd (fun m : ZMod n ↦ (toZModInt x m : ℂ)) (k : ZMod n) := by
  rw [seqPSD_eq_norm_sq_dft, ZMod.psd_apply]

/-- Bridge between `seqPAF` and canonical `ZMod.paf` (`PaperLib`). -/
theorem seqPAF_eq_zmod_paf {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    seqPAF x k = ZMod.paf (toZModInt x) (k : ZMod n) := by
  have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let r : Fin n := ⟨k.natMod n, Int.natMod_lt (NeZero.ne n)⟩
  have hk_mod : k % (n : ℤ) = (r.val : ℤ) := by
    simp [r, Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k hn_pos.ne')]
  have hcast : (k : ZMod n) = (r.val : ZMod n) := by
    rw [← ZMod.intCast_mod k n, hk_mod, Int.cast_natCast]
  rw [← seqPAF_emod, hk_mod, seqPAF_fin_val, hcast, ZMod.paf_def]
  dsimp only
  refine (Fintype.sum_equiv (zmodEquivFin n) _ _ fun m ↦ ?_).symm
  rw [zmodEquivFin_apply, toZModInt_apply, toZModInt_apply]
  congr 2
  apply Fin.ext
  rw [Fin.val_add]
  dsimp only
  rw [ZMod.val_add, ZMod.val_cast_of_lt r.isLt]

/-- Periodicity of `seqPSD` modulo `n`: `seqPSD x (k % n) = seqPSD x k`. -/
theorem seqPSD_emod {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℤ) :
    seqPSD x (k % (n : ℤ)) = seqPSD x k := by
  rw [seqPSD_eq_norm_sq_dft, seqPSD_eq_norm_sq_dft]
  have hcast : ((k % (n : ℤ) : ℤ) : ZMod n) = (k : ZMod n) := ZMod.intCast_mod k n
  rw [hcast]

/-- Symmetry of `seqPSD` under frequency negation: `seqPSD x (-k) = seqPSD x k`. -/
theorem seqPSD_neg {n : ℕ} (x : Fin n → ℤ) (k : ℤ) : seqPSD x (-k) = seqPSD x k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [seqPSD_def]
  · have : NeZero n := ⟨hn.ne'⟩
    rw [seqPSD_eq_norm_sq_dft, seqPSD_eq_norm_sq_dft, Int.cast_neg, ZMod.dft_intCast_neg,
      norm_star]

/-- Reflected frequency symmetry: `seqPSD x (n - k) = seqPSD x k`. -/
theorem seqPSD_sub_self {n : ℕ} (x : Fin n → ℤ) (k : ℤ) :
    seqPSD x ((n : ℤ) - k) = seqPSD x k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [seqPSD_def]
  · have : NeZero n := ⟨hn.ne'⟩
    rw [seqPSD_eq_norm_sq_dft, seqPSD_eq_norm_sq_dft]
    have hcast : (((n : ℤ) - k : ℤ) : ZMod n) = -(k : ZMod n) := by simp
    rw [hcast, ZMod.dft_intCast_neg, norm_star]

/-- Section 4.6 frequency symmetry reduction: checking `seqPSD x k ≤ B` for all integers `k` is
equivalent to checking `0 ≤ k ≤ n / 2`. -/
theorem forall_seqPSD_le_iff_le_half {n : ℕ} (x : Fin n → ℤ) (B : ℝ) :
    (∀ k : ℤ, seqPSD x k ≤ B) ↔ ∀ k : ℕ, k ≤ n / 2 → seqPSD x k ≤ B := by
  constructor
  · intro h k _; exact h k
  · intro h k
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [seqPSD_def] using h 0 (le_refl 0)
    · have : NeZero n := ⟨hn.ne'⟩
      set r := (k % (n : ℤ)).toNat
      have hr_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hn.ne')
      have hr_lt : r < n := by
        have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hn)
        omega
      have hr_cast : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hr_nonneg
      rw [← seqPSD_emod x k, ← hr_cast]
      by_cases hle : r ≤ n / 2
      · exact h r hle
      · rw [← seqPSD_sub_self x r]
        have hnr : ((n : ℤ) - (r : ℤ)) = ((n - r : ℕ) : ℤ) := by omega
        rw [hnr]
        exact h (n - r) (by omega)

/-- Section 4.6 frequency reduction with row-sum bound: when `(seqRowSum x : ℝ) ^ 2 ≤ B`,
`seqPSD x k ≤ B` holds for all `k : ℤ` iff it holds for `0 < k` with `2 * k < n` (odd `n`). -/
theorem forall_seqPSD_le_iff_pos_half {n : ℕ} (hn : Odd n) (x : Fin n → ℤ) {B : ℝ}
    (h0 : (seqRowSum x : ℝ) ^ 2 ≤ B) :
    (∀ k : ℤ, seqPSD x k ≤ B) ↔ ∀ k : ℕ, 0 < k → 2 * k < n → seqPSD x k ≤ B := by
  rw [forall_seqPSD_le_iff_le_half]
  constructor
  · intro h k _ hk; exact h k (by omega)
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using h0
    · obtain ⟨m, rfl⟩ := hn
      exact h k hk_pos (by omega)

private noncomputable def pafSignal {n : ℕ} [NeZero n] (x : Fin n → ℤ) : ZMod n → ℂ :=
  fun m ↦ (seqPAF x (m.val : ℤ) : ℂ)

private lemma dft_pafSignal {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ZMod n) :
    𝓕 (pafSignal x) k = (seqPSD x (k.val : ℤ) : ℂ) := by
  have hpaf_conv :
      pafSignal x = ZMod.cyclicConv (fun t : ZMod n ↦ (toZModInt x (-t) : ℂ))
        (fun t : ZMod n ↦ (toZModInt x t : ℂ)) := by
    ext m
    dsimp only [pafSignal]
    rw [seqPAF_fin_val x ⟨m.val, ZMod.val_lt m⟩, Int.cast_sum, ZMod.cyclicConv_apply]
    simp_rw [Int.cast_mul]
    have hsum1 : (∑ j : Fin n, (x j : ℂ) * (x (j + ⟨m.val, ZMod.val_lt m⟩) : ℂ)) =
        ∑ s : ZMod n, (toZModInt x s : ℂ) * (toZModInt x (m + s) : ℂ) := by
      refine (Fintype.sum_equiv (zmodEquivFin n) _ _ fun s ↦ ?_).symm
      rw [zmodEquivFin_apply, toZModInt_apply, toZModInt_apply]
      congr 3
      apply Fin.ext
      rw [Fin.val_add]
      dsimp only
      rw [← ZMod.val_add, add_comm]
    rw [hsum1]
    exact (Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun t ↦ by
      simp [sub_eq_add_neg]).symm
  rw [hpaf_conv, ZMod.dft_cyclicConv_apply]
  have hneg : 𝓕 (fun t : ZMod n ↦ (toZModInt x (-t) : ℂ)) k =
      star (𝓕 (fun t : ZMod n ↦ (toZModInt x t : ℂ)) k) := by
    have hcomp := congrFun (ZMod.dft_comp_neg (fun t : ZMod n ↦ (toZModInt x t : ℂ))) k
    simpa [ZMod.dft_intCast_neg] using hcomp
  rw [hneg, Complex.star_def, Complex.conj_mul', seqPSD_eq_norm_sq_dft x (k.val : ℤ)]
  push_cast
  rw [ZMod.natCast_zmod_val]

end PSD

/-! ### Theorem 2, Corollary 3, Corollary 4, and Lemma 5 -/

section FilteringTheorems

/-- General Fourier inversion equivalence between a constant `C` at lag `0` in `seqPAF` sum
and constant `C` across all frequencies in `seqPSD` sum. -/
theorem sum_seqPAF_eq_const_iff_sum_seqPSD_eq {n : ℕ} [NeZero n] (C : ℤ)
    (a b c d : Fin n → ℤ) :
    (∀ k : Fin n, seqPAF a k.val + seqPAF b k.val + seqPAF c k.val + seqPAF d k.val =
        if k.val = 0 then C else 0) ↔
      ∀ k : ℤ, seqPSD a k + seqPSD b k + seqPSD c k + seqPSD d k = (C : ℝ) := by
  let S : ZMod n → ℂ := pafSignal a + pafSignal b + pafSignal c + pafSignal d
  let T : ZMod n → ℂ := Pi.single (0 : ZMod n) (C : ℂ)
  have hT_dft : ∀ m : ZMod n, 𝓕 T m = (C : ℂ) := fun m ↦ by
    have hd : T = (C : ℂ) • (Pi.single (0 : ZMod n) (1 : ℂ)) := by
      ext j; by_cases hj : j = 0 <;> simp [T, hj]
    rw [hd, ZMod.dft_const_smul, Pi.smul_apply, ZMod.dft_delta]
    simp
  have hS_dft : ∀ m : ZMod n, 𝓕 S m =
      ((seqPSD a m.val + seqPSD b m.val + seqPSD c m.val + seqPSD d m.val : ℝ) : ℂ) := by
    intro m
    simp only [S, map_add, Pi.add_apply, dft_pafSignal, Complex.ofReal_add]
  constructor
  · intro hpaf k
    have hST : S = T := by
      ext m
      have hm := hpaf ⟨m.val, ZMod.val_lt m⟩
      by_cases hm0 : m = 0
      · subst hm0
        simp only [S, T, Pi.add_apply, pafSignal, ZMod.val_zero, Pi.single_apply, ↓reduceIte]
        simp only [ZMod.val_zero, Nat.cast_zero, ↓reduceIte] at hm
        exact_mod_cast hm
      · have hmval : m.val ≠ 0 := fun hv ↦ hm0 ((ZMod.val_eq_zero m).mp hv)
        simp only [S, T, Pi.add_apply, pafSignal, Pi.single_apply, hm0, ↓reduceIte]
        simp only [hmval, ↓reduceIte] at hm
        exact_mod_cast hm
    have hdft := congrFun (congrArg 𝓕 hST) (k : ZMod n)
    rw [hS_dft, hT_dft] at hdft
    have hreal : seqPSD a ((k : ZMod n).val : ℤ) + seqPSD b ((k : ZMod n).val : ℤ) +
        seqPSD c ((k : ZMod n).val : ℤ) + seqPSD d ((k : ZMod n).val : ℤ) = (C : ℝ) :=
      Complex.ofReal_injective (by simpa using hdft)
    have hmod_psd : ∀ x : Fin n → ℤ, seqPSD x k = seqPSD x ((k : ZMod n).val : ℤ) := fun x ↦ by
      rw [seqPSD_eq_norm_sq_dft, seqPSD_eq_norm_sq_dft]
      congr 2
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hmod_psd a, hmod_psd b, hmod_psd c, hmod_psd d]
    exact hreal
  · intro hpsd k
    have hdft : 𝓕 S = 𝓕 T := by
      ext m
      rw [hS_dft, hT_dft, hpsd m.val]
      norm_cast
    have hST := congrFun (ZMod.dft.injective hdft) (k.val : ZMod n)
    have hval : (k.val : ZMod n).val = k.val := ZMod.val_cast_of_lt k.isLt
    have h0 : (k.val : ZMod n) = 0 ↔ k.val = 0 := by
      rw [← ZMod.val_eq_zero, hval]
    simp only [S, T, Pi.add_apply, pafSignal, hval, Pi.single_apply, h0] at hST
    have hint : ((seqPAF a k.val + seqPAF b k.val + seqPAF c k.val + seqPAF d k.val : ℤ) : ℂ) =
        ((if k.val = 0 then C else 0 : ℤ) : ℂ) := by
      push_cast
      split_ifs with hk0 <;> simp_all
    exact Int.cast_injective hint

/-- Fourier inversion equivalence between zero off-lag `seqPAF` sum and constant `4 * n`
`seqPSD` sum for arbitrary quadruples of integer sequences of positive length `n`. -/
theorem sum_seqPAF_eq_iff_sum_seqPSD_eq {n : ℕ} [NeZero n] (a b c d : Fin n → ℤ) :
    (∀ k : Fin n, seqPAF a k.val + seqPAF b k.val + seqPAF c k.val + seqPAF d k.val =
        if k.val = 0 then 4 * (n : ℤ) else 0) ↔
      ∀ k : ℤ, seqPSD a k + seqPSD b k + seqPSD c k + seqPSD d k = 4 * (n : ℝ) := by
  simpa using sum_seqPAF_eq_const_iff_sum_seqPSD_eq (4 * (n : ℤ)) a b c d

/-- **Theorem 2**: sequences `a, b, c, d : Fin n → ℤ` (with `a, b, c, d` `{±1}`-sequences, `a`
skew, and `b, c, d` symmetric) are the defining rows of a set of good matrices if and only if
`seqPSD a k + seqPSD b k + seqPSD c k + seqPSD d k = 4 * n` for all integers `k`. -/
theorem isGoodDefiningRows_iff_seqPSD {n : ℕ} {a b c d : Fin n → ℤ}
    (ha_pm : IsPmOneSeq a) (hb_pm : IsPmOneSeq b) (hc_pm : IsPmOneSeq c) (hd_pm : IsPmOneSeq d)
    (ha_sk : IsSkewSeq a) (hb_sym : IsSymmSeq b) (hc_sym : IsSymmSeq c) (hd_sym : IsSymmSeq d) :
    IsGoodDefiningRows a b c d ↔
      ∀ k : ℤ, seqPSD a k + seqPSD b k + seqPSD c k + seqPSD d k = 4 * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _ k; simp [seqPSD_def]
    · intro _
      rw [isGoodDefiningRows_iff]
      exact ⟨ha_pm, hb_pm, hc_pm, hd_pm, ha_sk, hb_sym, hc_sym, hd_sym,
        Matrix.ext fun i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn.ne'⟩
    rw [isGoodDefiningRows_iff_seqPAF, sum_seqPAF_eq_iff_sum_seqPSD_eq]
    exact ⟨fun h ↦ h.2.2.2.2.2.2.2.2,
      fun h ↦ ⟨ha_pm, hb_pm, hc_pm, hd_pm, ha_sk, hb_sym, hc_sym, hd_sym, h⟩⟩

/-- **Corollary 3** (index-subset form): for any subset `S : Finset (Fin 4)`, the sum of `seqPSD`
values over `S` is at most `4 * n` at every integer frequency `k`. -/
theorem IsGoodDefiningRows.sum_seqPSD_le {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) (S : Finset (Fin 4)) (k : ℤ) :
    ∑ r ∈ S, seqPSD (![a, b, c, d] r) k ≤ 4 * (n : ℝ) := by
  have htot := (isGoodDefiningRows_iff_seqPSD h.isPmOneSeq_first h.isPmOneSeq_second
    h.isPmOneSeq_third h.isPmOneSeq_fourth h.isSkewSeq_first h.isSymmSeq_second
    h.isSymmSeq_third h.isSymmSeq_fourth).mp h k
  calc ∑ r ∈ S, seqPSD (![a, b, c, d] r) k
      ≤ ∑ r : Fin 4, seqPSD (![a, b, c, d] r) k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun r _ _ ↦ seqPSD_nonneg _ _
    _ = seqPSD a k + seqPSD b k + seqPSD c k + seqPSD d k := by
        simp [Fin.sum_univ_four]
    _ = 4 * (n : ℝ) := htot

/-- **Corollary 3** (sequence-subset form): for any subset `S ⊆ {a, b, c, d}`,
`∑ x ∈ S, seqPSD x k ≤ 4 * n` for all integers `k`. -/
theorem IsGoodDefiningRows.sum_seqPSD_subset_le {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) {S : Finset (Fin n → ℤ)}
    (hS : S ⊆ ({a, b, c, d} : Finset (Fin n → ℤ))) (k : ℤ) :
    ∑ x ∈ S, seqPSD x k ≤ 4 * (n : ℝ) := by
  have htot := (isGoodDefiningRows_iff_seqPSD h.isPmOneSeq_first h.isPmOneSeq_second
    h.isPmOneSeq_third h.isPmOneSeq_fourth h.isSkewSeq_first h.isSymmSeq_second
    h.isSymmSeq_third h.isSymmSeq_fourth).mp h k
  have hle_all : ∑ x ∈ ({a, b, c, d} : Finset (Fin n → ℤ)), seqPSD x k ≤
      seqPSD a k + seqPSD b k + seqPSD c k + seqPSD d k := by
    have h1 : ∀ {u : Fin n → ℤ} {T : Finset (Fin n → ℤ)},
        ∑ x ∈ insert u T, seqPSD x k ≤ seqPSD u k + ∑ x ∈ T, seqPSD x k := fun {u T} ↦ by
      by_cases hu : u ∈ T
      · rw [Finset.insert_eq_of_mem hu]
        linarith [seqPSD_nonneg u k]
      · rw [Finset.sum_insert hu]
    have ha := h1 (u := a) (T := {b, c, d})
    have hb := h1 (u := b) (T := {c, d})
    have hc := h1 (u := c) (T := {d})
    have hds : ∑ x ∈ ({d} : Finset (Fin n → ℤ)), seqPSD x k = seqPSD d k :=
      Finset.sum_singleton _ _
    linarith
  have hS_le : ∑ x ∈ S, seqPSD x k ≤
      ∑ x ∈ ({a, b, c, d} : Finset (Fin n → ℤ)), seqPSD x k :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun x _ _ ↦ seqPSD_nonneg x k
  linarith

/-- Singleton specialization of Corollary 3 for each defining row. -/
theorem IsGoodDefiningRows.seqPSD_le_four_mul {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) (k : ℤ) :
    seqPSD a k ≤ 4 * (n : ℝ) ∧ seqPSD b k ≤ 4 * (n : ℝ) ∧
      seqPSD c k ≤ 4 * (n : ℝ) ∧ seqPSD d k ≤ 4 * (n : ℝ) :=
  ⟨by simpa using h.sum_seqPSD_le {0} k, by simpa using h.sum_seqPSD_le {1} k,
   by simpa using h.sum_seqPSD_le {2} k, by simpa using h.sum_seqPSD_le {3} k⟩

/-- **Corollary 4**: for good defining rows `(a, b, c, d)` of odd order `n`,
`seqRowSum b ^ 2 + seqRowSum c ^ 2 + seqRowSum d ^ 2 = 4 * n - 1`. -/
theorem IsGoodDefiningRows.sum_seqRowSum_sq_eq {n : ℕ} (hn : Odd n) {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d) :
    seqRowSum b ^ 2 + seqRowSum c ^ 2 + seqRowSum d ^ 2 = 4 * (n : ℤ) - 1 := by
  have h0 := (isGoodDefiningRows_iff_seqPSD h.isPmOneSeq_first h.isPmOneSeq_second
    h.isPmOneSeq_third h.isPmOneSeq_fourth h.isSkewSeq_first h.isSymmSeq_second
    h.isSymmSeq_third h.isSymmSeq_fourth).mp h 0
  rw [seqPSD_zero, seqPSD_zero, seqPSD_zero, seqPSD_zero,
    h.isSkewSeq_first.seqRowSum_eq_one hn] at h0
  have hreal : ((seqRowSum b ^ 2 + seqRowSum c ^ 2 + seqRowSum d ^ 2 : ℤ) : ℝ) =
      ((4 * (n : ℤ) - 1 : ℤ) : ℝ) := by
    push_cast
    norm_num at h0
    linarith
  exact Int.cast_injective hreal

private lemma fin_neg_val_eq_sub {n : ℕ} [NeZero n] {j : Fin n} (hj : 1 ≤ j.val) :
    (-j).val = n - j.val := by
  have hneg : -j = ⟨n - j.val, by have := j.isLt; omega⟩ := by
    apply neg_eq_iff_add_eq_zero.mpr
    ext
    rw [Fin.val_add, Fin.val_zero, show j.val + (n - j.val) = n by have := j.isLt; omega,
      Nat.mod_self]
  exact congrArg Fin.val hneg

/-- **Lemma 5** (single-sequence form): for any symmetric `{±1}`-sequence `x` of odd length `n`
with `x 0 = 1`, `seqRowSum x ≡ n [ZMOD 4]`. -/
theorem IsSymmSeq.seqRowSum_modEq_four {n : ℕ} (hn : Odd n) {x : Fin n → ℤ}
    (hx_pm : IsPmOneSeq x) (hx_sym : IsSymmSeq x) (hx0 : x ⟨0, hn.pos⟩ = 1) :
    seqRowSum x ≡ (n : ℤ) [ZMOD 4] := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hzero : (0 : Fin n) = ⟨0, hn.pos⟩ := rfl
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 * j.val < n ∧ j ≠ 0
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ n < 2 * j.val
  have hdisj_ST : Disjoint S T :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have h0_not_ST : (0 : Fin n) ∉ S ∪ T := by simp [S, T]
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
  have hT_to_S : ∀ j ∈ T, -j ∈ S := fun j hj ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj1 : 1 ≤ j.val := by omega
    have hneg := fin_neg_val_eq_sub hj1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, fun h0 ↦ by have : (-j).val = 0 := congrArg Fin.val h0; omega⟩
  have hS_to_T : ∀ k ∈ S, -k ∈ T := fun k hk ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk1 : 1 ≤ k.val := by
      have : k.val ≠ 0 := fun h0 ↦ hk.2 (Fin.ext h0)
      omega
    have hneg := fin_neg_val_eq_sub hk1
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hbij : ∑ j ∈ T, x j = ∑ j ∈ S, x j :=
    Finset.sum_bij (fun j _ ↦ -j) hT_to_S (fun _ _ _ _ heq ↦ neg_injective heq)
      (fun k hk ↦ ⟨-k, hS_to_T k hk, neg_neg k⟩)
      (fun j _ ↦ (isSymmSeq_iff.mp hx_sym j).symm)
  have hrow : seqRowSum x = 1 + 2 * ∑ j ∈ S, x j := by
    rw [seqRowSum_def, huniv, Finset.sum_insert h0_not_ST, Finset.sum_union hdisj_ST, hbij,
      hzero, hx0]
    ring
  have hTcard : T.card = S.card := by
    have hb : ∑ _ ∈ T, (1 : ℤ) = ∑ _ ∈ S, (1 : ℤ) :=
      Finset.sum_bij (fun j _ ↦ -j) hT_to_S (fun _ _ _ _ heq ↦ neg_injective heq)
        (fun k hk ↦ ⟨-k, hS_to_T k hk, neg_neg k⟩) (fun _ _ ↦ rfl)
    simpa using Int.ofNat.inj (by simpa using hb)
  have hn_eq : (n : ℤ) = 1 + 2 * (S.card : ℤ) := by
    have hu : (Finset.univ : Finset (Fin n)).card = (insert 0 (S ∪ T)).card :=
      congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem h0_not_ST,
      Finset.card_union_of_disjoint hdisj_ST, hTcard] at hu
    omega
  have hsum_zmod2 : ((∑ j ∈ S, x j : ℤ) : ZMod 2) = (S.card : ZMod 2) := by
    rw [Int.cast_sum]
    have h1 : ∀ j ∈ S, (x j : ZMod 2) = 1 := fun j _ ↦ by
      rcases isPmOneSeq_iff.mp hx_pm j with hpm | hpm
      · simp [hpm]
      · rw [hpm]; decide
    rw [Finset.sum_congr rfl h1]
    simp
  have hsum_mod : (∑ j ∈ S, x j) ≡ (S.card : ℤ) [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp (by simpa using hsum_zmod2)
  have hmul_mod : 2 * ∑ j ∈ S, x j ≡ 2 * (S.card : ℤ) [ZMOD 4] := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hsum_mod
    exact Int.modEq_iff_dvd.mpr ⟨t, by linarith⟩
  rw [hrow, hn_eq]
  exact Int.ModEq.add_left 1 hmul_mod

/-- **Lemma 5**: for good defining rows `(a, b, c, d)` of odd order `n` with `b 0 = c 0 = d 0 = 1`,
`seqRowSum b ≡ seqRowSum c ≡ seqRowSum d ≡ n [ZMOD 4]`. -/
theorem IsGoodDefiningRows.seqRowSum_modEq_four {n : ℕ} (hn : Odd n) {a b c d : Fin n → ℤ}
    (h : IsGoodDefiningRows a b c d)
    (hb0 : b ⟨0, hn.pos⟩ = 1) (hc0 : c ⟨0, hn.pos⟩ = 1) (hd0 : d ⟨0, hn.pos⟩ = 1) :
    seqRowSum b ≡ (n : ℤ) [ZMOD 4] ∧ seqRowSum c ≡ (n : ℤ) [ZMOD 4] ∧
      seqRowSum d ≡ (n : ℤ) [ZMOD 4] :=
  ⟨h.isSymmSeq_second.seqRowSum_modEq_four hn h.isPmOneSeq_second hb0,
   h.isSymmSeq_third.seqRowSum_modEq_four hn h.isPmOneSeq_third hc0,
   h.isSymmSeq_fourth.seqRowSum_modEq_four hn h.isPmOneSeq_fourth hd0⟩

/-- Sign uniqueness modulo `4` for Lemma 5: if `n` is odd and `s ≡ n [ZMOD 4]`, then
`¬ (-s ≡ n [ZMOD 4])`. -/
theorem neg_not_modEq_four_of_odd {n : ℕ} (hn : Odd n) {s : ℤ}
    (hs : s ≡ (n : ℤ) [ZMOD 4]) : ¬ (-s ≡ (n : ℤ) [ZMOD 4]) := by
  intro hneg
  have hdiff : s - (-s) ≡ 0 [ZMOD 4] := by simpa using hs.sub hneg
  have h2s : (4 : ℤ) ∣ 2 * s := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hdiff
    exact ⟨-t, by linarith⟩
  have hs_even : (2 : ℤ) ∣ s := by
    obtain ⟨t, ht⟩ := h2s
    exact ⟨t, by linarith⟩
  have hn_even : (2 : ℤ) ∣ (n : ℤ) := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hs
    obtain ⟨u, hu⟩ := hs_even
    exact ⟨u + 2 * t, by linarith⟩
  obtain ⟨m, hm⟩ := hn
  obtain ⟨k, hk⟩ := hn_even
  omega

end FilteringTheorems

end Papers.arxiv_1811_05094
