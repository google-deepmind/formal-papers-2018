module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Flaut and Diana Savin,
   "Some remarks regarding l elements defined in algebras obtained by the Cayley-Dickson
   process", arXiv:1807.05601 (v1), https://arxiv.org/abs/1807.05601 (DOI:
   10.1016/j.chaos.2018.11.002). Original paper copyright (c) 2018 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_05601.LElements

/-!
# Examples of $l$-Elements Over Rational, Real, and Finite Fields (`arXiv:1807.05601`, Section 4)

This module formalizes Section 4 (Examples 4.1--4.9) of Cristina Flaut and Diana Savin,
*Some remarks regarding $l$ elements defined in algebras obtained by the Cayley-Dickson process*
(`arXiv:1807.05601v1`, `main.tex`, lines 549--641), inside `namespace Papers.arxiv_1807_05601`.

## Main declarations

* **Injectivity of $l$-element sequences**:
  `lElem_injective_of_two_le`.
* **Example 4.1 (Rational split quaternion algebras `ℍ[ℚ, -1, q]` and splitting discrepancy)**:
  `quaternion_rat_neg_one_two_split_counterexample`, `cdNorm_lElem_rat_neg_one_snoc`,
  `normForm_twoEquivQuaternion_lElem_rat`, `lElem_rat_neg_one_invertible`,
  `rat_neg_one_prime_split_and_lElem_invertible`.
* **Example 4.2 (Real octonions vs. sedenions and finite-field quaternion splitting)**:
  `real_octonion_division_and_sedenion_zeroDivisor`,
  `real_sedenion_lElem_one_norm_and_invertible`, `zmod_quaternion_split_and_zeroDivisor_iff`.
* **Examples 4.3 and 4.4 (Norm over `ZMod q` and Pell quaternions over `ZMod 3`)**:
  `cdNorm_lElem_zmod_two`, `pell_quaternion_zmod_three_zeroDivisor`.
* **Examples 4.5, 4.6, and 4.7 (Pell divisibility mod 5 and Pell quaternions over `ZMod 5`)**:
  `isLeast_pos_five_dvd_lNum_two`, `five_dvd_lNum_two_iff`,
  `pell_quaternion_zmod_five_zeroDivisor_iff`, `pell_quaternion_zmod_five_not_idempotent`.
* **Examples 4.8 and 4.9 (Pell divisibility mod 7 and Pell quaternions over `ZMod 7`)**:
  `isLeast_pos_seven_dvd_lNum_two`, `seven_dvd_lNum_two_iff`,
  `pell_quaternion_zmod_seven_no_zeroDivisor_and_invertible`.

## Source correspondence

From `main.tex` (`arXiv:1807.05601v1`, Section 4, lines 549--641):
* Example 4.1 (lines 554--573):
  `quaternion_rat_neg_one_two_split_counterexample`, `cdNorm_lElem_rat_neg_one_snoc`,
  `normForm_twoEquivQuaternion_lElem_rat`, `lElem_rat_neg_one_invertible`,
  `rat_neg_one_prime_split_and_lElem_invertible`.
* Example 4.2 (lines 575--601):
  `real_octonion_division_and_sedenion_zeroDivisor`,
  `real_sedenion_lElem_one_norm_and_invertible`, `zmod_quaternion_split_and_zeroDivisor_iff`.
* Example 4.3 (lines 603--609): `cdNorm_lElem_zmod_two`.
* Example 4.4 (lines 611--615): `pell_quaternion_zmod_three_zeroDivisor`.
* Example 4.5 (lines 617--620): `isLeast_pos_five_dvd_lNum_two`, `five_dvd_lNum_two_iff`.
* Example 4.6 (lines 622--624): `pell_quaternion_zmod_five_zeroDivisor_iff`.
* Example 4.7 (lines 626--628): `pell_quaternion_zmod_five_not_idempotent`.
* Example 4.8 (lines 630--633): `isLeast_pos_seven_dvd_lNum_two`, `seven_dvd_lNum_two_iff`.
* Example 4.9 (lines 635--639): `pell_quaternion_zmod_seven_no_zeroDivisor_and_invertible`.

## Formalization notes

* **Example 4.1 (`main.tex`, `arXiv:1807.05601v1`, lines 554--557)**:
  Example 4.1 asserts that for a prime positive integer $q$, the rational quaternion algebra
  $\mathbb{H}_{\mathbb{Q}}(-1, q)$ splits if and only if $q \equiv 1 \pmod{4}$. However, for the
  prime $q = 2$, $2 \not\equiv 1 \pmod{4}$ while $2 = 1^2 + 1^2$ is a sum of two squares, so
  $\mathbb{H}_{\mathbb{Q}}(-1, 2) \simeq_{\mathbb{Q}} M_2(\mathbb{Q})$ splits
  (`quaternion_rat_neg_one_two_split_counterexample`). The sharp prime splitting condition is
  $q = 2 \lor q \equiv 1 \pmod{4}$ (`rat_neg_one_prime_split_and_lElem_invertible`).
-/

public section

namespace Papers.arxiv_1807_05601

open scoped Quaternion

/-! ### 1. Pell rank-of-apparition divisibility (Examples 4.5 and 4.8) -/

section PellRank

/-- For the Pell sequence `lNum 2`, `d = 3` is the least positive index with `5 ∣ lNum 2 d`. -/
theorem isLeast_pos_five_dvd_lNum_two :
    IsLeast {k : ℕ | 0 < k ∧ 5 ∣ lNum 2 k} 3 := by
  refine ⟨by decide, fun k hk ↦ ?_⟩
  by_contra! hlt
  interval_cases k
  · exact absurd hk.1 (by decide)
  all_goals revert hk; decide

/-- Pell numbers are divisible by `5` if and only if their index is a multiple of `3`:
`5 ∣ lNum 2 n ↔ 3 ∣ n`. -/
theorem five_dvd_lNum_two_iff (n : ℕ) : 5 ∣ lNum 2 n ↔ 3 ∣ n :=
  dvd_lNum_iff_of_isLeast (by decide) Nat.prime_five isLeast_pos_five_dvd_lNum_two n

/-- For the Pell sequence `lNum 2`, `d = 6` is the least positive index with `7 ∣ lNum 2 d`. -/
theorem isLeast_pos_seven_dvd_lNum_two :
    IsLeast {k : ℕ | 0 < k ∧ 7 ∣ lNum 2 k} 6 := by
  refine ⟨by decide, fun k hk ↦ ?_⟩
  by_contra! hlt
  interval_cases k
  · exact absurd hk.1 (by decide)
  all_goals revert hk; decide

/-- Pell numbers are divisible by `7` if and only if their index is a multiple of `6`:
`7 ∣ lNum 2 n ↔ 6 ∣ n`. -/
theorem seven_dvd_lNum_two_iff (n : ℕ) : 7 ∣ lNum 2 n ↔ 6 ∣ n :=
  dvd_lNum_iff_of_isLeast (by decide) (by decide : Nat.Prime 7)
    isLeast_pos_seven_dvd_lNum_two n

end PellRank

/-! ### 2. Section 4 examples in Cayley–Dickson and quaternion algebras -/

section Section4Examples

open PaperLib.CayleyDickson (Tower)
open PaperLib.CayleyDickson.Tower

/-- Over any characteristic-zero commutative ring `R`, when `1 ≤ l` and `2 ≤ t`, the $l$-element
sequence `n ↦ lElem R γ l n` is injective. -/
theorem lElem_injective_of_two_le {R : Type*} [CommRing R] [CharZero R] {l t : ℕ} (hl : 1 ≤ l)
    (ht : 2 ≤ t) (γ : Fin t → R) : Function.Injective (lElem R γ l) := by
  have hpow : 4 ≤ 2 ^ t :=
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  intro m n hmn
  have hr := congrArg (fun z ↦ (basis R γ).repr z ⟨2, by omega⟩) hmn
  rw [repr_lElem, repr_lElem] at hr
  have heq : lNum l (m + 2) = lNum l (n + 2) :=
    Nat.cast_injective hr
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (lNum_strictMono_of_two_le hl (by omega) (by omega)).ne heq
  · exact (lNum_strictMono_of_two_le hl (by omega) (by omega)).ne heq.symm

/-! #### Example 4.1: Rational split quaternion algebras and $l$-quaternions -/

/-- Counterexample at `q = 2` to Example 4.1's claim that `ℍ[ℚ, -1, q]` splits only for
`q ≡ 1 (mod 4)`: `2` is prime with `2 % 4 ≠ 1`, yet both `ℍ[ℚ, -1, 2]` and
`Tower ℚ 2 ![-1, 2]` split as `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem quaternion_rat_neg_one_two_split_counterexample :
    Nat.Prime 2 ∧ 2 % 4 ≠ 1 ∧
      Nonempty (ℍ[ℚ, (-1 : ℚ), (2 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      Nonempty (Tower ℚ 2 ![-1, (2 : ℚ)] ≃+* Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨Nat.prime_two, by decide,
    (PaperLib.CayleyDickson.QuaternionAlgebra.nonempty_algEquiv_matrix_rat_neg_one_prime_iff
      Nat.prime_two).mpr (Or.inl rfl),
    (Tower.nonempty_ringEquiv_matrix_rat_neg_one_prime_iff Nat.prime_two).mpr (Or.inl rfl)⟩

/-- Explicit norm of the $n$-th $l$-quaternion in `Tower ℚ 2 ![-1, (q : ℚ)]`:
`cdNorm (lElem ℚ ![-1, (q : ℚ)] l n) = p_{2 * n + 1} - q * p_{2 * n + 5}`. -/
theorem cdNorm_lElem_rat_neg_one_snoc (l q n : ℕ) :
    cdNorm (lElem ℚ ![-1, (q : ℚ)] l n) =
      (lNum l (2 * n + 1) : ℚ) -
        (q : ℚ) * (lNum l (2 * n + 5) : ℚ) := by
  rw [← negOneSnocParam_two (q : ℚ), cdNorm_lElem_negOneSnocParam le_rfl (q : ℚ) l n]
  simp only [Nat.reduceSub, lSeqProd_one, Nat.cast_one, one_mul, Nat.reduceAdd,
    Nat.reducePow]
  rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega,
    show 2 * n + 8 - 1 - 2 = 2 * n + 5 by omega]

/-- Under `twoEquivQuaternion ℚ ![-1, (q : ℚ)]`, the quaternion norm form of the $n$-th
$l$-quaternion equals `p_{2 * n + 1} - q * p_{2 * n + 5}`. -/
theorem normForm_twoEquivQuaternion_lElem_rat (l q n : ℕ) :
    QuaternionAlgebra.normForm (-1 : ℚ) 0 (q : ℚ)
        (twoEquivQuaternion ℚ ![-1, (q : ℚ)] (lElem ℚ ![-1, (q : ℚ)] l n)) =
      (lNum l (2 * n + 1) : ℚ) -
        (q : ℚ) * (lNum l (2 * n + 5) : ℚ) := by
  rw [← cdNorm_lElem_rat_neg_one_snoc l q n]
  exact normForm_twoEquivQuaternion ![-1, (q : ℚ)] (lElem ℚ ![-1, (q : ℚ)] l n)

/-- For `1 ≤ l` and `1 ≤ q`, `p_{2 * n + 1} < q * p_{2 * n + 5}` in `ℚ`, so `lElem ℚ ![-1, q] l n`
has nonzero norm and is invertible in `Tower ℚ 2 ![-1, (q : ℚ)]` and a unit in
`ℍ[ℚ, (-1 : ℚ), (q : ℚ)]` for all `n : ℕ`. -/
theorem lElem_rat_neg_one_invertible {l q : ℕ} (hl : 1 ≤ l) (hq : 1 ≤ q) (n : ℕ) :
    (lNum l (2 * n + 1) : ℚ) <
        (q : ℚ) * (lNum l (2 * n + 5) : ℚ) ∧
      cdNorm (lElem ℚ ![-1, (q : ℚ)] l n) ≠ 0 ∧
      (∃ y : Tower ℚ 2 ![-1, (q : ℚ)],
        NonAssocRing.IsTwoSidedInverse (lElem ℚ ![-1, (q : ℚ)] l n) y) ∧
      IsUnit (twoEquivQuaternion ℚ ![-1, (q : ℚ)] (lElem ℚ ![-1, (q : ℚ)] l n) :
        ℍ[ℚ, (-1 : ℚ), (q : ℚ)]) := by
  have hlt_nat : lNum l (2 * n + 1) < lNum l (2 * n + 5) :=
    lNum_lt_of_add_two_le hl (by omega) (by omega)
  have hlt : (lNum l (2 * n + 1) : ℚ) <
      (lNum l (2 * n + 5) : ℚ) := by exact_mod_cast hlt_nat
  have hq_rat : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hp5_pos : (0 : ℚ) < (lNum l (2 * n + 5) : ℚ) := by
    exact_mod_cast lNum_pos hl (by omega : 1 ≤ 2 * n + 5)
  have hmul : (lNum l (2 * n + 5) : ℚ) ≤
      (q : ℚ) * (lNum l (2 * n + 5) : ℚ) := le_mul_of_one_le_left hp5_pos.le hq_rat
  have hstrict : (lNum l (2 * n + 1) : ℚ) <
      (q : ℚ) * (lNum l (2 * n + 5) : ℚ) := lt_of_lt_of_le hlt hmul
  have hnorm_ne : cdNorm (lElem ℚ ![-1, (q : ℚ)] l n) ≠ 0 := by
    rw [cdNorm_lElem_rat_neg_one_snoc]
    linarith
  have hinv : ∃ y : Tower ℚ 2 ![-1, (q : ℚ)],
      NonAssocRing.IsTwoSidedInverse (lElem ℚ ![-1, (q : ℚ)] l n) y :=
    exists_isTwoSidedInverse_of_cdNorm_ne_zero hnorm_ne
  have hunit : IsUnit (twoEquivQuaternion ℚ ![-1, (q : ℚ)] (lElem ℚ ![-1, (q : ℚ)] l n) :
      ℍ[ℚ, (-1 : ℚ), (q : ℚ)]) := by
    rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit]
    have hnf : QuaternionAlgebra.normForm (-1 : ℚ) 0 (q : ℚ)
        (twoEquivQuaternion ℚ ![-1, (q : ℚ)] (lElem ℚ ![-1, (q : ℚ)] l n)) ≠ 0 := by
      rw [normForm_twoEquivQuaternion_lElem_rat, ← cdNorm_lElem_rat_neg_one_snoc]
      exact hnorm_ne
    exact hnf.isUnit
  exact ⟨hstrict, hnorm_ne, hinv, hunit⟩

/-- Repaired Example 4.1: for prime `q`, `ℍ[ℚ, -1, q]` and `Tower ℚ 2 ![-1, q]` split as
`Matrix (Fin 2) (Fin 2) ℚ` if and only if `q = 2 ∨ q % 4 = 1`, and for `1 ≤ l` all $l$-quaternions
`lElem ℚ ![-1, (q : ℚ)] l n` (`n : ℕ`) are pairwise distinct and invertible. -/
theorem rat_neg_one_prime_split_and_lElem_invertible {l q : ℕ} (hl : 1 ≤ l) (hq : q.Prime) :
    (Nonempty (ℍ[ℚ, (-1 : ℚ), (q : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ↔
        q = 2 ∨ q % 4 = 1) ∧
      (Nonempty (Tower ℚ 2 ![-1, (q : ℚ)] ≃+* Matrix (Fin 2) (Fin 2) ℚ) ↔
        q = 2 ∨ q % 4 = 1) ∧
      Function.Injective (lElem ℚ ![-1, (q : ℚ)] l) ∧
      (∀ n : ℕ, ∃ y : Tower ℚ 2 ![-1, (q : ℚ)],
        NonAssocRing.IsTwoSidedInverse (lElem ℚ ![-1, (q : ℚ)] l n) y) ∧
      (∀ n : ℕ, IsUnit (twoEquivQuaternion ℚ ![-1, (q : ℚ)] (lElem ℚ ![-1, (q : ℚ)] l n) :
        ℍ[ℚ, (-1 : ℚ), (q : ℚ)])) :=
  ⟨PaperLib.CayleyDickson.QuaternionAlgebra.nonempty_algEquiv_matrix_rat_neg_one_prime_iff
      hq,
    Tower.nonempty_ringEquiv_matrix_rat_neg_one_prime_iff hq,
    lElem_injective_of_two_le hl le_rfl ![-1, (q : ℚ)],
    fun n ↦ (lElem_rat_neg_one_invertible hl hq.one_le n).2.2.1,
    fun n ↦ (lElem_rat_neg_one_invertible hl hq.one_le n).2.2.2⟩

/-! #### Example 4.2: Real octonions vs. sedenions and finite-field quaternion splitting -/

/-- Real octonions `Tower ℝ 3 (fun _ ↦ -1)` form a division algebra, whereas real sedenions
`Tower ℝ 4 (fun _ ↦ -1)` fail to be a division algebra, fail `NoZeroDivisors`, and satisfy
`(e_3 + e_{10}) * (e_6 - e_{15}) = 0` with both factors nonzero. -/
theorem real_octonion_division_and_sedenion_zeroDivisor :
    NonAssocRing.IsDivisionRing (Tower ℝ 3 (fun _ : Fin 3 ↦ (-1 : ℝ))) ∧
      ¬ NonAssocRing.IsDivisionRing (Tower ℝ 4 (fun _ : Fin 4 ↦ (-1 : ℝ))) ∧
      ¬ NoZeroDivisors (Tower ℝ 4 (fun _ : Fin 4 ↦ (-1 : ℝ))) ∧
      (let γ4 : Fin 4 → ℝ := fun _ ↦ -1
       let a := basis ℝ γ4 3 + basis ℝ γ4 10
       let b := basis ℝ γ4 6 - basis ℝ γ4 15
       a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) := by
  let γ4 : Fin 4 → ℝ := fun _ ↦ -1
  let a := basis ℝ γ4 3 + basis ℝ γ4 10
  let b := basis ℝ γ4 6 - basis ℝ γ4 15
  obtain ⟨hmul, hna, hnb⟩ := sedenion_zeroDivisor_mul_eq_zero (R := ℝ) (γ := γ4) (fun _ ↦ rfl)
  have ha0 : a ≠ 0 := by
    intro h
    have hn : cdNorm a = 0 := by rw [h, cdNorm_zero]
    rw [hna] at hn
    norm_num at hn
  have hb0 : b ≠ 0 := by
    intro h
    have hn : cdNorm b = 0 := by rw [h, cdNorm_zero]
    rw [hnb] at hn
    norm_num at hn
  exact ⟨isDivisionRing_real_of_le_three le_rfl (fun _ ↦ rfl),
    not_isDivisionRing_neg_one_of_four_le ℝ le_rfl (fun _ ↦ rfl),
    not_noZeroDivisors_neg_one_of_four_le le_rfl (fun _ ↦ rfl),
    ha0, hb0, hmul⟩

/-- In the real sedenion algebra `Tower ℝ 4 (fun _ ↦ -1)`, the first $l$-element
`P_1 = lElem ℝ (fun _ ↦ -1) l 1` expands as `p_1 • 1 + ∑ i : Fin 15, p_{i + 2} • e_{i + 1}`,
has norm `M_2 M_3 M_4 p_{17} ≠ 0`, and is two-sided invertible. -/
theorem real_sedenion_lElem_one_norm_and_invertible (l : ℕ) :
    lElem ℝ (fun _ : Fin 4 ↦ (-1 : ℝ)) l 1 =
        (lNum l 1 : ℝ) • (1 : Tower ℝ 4 (fun _ : Fin 4 ↦ (-1 : ℝ))) +
          ∑ i : Fin 15,
            (lNum l (i.val + 2) : ℝ) •
              basis ℝ (fun _ : Fin 4 ↦ (-1 : ℝ)) i.succ ∧
      cdNorm (lElem ℝ (fun _ : Fin 4 ↦ (-1 : ℝ)) l 1) =
        (lSeqFactor l 2 : ℝ) * (lSeqFactor l 3 : ℝ) *
          (lSeqFactor l 4 : ℝ) * (lNum l 17 : ℝ) ∧
      cdNorm (lElem ℝ (fun _ : Fin 4 ↦ (-1 : ℝ)) l 1) ≠ 0 ∧
      ∃ y : Tower ℝ 4 (fun _ : Fin 4 ↦ (-1 : ℝ)),
        NonAssocRing.IsTwoSidedInverse (lElem ℝ (fun _ : Fin 4 ↦ (-1 : ℝ)) l 1) y := by
  let γ4 : Fin 4 → ℝ := fun _ ↦ -1
  have hexpand : lElem ℝ γ4 l 1 =
      (lNum l 1 : ℝ) • (1 : Tower ℝ 4 γ4) +
        ∑ i : Fin 15,
          (lNum l (i.val + 2) : ℝ) • basis ℝ γ4 i.succ := by
    rw [lElem_def]
    conv_lhs =>
      change ∑ i : Fin 16, (lNum l (1 + i.val) : ℝ) • basis ℝ γ4 i
      rw [Fin.sum_univ_succ, Fin.val_zero, add_zero, basis_zero]
    refine congrArg ((lNum l 1 : ℝ) • (1 : Tower ℝ 4 γ4) + ·) ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_succ, add_comm 1 (i.val + 1), add_assoc]
  have hnorm : cdNorm (lElem ℝ γ4 l 1) =
      (lSeqFactor l 2 : ℝ) * (lSeqFactor l 3 : ℝ) *
        (lSeqFactor l 4 : ℝ) * (lNum l 17 : ℝ) := by
    rw [cdNorm_lElem_neg_one_of_one_le (by decide) (fun _ ↦ rfl) l 1,
      show 2 * 1 + 2 ^ 4 - 1 = 17 by decide, lSeqProd_eq_prod_Icc,
      show Finset.Icc 2 4 = {2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, (by decide : 2 ≠ 3),
      (by decide : 2 ≠ 4), (by decide : 3 ≠ 4), or_self, not_false_eq_true, Finset.prod_insert,
      Finset.prod_singleton, Nat.cast_mul]
    ring
  have hne : cdNorm (lElem ℝ γ4 l 1) ≠ 0 := by
    rw [hnorm]
    have hM2 : (lSeqFactor l 2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lSeqFactor_pos l (by decide)).ne'
    have hM3 : (lSeqFactor l 3 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lSeqFactor_pos l (by decide)).ne'
    have hM4 : (lSeqFactor l 4 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lSeqFactor_pos l (by decide)).ne'
    have hp17 : (lNum l 17 : ℝ) ≠ 0 := by
      rcases eq_or_ne l 0 with rfl | hl0
      · have hp : lNum 0 17 = 1 := by decide
        rw [hp]
        norm_num
      · exact Nat.cast_ne_zero.mpr (lNum_pos (by omega) (by decide)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hM2 hM3) hM4) hp17
  have hinv : ∃ y : Tower ℝ 4 γ4, NonAssocRing.IsTwoSidedInverse (lElem ℝ γ4 l 1) y :=
    exists_isTwoSidedInverse_real_of_neg_one (fun _ ↦ rfl) (lElem_ne_zero (by decide) γ4 l 1)
  exact ⟨hexpand, hnorm, hne, hinv⟩

private lemma exists_mul_eq_zero_quaternion_iff_normForm_eq_zero {K : Type*} [Field K]
    (a b : K) {x : ℍ[K,a,b]} (hx : x ≠ 0) :
    (∃ y : ℍ[K,a,b], y ≠ 0 ∧ x * y = 0) ↔ QuaternionAlgebra.normForm a 0 b x = 0 := by
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hn ↦ ⟨star x, ?_, ?_⟩⟩
  · by_contra hn
    have hu : IsUnit x :=
      (QuaternionAlgebra.isUnit_iff_normForm_isUnit a 0 b x).mpr (Ne.isUnit hn)
    exact hy (hu.mul_right_eq_zero.mp hxy)
  · intro hst
    exact hx (by simpa using congrArg star hst)
  · rw [QuaternionAlgebra.self_mul_star, hn, QuaternionAlgebra.coe_zero]

/-- For every odd prime `q ≥ 3`, `ℍ[ZMod q, -1, -1]` and `Tower (ZMod q) 2 (fun _ ↦ -1)` split
over `Matrix (Fin 2) (Fin 2) (ZMod q)`, contain proper zero divisors, and a nonzero element in
either algebra is a zero divisor if and only if its norm is `0`. -/
theorem zmod_quaternion_split_and_zeroDivisor_iff {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    Nonempty (ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)] ≃ₐ[ZMod q]
        Matrix (Fin 2) (Fin 2) (ZMod q)) ∧
      Nonempty (Tower (ZMod q) 2 (fun _ : Fin 2 ↦ (-1 : ZMod q)) ≃+*
        Matrix (Fin 2) (Fin 2) (ZMod q)) ∧
      (∃ x y : Tower (ZMod q) 2 (fun _ : Fin 2 ↦ (-1 : ZMod q)),
        x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
      (∃ x y : ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)], x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
      (∀ x : Tower (ZMod q) 2 (fun _ : Fin 2 ↦ (-1 : ZMod q)),
        x ≠ 0 → ((∃ y : Tower (ZMod q) 2 (fun _ : Fin 2 ↦ (-1 : ZMod q)),
          y ≠ 0 ∧ x * y = 0) ↔ cdNorm x = 0)) ∧
      (∀ x : ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)],
        x ≠ 0 → ((∃ y : ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)], y ≠ 0 ∧ x * y = 0) ↔
          QuaternionAlgebra.normForm (-1 : ZMod q) 0 (-1 : ZMod q) x = 0)) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let : Invertible (2 : ZMod q) := invertibleOfNonzero h2ne
  let γ : Fin 2 → ZMod q := fun _ ↦ -1
  let a : (ZMod q)ˣ := -1
  obtain ⟨eAlg⟩ :=
    PaperLib.CayleyDickson.QuaternionAlgebra.nonempty_algEquiv_matrix_of_finiteField a a
  have hsplitH : Nonempty (ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)] ≃ₐ[ZMod q]
      Matrix (Fin 2) (Fin 2) (ZMod q)) := ⟨eAlg⟩
  have hsplitT : Nonempty (Tower (ZMod q) 2 γ ≃+* Matrix (Fin 2) (Fin 2) (ZMod q)) :=
    ⟨(twoEquivQuaternion (ZMod q) γ).trans eAlg.toRingEquiv⟩
  have hzdT : ∀ x : Tower (ZMod q) 2 γ,
      x ≠ 0 → ((∃ y : Tower (ZMod q) 2 γ, y ≠ 0 ∧ x * y = 0) ↔ cdNorm x = 0) :=
    fun x hx ↦ exists_mul_eq_zero_of_le_three_iff_cdNorm_eq_zero (by decide) γ hx
  have hzdH : ∀ x : ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)], x ≠ 0 →
      ((∃ y : ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)], y ≠ 0 ∧ x * y = 0) ↔
        QuaternionAlgebra.normForm (-1 : ZMod q) 0 (-1 : ZMod q) x = 0) :=
    fun _ hx ↦ exists_mul_eq_zero_quaternion_iff_normForm_eq_zero (-1 : ZMod q) (-1 : ZMod q) hx
  obtain ⟨x, hx0, hxn⟩ := exists_ne_zero_cdNorm_eq_zero_of_finiteField_of_two_le (F := ZMod q)
    le_rfl (γ := γ) (by simp [γ]) (by simp [γ])
  obtain ⟨y, hy0, hxy⟩ := (hzdT x hx0).mpr hxn
  let e := twoEquivQuaternion (ZMod q) γ
  have hex0 : (e x : ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)]) ≠ 0 := fun h ↦ hx0 (e.injective
    (h.trans (map_zero e).symm))
  have hey0 : (e y : ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)]) ≠ 0 := fun h ↦ hy0 (e.injective
    (h.trans (map_zero e).symm))
  have hexy : (e x : ℍ[ZMod q, (-1 : ZMod q), (-1 : ZMod q)]) * e y = 0 := by
    rw [← map_mul, hxy, map_zero]
  exact ⟨hsplitH, hsplitT, ⟨x, y, hx0, hy0, hxy⟩, ⟨e x, e y, hex0, hey0, hexy⟩, hzdT, hzdH⟩

/-! #### Examples 4.3 and 4.4: Norm over `ZMod q` and Pell quaternions over `ZMod 3` -/

/-- Norm formula in `Tower (ZMod q) 2 (fun _ ↦ -1)` and `ℍ[ZMod q, -1, -1]`:
`n(P_n) = (l ^ 2 + 2) * p_{2 * n + 3}` in `ZMod q`. -/
theorem cdNorm_lElem_zmod_two (q l n : ℕ) :
    cdNorm (lElem (ZMod q) (fun _ : Fin 2 ↦ (-1 : ZMod q)) l n) =
        ((l ^ 2 + 2 : ℕ) : ZMod q) * (lNum l (2 * n + 3) : ZMod q) ∧
      QuaternionAlgebra.normForm (-1 : ZMod q) 0 (-1 : ZMod q)
          (twoEquivQuaternion (ZMod q) (fun _ : Fin 2 ↦ (-1 : ZMod q))
            (lElem (ZMod q) (fun _ : Fin 2 ↦ (-1 : ZMod q)) l n)) =
        ((l ^ 2 + 2 : ℕ) : ZMod q) * (lNum l (2 * n + 3) : ZMod q) := by
  have hnorm : cdNorm (lElem (ZMod q) (fun _ : Fin 2 ↦ (-1 : ZMod q)) l n) =
      ((l ^ 2 + 2 : ℕ) : ZMod q) * (lNum l (2 * n + 3) : ZMod q) := by
    rw [cdNorm_lElem_neg_one_of_one_le (by decide) (fun _ ↦ rfl) l n,
      lSeqProd_two, show 2 * n + 2 ^ 2 - 1 = 2 * n + 3 by omega]
  refine ⟨hnorm, ?_⟩
  rw [normForm_twoEquivQuaternion (fun _ : Fin 2 ↦ (-1 : ZMod q)), hnorm]

/-- All Pell quaternions (`l = 2`) in `Tower (ZMod 3) 2 (fun _ ↦ -1)` and `ℍ[ZMod 3, -1, -1]`
have norm `0`, are nonzero zero divisors, and are non-invertible. -/
theorem pell_quaternion_zmod_three_zeroDivisor (n : ℕ) :
    let γ : Fin 2 → ZMod 3 := fun _ ↦ -1
    let P := lElem (ZMod 3) γ 2 n
    let Q : ℍ[ZMod 3, (-1 : ZMod 3), (-1 : ZMod 3)] := twoEquivQuaternion (ZMod 3) γ P
    cdNorm P = 0 ∧
      QuaternionAlgebra.normForm (-1 : ZMod 3) 0 (-1 : ZMod 3) Q = 0 ∧
      P ≠ 0 ∧ (∃ y : Tower (ZMod 3) 2 γ, y ≠ 0 ∧ P * y = 0) ∧
      Q ≠ 0 ∧ (∃ y : ℍ[ZMod 3, (-1 : ZMod 3), (-1 : ZMod 3)], y ≠ 0 ∧ Q * y = 0) ∧
      (¬ ∃ y : Tower (ZMod 3) 2 γ, NonAssocRing.IsTwoSidedInverse P y) ∧
      ¬ IsUnit Q := by
  have h6 : ((2 ^ 2 + 2 : ℕ) : ZMod 3) = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let γ : Fin 2 → ZMod 3 := fun _ ↦ -1
  let P := lElem (ZMod 3) γ 2 n
  let Q : ℍ[ZMod 3, (-1 : ZMod 3), (-1 : ZMod 3)] := twoEquivQuaternion (ZMod 3) γ P
  have hnormT : cdNorm P = 0 := by
    rw [show cdNorm P = ((2 ^ 2 + 2 : ℕ) : ZMod 3) * (lNum 2 (2 * n + 3) : ZMod 3)
      from (cdNorm_lElem_zmod_two 3 2 n).1, h6, zero_mul]
  have hnormQ : QuaternionAlgebra.normForm (-1 : ZMod 3) 0 (-1 : ZMod 3) Q = 0 := by
    rw [show QuaternionAlgebra.normForm (-1 : ZMod 3) 0 (-1 : ZMod 3) Q = cdNorm P
      from normForm_twoEquivQuaternion γ P, hnormT]
  have hP0 : P ≠ 0 := lElem_ne_zero (by decide) γ 2 n
  obtain ⟨y, hy0, hPy⟩ := (exists_mul_eq_zero_of_le_three_iff_cdNorm_eq_zero (by decide) γ hP0).mpr
    hnormT
  have hQ0 : Q ≠ 0 := fun h ↦ hP0 ((twoEquivQuaternion (ZMod 3) γ).injective
    (h.trans (map_zero _).symm))
  have hQy : ∃ z : ℍ[ZMod 3, (-1 : ZMod 3), (-1 : ZMod 3)], z ≠ 0 ∧ Q * z = 0 := by
    refine ⟨twoEquivQuaternion (ZMod 3) γ y, ?_, ?_⟩
    · intro h
      exact hy0 ((twoEquivQuaternion (ZMod 3) γ).injective (h.trans (map_zero _).symm))
    · change twoEquivQuaternion (ZMod 3) γ P * twoEquivQuaternion (ZMod 3) γ y = 0
      rw [← map_mul, hPy, map_zero]
  have hno_inv : ¬ ∃ y : Tower (ZMod 3) 2 γ, NonAssocRing.IsTwoSidedInverse P y := by
    rintro ⟨z, -, hPz⟩
    have h1 := congrArg cdNorm hPz
    rw [cdNorm_mul_of_le_three (by decide) γ P z, hnormT, zero_mul, cdNorm_one] at h1
    exact zero_ne_one h1
  have hno_unit : ¬ IsUnit Q := by
    rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, hnormQ]
    exact not_isUnit_zero
  exact ⟨hnormT, hnormQ, hP0, ⟨y, hy0, hPy⟩, hQ0, hQy, hno_inv, hno_unit⟩

/-! #### Examples 4.6, 4.7, and 4.9: Pell quaternions over `ZMod 5` and `ZMod 7` -/

/-- A Pell quaternion `P_n` (`l = 2`) in `Tower (ZMod 5) 2 (fun _ ↦ -1)` or `ℍ[ZMod 5, -1, -1]`
is a nonzero zero divisor if and only if `3 ∣ n`, and is invertible if and only if `¬ 3 ∣ n`. -/
theorem pell_quaternion_zmod_five_zeroDivisor_iff (n : ℕ) :
    let γ : Fin 2 → ZMod 5 := fun _ ↦ -1
    let P := lElem (ZMod 5) γ 2 n
    let Q : ℍ[ZMod 5, (-1 : ZMod 5), (-1 : ZMod 5)] := twoEquivQuaternion (ZMod 5) γ P
    ((P ≠ 0 ∧ ∃ y : Tower (ZMod 5) 2 γ, y ≠ 0 ∧ P * y = 0) ↔ 3 ∣ n) ∧
      ((Q ≠ 0 ∧ ∃ y : ℍ[ZMod 5, (-1 : ZMod 5), (-1 : ZMod 5)], y ≠ 0 ∧ Q * y = 0) ↔ 3 ∣ n) ∧
      ((∃ y : Tower (ZMod 5) 2 γ, NonAssocRing.IsTwoSidedInverse P y) ↔ ¬ 3 ∣ n) ∧
      (IsUnit Q ↔ ¬ 3 ∣ n) := by
  have h6 : ((2 ^ 2 + 2 : ℕ) : ZMod 5) = 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let γ : Fin 2 → ZMod 5 := fun _ ↦ -1
  let P := lElem (ZMod 5) γ 2 n
  let Q : ℍ[ZMod 5, (-1 : ZMod 5), (-1 : ZMod 5)] := twoEquivQuaternion (ZMod 5) γ P
  have hP0 : P ≠ 0 := lElem_ne_zero (by decide) γ 2 n
  have hQ0 : Q ≠ 0 := fun h ↦ hP0 ((twoEquivQuaternion (ZMod 5) γ).injective
    (h.trans (map_zero _).symm))
  have hnorm_iff : cdNorm P = 0 ↔ 3 ∣ n := by
    rw [show cdNorm P = ((2 ^ 2 + 2 : ℕ) : ZMod 5) * (lNum 2 (2 * n + 3) : ZMod 5)
      from (cdNorm_lElem_zmod_two 5 2 n).1]
    rw [h6, one_mul, ZMod.natCast_eq_zero_iff, five_dvd_lNum_two_iff]
    omega
  have hzdT_iff : (P ≠ 0 ∧ ∃ y : Tower (ZMod 5) 2 γ, y ≠ 0 ∧ P * y = 0) ↔ 3 ∣ n := by
    rw [and_iff_right hP0, exists_mul_eq_zero_of_le_three_iff_cdNorm_eq_zero (by decide) γ hP0]
    exact hnorm_iff
  have hzdQ_iff :
      (Q ≠ 0 ∧ ∃ y : ℍ[ZMod 5, (-1 : ZMod 5), (-1 : ZMod 5)], y ≠ 0 ∧ Q * y = 0) ↔ 3 ∣ n := by
    rw [and_iff_right hQ0,
      exists_mul_eq_zero_quaternion_iff_normForm_eq_zero (-1 : ZMod 5) (-1 : ZMod 5) hQ0,
      show QuaternionAlgebra.normForm (-1 : ZMod 5) 0 (-1 : ZMod 5) Q = cdNorm P
        from normForm_twoEquivQuaternion γ P]
    exact hnorm_iff
  have hinvT_iff : (∃ y : Tower (ZMod 5) 2 γ, NonAssocRing.IsTwoSidedInverse P y) ↔ ¬ 3 ∣ n := by
    rw [← hnorm_iff]
    refine ⟨?_, fun hnz ↦ exists_isTwoSidedInverse_of_cdNorm_ne_zero hnz⟩
    rintro ⟨y, -, hPy⟩ h0
    have h1 := congrArg cdNorm hPy
    rw [cdNorm_mul_of_le_three (by decide) γ P y, h0, zero_mul, cdNorm_one] at h1
    exact zero_ne_one h1
  have hunitQ_iff : IsUnit Q ↔ ¬ 3 ∣ n := by
    rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit,
      show QuaternionAlgebra.normForm (-1 : ZMod 5) 0 (-1 : ZMod 5) Q = cdNorm P
        from normForm_twoEquivQuaternion γ P,
      ← hnorm_iff, isUnit_iff_ne_zero]
  exact ⟨hzdT_iff, hzdQ_iff, hinvT_iff, hunitQ_iff⟩

/-- There are no idempotent Pell quaternions (`l = 2`) in `Tower (ZMod 5) 2 (fun _ ↦ -1)` or
`ℍ[ZMod 5, -1, -1]`. -/
theorem pell_quaternion_zmod_five_not_idempotent (n : ℕ) :
    let γ : Fin 2 → ZMod 5 := fun _ ↦ -1
    let P := lElem (ZMod 5) γ 2 n
    let Q : ℍ[ZMod 5, (-1 : ZMod 5), (-1 : ZMod 5)] := twoEquivQuaternion (ZMod 5) γ P
    P * P ≠ P ∧ ¬ IsNontrivialIdempotent P ∧
      Q * Q ≠ Q ∧ ¬ IsNontrivialIdempotent Q := by
  let γ : Fin 2 → ZMod 5 := fun _ ↦ -1
  let P := lElem (ZMod 5) γ 2 n
  let Q : ℍ[ZMod 5, (-1 : ZMod 5), (-1 : ZMod 5)] := twoEquivQuaternion (ZMod 5) γ P
  have hsqP : P * P ≠ P :=
    lElem_mul_self_ne_lElem_zmod_of_odd_dvd (Or.inl rfl) (by decide) (by decide) (by decide)
      isLeast_pos_five_dvd_lNum_two (by decide) (by decide) n
  have hniP : ¬ IsNontrivialIdempotent P :=
    not_isNontrivialIdempotent_lElem_zmod_of_odd_dvd (Or.inl rfl) (by decide) (by decide)
      (by decide) isLeast_pos_five_dvd_lNum_two (by decide) (by decide) n
  have hsqQ : Q * Q ≠ Q := by
    intro h
    have h' : twoEquivQuaternion (ZMod 5) γ (P * P) = twoEquivQuaternion (ZMod 5) γ P := by
      rw [map_mul]
      exact h
    exact hsqP ((twoEquivQuaternion (ZMod 5) γ).injective h')
  have hniQ : ¬ IsNontrivialIdempotent Q := fun h ↦ hsqQ h.2.2
  exact ⟨hsqP, hniP, hsqQ, hniQ⟩

/-- In `Tower (ZMod 7) 2 (fun _ ↦ -1)` and `ℍ[ZMod 7, -1, -1]`, there are no Pell quaternion zero
divisors (`l = 2`), and every Pell quaternion `P_n` (`n : ℕ`) is invertible. -/
theorem pell_quaternion_zmod_seven_no_zeroDivisor_and_invertible (n : ℕ) :
    let γ : Fin 2 → ZMod 7 := fun _ ↦ -1
    let P := lElem (ZMod 7) γ 2 n
    let Q : ℍ[ZMod 7, (-1 : ZMod 7), (-1 : ZMod 7)] := twoEquivQuaternion (ZMod 7) γ P
    (¬ ∃ y : Tower (ZMod 7) 2 γ, y ≠ 0 ∧ P * y = 0) ∧
      (¬ ∃ y : Tower (ZMod 7) 2 γ, y ≠ 0 ∧ y * P = 0) ∧
      (¬ ∃ y : ℍ[ZMod 7, (-1 : ZMod 7), (-1 : ZMod 7)], y ≠ 0 ∧ Q * y = 0) ∧
      (¬ ∃ y : ℍ[ZMod 7, (-1 : ZMod 7), (-1 : ZMod 7)], y ≠ 0 ∧ y * Q = 0) ∧
      (∃ y : Tower (ZMod 7) 2 γ, NonAssocRing.IsTwoSidedInverse P y) ∧
      IsUnit Q := by
  let γ : Fin 2 → ZMod 7 := fun _ ↦ -1
  let P := lElem (ZMod 7) γ 2 n
  let Q : ℍ[ZMod 7, (-1 : ZMod 7), (-1 : ZMod 7)] := twoEquivQuaternion (ZMod 7) γ P
  have hinv := isTwoSidedInverse_lElem_zmod_of_even (l := 2) (t := 2) (q := 7) (d := 6)
    (by decide) (by decide) le_rfl (by decide) isLeast_pos_seven_dvd_lNum_two
    (by decide) n
  let yP := (cdNorm (lElem (ZMod 7) γ 2 n))⁻¹ • star (lElem (ZMod 7) γ 2 n)
  have hyP : NonAssocRing.IsTwoSidedInverse P yP := hinv
  have hnoL : ¬ ∃ z : Tower (ZMod 7) 2 γ, z ≠ 0 ∧ P * z = 0 := by
    rintro ⟨z, hz0, hPz⟩
    apply hz0
    calc
      z = (yP * P) * z := by rw [hyP.1, one_mul]
      _ = yP * (P * z) := mul_assoc_two γ yP P z
      _ = 0 := by rw [hPz, mul_zero]
  have hnoR : ¬ ∃ z : Tower (ZMod 7) 2 γ, z ≠ 0 ∧ z * P = 0 := by
    rintro ⟨z, hz0, hzP⟩
    apply hz0
    calc
      z = z * (P * yP) := by rw [hyP.2, mul_one]
      _ = (z * P) * yP := (mul_assoc_two γ z P yP).symm
      _ = 0 := by rw [hzP, zero_mul]
  let yQ : ℍ[ZMod 7, (-1 : ZMod 7), (-1 : ZMod 7)] := twoEquivQuaternion (ZMod 7) γ yP
  have hunitQ : IsUnit Q := ⟨⟨Q, yQ,
    by change twoEquivQuaternion (ZMod 7) γ P * twoEquivQuaternion (ZMod 7) γ yP = 1
       rw [← map_mul, hyP.2, map_one],
    by change twoEquivQuaternion (ZMod 7) γ yP * twoEquivQuaternion (ZMod 7) γ P = 1
       rw [← map_mul, hyP.1, map_one]⟩, rfl⟩
  have hnoQL : ¬ ∃ z : ℍ[ZMod 7, (-1 : ZMod 7), (-1 : ZMod 7)], z ≠ 0 ∧ Q * z = 0 := by
    rintro ⟨z, hz0, hQz⟩
    exact hz0 (hunitQ.mul_right_eq_zero.mp hQz)
  have hnoQR : ¬ ∃ z : ℍ[ZMod 7, (-1 : ZMod 7), (-1 : ZMod 7)], z ≠ 0 ∧ z * Q = 0 := by
    rintro ⟨z, hz0, hzQ⟩
    exact hz0 (hunitQ.mul_left_eq_zero.mp hzQ)
  exact ⟨hnoL, hnoR, hnoQL, hnoQR, ⟨yP, hyP⟩, hunitQ⟩

/-! ### 3. Concrete non-vacuity checks -/

/-- Rational quaternion splitting (`q = 5` splits, `q = 3` does not split) and invertibility of
$l$-quaternions (`l = 1, 2`). -/
example :
    Nonempty (ℍ[ℚ, (-1 : ℚ), (5 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Nonempty (ℍ[ℚ, (-1 : ℚ), (3 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧
      (∃ y : Tower ℚ 2 ![-1, (5 : ℚ)],
        NonAssocRing.IsTwoSidedInverse (lElem ℚ ![-1, (5 : ℚ)] 1 0) y) ∧
      (∃ y : Tower ℚ 2 ![-1, (3 : ℚ)],
        NonAssocRing.IsTwoSidedInverse (lElem ℚ ![-1, (3 : ℚ)] 2 0) y) := by
  have h5 := rat_neg_one_prime_split_and_lElem_invertible (l := 1) (q := 5) (by decide) (by decide)
  have h3 := rat_neg_one_prime_split_and_lElem_invertible (l := 2) (q := 3) (by decide) (by decide)
  exact ⟨h5.1.mpr (Or.inr rfl), fun hs ↦ by rcases h3.1.mp hs with h | h <;> simp_all,
    h5.2.2.2.1 0, h3.2.2.2.1 0⟩

/-- Concrete real sedenion sanity check (`l = 1`): `P_1` has positive norm and is two-sided
invertible despite sedenions having zero divisors. -/
example :
    cdNorm (lElem ℝ (fun _ : Fin 4 ↦ (-1 : ℝ)) 1 1) ≠ 0 ∧
      ∃ y : Tower ℝ 4 (fun _ : Fin 4 ↦ (-1 : ℝ)),
        NonAssocRing.IsTwoSidedInverse (lElem ℝ (fun _ : Fin 4 ↦ (-1 : ℝ)) 1 1) y :=
  let h := real_sedenion_lElem_one_norm_and_invertible 1
  ⟨h.2.2.1, h.2.2.2⟩

/-- Concrete `ZMod 5` and `ZMod 7` Pell quaternion sanity checks (`n = 3` vs. `n = 1` over `ZMod 5`,
and `n = 0` over `ZMod 7`). -/
example :
    (∃ y : Tower (ZMod 5) 2 (fun _ : Fin 2 ↦ (-1 : ZMod 5)),
        y ≠ 0 ∧ lElem (ZMod 5) (fun _ : Fin 2 ↦ (-1 : ZMod 5)) 2 3 * y = 0) ∧
      (∃ y : Tower (ZMod 5) 2 (fun _ : Fin 2 ↦ (-1 : ZMod 5)),
        NonAssocRing.IsTwoSidedInverse
          (lElem (ZMod 5) (fun _ : Fin 2 ↦ (-1 : ZMod 5)) 2 1) y) ∧
      IsUnit (twoEquivQuaternion (ZMod 7) (fun _ : Fin 2 ↦ (-1 : ZMod 7))
        (lElem (ZMod 7) (fun _ : Fin 2 ↦ (-1 : ZMod 7)) 2 0) :
        ℍ[ZMod 7, (-1 : ZMod 7), (-1 : ZMod 7)]) := by
  have h53 := pell_quaternion_zmod_five_zeroDivisor_iff 3
  have h51 := pell_quaternion_zmod_five_zeroDivisor_iff 1
  have h70 := pell_quaternion_zmod_seven_no_zeroDivisor_and_invertible 0
  exact ⟨(h53.1.mpr (by decide)).2, h51.2.2.1.mpr (by decide), h70.2.2.2.2.2⟩

end Section4Examples

end Papers.arxiv_1807_05601
