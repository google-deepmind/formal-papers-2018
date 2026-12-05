module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Gorodetsky, "Mean values of arithmetic
   functions in short intervals and in arithmetic progressions in the large-degree limit",
   arXiv:1810.00483 (v2), https://arxiv.org/abs/1810.00483, DOI: https://doi.org/10.1112/mtk.12032.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_00483.AnalyticLemmas
public import Papers.arxiv_1810_00483.GenFuncBounds
public import Papers.arxiv_1810_00483.HayesCharacters

import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
import PaperLib.NumberTheory.FunctionField.HayesLFunction
import PaperLib.NumberTheory.FunctionField.HayesWeilRH
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Sum Estimates for Factorization Functions Twisted by Hayes Characters

This module proves the prime-polynomial character sum estimates from the unconditional Weil–Rhin
Riemann Hypothesis for Hayes character $L$-functions (`HayesWeilRH`), develops the
generating-series majorization over extended factorization types via symmetric-function base change
and brick-tabloid row-weight bounds, and establishes both the explicit binomial upper bound and the
uniform subexponential bound for degree sums of factorization functions twisted by nontrivial Hayes
characters, under standard Lean axioms.

## Main declarations

* `norm_sum_irreducibles_hayesEval_le_trivial`,
  `norm_sum_irreducibles_one_hayesEval_le_of_ne_one`,
  `norm_sum_irreducibles_hayesEval_le_of_ne_one`, `norm_sum_irreducibles_hayesEval_le`:
  prime-polynomial Hayes character sum bounds (Lemma 3.1).
* `primeSumBoundZ1`, `primeSumBoundZ2`, `degreeSum_factTypeOfPartition_eq_sum_connCoeff_psum`,
  `norm_aeval_psumPart_hayesEval_le`, `sum_norm_degreeSum_factTypeOfPartition_le_permExpect`,
  `sum_norm_degreeSum_factTypeOfPartition_le`,
  `sum_extFactTypesOfSize_norm_degreeSum_le_coeff_paperGenFuncZ`,
  `sum_extFactTypesOfSize_norm_degreeSum_le_choose`,
  `sum_extFactTypesOfSize_norm_degreeSum_le_choose_add_two`,
  `sum_extFactTypesOfSize_norm_degreeSum_le_subexp`: Section 6 generating-series majorization.
* `norm_degreeSum_mul_hayesEval_le_choose`, `norm_degreeSum_mul_hayesEval_le_choose_twenty`,
  `exists_norm_degreeSum_mul_hayesEval_le_subexp`: Theorem 2.1 explicit binomial and uniform
  subexponential bounds.

## Source correspondence

* `MeanValue.tex` (`arXiv:1810.00483v2`):
  * Section 2 (Theorem 2.1, lines 245–254): `norm_degreeSum_mul_hayesEval_le_choose`,
    `norm_degreeSum_mul_hayesEval_le_choose_twenty`,
    `exists_norm_degreeSum_mul_hayesEval_le_subexp`.
  * Section 3.1.2 (Lemma 3.1, lines 332–358): `norm_sum_irreducibles_hayesEval_le_*`.
  * Section 6 (Proof of Theorem 2.1, lines 729–848): `primeSumBoundZ1`, `primeSumBoundZ2`,
    `sum_extFactTypesOfSize_norm_degreeSum_le_*`.
-/

public section

namespace Papers.arxiv_1810_00483

open Finset Polynomial
open scoped Nat PowerSeries

/-! ### 1. Prime Character Sum Bounds from the Riemann Hypothesis -/

section PrimeBounds

private theorem sum_Icc_one_pow_le_two_mul_pow {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_succ]
    nlinarith [pow_nonneg (by linarith : 0 ≤ q) m]

private theorem norm_sum_proper_divisors_irreducibles_pow_le
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]}
    (χ : HayesCharacter Fq ℂ ℓ M) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ d ∈ n.divisors.erase n, (d : ℂ) *
        ∑ P ∈ monicIrreduciblesFinset Fq d, χ.evalPoly P ^ (n / d)‖ ≤
      2 * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := Nat.ofNat_le_cast.mpr Finite.one_lt_card
  have hsub : n.divisors.erase n ⊆ Finset.Icc 1 (n / 2) := fun d hd ↦ by
    obtain ⟨hd_ne, hd_mem⟩ := Finset.mem_erase.mp hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_mem).1
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn
    have hmul := Nat.mul_div_cancel' hd_dvd
    have hquot : 2 ≤ n / d := by
      have := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
      have : n / d ≠ 1 := fun h1 ↦ hd_ne (by rw [h1, mul_one] at hmul; exact hmul)
      omega
    exact Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul_left d hquot).trans_eq hmul)⟩
  have hterm : ∀ d ∈ n.divisors.erase n,
      ‖(d : ℂ) * ∑ P ∈ monicIrreduciblesFinset Fq d, χ.evalPoly P ^ (n / d)‖ ≤ q ^ d :=
    fun d hd ↦ by
      rw [norm_mul, Complex.norm_natCast]
      have hP_le : ‖∑ P ∈ monicIrreduciblesFinset Fq d, χ.evalPoly P ^ (n / d)‖ ≤
          (monicIrreducibleCount Fq d : ℝ) :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun P hP ↦ by
          rw [norm_pow, ← hayesEval_def χ ⟨P, (mem_monicIrreduciblesFinset.mp hP).1⟩]
          exact pow_le_one₀ (norm_nonneg _) (norm_hayesEval_le_one χ _)).trans_eq
          (by rw [Finset.sum_const, card_monicIrreduciblesFinset, nsmul_one])
      have hd_pow : (d : ℝ) * (monicIrreducibleCount Fq d : ℝ) ≤ q ^ d := by
        dsimp only [q]
        exact_mod_cast mul_monicIrreducibleCount_le_natCard_pow (K := Fq)
          (Finset.mem_Icc.mp (hsub hd)).1
      exact (mul_le_mul_of_nonneg_left hP_le (Nat.cast_nonneg d)).trans hd_pow
  calc ‖∑ d ∈ n.divisors.erase n, (d : ℂ) *
          ∑ P ∈ monicIrreduciblesFinset Fq d, χ.evalPoly P ^ (n / d)‖
      ≤ ∑ d ∈ n.divisors.erase n, q ^ d := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), q ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg (by linarith) _
    _ ≤ 2 * q ^ (n / 2) := sum_Icc_one_pow_le_two_mul_pow hq2 (n / 2)
    _ ≤ 2 * q ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast q (n / 2)]
        have h2 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) zero_le_two

/-- Trivial upper bound on a Hayes character sum over monic irreducible polynomials of degree `n`:
for every Hayes character `χ` and `n ≥ 1`, the sum has norm at most `|Fq| ^ n / n`. -/
theorem norm_sum_irreducibles_hayesEval_le_trivial
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]}
    (χ : HayesCharacter Fq ℂ ℓ M) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ P ∈ monicIrreduciblesFinset Fq n, χ.evalPoly P‖ ≤ (Nat.card Fq : ℝ) ^ n / (n : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), mul_comm]
  have hsum : ‖∑ P ∈ monicIrreduciblesFinset Fq n, χ.evalPoly P‖ ≤
      (monicIrreducibleCount Fq n : ℝ) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun P hP ↦ by
      rw [← hayesEval_def χ ⟨P, (mem_monicIrreduciblesFinset.mp hP).1⟩]
      exact norm_hayesEval_le_one χ _).trans_eq
      (by rw [Finset.sum_const, card_monicIrreduciblesFinset, nsmul_one])
  exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)).trans
    (by exact_mod_cast mul_monicIrreducibleCount_le_natCard_pow (K := Fq) hn)

private theorem norm_sum_divisors_mul_irreducibles_pow_le_std
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ d ∈ n.divisors, (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset Fq d, χ.evalPoly P ^ (n / d)‖ ≤
      ((ℓ + M.natDegree - 1 : ℕ) : ℝ) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  obtain ⟨γ, hprod, hnorm⟩ := PaperLib.Polynomial.hayesLPoly_eq_prod_and_norm_mem hM hχ
  rw [sum_divisors_mul_sum_irreducibles_pow_eq_neg_sum_pow hM hχ hprod hn, norm_neg]
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Nat.card_pos
  have hq0 : 0 ≤ q := by linarith
  have hsq : Real.sqrt q ^ n = q ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; congr 1; ring
  have hterm : ∀ i : Fin (hayesLPoly χ).natDegree, ‖γ i ^ n‖ ≤ q ^ ((n : ℝ) / 2) := fun i ↦ by
    rw [norm_pow, ← hsq]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
    rcases hnorm i with h1 | hs <;> [exact h1.le.trans (Real.one_le_sqrt.mpr hq1); exact hs.le]
  calc ‖∑ i : Fin (hayesLPoly χ).natDegree, γ i ^ n‖
      ≤ ∑ i : Fin (hayesLPoly χ).natDegree, ‖γ i ^ n‖ := norm_sum_le _ _
    _ ≤ ((hayesLPoly χ).natDegree : ℝ) * q ^ ((n : ℝ) / 2) :=
        (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
    _ ≤ ((ℓ + M.natDegree - 1 : ℕ) : ℝ) * q ^ ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast natDegree_hayesLPoly_le hM hχ)
          (Real.rpow_nonneg hq0 _)

/-- Degree-`1` prime character sum bound for nontrivial Hayes characters: since `1` has no proper
divisors, the Weil–Rhin bound directly yields `(ℓ + M.natDegree - 1) * √|Fq|`. -/
theorem norm_sum_irreducibles_one_hayesEval_le_of_ne_one
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) :
    ‖∑ P ∈ monicIrreduciblesFinset Fq 1, χ.evalPoly P‖ ≤
      ((ℓ + M.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Nat.card Fq) := by
  simpa [Nat.divisors_one, Real.sqrt_eq_rpow, one_div] using
    norm_sum_divisors_mul_irreducibles_pow_le_std hM hχ (le_refl 1)

/-- Prime character sum bound for a nontrivial Hayes character `χ ≠ 1` at degree `n ≥ 1`,
combining the Riemann Hypothesis prime-power estimate with the trivial prime-count bound. -/
theorem norm_sum_irreducibles_hayesEval_le_of_ne_one
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ P ∈ monicIrreduciblesFinset Fq n, χ.evalPoly P‖ ≤
      min (((Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ)) * ((ℓ + M.natDegree + 1 : ℕ) : ℝ))
        ((Nat.card Fq : ℝ) ^ n / (n : ℝ)) := by
  refine le_min ?_ (norm_sum_irreducibles_hayesEval_le_trivial χ hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hD : 1 ≤ ℓ + M.natDegree := HayesCharacter.one_le_add_natDegree_of_ne_one hM hχ
  have hrh := norm_sum_divisors_mul_irreducibles_pow_le_std hM hχ hn
  have hprop := norm_sum_proper_divisors_irreducibles_pow_le χ hn
  rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩),
    Nat.div_self hn] at hrh
  simp only [pow_one] at hrh
  set S : ℂ := (n : ℂ) * ∑ P ∈ monicIrreduciblesFinset Fq n, χ.evalPoly P
  set E : ℂ := ∑ d ∈ n.divisors.erase n, (d : ℂ) *
    ∑ P ∈ monicIrreduciblesFinset Fq d, χ.evalPoly P ^ (n / d)
  have htri : ‖S‖ ≤ ‖S + E‖ + ‖E‖ := by simpa [add_sub_cancel_right] using norm_sub_le (S + E) E
  have hnormS : ‖S‖ = (n : ℝ) * ‖∑ P ∈ monicIrreduciblesFinset Fq n, χ.evalPoly P‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have hcast : ((ℓ + M.natDegree - 1 : ℕ) : ℝ) + 2 = ((ℓ + M.natDegree + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (ℓ + M.natDegree - 1) + 2 = ℓ + M.natDegree + 1)
  have hq0 : 0 ≤ (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; nlinarith

/-- Combined prime character sum bound for any Hayes character `χ` (`M ≠ 0`, `n ≥ 1`). -/
theorem norm_sum_irreducibles_hayesEval_le
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (χ : HayesCharacter Fq ℂ ℓ M) [Decidable (χ = 1)] {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ P ∈ monicIrreduciblesFinset Fq n, χ.evalPoly P‖ ≤
      if χ = 1 then (Nat.card Fq : ℝ) ^ n / (n : ℝ)
      else min (((Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ)) * ((ℓ + M.natDegree + 1 : ℕ) : ℝ))
        ((Nat.card Fq : ℝ) ^ n / (n : ℝ)) := by
  split_ifs with hχ
  · exact norm_sum_irreducibles_hayesEval_le_trivial χ hn
  · exact norm_sum_irreducibles_hayesEval_le_of_ne_one hM hχ hn

end PrimeBounds

/-! ### 2. Sharp Divisor-Sum and Small-Field Binomial Partial-Sum Estimates -/

section AuxiliaryMajorants

private lemma sum_ite_single_le {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (p₀ : α) (B : ℝ) (hB0 : 0 ≤ B)
    (huniq : ∀ p ∈ S, P p → p = p₀) (hf : ∀ p ∈ S, P p → f p ≤ B) :
    ∑ p ∈ S, (if P p then f p else 0) ≤ B := by
  classical
  calc ∑ p ∈ S, (if P p then f p else 0)
      ≤ ∑ p ∈ S, (if p = p₀ then B else 0) := Finset.sum_le_sum fun p hp ↦ by
        split_ifs with hP hp0 <;> [exact hf p hp hP; exact absurd (huniq p hp hP) hp0;
          exact hB0; exact le_rfl]
    _ ≤ B := by rw [Finset.sum_ite_eq']; split_ifs <;> linarith

private lemma sum_antidiag_fst_le (k a : ℕ) (ha : 1 ≤ a) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ Nat.divisorsAntidiagonal k) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (f : ℕ × ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h1 : ∀ p ∈ S, P p → p.1 = a) (hf : ∀ p ∈ S, P p → f p ≤ B) :
    ∑ p ∈ S, (if P p then f p else 0) ≤ B :=
  sum_ite_single_le S P f (a, k / a) B hB (fun p hp hP ↦ by
    have hp1 := h1 p hp hP; have hm := (Nat.mem_divisorsAntidiagonal.mp (hS hp)).1
    ext <;> [exact hp1; exact (Nat.mul_div_cancel_left p.2 ha).symm.trans
      (congrArg (· / a) (hp1 ▸ hm))]) hf

private lemma sum_antidiag_snd_le (k b : ℕ) (hb : 1 ≤ b) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ Nat.divisorsAntidiagonal k) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (f : ℕ × ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h2 : ∀ p ∈ S, P p → p.2 = b) (hf : ∀ p ∈ S, P p → f p ≤ B) :
    ∑ p ∈ S, (if P p then f p else 0) ≤ B :=
  sum_ite_single_le S P f (k / b, b) B hB (fun p hp hP ↦ by
    have hp2 := h2 p hp hP; have hm := (Nat.mem_divisorsAntidiagonal.mp (hS hp)).1
    ext <;> [exact (Nat.mul_div_cancel p.1 hb).symm.trans
      (congrArg (· / b) (hp2 ▸ hm)); exact hp2]) hf

private lemma card_filter_antidiag_le {k a b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    ((Nat.divisorsAntidiagonal k).filter fun p ↦ a ≤ p.1 ∧ b ≤ p.2).card ≤ k / b + 1 - a := by
  set T := (Nat.divisorsAntidiagonal k).filter fun p ↦ a ≤ p.1 ∧ b ≤ p.2
  have hsub : T.image Prod.fst ⊆ Finset.Icc a (k / b) := fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpA, ha1, hb2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨ha1, (Nat.le_div_iff_mul_le hb).mpr
      ((Nat.mul_le_mul_left p.1 hb2).trans_eq (Nat.mem_divisorsAntidiagonal.mp hpA).1)⟩
  have hinj : ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁.1 = p₂.1 → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have h1 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp₁).1).1
    have h2 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp₂).1).1
    have hp_pos : 0 < p₁.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h1; omega
    ext <;> [exact heq; exact Nat.eq_of_mul_eq_mul_left hp_pos (h1.trans (heq ▸ h2.symm))]
  exact (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]))

private lemma sum_divisorsAntidiagonal_two_pow_mul_rpow_le_six
    {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Nat.divisorsAntidiagonal n, (2 : ℝ) ^ p.1 * x ^ p.2 ≤ 6 * x ^ n := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set S := Nat.divisorsAntidiagonal n
  let term : ℕ × ℕ → ℝ := fun p ↦ (2 : ℝ) ^ p.1 * x ^ p.2
  have hmem : ∀ p ∈ S, p.1 * p.2 = n ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp ↦ by
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    exact ⟨hprod, Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod; omega,
      Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod; omega⟩
  have hdecomp : ∀ p ∈ S, term p =
      (if p.1 = 1 then term p else 0) + (if p.1 ≠ 1 ∧ p.2 = 1 then term p else 0) +
      (if p.1 = 2 ∧ 2 ≤ p.2 then term p else 0) + (if 3 ≤ p.1 ∧ p.2 = 2 then term p else 0) +
      (if 3 ≤ p.1 ∧ 3 ≤ p.2 then term p else 0) := fun p hp ↦ by
    obtain ⟨_, hp1, hp2⟩ := hmem p hp
    rcases eq_or_ne p.1 1 with h1 | h1; · simp [h1]
    rcases eq_or_ne p.2 1 with h2 | h2; · simp [h1, h2]
    rcases eq_or_ne p.1 2 with h1' | h1'; · simp [h1', h2, show 2 ≤ p.2 by omega]
    rcases eq_or_ne p.2 2 with h2' | h2' <;>
      simp [h1, h1', h2', show 3 ≤ p.1 by omega, show p.2 ≠ 1 by omega, show 2 ≤ p.2 by omega,
        show (3 ≤ p.2) ↔ p.2 ≠ 2 by omega]
  change ∑ p ∈ S, term p ≤ 6 * x ^ n
  rw [Finset.sum_congr rfl hdecomp]; simp only [Finset.sum_add_distrib]
  have hx_step : 2 * x ^ (n - 1) ≤ x ^ n := (mul_le_mul_of_nonneg_right hx
    (pow_nonneg hx0 _)).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hn])
  have hs1 := sum_antidiag_fst_le n 1 le_rfl S Subset.rfl (fun p ↦ p.1 = 1) term (2 * x ^ n)
    (by positivity) (fun _ _ h ↦ h) fun p hp h1 ↦ by
      dsimp [term]; obtain ⟨hprod, _⟩ := hmem p hp; rw [h1, one_mul] at hprod
      rw [h1, hprod, pow_one]
  have hs2 := sum_antidiag_snd_le n 1 le_rfl S Subset.rfl (fun p ↦ p.1 ≠ 1 ∧ p.2 = 1) term
    (2 * x ^ n) (by positivity) (fun _ _ h ↦ h.2) fun p hp h ↦ by
      dsimp [term]; obtain ⟨hprod, _⟩ := hmem p hp; rw [h.2, mul_one] at hprod
      rw [hprod, h.2, pow_one, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hn]]
      exact (by gcongr : 2 * (2 : ℝ) ^ (n - 1) * x ≤ 2 * x ^ (n - 1) * x).trans_eq
        (by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn])
  have hs3 := sum_antidiag_fst_le n 2 (by omega) S Subset.rfl (fun p ↦ p.1 = 2 ∧ 2 ≤ p.2) term
    (x ^ n) (by positivity) (fun _ _ h ↦ h.1) fun p hp h ↦ by
      dsimp [term]; obtain ⟨hprod, _⟩ := hmem p hp; rw [h.1] at hprod ⊢
      exact ((by gcongr : (2 : ℝ) ^ 2 * x ^ p.2 ≤ x ^ 2 * x ^ p.2).trans_eq
        (pow_add x 2 p.2).symm).trans (pow_le_pow_right₀ hx1 (by have := h.2; omega))
  have hs4 := sum_antidiag_snd_le n 2 (by omega) S Subset.rfl (fun p ↦ 3 ≤ p.1 ∧ p.2 = 2) term
    (0.5 * x ^ n) (by positivity) (fun _ _ h ↦ h.2) fun p hp h ↦ by
      dsimp [term]; obtain ⟨hprod, _⟩ := hmem p hp; rw [h.2] at hprod ⊢
      have h1 := ((by gcongr : (2 : ℝ) ^ p.1 * x ^ 2 ≤ x ^ p.1 * x ^ 2).trans_eq
        (pow_add x p.1 2).symm).trans
        (pow_le_pow_right₀ hx1 (by have := h.1; omega : p.1 + 2 ≤ n - 1))
      linarith
  have hs5 : ∑ p ∈ S, (if 3 ≤ p.1 ∧ 3 ≤ p.2 then term p else 0) ≤ 0.5 * x ^ n := by
    by_cases hn9 : n < 9
    · rw [Finset.sum_eq_zero fun p hp ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [ite_eq_right_iff]; intro h
        have := Nat.mul_le_mul h.1 h.2; omega]; positivity
    · set k := n / 3 + 1 - 3; set T := S.filter fun p ↦ 3 ≤ p.1 ∧ 3 ≤ p.2
      have hterm_T : ∀ p ∈ T, term p ≤ x ^ (n / 3 + 3) := fun p hp ↦ by
        dsimp [term]; obtain ⟨hpS, hp1, hp2⟩ := Finset.mem_filter.mp hp
        have hprod_z : (p.1 : ℤ) * p.2 = n := by exact_mod_cast (hmem p hpS).1
        have : 3 * ((p.1 : ℤ) + p.2) ≤ (n : ℤ) + 9 := by
          nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ p.1 - 3) (by omega : (0 : ℤ) ≤ p.2 - 3)]
        exact ((by gcongr : (2 : ℝ) ^ p.1 * x ^ p.2 ≤ x ^ p.1 * x ^ p.2).trans_eq
          (pow_add x p.1 p.2).symm).trans (pow_le_pow_right₀ hx1 (by omega))
      have hc : (T.card : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr
        ((card_filter_antidiag_le hn (by omega)).trans (Nat.lt_two_pow_self (n := k)).le)
      rw [(Finset.sum_filter _ _).symm]
      have h1 : ∑ p ∈ T, term p ≤ x ^ (n - 1) :=
        ((Finset.sum_le_sum hterm_T).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans <|
          (mul_le_mul_of_nonneg_right hc (by positivity)).trans <|
          ((by push_cast; gcongr : ((2 ^ k : ℕ) : ℝ) * x ^ (n / 3 + 3) ≤
            x ^ k * x ^ (n / 3 + 3)).trans_eq (pow_add x k _).symm).trans
            (pow_le_pow_right₀ hx1 (by omega))
      linarith
  linarith

private lemma sum_choose_range_two_le_sqrt_two (m : ℕ) :
    (∑ i ∈ Finset.range 2, (m.choose i : ℝ)) ≤ 2 * (Real.sqrt 2) ^ m := by
  have hnat : (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
    rcases Nat.lt_or_ge m 3 with hm | hm; · interval_cases m <;> norm_num
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hs : (r + 3 + 1 + 1) ^ 2 ≤ 2 * (r + 3 + 1) ^ 2 := by
        rw [show 2 * (r + 3 + 1) ^ 2 = (r + 3 + 1 + 1) ^ 2 + (r ^ 2 + 6 * r + 7) by ring]; omega
      exact hs.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [pow_succ]; ring))
  rw [show ∑ i ∈ Finset.range 2, (m.choose i : ℝ) = (m : ℝ) + 1 by
    simp [Finset.sum_range_succ, add_comm]]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num)]; exact_mod_cast hnat

private lemma sum_choose_range_three_le_sqrt_two (m : ℕ) :
    (∑ i ∈ Finset.range 3, (m.choose i : ℝ)) ≤ 3 * (Real.sqrt 2) ^ m := by
  have hnat : (m ^ 2 + m + 2) ^ 2 ≤ 36 * 2 ^ m := by
    rcases Nat.lt_or_ge m 5 with hm | hm; · interval_cases m <;> norm_num
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hs : ((r + 5 + 1) ^ 2 + (r + 5 + 1) + 2) ^ 2 ≤
          2 * ((r + 5) ^ 2 + (r + 5) + 2) ^ 2 := by
        rw [show 2 * ((r + 5) ^ 2 + (r + 5) + 2) ^ 2 = ((r + 5 + 1) ^ 2 + (r + 5 + 1) + 2) ^ 2 +
          (r ^ 4 + 18 * r ^ 3 + 113 * r ^ 2 + 264 * r + 112) by ring]; omega
      exact hs.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by rw [pow_succ]; ring))
  have h2s : 2 * ∑ i ∈ Finset.range 3, m.choose i = m ^ 2 + m + 2 := by
    clear hnat; induction m with
    | zero => decide
    | succ m ih =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_succ_succ, Nat.choose_one_right] at ih ⊢; linarith
  have hsq : (2 * ∑ i ∈ Finset.range 3, (m.choose i : ℝ)) ^ 2 ≤ (6 * (Real.sqrt 2) ^ m) ^ 2 := by
    rw [show 2 * ∑ i ∈ Finset.range 3, (m.choose i : ℝ) = ((m ^ 2 + m + 2 : ℕ) : ℝ) by
      rw [← h2s]; push_cast; rfl, mul_pow, ← pow_mul, mul_comm m 2, pow_mul,
      Real.sq_sqrt (by norm_num)]
    exact_mod_cast hnat
  linarith [le_of_sq_le_sq hsq (by positivity)]

private lemma sum_choose_range_four_le_sqrt_three (m : ℕ) :
    (∑ i ∈ Finset.range 4, (m.choose i : ℝ)) ≤ 2 * (Real.sqrt 3) ^ m := by
  have hnat : (m ^ 3 + 5 * m + 6) ^ 2 ≤ 144 * 3 ^ m := by
    rcases Nat.lt_or_ge m 5 with hm | hm; · interval_cases m <;> norm_num
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hs : ((r + 5 + 1) ^ 3 + 5 * (r + 5 + 1) + 6) ^ 2 ≤
          3 * ((r + 5) ^ 3 + 5 * (r + 5) + 6) ^ 2 := by
        rw [show 3 * ((r + 5) ^ 3 + 5 * (r + 5) + 6) ^ 2 =
          ((r + 5 + 1) ^ 3 + 5 * (r + 5 + 1) + 6) ^ 2 + (2 * r ^ 6 + 54 * r ^ 5 + 605 * r ^ 4 +
            3564 * r ^ 3 + 11399 * r ^ 2 + 17928 * r + 9504) by ring]; omega
      exact hs.trans ((Nat.mul_le_mul_left 3 ih).trans_eq (by rw [pow_succ]; ring))
  have h6s : 6 * ∑ i ∈ Finset.range 4, m.choose i = m ^ 3 + 5 * m + 6 := by
    clear hnat; induction m with
    | zero => decide
    | succ m ih =>
      have h2 := Nat.choose_two_right m ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      rcases m with _ | k <;> simp only [Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_succ_succ,
        Nat.choose_one_right, Nat.add_sub_cancel] at ih h2 ⊢ <;> nlinarith
  have hsq : (6 * ∑ i ∈ Finset.range 4, (m.choose i : ℝ)) ^ 2 ≤ (12 * (Real.sqrt 3) ^ m) ^ 2 := by
    rw [show 6 * ∑ i ∈ Finset.range 4, (m.choose i : ℝ) = ((m ^ 3 + 5 * m + 6 : ℕ) : ℝ) by
      rw [← h6s]; push_cast; rfl, mul_pow, ← pow_mul, mul_comm m 2, pow_mul,
      Real.sq_sqrt (by norm_num)]
    exact_mod_cast hnat
  linarith [le_of_sq_le_sq hsq (by positivity)]

private lemma sum_choose_le_two_pow (m k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ)) ≤ (2 : ℝ) ^ m := by
  have hnat : ∑ i ∈ Finset.range (k + 1), m.choose i ≤ 2 ^ m := by
    by_cases hkm : k ≤ m
    · exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hkm))).trans_eq
        (Nat.sum_range_choose m)
    · rw [← Nat.sum_range_choose m]
      exact le_of_eq (Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ k + 1))
        fun i _ hi ↦ Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hi; omega)).symm
  exact_mod_cast hnat

private noncomputable def sliceBase (q : ℝ) (d : ℕ) : ℝ :=
  if d ≤ 2 then min 2 (Real.sqrt q) else 2

private noncomputable def slicePrefactor (qNat d : ℕ) : ℝ :=
  if qNat = 2 then (if d = 1 then 3 else if d = 2 then 2 else 1)
  else if qNat = 3 then (if d ≤ 2 then 2 else 1) else 1

private lemma sliceBase_nonneg (q : ℝ) (d : ℕ) : 0 ≤ sliceBase q d := by
  dsimp [sliceBase]
  split_ifs <;> [exact le_min zero_le_two (Real.sqrt_nonneg q); exact zero_le_two]

private lemma sliceBase_le_two (q : ℝ) (d : ℕ) : sliceBase q d ≤ 2 := by
  dsimp [sliceBase]; split_ifs <;> [exact min_le_left 2 _; exact le_rfl]

private lemma prod_slicePrefactor_le (qNat n : ℕ) :
    (∏ d ∈ Finset.Icc 1 n, slicePrefactor qNat d) ≤ 7 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · simp
  · rw [Finset.Icc_self, Finset.prod_singleton]; dsimp [slicePrefactor]; split_ifs <;> norm_num
  · have hsplit : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hrest : ∀ d ∈ Finset.Icc 3 n, slicePrefactor qNat d = 1 := fun d hd ↦ by
      have hd3 := (Finset.mem_Icc.mp hd).1; dsimp [slicePrefactor]
      rw [ite_eq_right (by omega : d ≠ 1), ite_eq_right (by omega : d ≠ 2),
        ite_eq_right (by omega : ¬ d ≤ 2), ite_self, ite_self]
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_congr rfl hrest, Finset.prod_const_one, mul_one]
    dsimp [slicePrefactor]; split_ifs <;> norm_num

private lemma sum_choose_monicIrreducibleCount_le
    {Fq : Type*} [Field Fq] [Finite Fq] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (∑ i ∈ Finset.range (monicIrreducibleCount Fq d + 1), (m.choose i : ℝ)) ≤
      slicePrefactor (Nat.card Fq) d * (sliceBase (Nat.card Fq) d) ^ m := by
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  rw [slicePrefactor, sliceBase]
  rcases (by omega : Nat.card Fq = 2 ∨ Nat.card Fq = 3 ∨ 4 ≤ Nat.card Fq) with hq | hq | hq
  · have hmin : min (2 : ℝ) (Real.sqrt (Nat.card Fq : ℝ)) = Real.sqrt 2 := by
      rw [hq, Nat.cast_ofNat]
      exact min_eq_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    rw [ite_eq_left hq]
    rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
    · rw [ite_eq_left rfl, ite_eq_left (by decide), hmin,
        (monicIrreducibleCount_one (K := Fq)).trans hq]
      exact sum_choose_range_three_le_sqrt_two m
    · have h2c := two_mul_monicIrreducibleCount_two (K := Fq); rw [hq] at h2c
      rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left (by decide), hmin,
        show monicIrreducibleCount Fq 2 = 1 by omega]
      exact sum_choose_range_two_le_sqrt_two m
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), one_mul]
      exact sum_choose_le_two_pow m _
  · have hmin : min (2 : ℝ) (Real.sqrt (Nat.card Fq : ℝ)) = Real.sqrt 3 := by
      rw [hq, Nat.cast_ofNat]
      exact min_eq_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    rw [ite_eq_right (by omega), ite_eq_left hq]
    by_cases hdle2 : d ≤ 2
    · have hc : monicIrreducibleCount Fq d = 3 := by
        rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
        · exact (monicIrreducibleCount_one (K := Fq)).trans hq
        · have h2c := two_mul_monicIrreducibleCount_two (K := Fq); rw [hq] at h2c; omega
      rw [ite_eq_left hdle2, ite_eq_left hdle2, hmin, hc]
      exact sum_choose_range_four_le_sqrt_three m
    · rw [ite_eq_right hdle2, ite_eq_right hdle2, one_mul]; exact sum_choose_le_two_pow m _
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), one_mul,
      min_eq_left (Real.le_sqrt_of_sq_le (by exact_mod_cast hq)), ite_self]
    exact sum_choose_le_two_pow m _

private lemma sum_divisorsAntidiagonal_two_le_fst_sliceBase_le
    {x : ℝ} (hx : Real.sqrt 2 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    ∑ p ∈ (Nat.divisorsAntidiagonal k).filter (fun p ↦ 2 ≤ p.1),
      (if p.2 ≤ 2 then min 2 x else 2) ^ p.1 * (x ^ 2) ^ p.2 ≤ 16 * x ^ k := by
  have hx0 : 0 ≤ x := (Real.sqrt_nonneg 2).trans hx
  have hx1 : 1 ≤ x := (Real.one_le_sqrt.mpr (by norm_num)).trans hx
  have hxsq : 2 ≤ x ^ 2 := by simpa using pow_le_pow_left₀ (Real.sqrt_nonneg 2) hx 2
  set b : ℕ → ℝ := fun d ↦ if d ≤ 2 then min 2 x else 2
  let term : ℕ × ℕ → ℝ := fun p ↦ b p.2 ^ p.1 * (x ^ 2) ^ p.2
  have hb0 : ∀ d, 0 ≤ b d := fun d ↦ by dsimp [b]; split_ifs <;> positivity
  have hb_le2 : ∀ d, b d ≤ 2 := fun d ↦ by
    dsimp [b]; split_ifs <;> [exact min_le_left 2 x; exact le_rfl]
  have hb_small_x : ∀ d, d ≤ 2 → b d ≤ x := fun d hd ↦ by
    dsimp [b]; rw [ite_eq_left hd]; exact min_le_right 2 x
  have hb_gt2 : ∀ d, 3 ≤ d → b d = 2 := fun d hd ↦ ite_eq_right (by omega)
  set S := (Nat.divisorsAntidiagonal k).filter fun p ↦ 2 ≤ p.1
  have hS : S ⊆ Nat.divisorsAntidiagonal k := Finset.filter_subset _ _
  have hmem : ∀ p ∈ S, p.1 * p.2 = k ∧ 2 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp ↦ by
    obtain ⟨hp_ant, hp1⟩ := Finset.mem_filter.mp hp
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp_ant).1
    exact ⟨hprod, hp1, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hprod; omega⟩
  have hdecomp : ∀ p ∈ S, term p =
      (if p.2 = 1 then term p else 0) + (if p.2 = 2 then term p else 0) +
      (if p.1 = 2 ∧ 3 ≤ p.2 then term p else 0) + (if p.1 = 3 ∧ 3 ≤ p.2 then term p else 0) +
      (if 4 ≤ p.1 ∧ p.2 = 3 then term p else 0) + (if p.1 = 4 ∧ 4 ≤ p.2 then term p else 0) +
      (if 5 ≤ p.1 ∧ 4 ≤ p.2 then term p else 0) := fun p hp ↦ by
    obtain ⟨_, hp1, hp2⟩ := hmem p hp
    rcases eq_or_ne p.2 1 with hd1 | hd1; · simp [hd1]
    rcases eq_or_ne p.2 2 with hd2 | hd2; · simp [hd2]
    rcases eq_or_ne p.1 2 with hj2 | hj2; · simp [hd1, hd2, hj2, show 3 ≤ p.2 by omega]
    rcases eq_or_ne p.1 3 with hj3 | hj3; · simp [hd1, hd2, hj3, show 3 ≤ p.2 by omega]
    rcases eq_or_ne p.2 3 with hd3 | hd3; · simp [hj2, hj3, show 4 ≤ p.1 by omega, hd3]
    rcases eq_or_ne p.1 4 with hj4 | hj4
    · simp [hd1, hd2, hd3, hj4, show 4 ≤ p.2 by omega]
    · simp [hd1, hd2, hd3, hj2, hj3, hj4, show 5 ≤ p.1 by omega, show 4 ≤ p.2 by omega]
  change ∑ p ∈ S, term p ≤ 16 * x ^ k
  rw [Finset.sum_congr rfl hdecomp]; simp only [Finset.sum_add_distrib]
  have hs1 := sum_antidiag_snd_le k 1 le_rfl S hS (fun p ↦ p.2 = 1) term (4 * x ^ k)
    (by positivity) (fun _ _ h ↦ h) fun p hp hd1 ↦ by
      dsimp [term]; obtain ⟨hprod, hp1, _⟩ := hmem p hp; rw [hd1, mul_one] at hprod
      rw [hprod, hd1, pow_one, show b 1 ^ k = b 1 ^ 2 * b 1 ^ (k - 2) by
        rw [← pow_add, show 2 + (k - 2) = k by omega]]
      have h1 : b 1 ^ 2 ≤ 4 := (pow_le_pow_left₀ (hb0 1) (hb_le2 1) 2).trans_eq (by norm_num)
      have h2 : b 1 ^ (k - 2) ≤ x ^ (k - 2) :=
        pow_le_pow_left₀ (hb0 1) (hb_small_x 1 (by decide)) _
      exact (by gcongr : b 1 ^ 2 * b 1 ^ (k - 2) * x ^ 2 ≤ 4 * x ^ (k - 2) * x ^ 2).trans_eq
        (by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)])
  have hs2 := sum_antidiag_snd_le k 2 (by omega) S hS (fun p ↦ p.2 = 2) term
    (if k = 4 then 4 * x ^ k else 2 * x ^ k) (by split_ifs <;> positivity) (fun _ _ h ↦ h)
    fun p hp hd2 ↦ by
      dsimp [term]; obtain ⟨hprod, hp1, _⟩ := hmem p hp; rw [hd2] at hprod ⊢
      rw [← pow_mul, show 2 * 2 = 4 from rfl]; split_ifs with hk4
      · rw [show p.1 = 2 by omega, hk4]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (hb0 2) (hb_le2 2) 2).trans_eq (by norm_num)) (by positivity)
      · rcases eq_or_ne p.1 3 with hj3 | hj3
        · rw [hj3, show k = 6 by omega, show b 2 ^ 3 * x ^ 4 = b 2 * b 2 ^ 2 * x ^ 4 by ring]
          exact (by gcongr <;> [exact hb_le2 2; exact hb_small_x 2 le_rfl] :
            b 2 * b 2 ^ 2 * x ^ 4 ≤ 2 * x ^ 2 * x ^ 4).trans_eq (by ring)
        · exact (((by gcongr; exact hb_small_x 2 le_rfl : b 2 ^ p.1 * x ^ 4 ≤
              x ^ p.1 * x ^ 4).trans_eq (pow_add x p.1 4).symm).trans
            (pow_le_pow_right₀ hx1 (by omega : p.1 + 4 ≤ k))).trans
            (by linarith [pow_nonneg hx0 k])
  have hs3 := sum_antidiag_fst_le k 2 (by omega) S hS (fun p ↦ p.1 = 2 ∧ 3 ≤ p.2) term
    (if k = 4 then 0 else 4 * x ^ k) (by split_ifs <;> positivity) (fun _ _ h ↦ h.1)
    fun p hp h ↦ by
      dsimp [term]; obtain ⟨hprod, _⟩ := hmem p hp; rw [h.1] at hprod ⊢
      split_ifs with hk4
      · exfalso; have := h.2; omega
      · rw [hb_gt2 p.2 h.2, ← pow_mul, hprod]; norm_num
  have hs4 := sum_antidiag_fst_le k 3 (by omega) S hS (fun p ↦ p.1 = 3 ∧ 3 ≤ p.2) term
    (if k = 9 then 3 * x ^ k else 2 * x ^ k) (by split_ifs <;> positivity) (fun _ _ h ↦ h.1)
    fun p hp h ↦ by
      dsimp [term]; obtain ⟨hprod, _⟩ := hmem p hp; rw [h.1] at hprod ⊢
      rw [hb_gt2 p.2 h.2, ← pow_mul]; split_ifs with hk9
      · rw [show p.2 = 3 by omega, hk9, show 2 * 3 = 6 from rfl]
        have h43 : (4 : ℝ) ≤ 3 * x := le_of_sq_le_sq (by nlinarith) (by positivity)
        calc (2 : ℝ) ^ 3 * x ^ 6 = 4 * (2 * x ^ 6) := by ring
          _ ≤ 4 * (x ^ 2 * x ^ 6) := by gcongr
          _ = 4 * x ^ 8 := by ring
          _ ≤ (3 * x) * x ^ 8 := by gcongr
          _ = 3 * x ^ 9 := by ring
      · have hx4 : (4 : ℝ) ≤ x ^ 4 := by nlinarith
        calc (2 : ℝ) ^ 3 * x ^ (2 * p.2) = 2 * (4 * x ^ (2 * p.2)) := by ring
          _ ≤ 2 * (x ^ 4 * x ^ (2 * p.2)) := by gcongr
          _ = 2 * x ^ (4 + 2 * p.2) := by rw [← pow_add]
          _ ≤ 2 * x ^ k := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1 (by have := h.2; omega)) zero_le_two
  have hs5 := sum_antidiag_snd_le k 3 (by omega) S hS (fun p ↦ 4 ≤ p.1 ∧ p.2 = 3) term
    (if k = 9 then 0 else 2 * x ^ k) (by split_ifs <;> positivity) (fun _ _ h ↦ h.2)
    fun p hp h ↦ by
      dsimp [term]; obtain ⟨hprod, _⟩ := hmem p hp; rw [h.2] at hprod ⊢
      split_ifs with hk9
      · exfalso; have := h.1; omega
      · rw [hb_gt2 3 le_rfl, ← pow_mul, show 2 * 3 = 6 from rfl]
        rcases (by have := h.1; omega : p.1 = 4 ∨ p.1 = 5 ∨ 6 ≤ p.1) with hj4 | hj5 | hj6
        · rw [hj4, show k = 12 by omega, show (2 : ℝ) ^ 4 * x ^ 6 = 2 * (2 ^ 3 * x ^ 6) by ring]
          exact (by gcongr : 2 * ((2 : ℝ) ^ 3 * x ^ 6) ≤ 2 * ((x ^ 2) ^ 3 * x ^ 6)).trans_eq
            (by ring)
        · rw [hj5, show k = 15 by omega, show (2 : ℝ) ^ 5 * x ^ 6 = 2 * (2 ^ 4 * x ^ 6) by ring]
          exact ((by gcongr : 2 * ((2 : ℝ) ^ 4 * x ^ 6) ≤ 2 * ((x ^ 2) ^ 4 * x ^ 6)).trans_eq
            (by rw [← pow_mul, ← pow_add])).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) zero_le_two)
        · exact (((by gcongr : (2 : ℝ) ^ p.1 * x ^ 6 ≤ (x ^ 2) ^ p.1 * x ^ 6).trans_eq
            (by rw [← pow_mul, ← pow_add])).trans
            (pow_le_pow_right₀ hx1 (by omega : 2 * p.1 + 6 ≤ k))).trans
            (by linarith [pow_nonneg hx0 k])
  have hs6 := sum_antidiag_fst_le k 4 (by omega) S hS (fun p ↦ p.1 = 4 ∧ 4 ≤ p.2) term
    (x ^ k) (by positivity) (fun _ _ h ↦ h.1) fun p hp h ↦ by
      dsimp [term]; obtain ⟨hprod, _⟩ := hmem p hp; rw [h.1] at hprod ⊢
      rw [hb_gt2 p.2 (by have := h.2; omega)]
      exact ((by gcongr : (2 : ℝ) ^ 4 * (x ^ 2) ^ p.2 ≤ (x ^ 2) ^ 4 * (x ^ 2) ^ p.2).trans_eq
        (by rw [← pow_mul, ← pow_mul, ← pow_add])).trans
        (pow_le_pow_right₀ hx1 (by have := h.2; omega))
  have hs7 : ∑ p ∈ S, (if 5 ≤ p.1 ∧ 4 ≤ p.2 then term p else 0) ≤ x ^ k := by
    by_cases hk20 : k < 20
    · rw [Finset.sum_eq_zero fun p hp ↦ by
        obtain ⟨hprod, _⟩ := hmem p hp; rw [ite_eq_right_iff]; intro h
        have := Nat.mul_le_mul h.1 h.2; omega]; positivity
    · set m := k / 4 + 1 - 5; set T := S.filter fun p ↦ 5 ≤ p.1 ∧ 4 ≤ p.2
      have hTeq : T = (Nat.divisorsAntidiagonal k).filter fun p ↦ 5 ≤ p.1 ∧ 4 ≤ p.2 := by
        ext p; simp only [T, S, Finset.mem_filter]
        exact ⟨fun ⟨⟨hA, _⟩, h5, h4⟩ ↦ ⟨hA, h5, h4⟩, fun ⟨hA, h5, h4⟩ ↦ ⟨⟨hA, by omega⟩, h5, h4⟩⟩
      have hterm_T : ∀ p ∈ T, term p ≤ x ^ (k / 2 + 8) := fun p hp ↦ by
        dsimp [term]; obtain ⟨hpS, hp1, hp2⟩ := Finset.mem_filter.mp hp
        rw [hb_gt2 p.2 (by omega)]
        have hprod_z : (p.1 : ℤ) * p.2 = k := by exact_mod_cast (hmem p hpS).1
        have : 4 * ((p.1 : ℤ) + p.2) ≤ (k : ℤ) + 16 := by
          nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ p.1 - 4) (by omega : (0 : ℤ) ≤ p.2 - 4)]
        exact ((by gcongr : (2 : ℝ) ^ p.1 * (x ^ 2) ^ p.2 ≤
            (x ^ 2) ^ p.1 * (x ^ 2) ^ p.2).trans_eq
          (by rw [← pow_mul, ← pow_mul, ← pow_add])).trans (pow_le_pow_right₀ hx1 (by omega))
      have hc : (T.card : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := Nat.cast_le.mpr
        ((hTeq ▸ card_filter_antidiag_le hk (by omega)).trans (Nat.lt_two_pow_self (n := m)).le)
      rw [(Finset.sum_filter _ _).symm]
      exact ((Finset.sum_le_sum hterm_T).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hc (by positivity)).trans
          (((by push_cast; gcongr : ((2 ^ m : ℕ) : ℝ) * x ^ (k / 2 + 8) ≤
            (x ^ 2) ^ m * x ^ (k / 2 + 8)).trans_eq
            (by rw [← pow_mul, ← pow_add])).trans (pow_le_pow_right₀ hx1 (by omega))))
  have hs23 : (∑ p ∈ S, if p.2 = 2 then term p else 0) +
      (∑ p ∈ S, if p.1 = 2 ∧ 3 ≤ p.2 then term p else 0) ≤ 6 * x ^ k := by
    by_cases hk4 : k = 4
    · rw [ite_eq_left hk4] at hs2 hs3; linarith [pow_nonneg hx0 k]
    · rw [ite_eq_right hk4] at hs2 hs3; linarith [pow_nonneg hx0 k]
  have hs45 : (∑ p ∈ S, if p.1 = 3 ∧ 3 ≤ p.2 then term p else 0) +
      (∑ p ∈ S, if 4 ≤ p.1 ∧ p.2 = 3 then term p else 0) ≤ 4 * x ^ k := by
    by_cases hk9 : k = 9
    · rw [ite_eq_left hk9] at hs4 hs5; linarith [pow_nonneg hx0 k]
    · rw [ite_eq_right hk9] at hs4 hs5; linarith [pow_nonneg hx0 k]
  linarith

end AuxiliaryMajorants

/-! ### 3. Symmetric Power-Sum Expansion and Generating-Series Majorization -/

section GeneratingSeriesMajorization

/-- The nontrivial-power prime-sum majorant `z_{1, d}` over a field of size `q` at conductor
parameters `ℓ`, `degM` and prime degree `d`. -/
noncomputable def primeSumBoundZ1 (q : ℝ) (ℓ degM d : ℕ) : ℝ :=
  min ((q ^ ((d : ℝ) / 2) / (d : ℝ)) * ((ℓ + degM + 1 : ℕ) : ℝ)) (q ^ d / (d : ℝ))

/-- Definitional unfolding of `primeSumBoundZ1`. -/
theorem primeSumBoundZ1_def : primeSumBoundZ1 = fun (q : ℝ) (ℓ degM d : ℕ) ↦
    min ((q ^ ((d : ℝ) / 2) / (d : ℝ)) * ((ℓ + degM + 1 : ℕ) : ℝ)) (q ^ d / (d : ℝ)) := by
  unfold primeSumBoundZ1; rfl

/-- Evaluation of `primeSumBoundZ1`. -/
@[simp, grind =] theorem primeSumBoundZ1_apply (q : ℝ) (ℓ degM d : ℕ) :
    primeSumBoundZ1 q ℓ degM d =
      min ((q ^ ((d : ℝ) / 2) / (d : ℝ)) * ((ℓ + degM + 1 : ℕ) : ℝ)) (q ^ d / (d : ℝ)) := by
  unfold primeSumBoundZ1; rfl

/-- The trivial prime-sum majorant `z_{2, d} = q ^ d / d` at prime degree `d`. -/
noncomputable def primeSumBoundZ2 (q : ℝ) (d : ℕ) : ℝ := q ^ d / (d : ℝ)

/-- Definitional unfolding of `primeSumBoundZ2`. -/
theorem primeSumBoundZ2_def : primeSumBoundZ2 = fun (q : ℝ) (d : ℕ) ↦ q ^ d / (d : ℝ) := by
  unfold primeSumBoundZ2; rfl

/-- Evaluation of `primeSumBoundZ2`. -/
@[simp, grind =] theorem primeSumBoundZ2_apply (q : ℝ) (d : ℕ) :
    primeSumBoundZ2 q d = q ^ d / (d : ℝ) := by unfold primeSumBoundZ2; rfl

private lemma primeSumBoundZ1_nonneg {q : ℝ} (hq : 0 ≤ q) (ℓ degM d : ℕ) :
    0 ≤ primeSumBoundZ1 q ℓ degM d :=
  le_min (mul_nonneg (div_nonneg (Real.rpow_nonneg hq _) (Nat.cast_nonneg d)) (Nat.cast_nonneg _))
    (div_nonneg (pow_nonneg hq d) (Nat.cast_nonneg d))

private lemma primeSumBoundZ2_nonneg {q : ℝ} (hq : 0 ≤ q) (d : ℕ) :
    0 ≤ primeSumBoundZ2 q d := div_nonneg (pow_nonneg hq d) (Nat.cast_nonneg d)

/-- Power-sum expansion of `degreeSum` on `factTypeInd (factTypeOfPartition lam d hd)` in terms of
prime-degree character power sums. -/
theorem degreeSum_factTypeOfPartition_eq_sum_connCoeff_psum
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ m d : ℕ} {M : Fq[X]}
    (lam : m.Partition) (hd : 1 ≤ d) (χ : HayesCharacter Fq ℂ ℓ M) :
    degreeSum Fq (d * m)
        (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f) =
      ∑ mu : m.Partition, (connCoeff lam mu : ℂ) *
        (mu.parts.map fun r ↦
          ∑ P ∈ monicIrreduciblesFinset Fq d, (χ ^ r).evalPoly P).prod := by
  rw [← size_factTypeOfPartition lam d hd,
    degreeSum_factTypeOfPartition_eq_sum_connCoeff lam hd χ]
  exact Finset.sum_congr rfl fun mu _ ↦ congrArg ((connCoeff lam mu : ℂ) * ·)
    (aeval_psumPart_hayesEval mu χ)

private lemma multiset_norm_prod_le {α : Type*} (s : Multiset α) (f : α → ℂ) (g : α → ℝ)
    (h : ∀ x ∈ s, ‖f x‖ ≤ g x) : ‖(s.map f).prod‖ ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _)
      ((norm_nonneg (f a)).trans (h a (Multiset.mem_cons_self a s)))

/-- Upper bound on the modulus of `MvPolynomial.psumPart` evaluated at prime values of
`hayesEval χ` in terms of `orderOf χ`, `primeSumBoundZ1`, and `primeSumBoundZ2`. -/
theorem norm_aeval_psumPart_hayesEval_le
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ m d : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (mu : m.Partition) (hd : 1 ≤ d) (χ : HayesCharacter Fq ℂ ℓ M) :
    ‖MvPolynomial.aeval
        (fun P : monicIrreduciblesFinset Fq d ↦
          hayesEval χ ⟨P.1, (mem_monicIrreduciblesFinset.mp P.2).1⟩)
        (MvPolynomial.psumPart (monicIrreduciblesFinset Fq d) ℚ mu)‖ ≤
      (mu.parts.map fun r ↦
        if orderOf χ ∣ r then primeSumBoundZ2 (Nat.card Fq) d
        else primeSumBoundZ1 (Nat.card Fq) ℓ M.natDegree d).prod := by
  have _ : Finite (HayesCharacter Fq ℂ ℓ M) := finite_hayesCharacter ℓ hM
  rw [aeval_psumPart_hayesEval]
  refine multiset_norm_prod_le mu.parts _ _ fun r _ ↦ ?_
  split_ifs with hdvd
  · exact norm_sum_irreducibles_hayesEval_le_trivial (χ ^ r) hd
  · exact norm_sum_irreducibles_hayesEval_le_of_ne_one hM
      (mt orderOf_dvd_iff_pow_eq_one.mpr hdvd) hd

private def castPermPart (m : ℕ) (π : Equiv.Perm (Fin m)) : m.Partition :=
  Equiv.cast (congrArg Nat.Partition (Fintype.card_fin m)) π.partition

private lemma castPermPart_parts (m : ℕ) (π : Equiv.Perm (Fin m)) :
    (castPermPart m π).parts = π.partition.parts :=
  TauCeti.parts_equivCast (Fintype.card_fin m) π.partition

private lemma cycleTypeProb_real_eq_card_filter {m : ℕ} (mu : m.Partition) :
    (cycleTypeProb mu : ℝ) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ castPermPart m π = mu).card : ℝ) /
        (m.factorial : ℝ) := by
  classical
  rw [cycleTypeProb_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]; congr 2
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun π ↦ by
    rw [← castPermPart_parts m π, ← Nat.Partition.ext_iff]),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma norm_connCoeff_eq {m : ℕ} (lam mu : m.Partition) :
    ‖(connCoeff lam mu : ℂ)‖ = (brickTabloidTotalWeight lam mu : ℝ) * (cycleTypeProb mu : ℝ) := by
  have hprob_nn : 0 ≤ cycleTypeProb mu := by rw [cycleTypeProb_def]; positivity
  rw [connCoeff_def, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast hprob_nn)]

/-- Permutation-expectation majorant for the sum of `‖degreeSum‖` over partitions `lam` of `m`
with at most `monicIrreducibleCount Fq d` parts. -/
theorem sum_norm_degreeSum_factTypeOfPartition_le_permExpect
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ m d : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (hd : 1 ≤ d) (χ : HayesCharacter Fq ℂ ℓ M) :
    (∑ lam : m.Partition with lam.parts.card ≤ monicIrreducibleCount Fq d,
        ‖degreeSum Fq (d * m)
          (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f)‖) ≤
      permExpect m fun π ↦
        cycleWeightProd (orderOf χ) (primeSumBoundZ1 (Nat.card Fq) ℓ M.natDegree d)
          (primeSumBoundZ2 (Nat.card Fq) d) π *
        ((∑ lam : m.Partition with lam.parts.card ≤ monicIrreducibleCount Fq d,
          brickTabloidTotalWeight lam
            (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin m)) π.partition) : ℕ) : ℝ) := by
  set Lset := Finset.univ.filter fun lam : m.Partition ↦
    lam.parts.card ≤ monicIrreducibleCount Fq d
  set z₁ := primeSumBoundZ1 (Nat.card Fq) ℓ M.natDegree d
  set z₂ := primeSumBoundZ2 (Nat.card Fq) d
  let Pval : m.Partition → ℝ := fun mu ↦
    (mu.parts.map fun r ↦ if orderOf χ ∣ r then z₂ else z₁).prod
  have hstep1 : ∀ lam ∈ Lset, ‖degreeSum Fq (d * m)
        (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f)‖ ≤
      ∑ mu : m.Partition, (brickTabloidTotalWeight lam mu : ℝ) *
        (cycleTypeProb mu : ℝ) * Pval mu := fun lam _ ↦ by
    rw [← size_factTypeOfPartition lam d hd,
      degreeSum_factTypeOfPartition_eq_sum_connCoeff lam hd χ]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun mu _ ↦ ?_)
    rw [norm_mul, norm_connCoeff_eq]
    exact mul_le_mul_of_nonneg_left (norm_aeval_psumPart_hayesEval_le hM mu hd χ)
      (mul_nonneg (Nat.cast_nonneg _) (by rw [cycleTypeProb_def]; positivity))
  calc ∑ lam ∈ Lset, ‖degreeSum Fq (d * m)
          (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f)‖
      ≤ ∑ lam ∈ Lset, ∑ mu : m.Partition,
          (brickTabloidTotalWeight lam mu : ℝ) * (cycleTypeProb mu : ℝ) * Pval mu :=
        Finset.sum_le_sum hstep1
    _ = ∑ mu : m.Partition, (cycleTypeProb mu : ℝ) *
          (Pval mu * ((∑ lam ∈ Lset, brickTabloidTotalWeight lam mu : ℕ) : ℝ)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
        rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = permExpect m fun π ↦ cycleWeightProd (orderOf χ) z₁ z₂ π *
          ((∑ lam ∈ Lset, brickTabloidTotalWeight lam (castPermPart m π) : ℕ) : ℝ) := by
        classical
        rw [permExpect_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
        let g : Equiv.Perm (Fin m) → ℝ := fun π ↦ cycleWeightProd (orderOf χ) z₁ z₂ π *
          ((∑ lam ∈ Lset, brickTabloidTotalWeight lam (castPermPart m π) : ℕ) : ℝ)
        rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
          (g := castPermPart m) (f := g), Finset.mul_sum]
        refine Finset.sum_congr rfl fun mu _ ↦ ?_
        have hconst : ∑ π ∈ Finset.univ.filter (fun π ↦ castPermPart m π = mu), g π =
            ∑ _π ∈ Finset.univ.filter (fun π ↦ castPermPart m π = mu),
              (Pval mu * ((∑ lam ∈ Lset, brickTabloidTotalWeight lam mu : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun π hπ ↦ by
            have hmu := (Finset.mem_filter.mp hπ).2; dsimp only [g, Pval]
            rw [cycleWeightProd_eq_prod_ite, ← castPermPart_parts m π, hmu]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, cycleTypeProb_real_eq_card_filter,
          div_eq_inv_mul, mul_assoc]

/-- Upper bound on the sum of `‖degreeSum‖` over all partitions `lam` of `m` at prime degree `d`,
combining vanishing for `lam.parts.card > monicIrreducibleCount Fq d` with the brick-tabloid
binomial bound. -/
theorem sum_norm_degreeSum_factTypeOfPartition_le
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ m d : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    (hd : 1 ≤ d) (χ : HayesCharacter Fq ℂ ℓ M) :
    (∑ lam : m.Partition, ‖degreeSum Fq (d * m)
        (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f)‖) ≤
      (∑ i ∈ Finset.range (monicIrreducibleCount Fq d + 1), (m.choose i : ℝ)) *
        permExpect m (cycleWeightProd (orderOf χ)
          (primeSumBoundZ1 (Nat.card Fq) ℓ M.natDegree d) (primeSumBoundZ2 (Nat.card Fq) d)) := by
  have hfilter : (∑ lam : m.Partition, ‖degreeSum Fq (d * m)
        (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f)‖) =
      ∑ lam : m.Partition with lam.parts.card ≤ monicIrreducibleCount Fq d,
        ‖degreeSum Fq (d * m)
          (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f)‖ := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun lam _ hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot; push Not at hnot
    have hno := not_exists_polyFactType_eq_factTypeOfPartition_of_lt (Fq := Fq) hd
      (hnot (Finset.mem_univ lam))
    rw [show degreeSum Fq (d * m)
        (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f) = 0 by
      rw [degreeSum_def]; exact Finset.sum_eq_zero fun f _ ↦ by
        rw [factTypeInd_eq_zero_iff.mpr fun heq ↦ hno ⟨f, heq⟩, mul_zero], norm_zero]
  rw [hfilter]; refine (sum_norm_degreeSum_factTypeOfPartition_le_permExpect hM hd χ).trans ?_
  have hz₁0 := primeSumBoundZ1_nonneg (Nat.cast_nonneg (Nat.card Fq)) ℓ M.natDegree d
  have hz₂0 := primeSumBoundZ2_nonneg (Nat.cast_nonneg (Nat.card Fq)) d
  exact (permExpect_le_permExpect fun π ↦ mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (sum_brickTabloidTotalWeight_le_sum_choose m (monicIrreducibleCount Fq d)
      (castPermPart m π))) (by rw [cycleWeightProd_eq_pow]; positivity)).trans_eq
    (by rw [permExpect_mul_const, mul_comm, Nat.cast_sum])

private def eraseSlice (ω : ExtFactType) (a : ℕ) : ExtFactType where
  entries := ω.entries.filter fun p ↦ p.1 ≠ a
  pos p hp := ω.pos p (Multiset.mem_of_mem_filter hp)

private lemma slice_add_eraseSlice (ω : ExtFactType) (a : ℕ) : ω.slice a + eraseSlice ω a = ω :=
  ExtFactType.ext <| (ExtFactType.entries_add _ _).trans <| by
    rw [ExtFactType.entries_slice]; exact Multiset.filter_add_not (fun p : ℕ × ℕ ↦ p.1 = a) _

private lemma slice_factTypeOfPartition_self {m : ℕ} (lam : m.Partition) {d : ℕ} (hd : 1 ≤ d) :
    (factTypeOfPartition lam d hd).slice d = factTypeOfPartition lam d hd := ExtFactType.ext <| by
  rw [ExtFactType.entries_slice, entries_factTypeOfPartition, Multiset.filter_eq_self]
  intro p hp; obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; rfl

private lemma slice_factTypeOfPartition_of_ne {m : ℕ} (lam : m.Partition) {a d : ℕ} (ha : 1 ≤ a)
    (hne : a ≠ d) : (factTypeOfPartition lam a ha).slice d = 0 := ExtFactType.ext <| by
  rw [ExtFactType.entries_slice, entries_factTypeOfPartition, ExtFactType.entries_zero,
    Multiset.filter_eq_nil]
  intro p hp heq; obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact hne heq

private lemma slice_eq_zero_of_forall_ne {ω : ExtFactType} {a : ℕ}
    (h : ∀ p ∈ ω.entries, p.1 ≠ a) : ω.slice a = 0 := ExtFactType.ext <| by
  rw [ExtFactType.entries_slice, ExtFactType.entries_zero, Multiset.filter_eq_nil]; exact h

private lemma eraseSlice_add_factTypeOfPartition {m : ℕ} (lam : m.Partition) {a : ℕ} (ha : 1 ≤ a)
    {ω₂ : ExtFactType} (hω₂ : ∀ p ∈ ω₂.entries, p.1 ≠ a) :
    eraseSlice (factTypeOfPartition lam a ha + ω₂) a = ω₂ := ExtFactType.ext <| by
  have h1 : (lam.parts.map fun e ↦ (a, e)).filter (fun p ↦ p.1 ≠ a) = 0 :=
    Multiset.filter_eq_nil.mpr fun p hp hne ↦ by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact hne rfl
  change ((factTypeOfPartition lam a ha).entries + ω₂.entries).filter
    (fun p ↦ p.1 ≠ a) = ω₂.entries
  rw [Multiset.filter_add, entries_factTypeOfPartition, h1, zero_add,
    Multiset.filter_eq_self.mpr hω₂]

private noncomputable def supportedFactTypes (S : Finset ℕ) (m : ℕ) : Finset ExtFactType := by
  classical exact (extFactTypesOfSize m).filter fun ω ↦ ∀ p ∈ ω.entries, p.1 ∈ S

private lemma sum_supportedFactTypes_eq_coeff_prod
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (χ : HayesCharacter Fq ℂ ℓ M)
    (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) (m : ℕ) :
    (∑ ω ∈ supportedFactTypes S m, ∏ d ∈ S,
        ‖degreeSum Fq (ω.slice d).size (fun g ↦ hayesEval χ g * factTypeInd (ω.slice d) g)‖) =
      PowerSeries.coeff m (∏ d ∈ S.attach, PowerSeries.expand d.1 (Nat.ne_of_gt (hS d.1 d.2))
        (PowerSeries.mk fun k ↦ ∑ lam : k.Partition, ‖degreeSum Fq (d.1 * k) (fun f ↦
          hayesEval χ f * factTypeInd (factTypeOfPartition lam d.1 (hS d.1 d.2)) f)‖)) := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.attach_empty, Finset.prod_empty, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : supportedFactTypes ∅ 0 = {0} := by
        ext ω; rw [supportedFactTypes, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨_, h⟩ ↦ ExtFactType.ext (Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦
          Finset.notMem_empty p.1 (h p hp)), ?_⟩
        rintro rfl
        exact ⟨mem_extFactTypesOfSize.mpr ExtFactType.size_zero, fun _ hp ↦ by simp at hp⟩
      rw [h0, Finset.sum_singleton, Finset.prod_empty, ite_eq_left rfl]
    · have hempty : supportedFactTypes ∅ m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun ω hω ↦ by
          obtain ⟨hsz, hsupp⟩ := Finset.mem_filter.mp hω
          have h0 : ω = 0 := ExtFactType.ext (Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦
            Finset.notMem_empty p.1 (hsupp p hp))
          rw [mem_extFactTypesOfSize, h0, ExtFactType.size_zero] at hsz; omega
      rw [hempty, Finset.sum_empty, ite_eq_right hm.ne']
  | @insert a S haS ih =>
    have ha : 1 ≤ a := hS a (Finset.mem_insert_self a S)
    have ha0 : a ≠ 0 := by omega
    have hS' : ∀ d ∈ S, 1 ≤ d := fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)
    let termFn : (d : ℕ) → 1 ≤ d → PowerSeries ℝ := fun d hd ↦
      PowerSeries.expand d (Nat.ne_of_gt hd) (PowerSeries.mk fun k ↦ ∑ lam : k.Partition,
        ‖degreeSum Fq (d * k)
          (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d hd) f)‖)
    have hprod_attach : (∏ d ∈ (insert a S).attach, termFn d.1 (hS d.1 d.2)) =
        termFn a ha * ∏ d ∈ S.attach, termFn d.1 (hS' d.1 d.2) := by
      rw [Finset.attach_insert, Finset.prod_insert (by
        simp only [Finset.mem_image, Subtype.mk.injEq]; rintro ⟨x, _, rfl⟩; exact haS x.2),
        Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h))]
    change _ = PowerSeries.coeff m (∏ d ∈ (insert a S).attach, termFn d.1 (hS d.1 d.2))
    rw [hprod_attach, PowerSeries.coeff_mul]
    conv_rhs => rw [Finset.sum_congr rfl fun x _ ↦
      congrArg (PowerSeries.coeff x.1 (termFn a ha) * ·) (ih hS' x.2).symm]
    let Pset := ((Finset.antidiagonal m).filter fun x ↦ a ∣ x.1).sigma fun x ↦
      (Finset.univ : Finset (x.1 / a).Partition) ×ˢ supportedFactTypes S x.2
    have hRHS : ∑ x ∈ Finset.antidiagonal m,
          PowerSeries.coeff x.1 (termFn a ha) *
            (∑ ω₂ ∈ supportedFactTypes S x.2, ∏ d ∈ S,
              ‖degreeSum Fq (ω₂.slice d).size
                (fun g ↦ hayesEval χ g * factTypeInd (ω₂.slice d) g)‖) =
        ∑ u ∈ Pset,
          (‖degreeSum Fq (a * (u.1.1 / a))
              (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition u.2.1 a ha) f)‖ *
            ∏ d ∈ S, ‖degreeSum Fq (u.2.2.slice d).size
              (fun g ↦ hayesEval χ g * factTypeInd (u.2.2.slice d) g)‖) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun x ↦ a ∣ x.1) _) (fun x _ hnot ↦ by
        have hnd : ¬ a ∣ x.1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, h⟩)
        dsimp [termFn]; rw [PowerSeries.coeff_expand_of_not_dvd a ha0 _ hnd, zero_mul]),
        Finset.sum_sigma]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hdvd : a ∣ x.1 := (Finset.mem_filter.mp hx).2; dsimp [termFn]
      rw [PowerSeries.coeff_expand, ite_eq_left hdvd, PowerSeries.coeff_mk, Finset.sum_mul_sum,
        ← Finset.sum_product']
    rw [hRHS]; symm
    refine Finset.sum_bij (fun u _ ↦ factTypeOfPartition u.2.1 a ha + u.2.2)
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun ω hω ↦ ?_) (fun u hu ↦ ?_)
    · obtain ⟨hx, hprod_mem⟩ := Finset.mem_sigma.mp hu
      obtain ⟨hx_ant, hdvd⟩ := Finset.mem_filter.mp hx
      obtain ⟨hω₂_sz, hω₂_supp⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hprod_mem).2
      refine Finset.mem_filter.mpr ⟨mem_extFactTypesOfSize.mpr ?_, fun p hp ↦ ?_⟩
      · rw [ExtFactType.size_add, size_factTypeOfPartition, Nat.mul_div_cancel' hdvd,
          mem_extFactTypesOfSize.mp hω₂_sz, Finset.mem_antidiagonal.mp hx_ant]
      · rcases Multiset.mem_add.mp hp with hp1 | hp2
        · rw [entries_factTypeOfPartition] at hp1
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp1; exact Finset.mem_insert_self a S
        · exact Finset.mem_insert_of_mem (hω₂_supp p hp2)
    · obtain ⟨hx₁, hp₁⟩ := Finset.mem_sigma.mp hu₁
      obtain ⟨hx₂, hp₂⟩ := Finset.mem_sigma.mp hu₂
      obtain ⟨hant₁, hdvd₁⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨hant₂, hdvd₂⟩ := Finset.mem_filter.mp hx₂
      have hne₁ : ∀ p ∈ u₁.2.2.entries, p.1 ≠ a := fun p hp hpa ↦
        haS (hpa ▸ (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2 p hp)
      have hne₂ : ∀ p ∈ u₂.2.2.entries, p.1 ≠ a := fun p hp hpa ↦
        haS (hpa ▸ (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2 p hp)
      have hω₂_eq : u₁.2.2 = u₂.2.2 :=
        (eraseSlice_add_factTypeOfPartition u₁.2.1 ha hne₁).symm.trans
          ((congrArg (fun ω ↦ eraseSlice ω a) heq).trans
            (eraseSlice_add_factTypeOfPartition u₂.2.1 ha hne₂))
      have hs := congrArg (fun ω ↦ ω.slice a) heq
      rw [ExtFactType.slice_add, ExtFactType.slice_add, slice_factTypeOfPartition_self _ ha,
        slice_factTypeOfPartition_self _ ha, slice_eq_zero_of_forall_ne hne₁,
        slice_eq_zero_of_forall_ne hne₂, add_zero, add_zero] at hs
      have hsig := (factTypeOfPartition_eq_iff ha).mp hs
      have hx1_eq : u₁.1.1 = u₂.1.1 := by
        rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, (Sigma.mk.inj hsig).1]
      have hx2_eq : u₁.1.2 = u₂.1.2 := by
        have := Finset.mem_antidiagonal.mp hant₁
        have := Finset.mem_antidiagonal.mp hant₂; omega
      rcases u₁ with ⟨⟨b₁, c₁⟩, ⟨lam₁, τ₁⟩⟩; rcases u₂ with ⟨⟨b₂, c₂⟩, ⟨lam₂, τ₂⟩⟩
      dsimp only at hx1_eq hx2_eq hω₂_eq hsig; subst hx1_eq; subst hx2_eq; subst hω₂_eq
      have hlam := eq_of_heq (Sigma.mk.inj hsig).2; subst hlam; rfl
    · obtain ⟨hsz, hsupp⟩ := Finset.mem_filter.mp hω
      let ω₁ := ω.slice a; let ω₂ := eraseSlice ω a
      have hsum_ω : ω₁ + ω₂ = ω := slice_add_eraseSlice ω a
      obtain ⟨⟨k, lam⟩, hlam, _⟩ := existsUnique_partition_of_fst_eq (ω := ω₁) ha
        (fun p hp ↦ ExtFactType.fst_eq_of_mem_slice hp)
      dsimp only at hlam
      have hω₁_sz : ω₁.size = a * k := by rw [← hlam, size_factTypeOfPartition]
      have hk_eq : k = ω₁.size / a := by rw [hω₁_sz, Nat.mul_div_cancel_left k ha]
      let lam' : (ω₁.size / a).Partition := hk_eq ▸ lam
      have hlam' : factTypeOfPartition lam' a ha = ω₁ :=
        ((factTypeOfPartition_eq_iff ha).mpr (by subst hk_eq; rfl)).trans hlam
      have hω₂_mem : ω₂ ∈ supportedFactTypes S ω₂.size :=
        Finset.mem_filter.mpr ⟨mem_extFactTypesOfSize.mpr rfl, fun p hp ↦
          (Finset.mem_insert.mp (hsupp p (Multiset.mem_of_mem_filter hp))).resolve_left
            (Multiset.mem_filter.mp hp).2⟩
      have hant : (ω₁.size, ω₂.size) ∈ Finset.antidiagonal m := by
        rw [Finset.mem_antidiagonal, ← ExtFactType.size_add, hsum_ω,
          mem_extFactTypesOfSize.mp hsz]
      exact ⟨⟨(ω₁.size, ω₂.size), (lam', ω₂)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hant, ⟨k, hω₁_sz⟩⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, hω₂_mem⟩⟩, by dsimp only; rw [hlam', hsum_ω]⟩
    · obtain ⟨_, hp⟩ := Finset.mem_sigma.mp hu
      have hne₂ : ∀ p ∈ u.2.2.entries, p.1 ≠ a := fun p hp₂ hpa ↦
        haS (hpa ▸ (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2 p hp₂)
      rw [Finset.prod_insert haS, ExtFactType.slice_add, slice_factTypeOfPartition_self _ ha,
        slice_eq_zero_of_forall_ne hne₂, add_zero, size_factTypeOfPartition]
      congr 1; refine Finset.prod_congr rfl fun d hdS ↦ ?_
      rw [ExtFactType.slice_add,
        slice_factTypeOfPartition_of_ne _ ha (fun h ↦ haS (h ▸ hdS)), zero_add]

private lemma coeff_prod_le_prod_of_nonneg {ι : Type*} (I : Finset ι) (f g : ι → PowerSeries ℝ)
    (hf0 : ∀ i ∈ I, ∀ k, 0 ≤ PowerSeries.coeff k (f i))
    (hle : ∀ i ∈ I, ∀ k, PowerSeries.coeff k (f i) ≤ PowerSeries.coeff k (g i)) :
    (∀ k, 0 ≤ PowerSeries.coeff k (∏ i ∈ I, f i)) ∧
      (∀ k, PowerSeries.coeff k (∏ i ∈ I, f i) ≤ PowerSeries.coeff k (∏ i ∈ I, g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    exact ⟨fun _ ↦ by split_ifs <;> norm_num, fun _ ↦ le_rfl⟩
  | @insert a I haI ih =>
    obtain ⟨h0_I, hle_I⟩ := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
    have ha0 := hf0 a (Finset.mem_insert_self a I)
    have hale := hle a (Finset.mem_insert_self a I)
    simp only [Finset.prod_insert haI, PowerSeries.coeff_mul]
    exact ⟨fun k ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (ha0 p.1) (h0_I p.2),
      fun k ↦ Finset.sum_le_sum fun p _ ↦ mul_le_mul (hale p.1) (hle_I p.2) (h0_I p.2)
        ((ha0 p.1).trans (hale p.1))⟩

private lemma subst_expand_exp_real (m : ℕ) (hm : m ≠ 0) {g : PowerSeries ℝ}
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.expand m hm ((PowerSeries.exp ℝ).subst g) =
      (PowerSeries.exp ℝ).subst (PowerSeries.expand m hm g) := by
  have hg' : PowerSeries.constantCoeff (PowerSeries.expand m hm g) = 0 := by
    rw [PowerSeries.constantCoeff_expand, hg]
  ext n; rw [PowerSeries.coeff_expand, PowerSeries.coeff_subst_eq_sum_range _ hg' n]
  split_ifs with hmn
  · obtain ⟨q, rfl⟩ := hmn
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm),
      PowerSeries.coeff_subst_eq_sum_range _ hg q]
    have hsub : q + 1 ≤ m * q + 1 := by
      have := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hm); omega
    have hzero : ∑ k ∈ Finset.Ico (q + 1) (m * q + 1), PowerSeries.coeff k (PowerSeries.exp ℝ) •
        PowerSeries.coeff (m * q) ((PowerSeries.expand m hm g) ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [← map_pow, PowerSeries.coeff_expand_mul,
          PowerSeries.coeff_of_lt_order q ((Nat.cast_lt.mpr hk.1).trans_le
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hg)), smul_zero]
    rw [← Finset.sum_range_add_sum_Ico _ hsub, hzero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← map_pow, PowerSeries.coeff_expand_mul]
  · exact (Finset.sum_eq_zero fun k _ ↦ by
      rw [← map_pow, PowerSeries.coeff_expand_of_not_dvd m hm _ hmn, smul_zero]).symm

private lemma prod_subst_exp_real {ι : Type*} (I : Finset ι) (h : ι → PowerSeries ℝ)
    (hh : ∀ i ∈ I, PowerSeries.constantCoeff (h i) = 0) :
    (∏ i ∈ I, (PowerSeries.exp ℝ).subst (h i)) = (PowerSeries.exp ℝ).subst (∑ i ∈ I, h i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I haI ih =>
    have hsum0 : PowerSeries.constantCoeff (∑ i ∈ I, h i) = 0 := by
      rw [_root_.map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert haI, Finset.sum_insert haI,
      ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi),
      PowerSeries.subst_exp_add (hh a (Finset.mem_insert_self a I)) hsum0]

private noncomputable def sliceLogSeries (q : ℝ) (ord ℓ degM n : ℕ) : PowerSeries ℝ :=
  ∑ d ∈ (Finset.Icc 1 n).attach,
    PowerSeries.expand d.1 (Nat.ne_of_gt (Finset.mem_Icc.mp d.2).1)
      (PowerSeries.mk fun j ↦
        if j = 0 then 0
        else (sliceBase q d.1) ^ j * algebraMap ℚ ℝ (j : ℚ)⁻¹ *
          (if ord ∣ j then primeSumBoundZ2 q d.1 else primeSumBoundZ1 q ℓ degM d.1))

private lemma constantCoeff_sliceLogSeries (q : ℝ) (ord ℓ degM n : ℕ) :
    PowerSeries.constantCoeff (sliceLogSeries q ord ℓ degM n) = 0 := by
  rw [sliceLogSeries, _root_.map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma coeff_sliceLogSeries_nonneg {q : ℝ} (hq : 0 ≤ q) (ord ℓ degM n k : ℕ) :
    0 ≤ PowerSeries.coeff k (sliceLogSeries q ord ℓ degM n) := by
  rw [sliceLogSeries, _root_.map_sum]; refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [PowerSeries.coeff_expand]; split_ifs with hdvd
  · rw [PowerSeries.coeff_mk]; by_cases hj : k / d.1 = 0
    · simp [hj]
    · rw [ite_eq_right hj]
      refine mul_nonneg (mul_nonneg (pow_nonneg (sliceBase_nonneg q d.1) _) ?_) ?_
      · rw [eq_ratCast]; positivity
      · split_ifs <;> [exact primeSumBoundZ2_nonneg hq d.1;
          exact primeSumBoundZ1_nonneg hq ℓ degM d.1]
  · exact le_rfl

private lemma sum_extFactTypesOfSize_le_sliceLogSeries
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) (n : ℕ) :
    (∑ ω ∈ extFactTypesOfSize n,
        ‖degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)‖) ≤
      7 * PowerSeries.coeff n ((PowerSeries.exp ℝ).subst
        (sliceLogSeries (Nat.card Fq) (orderOf χ) ℓ M.natDegree n)) := by
  have _ : Finite (HayesCharacter Fq ℂ ℓ M) := finite_hayesCharacter ℓ hM
  have hord2 : 2 ≤ orderOf χ := by
    have := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
    have : orderOf χ ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1); omega
  set qNat := Nat.card Fq; set q : ℝ := (qNat : ℝ)
  have hq0 : 0 ≤ q := Nat.cast_nonneg qNat
  set I := Finset.Icc 1 n
  have hI : ∀ d ∈ I, 1 ≤ d := fun _ hd ↦ (Finset.mem_Icc.mp hd).1
  have hsupp_eq : extFactTypesOfSize n = supportedFactTypes I n := by
    ext ω
    refine ⟨fun hsz ↦ Finset.mem_filter.mpr ⟨hsz, fun p hp ↦ Finset.mem_Icc.mpr
      ⟨ω.fst_pos hp, (ω.fst_le_size hp).trans_eq (mem_extFactTypesOfSize.mp hsz)⟩⟩,
      fun h ↦ (Finset.mem_filter.mp h).1⟩
  have hprod_norm : ∑ ω ∈ extFactTypesOfSize n,
        ‖degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)‖ =
      ∑ ω ∈ supportedFactTypes I n,
        ∏ d ∈ I, ‖degreeSum Fq (ω.slice d).size
          (fun g ↦ hayesEval χ g * factTypeInd (ω.slice d) g)‖ := by
    rw [← hsupp_eq]; refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [degreeSum_hayesEval_mul_factTypeInd_eq_prod χ (mem_extFactTypesOfSize.mp hω), norm_prod]
  rw [hprod_norm, sum_supportedFactTypes_eq_coeff_prod χ I hI n]
  let fSlice : I → PowerSeries ℝ := fun d ↦
    PowerSeries.expand d.1 (Nat.ne_of_gt (hI d.1 d.2))
      (PowerSeries.mk fun k ↦ ∑ lam : k.Partition, ‖degreeSum Fq (d.1 * k)
        (fun f ↦ hayesEval χ f * factTypeInd (factTypeOfPartition lam d.1 (hI d.1 d.2)) f)‖)
  let eSlice : I → PowerSeries ℝ := fun d ↦
    PowerSeries.expand d.1 (Nat.ne_of_gt (hI d.1 d.2))
      (PowerSeries.mk fun k ↦ (sliceBase q d.1) ^ k *
        permExpect k (cycleWeightProd (orderOf χ)
          (primeSumBoundZ1 q ℓ M.natDegree d.1) (primeSumBoundZ2 q d.1)))
  let gSlice : I → PowerSeries ℝ := fun d ↦ PowerSeries.C (slicePrefactor qNat d.1) * eSlice d
  have hf0 : ∀ d ∈ I.attach, ∀ k, 0 ≤ PowerSeries.coeff k (fSlice d) := fun d _ k ↦ by
    dsimp [fSlice]; rw [PowerSeries.coeff_expand]; split_ifs
    · rw [PowerSeries.coeff_mk]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · exact le_rfl
  have hfg : ∀ d ∈ I.attach, ∀ k,
      PowerSeries.coeff k (fSlice d) ≤ PowerSeries.coeff k (gSlice d) := fun d _ k ↦ by
    dsimp [fSlice, gSlice, eSlice]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs with hdvd
    · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have h1 := sum_norm_degreeSum_factTypeOfPartition_le (Fq := Fq) (m := k / d.1)
        hM (hI d.1 d.2) χ
      have h2 := sum_choose_monicIrreducibleCount_le (Fq := Fq) (hI d.1 d.2) (k / d.1)
      have hpe0 : 0 ≤ permExpect (k / d.1) (cycleWeightProd (orderOf χ)
          (primeSumBoundZ1 q ℓ M.natDegree d.1) (primeSumBoundZ2 q d.1)) :=
        permExpect_nonneg fun π ↦ by
          rw [cycleWeightProd_eq_pow]
          exact mul_nonneg (pow_nonneg (primeSumBoundZ1_nonneg hq0 _ _ _) _)
            (pow_nonneg (primeSumBoundZ2_nonneg hq0 _) _)
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 hpe0).trans_eq (mul_assoc _ _ _))
    · rw [mul_zero]
  have hprod_le := (coeff_prod_le_prod_of_nonneg I.attach fSlice gSlice hf0 hfg).2 n
  have hg_eq : PowerSeries.coeff n (∏ d ∈ I.attach, gSlice d) =
      (∏ d ∈ I, slicePrefactor qNat d) * PowerSeries.coeff n (∏ d ∈ I.attach, eSlice d) := by
    dsimp [gSlice]
    rw [Finset.prod_mul_distrib, ← map_prod, PowerSeries.coeff_C_mul, Finset.prod_attach]
  have he_eq : (∏ d ∈ I.attach, eSlice d) =
      (PowerSeries.exp ℝ).subst (sliceLogSeries q (orderOf χ) ℓ M.natDegree n) := by
    have hterm : ∀ d : I, eSlice d = (PowerSeries.exp ℝ).subst
        (PowerSeries.expand d.1 (Nat.ne_of_gt (hI d.1 d.2)) (PowerSeries.mk fun j ↦
          if j = 0 then 0 else (sliceBase q d.1) ^ j * algebraMap ℚ ℝ (j : ℚ)⁻¹ *
            (if orderOf χ ∣ j then primeSumBoundZ2 q d.1
              else primeSumBoundZ1 q ℓ M.natDegree d.1))) := fun d ↦ by
      dsimp [eSlice]
      rw [(rescale_permExpect_cycleWeightProd_eq hord2 (sliceBase q d.1)
        (primeSumBoundZ1 q ℓ M.natDegree d.1) (primeSumBoundZ2 q d.1)).2,
        subst_expand_exp_real d.1 (Nat.ne_of_gt (hI d.1 d.2)) (by simp)]
    rw [Finset.prod_congr rfl fun d _ ↦ hterm d,
      prod_subst_exp_real I.attach _ fun d _ ↦ by simp]; rfl
  rw [hg_eq, he_eq] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right (prod_slicePrefactor_le qNat n)
    (coeff_exp_subst_nonneg (constantCoeff_sliceLogSeries _ _ _ _ _)
      (coeff_sliceLogSeries_nonneg hq0 _ _ _ _) n))

private lemma sqrt_pow_eq_rpow_half {q : ℝ} (hq0 : 0 ≤ q) (k : ℕ) :
    (Real.sqrt q) ^ k = q ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul hq0]
  congr 1; ring

private lemma coeff_sliceLogSeries_le {q : ℝ} (hq2 : 2 ≤ q) {ord : ℕ} (hord2 : 2 ≤ ord)
    {ℓ degM : ℕ} (hD : 1 ≤ ℓ + degM) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (sliceLogSeries q ord ℓ degM n) ≤ 10 * q ^ k / (k : ℝ) ∧
      PowerSeries.coeff k (sliceLogSeries q ord ℓ degM n) ≤
        10 * ((ℓ + degM + 1 : ℕ) : ℝ) * q ^ ((k : ℝ) / 2) / (k : ℝ) := by
  have hq0 : 0 ≤ q := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let w : ℕ → ℕ → ℝ := fun j d ↦
    if ord ∣ j then primeSumBoundZ2 q d else primeSumBoundZ1 q ℓ degM d
  have hw0 : ∀ j d, 0 ≤ w j d := fun j d ↦ by
    dsimp [w]; split_ifs <;> [exact primeSumBoundZ2_nonneg hq0 d;
      exact primeSumBoundZ1_nonneg hq0 ℓ degM d]
  have hw_le_q : ∀ (j d : ℕ), 1 ≤ d → (d : ℝ) * w j d ≤ q ^ d := fun j d hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hle : w j d ≤ q ^ d / (d : ℝ) := by
      dsimp [w]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]
    exact (mul_le_mul_of_nonneg_left hle hd_pos.le).trans_eq (mul_div_cancel₀ _ hd_pos.ne')
  let termDiv : ℕ → ℝ := fun d ↦
    ((sliceBase q d) ^ (k / d) * ((d : ℝ) * w (k / d) d)) / (k : ℝ)
  have hsum_le : PowerSeries.coeff k (sliceLogSeries q ord ℓ degM n) ≤
      (∑ p ∈ Nat.divisorsAntidiagonal k, (sliceBase q p.2) ^ p.1 * ((p.2 : ℝ) * w p.1 p.2)) /
        (k : ℝ) := by
    rw [sliceLogSeries, _root_.map_sum]
    have hcongr : ∑ d ∈ (Finset.Icc 1 n).attach,
          PowerSeries.coeff k (PowerSeries.expand d.1 (Nat.ne_of_gt (Finset.mem_Icc.mp d.2).1)
            (PowerSeries.mk fun j ↦ if j = 0 then 0
              else (sliceBase q d.1) ^ j * algebraMap ℚ ℝ (j : ℚ)⁻¹ * w j d.1)) =
        ∑ d ∈ (Finset.Icc 1 n).attach, (if d.1 ∣ k then termDiv d.1 else 0) :=
      Finset.sum_congr rfl fun d _ ↦ by
        rw [PowerSeries.coeff_expand]; split_ifs with hdvd
        · have hd1 := (Finset.mem_Icc.mp d.2).1
          have hkd_pos : 0 < k / d.1 := Nat.div_pos (Nat.le_of_dvd hk hdvd) hd1
          rw [PowerSeries.coeff_mk, ite_eq_right hkd_pos.ne', eq_ratCast, Rat.cast_inv,
            Rat.cast_natCast]
          have hmul : (d.1 : ℝ) * ((k / d.1 : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' hdvd
          have hd_ne : (d.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.1 ≠ 0)
          dsimp [termDiv]
          rw [← hmul, mul_left_comm (sliceBase q d.1 ^ (k / d.1)),
            mul_div_mul_left _ _ hd_ne, div_eq_mul_inv, mul_right_comm]
        · rfl
    rw [hcongr, Finset.sum_attach (Finset.Icc 1 n) (fun d ↦ if d ∣ k then termDiv d else 0),
      ← Finset.sum_filter, Nat.sum_divisorsAntidiagonal'
        (fun j d ↦ (sliceBase q d) ^ j * ((d : ℝ) * w j d)), Finset.sum_div]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩)
      (fun d _ _ ↦ div_nonneg (mul_nonneg (pow_nonneg (sliceBase_nonneg q d) _)
        (mul_nonneg (Nat.cast_nonneg d) (hw0 _ d))) hk_pos.le)
  have hmem_ant : ∀ p ∈ Nat.divisorsAntidiagonal k, p.1 * p.2 = k ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 :=
    fun p hp ↦ by
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
      exact ⟨hprod, Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod; omega,
        Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod; omega⟩
  constructor
  · refine hsum_le.trans (div_le_div_of_nonneg_right ?_ hk_pos.le)
    calc ∑ p ∈ Nat.divisorsAntidiagonal k, (sliceBase q p.2) ^ p.1 * ((p.2 : ℝ) * w p.1 p.2)
        ≤ ∑ p ∈ Nat.divisorsAntidiagonal k, (2 : ℝ) ^ p.1 * q ^ p.2 :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul
            (pow_le_pow_left₀ (sliceBase_nonneg q p.2) (sliceBase_le_two q p.2) p.1)
            (hw_le_q p.1 p.2 (hmem_ant p hp).2.2)
            (mul_nonneg (Nat.cast_nonneg _) (hw0 _ _)) (by positivity)
      _ ≤ 6 * q ^ k := sum_divisorsAntidiagonal_two_pow_mul_rpow_le_six hq2 hk
      _ ≤ 10 * q ^ k := by linarith [pow_nonneg hq0 k]
  · refine hsum_le.trans (div_le_div_of_nonneg_right ?_ hk_pos.le)
    set R : ℕ := ℓ + degM + 1
    have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 2 ≤ R)
    have hsplit : ∀ p ∈ Nat.divisorsAntidiagonal k,
        (sliceBase q p.2) ^ p.1 * ((p.2 : ℝ) * w p.1 p.2) =
          (if p.1 = 1 then (sliceBase q p.2) ^ p.1 * ((p.2 : ℝ) * w p.1 p.2) else 0) +
            (if 2 ≤ p.1 then (sliceBase q p.2) ^ p.1 * ((p.2 : ℝ) * w p.1 p.2) else 0) :=
      fun p hp ↦ by
        have := (hmem_ant p hp).2.1
        rcases eq_or_ne p.1 1 with h1 | h1 <;> [simp [h1]; simp [h1, show 2 ≤ p.1 by omega]]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hp1_le := sum_antidiag_fst_le k 1 le_rfl (Nat.divisorsAntidiagonal k) Subset.rfl
      (fun p ↦ p.1 = 1) (fun p ↦ (sliceBase q p.2) ^ p.1 * ((p.2 : ℝ) * w p.1 p.2))
      (2 * (R : ℝ) * q ^ ((k : ℝ) / 2)) (by positivity) (fun _ _ h ↦ h)
      fun p hp h1 ↦ by
        obtain ⟨hprod, _⟩ := hmem_ant p hp; rw [h1, one_mul] at hprod; rw [h1, hprod, pow_one]
        have hw1 : (k : ℝ) * w 1 k ≤ (R : ℝ) * q ^ ((k : ℝ) / 2) := by
          dsimp [w]; rw [ite_eq_right (cycleWeightProd_one_not_dvd hord2)]
          exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hk_pos.le).trans_eq
            (by rw [← mul_assoc, mul_div_cancel₀ _ hk_pos.ne', mul_comm])
        exact (mul_le_mul (sliceBase_le_two q k) hw1
          (mul_nonneg hk_pos.le (hw0 1 k)) zero_le_two).trans_eq (by ring)
    have hp2_le : ∑ p ∈ Nat.divisorsAntidiagonal k,
        (if 2 ≤ p.1 then (sliceBase q p.2) ^ p.1 * ((p.2 : ℝ) * w p.1 p.2) else 0) ≤
          16 * q ^ ((k : ℝ) / 2) := by
      rw [← Finset.sum_filter]
      calc ∑ p ∈ (Nat.divisorsAntidiagonal k).filter (fun p ↦ 2 ≤ p.1),
            (sliceBase q p.2) ^ p.1 * ((p.2 : ℝ) * w p.1 p.2)
          ≤ ∑ p ∈ (Nat.divisorsAntidiagonal k).filter (fun p ↦ 2 ≤ p.1),
              (if p.2 ≤ 2 then min 2 (Real.sqrt q) else 2) ^ p.1 * ((Real.sqrt q) ^ 2) ^ p.2 :=
            Finset.sum_le_sum fun p hp ↦ by
              rw [Real.sq_sqrt hq0]
              exact mul_le_mul_of_nonneg_left
                (hw_le_q p.1 p.2 (hmem_ant p (Finset.mem_filter.mp hp).1).2.2)
                (pow_nonneg (sliceBase_nonneg q p.2) p.1)
        _ ≤ 16 * (Real.sqrt q) ^ k :=
            sum_divisorsAntidiagonal_two_le_fst_sliceBase_le (Real.sqrt_le_sqrt hq2) hk
        _ = 16 * q ^ ((k : ℝ) / 2) := by rw [sqrt_pow_eq_rpow_half hq0 k]
    have hq_nn : 0 ≤ q ^ ((k : ℝ) / 2) := Real.rpow_nonneg hq0 _
    nlinarith

/-- Generating-series majorization: the sum of `‖degreeSum‖` over all extended factorization types
`ω` of size `n` for a nontrivial Hayes character `χ ≠ 1` (`M ≠ 0`) is at most `7` times the `n`-th
coefficient of `paperGenFuncZ |Fq| (ℓ + M.natDegree + 1)`. -/
theorem sum_extFactTypesOfSize_norm_degreeSum_le_coeff_paperGenFuncZ
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) (n : ℕ) :
    (∑ ω ∈ extFactTypesOfSize n,
        ‖degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)‖) ≤
      7 * PowerSeries.coeff n
        (paperGenFuncZ (Nat.card Fq) ((ℓ + M.natDegree + 1 : ℕ) : ℝ)) := by
  have _ : Finite (HayesCharacter Fq ℂ ℓ M) := finite_hayesCharacter ℓ hM
  have hord2 : 2 ≤ orderOf χ := by
    have := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
    have : orderOf χ ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1); omega
  have hD : 1 ≤ ℓ + M.natDegree := HayesCharacter.one_le_add_natDegree_of_ne_one hM hχ
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := Nat.ofNat_le_cast.mpr Finite.one_lt_card
  refine (sum_extFactTypesOfSize_le_sliceLogSeries hM hχ n).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [paperGenFuncZ_def, genFuncZ_def]
  refine coeff_exp_subst_le_of_le (constantCoeff_sliceLogSeries _ _ _ _ _) (by simp)
    (coeff_sliceLogSeries_nonneg (by linarith) _ _ _ _) (fun k ↦ ?_) n
  rw [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_sliceLogSeries]
  · rw [ite_eq_right hk.ne']
    obtain ⟨hb1, hb2⟩ := coeff_sliceLogSeries_le hq2 hord2 hD n hk
    split_ifs
    · exact hb1
    · exact hb2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))
        (Nat.cast_nonneg k))

/-- Explicit binomial bound on the sum of `‖degreeSum‖` over `extFactTypesOfSize n` for a
nontrivial Hayes character `χ ≠ 1` (`M ≠ 0`), valid for every `n : ℕ`. -/
theorem sum_extFactTypesOfSize_norm_degreeSum_le_choose
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) (n : ℕ) :
    (∑ ω ∈ extFactTypesOfSize n,
        ‖degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)‖) ≤
      7 * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
        (Nat.choose (10 * (ℓ + M.natDegree + 1) + n - 1) n : ℝ) := by
  have _ : Finite (HayesCharacter Fq ℂ ℓ M) := finite_hayesCharacter ℓ hM
  have hord2 : 2 ≤ orderOf χ := by
    have := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
    have : orderOf χ ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1); omega
  have hD : 1 ≤ ℓ + M.natDegree := HayesCharacter.one_le_add_natDegree_of_ne_one hM hχ
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := Nat.ofNat_le_cast.mpr Finite.one_lt_card
  have hq0 : 0 ≤ q := by linarith
  set R : ℕ := ℓ + M.natDegree + 1
  set w : ℝ := ((10 * R : ℕ) : ℝ)
  have hcomp : PowerSeries.coeff n ((PowerSeries.exp ℝ).subst
        (sliceLogSeries q (orderOf χ) ℓ M.natDegree n)) ≤
      PowerSeries.coeff n (oneSubXPowSeries (Real.sqrt q) 1 le_rfl (-w)) := by
    rw [oneSubXPowSeries_neg_eq_subst_exp (Real.sqrt q) 1 le_rfl w]
    refine coeff_exp_subst_le_of_le (constantCoeff_sliceLogSeries _ _ _ _ _) (by simp)
      (coeff_sliceLogSeries_nonneg hq0 _ _ _ _) (fun k ↦ ?_) n
    rw [PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_sliceLogSeries]
    · simp only [hk.ne', ite_false, one_dvd, Nat.div_one, eq_ratCast, Rat.cast_inv,
        Rat.cast_natCast]
      refine (coeff_sliceLogSeries_le hq2 hord2 hD n hk).2.trans_eq ?_
      rw [← sqrt_pow_eq_rpow_half hq0 k, div_eq_mul_inv]; dsimp [w, R]; push_cast; ring
  have hbin : PowerSeries.coeff n (oneSubXPowSeries (Real.sqrt q) 1 le_rfl (-w)) =
      q ^ ((n : ℝ) / 2) * (Nat.choose (10 * R + n - 1) n : ℝ) := by
    have hres : oneSubXPowSeries (Real.sqrt q) 1 le_rfl (-w) =
        PowerSeries.rescale (Real.sqrt q) (oneSubXPowSeries 1 1 le_rfl (-w)) := by
      rw [rescale_oneSubXPowSeries, one_mul, pow_one]
    have hcast : w + (n : ℝ) - 1 = ((10 * R + n - 1 : ℕ) : ℝ) := by
      dsimp [w]; rw [Nat.cast_sub (by omega : 1 ≤ 10 * R + n), Nat.cast_add, Nat.cast_one]
    rw [hres, PowerSeries.coeff_rescale, coeff_oneSubXPowSeries_one_neg,
      sqrt_pow_eq_rpow_half hq0 n, hcast, Ring.choose_natCast]
  rw [mul_assoc]
  exact (sum_extFactTypesOfSize_le_sliceLogSeries hM hχ n).trans
    (mul_le_mul_of_nonneg_left (hcomp.trans_eq hbin) (by norm_num))

/-- Relaxed `ℓ + M.natDegree + 2` binomial bound on the sum of `‖degreeSum‖` over
`extFactTypesOfSize n`. -/
theorem sum_extFactTypesOfSize_norm_degreeSum_le_choose_add_two
    {Fq : Type*} [Field Fq] [Finite Fq] {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) (n : ℕ) :
    (∑ ω ∈ extFactTypesOfSize n,
        ‖degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)‖) ≤
      7 * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
        (Nat.choose (10 * (ℓ + M.natDegree + 2) + n - 1) n : ℝ) :=
  (sum_extFactTypesOfSize_norm_degreeSum_le_choose hM hχ n).trans <|
    mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.choose_le_choose n (by omega)) (by positivity)

/-- Uniform subexponential bound on the sum of `‖degreeSum‖` over `extFactTypesOfSize n` whenever
`ℓ + M.natDegree ≤ B * n`. -/
theorem sum_extFactTypesOfSize_norm_degreeSum_le_subexp
    (Fq : Type*) [Field Fq] [Finite Fq] {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (ℓ : ℕ) (M : Fq[X]), M ≠ 0 →
      ∀ (χ : HayesCharacter Fq ℂ ℓ M), χ ≠ 1 →
      ∀ (n : ℕ), ((ℓ + M.natDegree : ℕ) : ℝ) ≤ B * (n : ℝ) →
        (∑ ω ∈ extFactTypesOfSize n,
            ‖degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)‖) ≤
          (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : 2 ≤ q := Nat.ofNat_le_cast.mpr Finite.one_lt_card
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hll3 : 0 < Real.log (Real.log 3) := Real.log_pos (by linarith [Real.log_three_gt_d9])
  obtain ⟨K, hK_pos, hK⟩ := abs_coeff_paperGenFuncZ_le_subexp (t := q) (B := B + 2)
    hq2 (by linarith)
  set c₀ : ℝ := Real.log (Real.log 3) / 2
  have hc₀_pos : 0 < c₀ := by positivity
  set C : ℝ := K * Real.log q + Real.log 7 / c₀
  have hlog7_pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
  refine ⟨C, by positivity, fun ℓ M hM χ hχ n hBn ↦ ?_⟩
  have hD : 1 ≤ ℓ + M.natDegree := HayesCharacter.one_le_add_natDegree_of_ne_one hM hχ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso; have : (1 : ℝ) ≤ ((ℓ + M.natDegree : ℕ) : ℝ) := by exact_mod_cast hD
    rw [Nat.cast_zero, mul_zero] at hBn; linarith
  · set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_n2_ge : Real.log 3 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog_n2_pos : 0 < Real.log ((n : ℝ) + 2) := by linarith [Real.log_three_gt_d9]
    have hlog_n2_le : Real.log ((n : ℝ) + 2) ≤ 2 * (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) + 2 by positivity)]
    have hc₀_le_Φ : c₀ ≤ Φ := (le_div_iff₀ hlog_n2_pos).mpr <|
      ((mul_le_mul_of_nonneg_left hlog_n2_le hc₀_pos.le).trans_eq (by dsimp [c₀]; ring)).trans
        (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith [Real.log_three_gt_d9]) hlog_n2_ge) (by linarith))
    set r : ℝ := ((ℓ + M.natDegree + 1 : ℕ) : ℝ)
    have hr2 : (2 : ℝ) ≤ r := by dsimp [r]; exact_mod_cast (by omega : 2 ≤ ℓ + M.natDegree + 1)
    have hrB : r ≤ (B + 2) * (n : ℝ) := by
      have : r = ((ℓ + M.natDegree : ℕ) : ℝ) + 1 := by dsimp [r]; rw [Nat.cast_add, Nat.cast_one]
      nlinarith
    have hZ := (le_abs_self _).trans (hK n r hn hr2 hrB)
    have h7_le : (7 : ℝ) ≤ Real.exp ((Real.log 7 / c₀) * Φ) := by
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 7)]
      exact Real.exp_le_exp.mpr <| (div_mul_cancel₀ (Real.log 7) hc₀_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hc₀_le_Φ (div_nonneg hlog7_pos.le hc₀_pos.le))
    calc (∑ ω ∈ extFactTypesOfSize n, ‖degreeSum Fq n (fun f ↦ hayesEval χ f * factTypeInd ω f)‖)
        ≤ 7 * PowerSeries.coeff n (paperGenFuncZ q r) :=
          sum_extFactTypesOfSize_norm_degreeSum_le_coeff_paperGenFuncZ hM hχ n
      _ ≤ 7 * q ^ ((n : ℝ) / 2 + K * Φ) := mul_le_mul_of_nonneg_left hZ (by norm_num)
      _ = q ^ ((n : ℝ) / 2) * (7 * Real.exp (K * Real.log q * Φ)) := by
          rw [Real.rpow_add hq0, Real.rpow_def_of_pos hq0 (K * Φ),
            show Real.log q * (K * Φ) = K * Real.log q * Φ by ring]; ring
      _ ≤ q ^ ((n : ℝ) / 2) *
            (Real.exp ((Real.log 7 / c₀) * Φ) * Real.exp (K * Real.log q * Φ)) := by gcongr
      _ = q ^ ((n : ℝ) / 2) * Real.exp (C * Φ) := by
          rw [← Real.exp_add]; congr 2; dsimp [C]; ring

end GeneratingSeriesMajorization

/-! ### 4. Main Exponential Sum Bounds for Factorization Functions -/

section MainTheorems

/-- Explicit binomial upper bound on the degree-`n` character sum of any factorization function
`α` twisted by a nontrivial Hayes character `χ ≠ 1` (`M ≠ 0`), valid for all `n : ℕ`. -/
theorem norm_degreeSum_mul_hayesEval_le_choose
    {Fq : Type*} [Field Fq] [Finite Fq] {α : MonicPoly Fq → ℂ}
    (hα : IsFactorizationFunction α) {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : Polynomial.HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) (n : ℕ) :
    ‖degreeSum Fq n (fun f ↦ α f * hayesEval χ f)‖ ≤
      7 * maxNormOn (monicCoprimePolys Fq n M) α *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
        (Nat.choose (10 * (ℓ + M.natDegree + 1) + n - 1) n : ℝ) :=
  ((norm_degreeSum_mul_hayesEval_le hM hα χ n).trans
    (mul_le_mul_of_nonneg_left (sum_extFactTypesOfSize_norm_degreeSum_le_choose hM hχ n)
      (maxNormOn_nonneg _ α))).trans_eq (by ring)

/-- Explicit binomial upper bound matching Theorem 2.1 (`arXiv:1810.00483v2`, constant `20`). -/
theorem norm_degreeSum_mul_hayesEval_le_choose_twenty
    {Fq : Type*} [Field Fq] [Finite Fq] {α : MonicPoly Fq → ℂ}
    (hα : IsFactorizationFunction α) {ℓ : ℕ} {M : Fq[X]} (hM : M ≠ 0)
    {χ : Polynomial.HayesCharacter Fq ℂ ℓ M} (hχ : χ ≠ 1) (n : ℕ) :
    ‖degreeSum Fq n (fun f ↦ α f * hayesEval χ f)‖ ≤
      7 * maxNormOn (monicCoprimePolys Fq n M) α *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
        (Nat.choose (20 * (ℓ + M.natDegree + 1) + n - 1) n : ℝ) :=
  (norm_degreeSum_mul_hayesEval_le_choose hα hM hχ n).trans <|
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose n (by omega))
      (mul_nonneg (mul_nonneg (by norm_num) (maxNormOn_nonneg _ α))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Uniform subexponential bound on the degree-`n` character sum of any factorization function `α`
twisted by a nontrivial Hayes character `χ ≠ 1` (`M ≠ 0`) across the entire range
`ℓ + M.natDegree ≤ B * n`. -/
theorem exists_norm_degreeSum_mul_hayesEval_le_subexp
    (Fq : Type*) [Field Fq] [Finite Fq] {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (ℓ : ℕ) (M : Fq[X]), M ≠ 0 →
      ∀ (χ : Polynomial.HayesCharacter Fq ℂ ℓ M), χ ≠ 1 →
      ∀ (n : ℕ), ((ℓ + M.natDegree : ℕ) : ℝ) ≤ B * (n : ℝ) →
        ‖degreeSum Fq n (fun f ↦ α f * hayesEval χ f)‖ ≤
          maxNormOn (monicCoprimePolys Fq n M) α *
            (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := sum_extFactTypesOfSize_norm_degreeSum_le_subexp Fq hB
  refine ⟨C, hC_pos, fun α hα ℓ M hM χ hχ n hBn ↦ ?_⟩
  rw [mul_assoc]
  exact (norm_degreeSum_mul_hayesEval_le hM hα χ n).trans
    (mul_le_mul_of_nonneg_left (hC ℓ M hM χ hχ n hBn) (maxNormOn_nonneg _ α))

end MainTheorems

end Papers.arxiv_1810_00483

end
