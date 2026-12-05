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

public import Papers.arxiv_1810_00483.DivisorBounds
public import Papers.arxiv_1810_00483.ExpSumBound
public import Papers.arxiv_1810_00483.HayesCharacters

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Mean-Value and Variance Theorems, Divisor and Hooley $\Delta_q$ Asymptotics, and Witnesses

This module proves the main uniform short-interval and arithmetic-progression mean-value and
variance bounds for arbitrary factorization functions over $\mathbb{F}_q[T]$, derives large-degree
asymptotic formulas for polynomial divisor-degree indicators and Hooley's $\Delta_q$ function, and
gives concrete witnesses over $\mathbb{F}_2$ and $\mathbb{F}_3$, formalized under standard Lean
axioms.

## Main declarations

* `exists_norm_meanValue_shortInterval_sub_le`, `exists_norm_meanValue_arithProg_sub_le`,
  `exists_variance_shortInterval_le`, `exists_finsetVariance_shortInterval_le`,
  `exists_variance_arithProg_le`, `exists_finsetVariance_arithProg_le`: uniform subexponential
  mean-value and variance bounds in short intervals and arithmetic progressions.
* `exists_norm_sum_shortInterval_hasDivisorOfDegInd_sub_le`, `one_half_lt_liminf_div_iff`,
  `limsup_natDegree_div_lt_one_half_iff`, `isEquivalent_sum_shortInterval_hasDivisorOfDeg`,
  `isEquivalent_card_shortInterval_hasDivisorOfDeg`: quantitative error bound and large-degree
  asymptotic equivalence for monic polynomials with a divisor of degree $d$.
* `isEquivalent_meanValue_shortInterval_polyHooleyDelta`,
  `isEquivalent_meanValue_arithProg_polyHooleyDelta`: large-degree asymptotic equivalences for
  Hooley's $\Delta_q$ function in short intervals and arithmetic progressions.
* `witness_shortInterval_zmod_three`, `witness_shortInterval_zmod_two`,
  `witness_arithProg_zmod_three`, `witness_hayesExpSum_zmod_three`: concrete intended-domain
  witnesses over $\mathbb{F}_3$ and $\mathbb{F}_2$.

## Source correspondence

* `MeanValue.tex` (`arXiv:1810.00483v2`): Sections 1.2 and 4 (Theorems 1.1–1.3, lines 132–165 and
  405–418) and Section 1.3 (Corollaries 1.4 and 1.5, lines 185–227). See `README.md`
  (`Formalization Notes`) for the $\limsup$-vs.-$\liminf$ clarification on the short-interval
  corollaries.
-/

public section

namespace Papers.arxiv_1810_00483

open Polynomial

/-! ### 1. Proofs of Main Mean-Value and Variance Theorems -/

section MainMeanAndVariance

private theorem monicCoprimePolys_one (Fq : Type*) [Field Fq] [Finite Fq] (n : ℕ) :
    monicCoprimePolys Fq n (1 : Fq[X]) = monicOfDeg Fq n := by
  ext f; simp [isCoprime_one_right]

private theorem polyTotient_pos_of_ne_zero' {Fq : Type*} [Field Fq] [Finite Fq] {M : Fq[X]}
    (hM : M ≠ 0) : 0 < Polynomial.polyTotient M := by
  have hc : 0 < Nat.card (Fq[X] ⧸ Ideal.span {M}) :=
    (Polynomial.natCard_quotient_span_eq_polyNorm hM).symm ▸ Polynomial.polyNorm_pos_iff.mpr hM
  have _ : Finite (Fq[X] ⧸ Ideal.span {M}) := Nat.finite_of_card_ne_zero hc.ne'
  have _ : Finite (Fq[X] ⧸ Ideal.span {M})ˣ := Finite.of_injective Units.val Units.val_injective
  rw [Polynomial.polyTotient_of_ne_zero hM]; exact Nat.card_pos

private theorem card_erase_one_hayesCharactersFinset_le (Fq : Type*) [Field Fq] [Finite Fq]
    (ℓ : ℕ) {M : Fq[X]} (hM : M ≠ 0) [DecidableEq (HayesCharacter Fq ℂ ℓ M)] :
    ((Polynomial.hayesCharactersFinset Fq ℓ M).erase 1).card ≤
      Nat.card Fq ^ ℓ * Polynomial.polyTotient M :=
  Finset.card_erase_le.trans_eq (Polynomial.card_hayesCharactersFinset ℓ hM)

private theorem finsetVariance_congr {α : Type*} {S : Finset α} {F G : α → ℂ}
    (hFG : ∀ x ∈ S, F x = G x) : finsetVariance S F = finsetVariance S G := by
  rw [finsetVariance_def, finsetVariance_def]
  have hsum : ∑ y ∈ S, F y = ∑ y ∈ S, G y := Finset.sum_congr rfl hFG
  exact congrArg ((S.card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x hx ↦ by rw [hFG x hx, hsum])

private theorem exists_norm_meanValue_genArithProg_sub_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (n ℓ : ℕ) (M : Fq[X]) (f₀ : MonicPoly Fq),
        M ≠ 0 → IsCoprime f₀.1 M → f₀.1.natDegree = n → ℓ + M.natDegree ≤ n →
        ‖meanValue (genArithProg f₀ ℓ M) α - meanValue (monicCoprimePolys Fq n M) α‖ ≤
          maxNormOn (monicCoprimePolys Fq n M) α *
            (Nat.card Fq : ℝ) ^ ((ℓ : ℝ) + (M.natDegree : ℝ) - (n : ℝ) / 2) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  classical
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_degreeSum_mul_hayesEval_le_subexp Fq (B := 1) zero_le_one
  refine ⟨C, hC_pos, fun α hα n ℓ M f₀ hM hcop hf₀ hle ↦ ?_⟩
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast Nat.card_pos (α := Fq)
  set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
  have _ : Finite (MonicModHayes Fq ℓ M)ˣ := Polynomial.finite_monicModHayes_units ℓ hM
  obtain ⟨A, hA⟩ := (Polynomial.isUnit_hayesQuotMk_iff ℓ hM ⟨f₀.1, f₀.2⟩).mpr hcop
  have hsum_id := sum_genArithProg_eq_meanValue_add hM hle A hf₀ hA.symm α
  have hgap_sum : ∑ g ∈ genArithProg f₀ ℓ M, α g =
      (Nat.card Fq : ℂ) ^ (n - ℓ - M.natDegree) * meanValue (genArithProg f₀ ℓ M) α := by
    rw [meanValue_def, card_genArithProg hM (hf₀ ▸ hle), hf₀, Nat.sub_sub, Nat.cast_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
      one_mul]
  rw [hgap_sum] at hsum_id
  have hdenom_pos : 0 < q ^ ℓ * (Polynomial.polyTotient M : ℝ) :=
    mul_pos (pow_pos hq_pos ℓ) (Nat.cast_pos.mpr (polyTotient_pos_of_ne_zero' hM))
  have hnorm_lhs : q ^ (n - ℓ - M.natDegree) *
      ‖meanValue (genArithProg f₀ ℓ M) α - meanValue (monicCoprimePolys Fq n M) α‖ =
      ‖∑ χ ∈ (Polynomial.hayesCharactersFinset Fq ℓ M).erase 1,
        starRingEnd ℂ (χ A.1) * degreeSum Fq n (fun g ↦ α g * hayesEval χ g)‖ /
        (q ^ ℓ * (Polynomial.polyTotient M : ℝ)) := by
    have h := congrArg norm (show (Nat.card Fq : ℂ) ^ (n - ℓ - M.natDegree) *
        (meanValue (genArithProg f₀ ℓ M) α - meanValue (monicCoprimePolys Fq n M) α) = _ by
      rw [mul_sub, hsum_id, add_sub_cancel_left])
    simpa [norm_mul, norm_div, norm_pow, q] using h
  have hterm : ∀ χ ∈ (Polynomial.hayesCharactersFinset Fq ℓ M).erase 1,
      ‖starRingEnd ℂ (χ A.1) * degreeSum Fq n (fun g ↦ α g * hayesEval χ g)‖ ≤
        maxNormOn (monicCoprimePolys Fq n M) α * q ^ ((n : ℝ) / 2) * Real.exp (C * Φ) :=
    fun χ hχ ↦ by
      rw [norm_mul, Complex.norm_conj, MulChar.norm_apply_unit χ A, one_mul]
      exact hC α hα ℓ M hM χ (Finset.ne_of_mem_erase hχ) n (by rw [one_mul]; exact_mod_cast hle)
  have hsum_le : ‖∑ χ ∈ (Polynomial.hayesCharactersFinset Fq ℓ M).erase 1,
        starRingEnd ℂ (χ A.1) * degreeSum Fq n (fun g ↦ α g * hayesEval χ g)‖ ≤
      (q ^ ℓ * (Polynomial.polyTotient M : ℝ)) *
        (maxNormOn (monicCoprimePolys Fq n M) α * q ^ ((n : ℝ) / 2) * Real.exp (C * Φ)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc := card_erase_one_hayesCharactersFinset_le Fq ℓ hM
    exact mul_le_mul_of_nonneg_right (by dsimp [q]; exact_mod_cast hc)
      (mul_nonneg (mul_nonneg (maxNormOn_nonneg _ α) (Real.rpow_nonneg hq_pos.le _))
        (Real.exp_pos _).le)
  have hdiv_le : q ^ (n - ℓ - M.natDegree) *
      ‖meanValue (genArithProg f₀ ℓ M) α - meanValue (monicCoprimePolys Fq n M) α‖ ≤
      maxNormOn (monicCoprimePolys Fq n M) α * q ^ ((n : ℝ) / 2) * Real.exp (C * Φ) := by
    rw [hnorm_lhs, div_le_iff₀ hdenom_pos]; linarith
  have hpow_eq : q ^ (n - ℓ - M.natDegree) * q ^ ((ℓ : ℝ) + (M.natDegree : ℝ) - (n : ℝ) / 2) =
      q ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast q (n - ℓ - M.natDegree), ← Real.rpow_add hq_pos, Nat.sub_sub,
      Nat.cast_sub hle, Nat.cast_add]; congr 1; ring
  exact le_of_mul_le_mul_left (hdiv_le.trans_eq (by rw [← hpow_eq]; ring))
    (pow_pos hq_pos (n - ℓ - M.natDegree))

private theorem exists_finsetVariance_genArithProg_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (n ℓ : ℕ) (M : Fq[X]), M ≠ 0 → ℓ + M.natDegree ≤ n →
        finsetVariance (monicCoprimePolys Fq n M) (fun f₀ ↦ ∑ g ∈ genArithProg f₀ ℓ M, α g) ≤
          maxNormOn (monicCoprimePolys Fq n M) α ^ 2 *
            ((Nat.card Fq : ℝ) ^ (n - ℓ) / (Polynomial.polyTotient M : ℝ)) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  classical
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_degreeSum_mul_hayesEval_le_subexp Fq (B := 1) zero_le_one
  refine ⟨2 * C₀, by positivity, fun α hα n ℓ M hM hle ↦ ?_⟩
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast Nat.card_pos (α := Fq)
  set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
  have htot_pos : (0 : ℝ) < Polynomial.polyTotient M :=
    Nat.cast_pos.mpr (polyTotient_pos_of_ne_zero' hM)
  rw [finsetVariance_sum_genArithProg hM hle α,
    div_le_iff₀ (mul_pos (pow_pos hq_pos (2 * ℓ)) (sq_pos_of_pos htot_pos))]
  have hterm : ∀ χ ∈ (Polynomial.hayesCharactersFinset Fq ℓ M).erase 1,
      ‖degreeSum Fq n (fun g ↦ α g * hayesEval χ g)‖ ^ 2 ≤
        maxNormOn (monicCoprimePolys Fq n M) α ^ 2 * q ^ n * Real.exp ((2 * C₀) * Φ) :=
    fun χ hχ ↦ by
      have hb := hC₀ α hα ℓ M hM χ (Finset.ne_of_mem_erase hχ) n
        (by rw [one_mul]; exact_mod_cast hle)
      have hq_sq : (q ^ ((n : ℝ) / 2)) ^ 2 = q ^ n := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le,
          show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
      have hexp_sq : Real.exp (C₀ * Φ) ^ 2 = Real.exp ((2 * C₀) * Φ) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
        (by rw [mul_pow, mul_pow, hq_sq, hexp_sq])
  have hsum_le : (∑ χ ∈ (Polynomial.hayesCharactersFinset Fq ℓ M).erase 1,
        ‖degreeSum Fq n (fun g ↦ α g * hayesEval χ g)‖ ^ 2) ≤
      (q ^ ℓ * (Polynomial.polyTotient M : ℝ)) *
        (maxNormOn (monicCoprimePolys Fq n M) α ^ 2 * q ^ n * Real.exp ((2 * C₀) * Φ)) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc := card_erase_one_hayesCharactersFinset_le Fq ℓ hM
    exact mul_le_mul_of_nonneg_right (by dsimp [q]; exact_mod_cast hc) (by positivity)
  have hpow : q ^ ℓ * q ^ n = q ^ (n - ℓ) * q ^ (2 * ℓ) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  refine hsum_le.trans_eq ?_
  calc (q ^ ℓ * (Polynomial.polyTotient M : ℝ)) *
        (maxNormOn (monicCoprimePolys Fq n M) α ^ 2 * q ^ n * Real.exp ((2 * C₀) * Φ))
      = maxNormOn (monicCoprimePolys Fq n M) α ^ 2 * (q ^ ℓ * q ^ n) *
          (Polynomial.polyTotient M : ℝ) * Real.exp ((2 * C₀) * Φ) := by ring
    _ = maxNormOn (monicCoprimePolys Fq n M) α ^ 2 *
          (q ^ (n - ℓ) / (Polynomial.polyTotient M : ℝ)) * Real.exp ((2 * C₀) * Φ) *
          (q ^ (2 * ℓ) * (Polynomial.polyTotient M : ℝ) ^ 2) := by
        rw [hpow]; field_simp [htot_pos.ne']

/-- Uniform short-interval mean-value bound for factorization functions over `monicOfDeg Fq n`. -/
theorem exists_norm_meanValue_shortInterval_sub_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (n h : ℕ) (f₀ : MonicPoly Fq), h + 1 ≤ n → f₀.1.natDegree = n →
        ‖meanValue (shortInterval f₀ h) α - meanValue (monicOfDeg Fq n) α‖ ≤
          maxNormOn (monicOfDeg Fq n) α *
            (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2 - (h : ℝ) - 1) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_meanValue_genArithProg_sub_le Fq
  refine ⟨C, hC_pos, fun α hα n h f₀ hhn hf₀ ↦ ?_⟩
  have hgap : genArithProg f₀ (n - h - 1) 1 = shortInterval f₀ h := by
    have h1 := genArithProg_one_right f₀ (h := h) (by omega); rwa [hf₀] at h1
  have hb := hC α hα n (n - h - 1) 1 f₀ one_ne_zero isCoprime_one_right hf₀
    (by rw [Polynomial.natDegree_one]; omega)
  rw [hgap, monicCoprimePolys_one, Polynomial.natDegree_one, Nat.cast_zero, add_zero] at hb
  have hexp : ((n - h - 1 : ℕ) : ℝ) - (n : ℝ) / 2 = (n : ℝ) / 2 - (h : ℝ) - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hhn, Nat.cast_add, Nat.cast_one]; ring
  rwa [hexp] at hb

/-- Uniform arithmetic-progression mean-value bound for factorization functions over
`monicCoprimePolys Fq n M`. -/
theorem exists_norm_meanValue_arithProg_sub_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (n : ℕ) (M : Fq[X]) (f₀ : MonicPoly Fq),
        M ≠ 0 → IsCoprime f₀.1 M → f₀.1.natDegree = n → M.natDegree ≤ n →
        ‖meanValue (arithProg f₀ M) α - meanValue (monicCoprimePolys Fq n M) α‖ ≤
          maxNormOn (monicCoprimePolys Fq n M) α *
            (Nat.card Fq : ℝ) ^ ((M.natDegree : ℝ) - (n : ℝ) / 2) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_meanValue_genArithProg_sub_le Fq
  refine ⟨C, hC_pos, fun α hα n M f₀ hM hcop hf₀ hMn ↦ ?_⟩
  have hb := hC α hα n 0 M f₀ hM hcop hf₀ (by omega)
  rwa [genArithProg_zero_left, Nat.cast_zero, zero_add] at hb

private theorem genArithProg_eq_shortInterval_of_mem {Fq : Type*} [Field Fq] [Finite Fq]
    {n h : ℕ} (hhn : h + 1 ≤ n) {f₀ : MonicPoly Fq} (hf₀ : f₀ ∈ monicOfDeg Fq n) :
    genArithProg f₀ (n - h - 1) 1 = shortInterval f₀ h := by
  have hg := genArithProg_one_right f₀ (h := h) (by have := mem_monicOfDeg.mp hf₀; omega)
  rwa [mem_monicOfDeg.mp hf₀] at hg

/-- Empirical-variance (`finsetVariance`) form of the short-interval variance bound for
factorization functions over `monicOfDeg Fq n`. -/
theorem exists_finsetVariance_shortInterval_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (n h : ℕ), h + 1 ≤ n →
        finsetVariance (monicOfDeg Fq n) (fun f₀ ↦ ∑ f ∈ shortInterval f₀ h, α f) ≤
          maxNormOn (monicOfDeg Fq n) α ^ 2 * (Nat.card Fq : ℝ) ^ (h + 1) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_finsetVariance_genArithProg_le Fq
  refine ⟨C, hC_pos, fun α hα n h hhn ↦ ?_⟩
  have hcongr : finsetVariance (monicOfDeg Fq n) (fun f₀ ↦ ∑ f ∈ shortInterval f₀ h, α f) =
      finsetVariance (monicCoprimePolys Fq n (1 : Fq[X]))
        (fun f₀ ↦ ∑ g ∈ genArithProg f₀ (n - h - 1) 1, α g) := by
    rw [monicCoprimePolys_one]
    exact finsetVariance_congr fun f₀ hf₀ ↦ by rw [genArithProg_eq_shortInterval_of_mem hhn hf₀]
  have hb := hC α hα n (n - h - 1) 1 one_ne_zero (by rw [Polynomial.natDegree_one]; omega)
  rwa [← hcongr, monicCoprimePolys_one, Polynomial.polyTotient_one, Nat.cast_one, div_one,
    show n - (n - h - 1) = h + 1 by omega] at hb

/-- Uniform short-interval variance bound for factorization functions over `monicOfDeg Fq n`. -/
theorem exists_variance_shortInterval_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (n h : ℕ), h + 1 ≤ n →
        ((monicOfDeg Fq n).card : ℝ)⁻¹ *
          (∑ f₀ ∈ monicOfDeg Fq n, ‖(∑ f ∈ shortInterval f₀ h, α f) -
            (Nat.card Fq : ℂ) ^ (h + 1) * meanValue (monicOfDeg Fq n) α‖ ^ 2) ≤
          maxNormOn (monicOfDeg Fq n) α ^ 2 * (Nat.card Fq : ℝ) ^ (h + 1) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_finsetVariance_shortInterval_le Fq
  refine ⟨C, hC_pos, fun α hα n h hhn ↦ ?_⟩
  have h1 := finsetVariance_sum_genArithProg_eq (ℓ := n - h - 1) (n := n) (M := (1 : Fq[X]))
    one_ne_zero (by rw [Polynomial.natDegree_one]; omega) α
  rw [monicCoprimePolys_one, Polynomial.natDegree_one,
    show n - (n - h - 1) - 0 = h + 1 by omega] at h1
  rw [Finset.sum_congr rfl fun f₀ hf₀ ↦ by
      rw [← genArithProg_eq_shortInterval_of_mem hhn hf₀], h1,
    finsetVariance_congr fun f₀ hf₀ ↦ by rw [genArithProg_eq_shortInterval_of_mem hhn hf₀]]
  exact hC α hα n h hhn

/-- Empirical-variance (`finsetVariance`) form of the arithmetic-progression variance bound for
factorization functions over `monicCoprimePolys Fq n M`. -/
theorem exists_finsetVariance_arithProg_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (n : ℕ) (M : Fq[X]), M ≠ 0 → M.natDegree ≤ n →
        finsetVariance (monicCoprimePolys Fq n M) (fun f₀ ↦ ∑ f ∈ arithProg f₀ M, α f) ≤
          maxNormOn (monicCoprimePolys Fq n M) α ^ 2 *
            ((Nat.card Fq : ℝ) ^ n / (Polynomial.polyTotient M : ℝ)) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_finsetVariance_genArithProg_le Fq
  refine ⟨C, hC_pos, fun α hα n M hM hMn ↦ ?_⟩
  simpa only [genArithProg_zero_left, Nat.sub_zero] using hC α hα n 0 M hM (by omega)

/-- Uniform arithmetic-progression variance estimate for factorization functions over
`monicCoprimePolys Fq n M`. -/
theorem exists_variance_arithProg_le (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (α : MonicPoly Fq → ℂ), IsFactorizationFunction α →
      ∀ (n : ℕ) (M : Fq[X]), M ≠ 0 → M.natDegree ≤ n →
        ((monicCoprimePolys Fq n M).card : ℝ)⁻¹ *
          (∑ f₀ ∈ monicCoprimePolys Fq n M, ‖(∑ f ∈ arithProg f₀ M, α f) -
            (Nat.card Fq : ℂ) ^ (n - M.natDegree) *
              meanValue (monicCoprimePolys Fq n M) α‖ ^ 2) ≤
          maxNormOn (monicCoprimePolys Fq n M) α ^ 2 *
            ((Nat.card Fq : ℝ) ^ n / (Polynomial.polyTotient M : ℝ)) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_finsetVariance_arithProg_le Fq
  refine ⟨C, hC_pos, fun α hα n M hM hMn ↦ ?_⟩
  have h1 := finsetVariance_sum_genArithProg_eq (ℓ := 0) (n := n) hM (by omega) α
  simp only [genArithProg_zero_left, Nat.sub_zero] at h1
  rw [h1]; exact hC α hα n M hM hMn

end MainMeanAndVariance

/-! ### 2. Applications to Divisors of Given Degree and Hooley's $\Delta_q$ Function -/

section Applications

/-- Quantitative short-interval error bound for monic polynomials with a divisor of degree `d`. -/
theorem exists_norm_sum_shortInterval_hasDivisorOfDegInd_sub_le
    (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ C > 0, ∀ (n h d : ℕ) (f₀ : MonicPoly Fq), h + 1 ≤ n → f₀.1.natDegree = n →
      ‖(∑ f ∈ shortInterval f₀ h, hasDivisorOfDegInd d f) -
        (Nat.card Fq : ℂ) ^ (h + 1) * (countWithDivisorOfDeg Fq n d : ℂ) /
          (Nat.card Fq : ℂ) ^ n‖ ≤
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
          Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
            Real.log ((n : ℝ) + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_meanValue_shortInterval_sub_le Fq
  refine ⟨C, hC_pos, fun n h d f₀ hhn hf₀ ↦ ?_⟩
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast Nat.card_pos (α := Fq)
  set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
  have hmax_le : maxNormOn (monicOfDeg Fq n) (hasDivisorOfDegInd d) ≤ 1 := by
    refine (maxNormOn_le_iff (monicOfDeg_nonempty Fq n) _).mpr fun f _ ↦ ?_
    classical rw [hasDivisorOfDegInd_def]; split_ifs <;> simp
  have hlhs_eq : (∑ f ∈ shortInterval f₀ h, hasDivisorOfDegInd d f) -
      (Nat.card Fq : ℂ) ^ (h + 1) * (countWithDivisorOfDeg Fq n d : ℂ) / (Nat.card Fq : ℂ) ^ n =
      (Nat.card Fq : ℂ) ^ (h + 1) * (meanValue (shortInterval f₀ h) (hasDivisorOfDegInd d) -
        meanValue (monicOfDeg Fq n) (hasDivisorOfDegInd d)) := by
    have hshort_sum : ∑ f ∈ shortInterval f₀ h, hasDivisorOfDegInd d f =
        (Nat.card Fq : ℂ) ^ (h + 1) * meanValue (shortInterval f₀ h) (hasDivisorOfDegInd d) := by
      rw [meanValue_def, card_shortInterval (by omega : h < f₀.1.natDegree), Nat.cast_pow,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
        one_mul]
    rw [hshort_sum, meanValue_def (monicOfDeg Fq n), card_monicOfDeg, Nat.cast_pow,
      ← countWithDivisorOfDeg_eq_sum, ← div_eq_inv_mul, mul_sub, mul_div_assoc]
  have hpow_eq : q ^ (h + 1) * q ^ ((n : ℝ) / 2 - (h : ℝ) - 1) = q ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast q (h + 1), ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
  rw [hlhs_eq, norm_mul, norm_pow, Complex.norm_natCast]
  calc q ^ (h + 1) * ‖meanValue (shortInterval f₀ h) (hasDivisorOfDegInd d) -
          meanValue (monicOfDeg Fq n) (hasDivisorOfDegInd d)‖
      ≤ q ^ (h + 1) * (maxNormOn (monicOfDeg Fq n) (hasDivisorOfDegInd d) *
          q ^ ((n : ℝ) / 2 - (h : ℝ) - 1) * Real.exp (C * Φ)) :=
        mul_le_mul_of_nonneg_left
          (hC _ (isFactorizationFunction_hasDivisorOfDegInd d) n h f₀ hhn hf₀)
          (pow_nonneg hq_pos.le _)
    _ ≤ q ^ (h + 1) * (1 * q ^ ((n : ℝ) / 2 - (h : ℝ) - 1) * Real.exp (C * Φ)) := by gcongr
    _ = q ^ ((n : ℝ) / 2) * Real.exp (C * Φ) := by rw [one_mul, ← mul_assoc, hpow_eq]

private theorem tendsto_add_two_mul_subexp_mul_rpow_neg_atTop
    {q C δ : ℝ} (hq : 1 < q) (hC : 0 < C) (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 2) *
        Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))) *
        q ^ (-(δ * (n : ℝ))))
      Filter.atTop (nhds 0) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  set η : ℝ := δ * Real.log q / 2
  have hη : 0 < η := by positivity
  have hlog_div_x : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hn2_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
  have ht1 := hlog_div_x.comp (Real.tendsto_log_atTop.comp hn2_atTop)
  have ht2 := hlog_div_x.comp hn2_atTop
  have hexp_zero : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(η * (n : ℝ))))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Filter.tendsto_id.const_mul_atTop' hη).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_ hexp_zero
  filter_upwards [(tendsto_order.mp ht1).2 (η / (2 * C)) (by positivity),
    (tendsto_order.mp ht2).2 (η / 6) (by positivity),
    Filter.eventually_ge_atTop 1] with n h1 h2 hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ η / 2 * (n : ℝ) := by
    have hlt : Real.log ((n : ℝ) + 2) < η / 6 * ((n : ℝ) + 2) := (div_lt_iff₀ hn2_pos).mp h2
    nlinarith
  have hphi_le : C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)) ≤
      η / 2 * (n : ℝ) := by
    have hmul : C * (Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)) ≤ η / 2 := by
      have := mul_lt_mul_of_pos_left (show Real.log (Real.log ((n : ℝ) + 2)) /
        Real.log ((n : ℝ) + 2) < η / (2 * C) from h1) hC
      have heq : C * (η / (2 * C)) = η / 2 := by field_simp [hC.ne']
      linarith
    exact (by ring :
      C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)) =
      (C * (Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))) * (n : ℝ)).trans_le
      (mul_le_mul_of_nonneg_right hmul (by positivity))
  nth_rw 1 [← Real.exp_log hn2_pos]
  rw [Real.rpow_def_of_pos hq0, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlogq_eq : Real.log q * -(δ * (n : ℝ)) = -(2 * η * (n : ℝ)) := by dsimp [η]; ring
  linarith

private theorem bdd_ratio_of_eventually_le {u : ℕ → ℕ} (hle : ∀ᶠ n in Filter.atTop, u n ≤ n) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ (u n : ℝ) / (n : ℝ)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (u n : ℝ) / (n : ℝ)) := by
  refine ⟨Filter.isBoundedUnder_of ⟨0, fun n ↦ by positivity⟩, ⟨1, Filter.eventually_map.mpr ?_⟩⟩
  filter_upwards [hle] with n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]; exact_mod_cast hn

/-- Equivalence between `1 / 2 < Filter.liminf (fun n ↦ (h n : ℝ) / n) Filter.atTop` and a uniform
eventual margin `1 / 2 + ε ≤ (h n : ℝ) / n` whenever `h n ≤ n` eventually, proved with explicit
boundedness and coboundedness witnesses so `Filter.liminf` in `ℝ` is completely junk-free. -/
theorem one_half_lt_liminf_div_iff {h : ℕ → ℕ} (hle : ∀ᶠ n in Filter.atTop, h n ≤ n) :
    (1 / 2 : ℝ) < Filter.liminf (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop ↔
      ∃ ε > 0, ∀ᶠ n in Filter.atTop, 1 / 2 + ε ≤ (h n : ℝ) / (n : ℝ) := by
  obtain ⟨hbdd_below, hbdd_above⟩ := bdd_ratio_of_eventually_le hle
  set u : ℕ → ℝ := fun n ↦ (h n : ℝ) / (n : ℝ)
  refine ⟨fun hlt ↦ ?_, fun ⟨ε, hε, hev⟩ ↦ by
    linarith [Filter.le_liminf_of_le hbdd_above.isCoboundedUnder_ge hev]⟩
  let ε : ℝ := (Filter.liminf u Filter.atTop - 1 / 2) / 2
  have hlt' : 1 / 2 + ε < Filter.liminf u Filter.atTop := by dsimp only [ε]; linarith
  refine ⟨ε, by dsimp only [ε]; linarith, ?_⟩
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt' hbdd_below] with n hn using hn.le

/-- Equivalence between `Filter.limsup (fun n ↦ (d n : ℝ) / n) Filter.atTop < 1 / 2` and a uniform
eventual margin `(d n : ℝ) / n ≤ 1 / 2 - ε` whenever `d n ≤ n` eventually, proved with explicit
boundedness and coboundedness witnesses so `Filter.limsup` in `ℝ` is completely junk-free. -/
theorem limsup_natDegree_div_lt_one_half_iff {d : ℕ → ℕ} (hle : ∀ᶠ n in Filter.atTop, d n ≤ n) :
    Filter.limsup (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) Filter.atTop < (1 / 2 : ℝ) ↔
      ∃ ε > 0, ∀ᶠ n in Filter.atTop, (d n : ℝ) / (n : ℝ) ≤ 1 / 2 - ε := by
  obtain ⟨hbdd_below, hbdd_above⟩ := bdd_ratio_of_eventually_le hle
  set v : ℕ → ℝ := fun n ↦ (d n : ℝ) / (n : ℝ)
  refine ⟨fun hlt ↦ ?_, fun ⟨ε, hε, hev⟩ ↦ by
    linarith [Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le hev]⟩
  have h0_le : 0 ≤ Filter.limsup v Filter.atTop := Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ by dsimp [v]; positivity))
    hbdd_above
  let ε : ℝ := (1 / 2 - Filter.limsup v Filter.atTop) / 2
  have hlt' : Filter.limsup v Filter.atTop < 1 / 2 - ε := by dsimp only [ε]; linarith
  refine ⟨ε, by dsimp only [ε]; linarith, ?_⟩
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt' hbdd_above] with n hn using hn.le

/-- Short-interval asymptotic equivalence for the divisor-degree indicator `hasDivisorOfDegInd`
under an explicit eventual margin `1 / 2 + ε ≤ (h n : ℝ) / n`. -/
theorem isEquivalent_sum_shortInterval_hasDivisorOfDeg_of_eventually
    (Fq : Type*) [Field Fq] [Finite Fq] {f₀ : ℕ → MonicPoly Fq} {h d : ℕ → ℕ}
    (hevent : ∀ᶠ n in Filter.atTop, (f₀ n).1.natDegree = n ∧ h n + 1 ≤ n ∧ d n ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hmargin : ∀ᶠ n in Filter.atTop, 1 / 2 + ε ≤ (h n : ℝ) / (n : ℝ)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ ∑ f ∈ shortInterval (f₀ n) (h n), hasDivisorOfDegInd (d n) f)
      (fun n ↦ (Nat.card Fq : ℂ) ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℂ) /
        (Nat.card Fq : ℂ) ^ n) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sum_shortInterval_hasDivisorOfDegInd_sub_le Fq
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq1 : 1 < q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := Fq))
  have hq0 : 0 < q := zero_lt_one.trans hq1
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]; intro c hc
  have htend := (tendsto_add_two_mul_subexp_mul_rpow_neg_atTop hq1 hC_pos hε).const_mul 8
  rw [mul_zero] at htend
  filter_upwards [hevent, hmargin, Filter.eventually_ge_atTop 1,
    (tendsto_order.mp htend).2 c hc] with n ⟨hf₀, hhn, hdn⟩ hmar hn1 hsmall
  set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hexp_le : (n : ℝ) / 2 ≤ ((h n + 1 : ℕ) : ℝ) - ε * (n : ℝ) := by
    have hm := (le_div_iff₀ hn_pos).mp hmar; push_cast; linarith
  have hpow_le : q ^ ((n : ℝ) / 2) ≤ q ^ (h n + 1) * q ^ (-(ε * (n : ℝ))) :=
    (Real.rpow_le_rpow_of_exponent_le hq1.le hexp_le).trans_eq
      (by rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_natCast])
  have hrhs_norm : q ^ (h n + 1) / (8 * (n : ℝ)) ≤
      ‖(Nat.card Fq : ℂ) ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℂ) /
        (Nat.card Fq : ℂ) ^ n‖ := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc q ^ (h n + 1) / (8 * (n : ℝ)) = q ^ (h n + 1) * (q ^ n / (8 * (n : ℝ))) / q ^ n := by
          field_simp [(pow_pos hq0 n).ne']
      _ ≤ q ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℝ) / q ^ n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (natCard_pow_div_eight_mul_le_countWithDivisorOfDeg Fq hn1 hdn)
            (pow_nonneg hq0.le _)) (pow_nonneg hq0.le _)
  have hle8 : 8 * (n : ℝ) * Real.exp (C * Φ) * q ^ (-(ε * (n : ℝ))) ≤
      8 * (((n : ℝ) + 2) * Real.exp (C * Φ) * q ^ (-(ε * (n : ℝ)))) := by
    nlinarith [mul_nonneg (Real.exp_pos (C * Φ)).le (Real.rpow_nonneg hq0.le (-(ε * (n : ℝ))))]
  calc ‖(∑ f ∈ shortInterval (f₀ n) (h n), hasDivisorOfDegInd (d n) f) -
        (Nat.card Fq : ℂ) ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℂ) /
          (Nat.card Fq : ℂ) ^ n‖
      ≤ q ^ ((n : ℝ) / 2) * Real.exp (C * Φ) := hC n (h n) (d n) (f₀ n) hhn hf₀
    _ ≤ (q ^ (h n + 1) * q ^ (-(ε * (n : ℝ)))) * Real.exp (C * Φ) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = (8 * (n : ℝ) * Real.exp (C * Φ) * q ^ (-(ε * (n : ℝ)))) *
          (q ^ (h n + 1) / (8 * (n : ℝ))) := by field_simp [hn_pos.ne']
    _ ≤ (8 * (((n : ℝ) + 2) * Real.exp (C * Φ) * q ^ (-(ε * (n : ℝ))))) *
          ‖(Nat.card Fq : ℂ) ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℂ) /
            (Nat.card Fq : ℂ) ^ n‖ := mul_le_mul hle8 hrhs_norm (by positivity) (by positivity)
    _ ≤ c * ‖(Nat.card Fq : ℂ) ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℂ) /
          (Nat.card Fq : ℂ) ^ n‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)

/-- Large-degree short-interval asymptotic formula for the complex-valued divisor-degree sum
`∑ f ∈ shortInterval (f₀ n) (h n), hasDivisorOfDegInd (d n) f` whenever
`1 / 2 < Filter.liminf (fun n ↦ (h n : ℝ) / n) Filter.atTop`. -/
theorem isEquivalent_sum_shortInterval_hasDivisorOfDeg
    (Fq : Type*) [Field Fq] [Finite Fq] {f₀ : ℕ → MonicPoly Fq} {h d : ℕ → ℕ}
    (hevent : ∀ᶠ n in Filter.atTop, (f₀ n).1.natDegree = n ∧ h n + 1 ≤ n ∧ d n ≤ n)
    (hlim : (1 / 2 : ℝ) < Filter.liminf (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ ∑ f ∈ shortInterval (f₀ n) (h n), hasDivisorOfDegInd (d n) f)
      (fun n ↦ (Nat.card Fq : ℂ) ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℂ) /
        (Nat.card Fq : ℂ) ^ n) := by
  have hle : ∀ᶠ n in Filter.atTop, h n ≤ n := by filter_upwards [hevent] with n hn using by omega
  obtain ⟨ε, hε, hmar⟩ := (one_half_lt_liminf_div_iff hle).mp hlim
  exact isEquivalent_sum_shortInterval_hasDivisorOfDeg_of_eventually Fq hevent hε hmar

/-- Real-valued cardinality form of the large-degree short-interval divisor-degree asymptotic
equivalence whenever `1 / 2 < Filter.liminf (fun n ↦ (h n : ℝ) / n) Filter.atTop`. -/
theorem isEquivalent_card_shortInterval_hasDivisorOfDeg
    (Fq : Type*) [Field Fq] [Finite Fq] {f₀ : ℕ → MonicPoly Fq} {h d : ℕ → ℕ}
    [∀ n, DecidablePred (fun f : MonicPoly Fq ↦ ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d n)]
    (hevent : ∀ᶠ n in Filter.atTop, (f₀ n).1.natDegree = n ∧ h n + 1 ≤ n ∧ d n ≤ n)
    (hlim : (1 / 2 : ℝ) < Filter.liminf (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (((shortInterval (f₀ n) (h n)).filter fun f ↦
        ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d n).card : ℝ))
      (fun n ↦ (Nat.card Fq : ℝ) ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℝ) /
        (Nat.card Fq : ℝ) ^ n) := by
  have heqC := isEquivalent_sum_shortInterval_hasDivisorOfDeg Fq hevent hlim
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at heqC ⊢
  intro c hc
  filter_upwards [heqC hc] with n hn
  dsimp only [Pi.sub_apply] at hn ⊢
  have hlhs_cast : (∑ f ∈ shortInterval (f₀ n) (h n), hasDivisorOfDegInd (d n) f) =
      ((((shortInterval (f₀ n) (h n)).filter fun f ↦
        ∃ g : MonicPoly Fq, g ∣ f ∧ g.1.natDegree = d n).card : ℝ) : ℂ) := by
    simp_rw [hasDivisorOfDegInd_def]; rw [Finset.sum_boole, Complex.ofReal_natCast]
  have hrhs_cast : (Nat.card Fq : ℂ) ^ (h n + 1) * (countWithDivisorOfDeg Fq n (d n) : ℂ) /
      (Nat.card Fq : ℂ) ^ n = (((Nat.card Fq : ℝ) ^ (h n + 1) *
        (countWithDivisorOfDeg Fq n (d n) : ℝ) / (Nat.card Fq : ℝ) ^ n : ℝ) : ℂ) := by
    push_cast; rfl
  rwa [hlhs_cast, hrhs_cast, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at hn

private theorem hooley_step_bound {q C₁ C₂ ε c : ℝ} {n : ℕ} {a b : ℂ} {e : ℝ}
    (hq1 : 1 < q) (hC₂ : 0 < C₂) (he : e ≤ -(ε * (n : ℝ))) (h1 : 1 ≤ ‖b‖)
    (herr : ‖a - b‖ ≤ C₂ * q ^ ((ε / 2) * (n : ℝ)) * q ^ e *
      Real.exp (C₁ * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))))
    (hsmall : C₂ * (((n : ℝ) + 2) *
      Real.exp (C₁ * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))) *
      q ^ (-(ε / 2 * (n : ℝ)))) < c) :
    ‖a - b‖ ≤ c * ‖b‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  set Φ : ℝ := (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2)
  have hpow : q ^ ((ε / 2) * (n : ℝ)) * q ^ e ≤ q ^ (-(ε / 2 * (n : ℝ))) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le he)
      (Real.rpow_nonneg hq0.le _)).trans_eq (by rw [← Real.rpow_add hq0]; congr 1; ring)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc ‖a - b‖ ≤ C₂ * (q ^ ((ε / 2) * (n : ℝ)) * q ^ e) * Real.exp (C₁ * Φ) := by linarith
    _ ≤ C₂ * q ^ (-(ε / 2 * (n : ℝ))) * Real.exp (C₁ * Φ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₂.le) (Real.exp_pos _).le
    _ = (C₂ * (1 * Real.exp (C₁ * Φ) * q ^ (-(ε / 2 * (n : ℝ))))) * 1 := by ring
    _ ≤ (C₂ * (((n : ℝ) + 2) * Real.exp (C₁ * Φ) * q ^ (-(ε / 2 * (n : ℝ))))) * ‖b‖ := by gcongr
    _ ≤ c * ‖b‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)

/-- Short-interval asymptotic equivalence for the mean value of Hooley's `polyHooleyDelta` under
an explicit eventual margin `1 / 2 + ε ≤ (h n : ℝ) / n`. -/
theorem isEquivalent_meanValue_shortInterval_polyHooleyDelta_of_eventually
    (Fq : Type*) [Field Fq] [Finite Fq] {f₀ : ℕ → MonicPoly Fq} {h : ℕ → ℕ}
    (hevent : ∀ᶠ n in Filter.atTop, (f₀ n).1.natDegree = n ∧ h n + 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hmargin : ∀ᶠ n in Filter.atTop, 1 / 2 + ε ≤ (h n : ℝ) / (n : ℝ)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ meanValue (shortInterval (f₀ n) (h n)) polyHooleyDelta)
      (fun n ↦ meanValue (monicOfDeg Fq n) polyHooleyDelta) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_meanValue_shortInterval_sub_le Fq
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := maxNormOn_polyHooleyDelta_le_rpow Fq (ε := ε / 2) (by linarith)
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq1 : 1 < q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := Fq))
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]; intro c hc
  have htend := (tendsto_add_two_mul_subexp_mul_rpow_neg_atTop hq1 hC₁_pos
    (show 0 < ε / 2 by linarith)).const_mul C₂
  rw [mul_zero] at htend
  filter_upwards [hevent, hmargin, Filter.eventually_ge_atTop 1,
    (tendsto_order.mp htend).2 c hc] with n ⟨hf₀, hhn⟩ hmar hn1 hsmall
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have herr := (hC₁ polyHooleyDelta isFactorizationFunction_polyHooleyDelta n (h n) (f₀ n)
    hhn hf₀).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hC₂ n (monicOfDeg Fq n) Finset.Subset.rfl) (Real.rpow_nonneg (zero_lt_one.trans hq1).le _))
      (Real.exp_pos _).le)
  exact hooley_step_bound hq1 hC₂_pos (by have := (le_div_iff₀ hn_pos).mp hmar; linarith)
    (one_le_norm_meanValue_monicOfDeg_polyHooleyDelta Fq n) herr hsmall

/-- Large-degree short-interval asymptotic equivalence for the mean value of Hooley's
`polyHooleyDelta` whenever `1 / 2 < Filter.liminf (fun n ↦ (h n : ℝ) / n) Filter.atTop`. -/
theorem isEquivalent_meanValue_shortInterval_polyHooleyDelta
    (Fq : Type*) [Field Fq] [Finite Fq] {f₀ : ℕ → MonicPoly Fq} {h : ℕ → ℕ}
    (hevent : ∀ᶠ n in Filter.atTop, (f₀ n).1.natDegree = n ∧ h n + 1 ≤ n)
    (hlim : (1 / 2 : ℝ) < Filter.liminf (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ meanValue (shortInterval (f₀ n) (h n)) polyHooleyDelta)
      (fun n ↦ meanValue (monicOfDeg Fq n) polyHooleyDelta) := by
  have hle : ∀ᶠ n in Filter.atTop, h n ≤ n := by filter_upwards [hevent] with n hn using by omega
  obtain ⟨ε, hε, hmar⟩ := (one_half_lt_liminf_div_iff hle).mp hlim
  exact isEquivalent_meanValue_shortInterval_polyHooleyDelta_of_eventually Fq hevent hε hmar

/-- Arithmetic-progression asymptotic equivalence for the mean value of Hooley's `polyHooleyDelta`
under an explicit eventual margin `((M n).natDegree : ℝ) / n ≤ 1 / 2 - ε`. -/
theorem isEquivalent_meanValue_arithProg_polyHooleyDelta_of_eventually
    (Fq : Type*) [Field Fq] [Finite Fq] {f₀ : ℕ → MonicPoly Fq} {M : ℕ → Fq[X]}
    (hevent : ∀ᶠ n in Filter.atTop,
      M n ≠ 0 ∧ IsCoprime (f₀ n).1 (M n) ∧ (f₀ n).1.natDegree = n ∧ (M n).natDegree ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hmargin : ∀ᶠ n in Filter.atTop, ((M n).natDegree : ℝ) / (n : ℝ) ≤ 1 / 2 - ε) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ meanValue (arithProg (f₀ n) (M n)) polyHooleyDelta)
      (fun n ↦ meanValue (monicCoprimePolys Fq n (M n)) polyHooleyDelta) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_meanValue_arithProg_sub_le Fq
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := maxNormOn_polyHooleyDelta_le_rpow Fq (ε := ε / 2) (by linarith)
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq1 : 1 < q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := Fq))
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]; intro c hc
  have htend := (tendsto_add_two_mul_subexp_mul_rpow_neg_atTop hq1 hC₁_pos
    (show 0 < ε / 2 by linarith)).const_mul C₂
  rw [mul_zero] at htend
  filter_upwards [hevent, hmargin, Filter.eventually_ge_atTop 1,
    (tendsto_order.mp htend).2 c hc] with n ⟨hMn0, hcop, hf₀, hMn⟩ hmar hn1 hsmall
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have herr := (hC₁ polyHooleyDelta isFactorizationFunction_polyHooleyDelta n (M n) (f₀ n)
    hMn0 hcop hf₀ hMn).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hC₂ n (monicCoprimePolys Fq n (M n)) (monicCoprimePolys_subset_monicOfDeg Fq n (M n)))
      (Real.rpow_nonneg (zero_lt_one.trans hq1).le _)) (Real.exp_pos _).le)
  exact hooley_step_bound hq1 hC₂_pos (by have := (div_le_iff₀ hn_pos).mp hmar; linarith)
    (one_le_norm_meanValue_monicCoprimePolys_polyHooleyDelta Fq hMn0 hMn) herr hsmall

/-- Large-degree arithmetic-progression asymptotic equivalence for the mean value of Hooley's
`polyHooleyDelta` whenever `Filter.limsup (fun n ↦ ((M n).natDegree : ℝ) / n) Filter.atTop <
1 / 2`. -/
theorem isEquivalent_meanValue_arithProg_polyHooleyDelta
    (Fq : Type*) [Field Fq] [Finite Fq] {f₀ : ℕ → MonicPoly Fq} {M : ℕ → Fq[X]}
    (hevent : ∀ᶠ n in Filter.atTop,
      M n ≠ 0 ∧ IsCoprime (f₀ n).1 (M n) ∧ (f₀ n).1.natDegree = n ∧ (M n).natDegree ≤ n)
    (hlim : Filter.limsup (fun n : ℕ ↦ ((M n).natDegree : ℝ) / (n : ℝ)) Filter.atTop <
      (1 / 2 : ℝ)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ meanValue (arithProg (f₀ n) (M n)) polyHooleyDelta)
      (fun n ↦ meanValue (monicCoprimePolys Fq n (M n)) polyHooleyDelta) := by
  have hle : ∀ᶠ n in Filter.atTop, (M n).natDegree ≤ n := by
    filter_upwards [hevent] with n hn using hn.2.2.2
  obtain ⟨ε, hε, hmar⟩ := (limsup_natDegree_div_lt_one_half_iff hle).mp hlim
  exact isEquivalent_meanValue_arithProg_polyHooleyDelta_of_eventually Fq hevent hε hmar

end Applications

/-! ### 3. Concrete Intended-Domain Witnesses over $\mathbb{F}_3$ and $\mathbb{F}_2$ -/

section NonVacuityWitnesses

private theorem shortInterval_witness_props (Fq : Type*) [Field Fq] :
    (∀ᶠ n : ℕ in Filter.atTop,
      (⟨X ^ n, Polynomial.monic_X_pow n⟩ : MonicPoly Fq).1.natDegree = n ∧
        2 * n / 3 + 1 ≤ n ∧ n / 3 ≤ n) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (⟨X ^ n, Polynomial.monic_X_pow n⟩ : MonicPoly Fq).1.natDegree = n ∧ 2 * n / 3 + 1 ≤ n) ∧
      (1 / 2 : ℝ) < Filter.liminf (fun n : ℕ ↦ ((2 * n / 3 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (⟨X ^ n, Polynomial.monic_X_pow n⟩ : MonicPoly Fq).1.natDegree = n ∧
        2 * n / 3 + 1 ≤ n ∧ n / 3 ≤ n := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      using ⟨Polynomial.natDegree_X_pow n, by omega, by omega⟩
  refine ⟨hev, by filter_upwards [hev] with n hn using ⟨hn.1, hn.2.1⟩,
    (one_half_lt_liminf_div_iff ?_).mpr ⟨1 / 12, by norm_num, ?_⟩⟩
  · filter_upwards [hev] with n hn using by omega
  · filter_upwards [Filter.eventually_ge_atTop 24] with n hn
    rw [le_div_iff₀ (by positivity)]
    have hcast : ((7 * n : ℕ) : ℝ) ≤ ((12 * (2 * n / 3) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hcast; linarith

private theorem X_sq_add_one_zmod_three_props :
    (X ^ 2 + 1 : (ZMod 3)[X]).Monic ∧ (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 ∧
      (X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 ∧ (∀ n : ℕ, IsCoprime ((X : (ZMod 3)[X]) ^ n) (X ^ 2 + 1)) ∧
      Filter.limsup (fun n : ℕ ↦ (((X ^ 2 + 1 : (ZMod 3)[X]).natDegree : ℝ) / (n : ℝ)))
        Filter.atTop < (1 / 2 : ℝ) := by
  have hlt : (1 : (ZMod 3)[X]).degree < (X ^ 2 : (ZMod 3)[X]).degree := by simp
  have hmon : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := (Polynomial.monic_X_pow 2).add_of_left hlt
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      Polynomial.natDegree_X_pow]
  have hcop1 : IsCoprime (X : (ZMod 3)[X]) (X ^ 2 + 1) := ⟨-X, 1, by ring⟩
  refine ⟨hmon, hdeg, hmon.ne_zero, fun n ↦ hcop1.pow_left,
    (limsup_natDegree_div_lt_one_half_iff ?_).mpr ⟨1 / 4, by norm_num, ?_⟩⟩
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn; rw [hdeg]; exact hn
  · filter_upwards [Filter.eventually_ge_atTop 8] with n hn
    rw [hdeg, div_le_iff₀ (by positivity)]
    linarith [show (8 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

/-- Concrete non-degenerate intended-domain witness over `ZMod 3` simultaneously inhabiting the
short-interval mean-value bound (for `polyVonMangoldt`, `polyMoebius`, `hasDivisorOfDegInd`, and
`polyHooleyDelta`) and both short-interval asymptotic equivalences on `f₀ n = X ^ n`,
`h n = 2 * n / 3`, and `d n = n / 3`. -/
theorem witness_shortInterval_zmod_three :
    let f₀ : ℕ → MonicPoly (ZMod 3) := fun n ↦ ⟨X ^ n, Polynomial.monic_X_pow n⟩
    let h : ℕ → ℕ := fun n ↦ 2 * n / 3
    let d : ℕ → ℕ := fun n ↦ n / 3
    (∀ n, (f₀ n).1.natDegree = n) ∧
    (∀ᶠ n in Filter.atTop, (f₀ n).1.natDegree = n ∧ h n + 1 ≤ n ∧ d n ≤ n) ∧
    (1 / 2 : ℝ) < Filter.liminf (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop ∧
    IsFactorizationFunction (polyVonMangoldt (Fq := ZMod 3)) ∧
    IsFactorizationFunction (polyMoebius (Fq := ZMod 3)) ∧
    (∀ k, IsFactorizationFunction (hasDivisorOfDegInd (Fq := ZMod 3) k)) ∧
    IsFactorizationFunction (polyHooleyDelta (Fq := ZMod 3)) ∧
    (∃ C > 0, ∀ n, 3 ≤ n →
      ‖meanValue (shortInterval (f₀ n) (h n)) polyVonMangoldt -
        meanValue (monicOfDeg (ZMod 3) n) polyVonMangoldt‖ ≤
        maxNormOn (monicOfDeg (ZMod 3) n) polyVonMangoldt *
          (Nat.card (ZMod 3) : ℝ) ^ ((n : ℝ) / 2 - (h n : ℝ) - 1) *
          Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
            Real.log ((n : ℝ) + 2)))) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ ∑ f ∈ shortInterval (f₀ n) (h n), hasDivisorOfDegInd (d n) f)
      (fun n ↦ (Nat.card (ZMod 3) : ℂ) ^ (h n + 1) *
        (countWithDivisorOfDeg (ZMod 3) n (d n) : ℂ) / (Nat.card (ZMod 3) : ℂ) ^ n) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ meanValue (shortInterval (f₀ n) (h n)) polyHooleyDelta)
      (fun n ↦ meanValue (monicOfDeg (ZMod 3) n) polyHooleyDelta) := by
  dsimp only
  obtain ⟨hev, hev_s, hlim⟩ := shortInterval_witness_props (ZMod 3)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_meanValue_shortInterval_sub_le (ZMod 3)
  exact ⟨Polynomial.natDegree_X_pow, hev, hlim, isFactorizationFunction_polyVonMangoldt,
    isFactorizationFunction_polyMoebius, isFactorizationFunction_hasDivisorOfDegInd,
    isFactorizationFunction_polyHooleyDelta,
    ⟨C, hC_pos, fun n hn3 ↦ hC polyVonMangoldt isFactorizationFunction_polyVonMangoldt n
      (2 * n / 3) _ (by omega) (Polynomial.natDegree_X_pow n)⟩,
    isEquivalent_sum_shortInterval_hasDivisorOfDeg (ZMod 3) hev hlim,
    isEquivalent_meanValue_shortInterval_polyHooleyDelta (ZMod 3) hev_s hlim⟩

/-- Concrete non-degenerate intended-domain witness over `ZMod 2` simultaneously inhabiting the
short-interval hypotheses and both short-interval asymptotic equivalences on `f₀ n = X ^ n`,
`h n = 2 * n / 3`, and `d n = n / 3`. -/
theorem witness_shortInterval_zmod_two :
    let f₀ : ℕ → MonicPoly (ZMod 2) := fun n ↦ ⟨X ^ n, Polynomial.monic_X_pow n⟩
    let h : ℕ → ℕ := fun n ↦ 2 * n / 3
    let d : ℕ → ℕ := fun n ↦ n / 3
    (∀ᶠ n in Filter.atTop, (f₀ n).1.natDegree = n ∧ h n + 1 ≤ n ∧ d n ≤ n) ∧
    (1 / 2 : ℝ) < Filter.liminf (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ ∑ f ∈ shortInterval (f₀ n) (h n), hasDivisorOfDegInd (d n) f)
      (fun n ↦ (Nat.card (ZMod 2) : ℂ) ^ (h n + 1) *
        (countWithDivisorOfDeg (ZMod 2) n (d n) : ℂ) / (Nat.card (ZMod 2) : ℂ) ^ n) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ meanValue (shortInterval (f₀ n) (h n)) polyHooleyDelta)
      (fun n ↦ meanValue (monicOfDeg (ZMod 2) n) polyHooleyDelta) := by
  dsimp only
  obtain ⟨hev, hev_s, hlim⟩ := shortInterval_witness_props (ZMod 2)
  exact ⟨hev, hlim, isEquivalent_sum_shortInterval_hasDivisorOfDeg (ZMod 2) hev hlim,
    isEquivalent_meanValue_shortInterval_polyHooleyDelta (ZMod 2) hev_s hlim⟩

/-- Concrete non-degenerate intended-domain witness over `ZMod 3` simultaneously inhabiting the
arithmetic-progression mean-value bound and Hooley-`Δ_q` asymptotic equivalence on
`M n = X ^ 2 + 1` and `f₀ n = X ^ n` coprime to `X ^ 2 + 1`. -/
theorem witness_arithProg_zmod_three :
    let f₀ : ℕ → MonicPoly (ZMod 3) := fun n ↦ ⟨X ^ n, Polynomial.monic_X_pow n⟩
    let M : ℕ → (ZMod 3)[X] := fun _ ↦ X ^ 2 + 1
    (∀ᶠ n in Filter.atTop,
      M n ≠ 0 ∧ IsCoprime (f₀ n).1 (M n) ∧ (f₀ n).1.natDegree = n ∧ (M n).natDegree ≤ n) ∧
    Filter.limsup (fun n : ℕ ↦ ((M n).natDegree : ℝ) / (n : ℝ)) Filter.atTop < (1 / 2 : ℝ) ∧
    (∀ n, 2 ≤ n → 1 ≤ ‖meanValue (monicCoprimePolys (ZMod 3) n (M n)) polyHooleyDelta‖) ∧
    (∃ C > 0, ∀ n, 2 ≤ n →
      ‖meanValue (arithProg (f₀ n) (M n)) polyMoebius -
        meanValue (monicCoprimePolys (ZMod 3) n (M n)) polyMoebius‖ ≤
        maxNormOn (monicCoprimePolys (ZMod 3) n (M n)) polyMoebius *
          (Nat.card (ZMod 3) : ℝ) ^ (((M n).natDegree : ℝ) - (n : ℝ) / 2) *
          Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
            Real.log ((n : ℝ) + 2)))) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ meanValue (arithProg (f₀ n) (M n)) polyHooleyDelta)
      (fun n ↦ meanValue (monicCoprimePolys (ZMod 3) n (M n)) polyHooleyDelta) := by
  dsimp only
  obtain ⟨_, hdegM, hneM, hcop, hlimsup⟩ := X_sq_add_one_zmod_three_props
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_meanValue_arithProg_sub_le (ZMod 3)
  have hev : ∀ᶠ n in Filter.atTop, (X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 ∧
      IsCoprime ((X : (ZMod 3)[X]) ^ n) (X ^ 2 + 1) ∧
      (⟨X ^ n, Polynomial.monic_X_pow n⟩ : MonicPoly (ZMod 3)).1.natDegree = n ∧
      (X ^ 2 + 1 : (ZMod 3)[X]).natDegree ≤ n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      using ⟨hneM, hcop n, Polynomial.natDegree_X_pow n, by rw [hdegM]; exact hn⟩
  exact ⟨hev, hlimsup,
    fun n hn ↦ one_le_norm_meanValue_monicCoprimePolys_polyHooleyDelta (ZMod 3) hneM
      (by rw [hdegM]; exact hn),
    ⟨C, hC_pos, fun n hn ↦ hC polyMoebius isFactorizationFunction_polyMoebius n (X ^ 2 + 1) _
      hneM (hcop n) (Polynomial.natDegree_X_pow n) (by rw [hdegM]; exact hn)⟩,
    isEquivalent_meanValue_arithProg_polyHooleyDelta (ZMod 3) hev hlimsup⟩

/-- Concrete non-degenerate witness for the Hayes character exponential-sum bounds over `ZMod 3`
at `ℓ = 1` and `M = X ^ 2 + 1`, producing a nontrivial character `χ ≠ 1` in
`HayesCharacter (ZMod 3) ℂ 1 (X ^ 2 + 1)` and simultaneously instantiating both the explicit
binomial bound and the uniform subexponential bound for `polyMoebius` and `polyHooleyDelta`. -/
theorem witness_hayesExpSum_zmod_three :
    ∃ (χ : Polynomial.HayesCharacter (ZMod 3) ℂ 1 (X ^ 2 + 1)) (C : ℝ),
      χ ≠ 1 ∧ 0 < C ∧ (X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 ∧
      polyMoebius (1 : MonicPoly (ZMod 3)) = 1 ∧
      (∀ (α : MonicPoly (ZMod 3) → ℂ), (α = polyMoebius ∨ α = polyHooleyDelta) →
        (∀ n : ℕ, ‖degreeSum (ZMod 3) n (fun f ↦ α f * hayesEval χ f)‖ ≤
          7 * maxNormOn (monicCoprimePolys (ZMod 3) n (X ^ 2 + 1)) α *
            (Nat.card (ZMod 3) : ℝ) ^ ((n : ℝ) / 2) * (Nat.choose (40 + n - 1) n : ℝ)) ∧
        (∀ n : ℕ, 3 ≤ n → ‖degreeSum (ZMod 3) n (fun f ↦ α f * hayesEval χ f)‖ ≤
          maxNormOn (monicCoprimePolys (ZMod 3) n (X ^ 2 + 1)) α *
            (Nat.card (ZMod 3) : ℝ) ^ ((n : ℝ) / 2) *
            Real.exp (C * ((n : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) /
              Real.log ((n : ℝ) + 2))))) := by
  obtain ⟨_, hdegM, hneM, _, _⟩ := X_sq_add_one_zmod_three_props
  have _ : Finite (Polynomial.HayesCharacter (ZMod 3) ℂ 1 (X ^ 2 + 1)) :=
    Polynomial.finite_hayesCharacter 1 hneM
  have hcard : Nat.card (Polynomial.HayesCharacter (ZMod 3) ℂ 1 (X ^ 2 + 1)) = 24 := by
    rw [Polynomial.natCard_hayesCharacter 1 hneM, ← Polynomial.natCard_monicModHayes_units 1 hneM,
      Polynomial.natCard_monicModHayes_units_zmod_three_X_sq_add_one]
  have _ : Nontrivial (Polynomial.HayesCharacter (ZMod 3) ℂ 1 (X ^ 2 + 1)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : Polynomial.HayesCharacter (ZMod 3) ℂ 1 (X ^ 2 + 1))
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_degreeSum_mul_hayesEval_le_subexp (ZMod 3) (B := 1) zero_le_one
  refine ⟨χ, C, hχ, hC_pos, hneM, polyMoebius_one, fun α hα_or ↦ ?_⟩
  have hα : IsFactorizationFunction α := hα_or.elim
    (· ▸ isFactorizationFunction_polyMoebius) (· ▸ isFactorizationFunction_polyHooleyDelta)
  refine ⟨fun n ↦ ?_, fun n hn3 ↦ hC α hα 1 (X ^ 2 + 1) hneM χ hχ n
    (by rw [hdegM, one_mul]; exact_mod_cast hn3)⟩
  have hb := norm_degreeSum_mul_hayesEval_le_choose hα hneM hχ n
  rwa [hdegM] at hb

end NonVacuityWitnesses

end Papers.arxiv_1810_00483

end
