module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca Amato, Maximilian F. Hasler,
   Giuseppe Melfi, Maurizio Parton, "Primitive abundant and weird numbers with many prime
   factors", arXiv:1802.07178v2, https://arxiv.org/abs/1802.07178, DOI:
   https://doi.org/10.1016/j.jnt.2019.02.027. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1802_07178.Enumerate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Squarefree Obstructions and Stopping-Condition Completeness

This module formalizes the non-squarefree obstructions (Remark 3.4 and the discussion after
Corollary 3.5) and the completeness theorems for the squarefree and non-squarefree stopping
conditions (Theorem 3.6, Theorem 3.7, and the obstruction witness after Theorem 3.7) of Section 3
of Amato, Hasler, Melfi, and Parton, *Primitive abundant and weird numbers with many prime
factors*, `arXiv:1802.07178v2`. The computable enumeration algorithms (Algorithms 1–2), their
soundness/completeness theorems, and Table 1 / Table 2 verifications live in
`Papers.arxiv_1802_07178.EnumerateSfpan` and `Papers.arxiv_1802_07178.EnumerateAlgorithms`.

## Main declarations

- Non-squarefree obstructions: `center_3_pow_8_mul_5`,
  `not_primitiveAbundant_3_pow_8_mul_5_mul_11_mul_53`,
  `not_primitiveAbundant_3_pow_8_mul_5_mul_primes`, `erratum_center_3_pow_8_mul_5_mul_primes`,
  `abundant_3_pow_8_mul_5_mul_7`.
- Completeness of stopping conditions: `extend_of_center_ge_gpf`,
  `complete_nonSquarefree_extend_of_nonDeficient`, `complete_squarefree_extend`,
  `complete_nonSquarefree_extend`, `primitiveAbundant_3_pow_6_mul_5_mul_13_mul_31`,
  `not_primitiveAbundant_3_pow_6_mul_5_mul_11_mul`.

## Source correspondence (`arXiv:1802.07178v2`, Section 3)

- Remark 3.4 & discussion after Corollary 3.5: `center_3_pow_8_mul_5`,
  `not_primitiveAbundant_3_pow_8_mul_5_mul_11_mul_53`,
  `not_primitiveAbundant_3_pow_8_mul_5_mul_primes`, `erratum_center_3_pow_8_mul_5_mul_primes`,
  `abundant_3_pow_8_mul_5_mul_7`.
- Theorem 3.6: `complete_squarefree_extend`.
- Theorem 3.7 & following obstruction example: `complete_nonSquarefree_extend`,
  `primitiveAbundant_3_pow_6_mul_5_mul_13_mul_31`,
  `not_primitiveAbundant_3_pow_6_mul_5_mul_11_mul`.

## Formalization notes

In Remark 3.4, the text writes $c(m \cdot p) \ge c(m \cdot 19) > 17$ for primes
$p \ge 19$ ($m = 3^8 \cdot 5$). By Proposition 2.7(4) (`center_mul_lt_of_lt`),
$p \mapsto c(m \cdot p)$ is strictly decreasing above $c(m) < 9$, so
$c(m \cdot 23) < 17 < c(m \cdot 19) < 18$ (`erratum_center_3_pow_8_mul_5_mul_primes`).
-/

public section

namespace Papers.arxiv_1802_07178

open Finset Nat
open scoped ArithmeticFunction.sigma

section NonSquarefreeObstructions

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private theorem coprime_of_gpf_lt {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hlt : m.greatestPrimeFactor < p) : m.Coprime p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hdvd
  exact (Nat.le_greatestPrimeFactor_of_mem_primeFactors
    (mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)).not_gt hlt

private theorem not_pa_of_def {n : ℕ} (h : n.Deficient) : ¬ PrimitiveAbundant n := fun hpa ↦
  ((abundant_iff_not_perfect_and_not_deficient hpa.abundant.pos.ne).mp hpa.abundant).2 h

private theorem not_pa_of_ab_proper {a n : ℕ} (ha : a.Abundant) (hdvd : a ∣ n) (hlt : a < n) :
    ¬ PrimitiveAbundant n := fun hpa ↦
  (abundant_nonDeficient ha).not_deficient
    (hpa.deficient_of_mem_properDivisors (mem_properDivisors.mpr ⟨hdvd, hlt⟩))

private theorem center_gt_of_nat_mul_lt {n B : ℕ} (hn : n.Deficient)
    (h : B * (2 * n - σ 1 n) < σ 1 n) : (B : ℚ) < center n := by
  have hlt : σ 1 n < 2 * n := deficient_iff_sigma_one_lt_two_mul.mp hn
  have hltq : (σ 1 n : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hlt
  rw [center_def, lt_div_iff₀ (by linarith)]
  have hq : (B : ℚ) * ((2 * n - σ 1 n : ℕ) : ℚ) < (σ 1 n : ℚ) := by exact_mod_cast h
  rwa [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat] at hq

private theorem center_lt_of_nat_lt_mul {n B' : ℕ} (hn : n.Deficient)
    (h : σ 1 n < B' * (2 * n - σ 1 n)) : center n < (B' : ℚ) := by
  have hlt : σ 1 n < 2 * n := deficient_iff_sigma_one_lt_two_mul.mp hn
  have hltq : (σ 1 n : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hlt
  rw [center_def, div_lt_iff₀ (by linarith)]
  have hq : (σ 1 n : ℚ) < (B' : ℚ) * ((2 * n - σ 1 n : ℕ) : ℚ) := by exact_mod_cast h
  rwa [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat] at hq

private theorem sigma_one_three_pow_seven_mul_five : σ 1 (3 ^ 7 * 5) = 19680 := by
  rw [(by decide : Nat.Coprime (3 ^ 7) 5).sigma_one_mul,
    Nat.sigma_one_prime_pow_eq_div (by norm_num), sigma_one_prime (by norm_num)]; norm_num

private theorem sigma_one_three_pow_eight_mul_five : σ 1 (3 ^ 8 * 5) = 59046 := by
  rw [(by decide : Nat.Coprime (3 ^ 8) 5).sigma_one_mul,
    Nat.sigma_one_prime_pow_eq_div (by norm_num), sigma_one_prime (by norm_num)]; norm_num

/-- For $m = 3^8 \cdot 5$, its center satisfies $8 < c(m) < 9$. -/
theorem center_3_pow_8_mul_5 :
    (8 : ℚ) < center (3 ^ 8 * 5) ∧ center (3 ^ 8 * 5) < 9 := by
  rw [center_def, sigma_one_three_pow_eight_mul_five]; norm_num

/-- Concrete witness in Remark 3.4: $3^7 \cdot 5 \cdot 11 \cdot 53$ is
abundant, so $3^8 \cdot 5 \cdot 11 \cdot 53$ is not primitive abundant. -/
theorem not_primitiveAbundant_3_pow_8_mul_5_mul_11_mul_53 :
    (3 ^ 7 * 5 * 11 * 53).Abundant ∧ ¬ PrimitiveAbundant (3 ^ 8 * 5 * 11 * 53) := by
  have hab : (3 ^ 7 * 5 * 11 * 53).Abundant := by
    rw [abundant_iff_two_mul_lt_sigma_one,
      (by decide : Nat.Coprime (3 ^ 7 * 5 * 11) 53).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 7 * 5) 11).sigma_one_mul,
      sigma_one_three_pow_seven_mul_five, sigma_one_prime (by norm_num),
      sigma_one_prime (by norm_num)]
    norm_num
  exact ⟨hab, not_pa_of_ab_proper hab ⟨3, by ring⟩ (by norm_num)⟩

private theorem coprime_three_pow_mul_five_of_gt {e r : ℕ} (hr : r.Prime) (hgt : 5 < r) :
    (3 ^ e * 5).Coprime r := by
  rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]; intro hdvd
  rcases hr.dvd_mul.mp hdvd with h3 | h5
  · have := (prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h3); omega
  · have := (prime_dvd_prime_iff_eq hr (by norm_num)).mp h5; omega

private theorem coprime_three_pow_mul_five_mul_of_gt {e p r : ℕ} (hp5 : 5 ≤ p) (hr : r.Prime)
    (hgt : p < r) : (3 ^ e * 5 * p).Coprime r := by
  rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]; intro hdvd
  rcases hr.dvd_mul.mp hdvd with h35 | hp_dvd
  · exact (hr.coprime_iff_not_dvd.mp (coprime_three_pow_mul_five_of_gt hr (by omega)).symm) h35
  · have := Nat.le_of_dvd (by omega) hp_dvd; omega

private theorem not_pa_3_pow_8_mul_5_step (p q B B' : ℕ) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (ha_def : (3 ^ 7 * 5 * p).Deficient) (hm_def : (3 ^ 8 * 5 * p).Deficient)
    (hca : (B : ℚ) < center (3 ^ 7 * 5 * p)) (hcm : center (3 ^ 8 * 5 * p) < (B' : ℚ))
    (hgap : ∀ n : ℕ, n.Prime → B < n → n < B' → False) :
    ¬ PrimitiveAbundant (3 ^ 8 * 5 * p * q) := by
  by_cases hqB : q ≤ B
  · have hab : (3 ^ 7 * 5 * p * q).Abundant :=
      (abundant_mul_prime_iff ha_def hq (coprime_three_pow_mul_five_mul_of_gt hp5 hq hpq)).mpr
        ((Nat.cast_le.mpr hqB).trans_lt hca)
    exact not_pa_of_ab_proper hab ⟨3, by ring⟩ (by nlinarith [hq.pos])
  · have hqB' : B' ≤ q := by by_contra! hlt; exact hgap q hq (by omega) hlt
    exact not_pa_of_def ((deficient_mul_prime_iff hm_def hq
      (coprime_three_pow_mul_five_mul_of_gt hp5 hq hpq)).mpr
      (hcm.trans_le (Nat.cast_le.mpr hqB')))

private theorem not_pa_3_pow_8_mul_5_coprime_case (p q B B' : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hp5 : 5 < p) (hpq : p ≤ q) (hB' : B' < p * (p + 1))
    (h1 : 19680 * (p + 1) < 2 * (10935 * p)) (h2 : 59046 * (p + 1) < 2 * (32805 * p))
    (h3 : B * (2 * (10935 * p) - 19680 * (p + 1)) < 19680 * (p + 1))
    (h4 : 59046 * (p + 1) < B' * (2 * (32805 * p) - 59046 * (p + 1)))
    (hgap : ∀ n : ℕ, n.Prime → B < n → n < B' → False) :
    ¬ PrimitiveAbundant (3 ^ 8 * 5 * p * q) := by
  have hσa : σ 1 (3 ^ 7 * 5 * p) = 19680 * (p + 1) := by
    rw [(coprime_three_pow_mul_five_of_gt hp hp5).sigma_one_mul,
      sigma_one_three_pow_seven_mul_five, sigma_one_prime hp]
  have hσmp : σ 1 (3 ^ 8 * 5 * p) = 59046 * (p + 1) := by
    rw [(coprime_three_pow_mul_five_of_gt hp hp5).sigma_one_mul,
      sigma_one_three_pow_eight_mul_five, sigma_one_prime hp]
  have ha_def : (3 ^ 7 * 5 * p).Deficient := by
    rw [deficient_iff_sigma_one_lt_two_mul, hσa]; exact h1
  have hm_def : (3 ^ 8 * 5 * p).Deficient := by
    rw [deficient_iff_sigma_one_lt_two_mul, hσmp]; exact h2
  have hca' : (B : ℚ) < center (3 ^ 7 * 5 * p) :=
    center_gt_of_nat_mul_lt ha_def (by rw [hσa]; exact h3)
  have hcm' : center (3 ^ 8 * 5 * p) < (B' : ℚ) :=
    center_lt_of_nat_lt_mul hm_def (by rw [hσmp]; exact h4)
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · have hcop : (3 ^ 8 * 5).Coprime p := coprime_three_pow_mul_five_of_gt hp hp5
    have hfac : (3 ^ 8 * 5 * p).factorization p = 1 := by
      rw [Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
        hp.factorization_self, Finsupp.notMem_support_iff.mp
          (Nat.support_factorization _ ▸ hp.notMem_primeFactors_of_coprime hcop.symm), zero_add]
    have hlt_pp : center (3 ^ 8 * 5 * p) < (p : ℚ) * ((σ 1 p : ℕ) : ℚ) := by
      rw [sigma_one_prime hp]
      have hB'_q : (B' : ℚ) < (p : ℚ) * ((p : ℚ) + 1) := by exact_mod_cast hB'
      have hcast : ((p + 1 : ℕ) : ℚ) = (p : ℚ) + 1 := by push_cast; rfl
      rw [hcast]; exact hcm'.trans hB'_q
    exact not_pa_of_def ((deficient_mul_prime_of_dvd_iff hm_def hp (dvd_mul_left p _)).mpr
      (by rwa [hfac, pow_one]))
  · exact not_pa_3_pow_8_mul_5_step p q B B' hq (by omega) hpq_lt ha_def hm_def hca' hcm' hgap

/-- Non-squarefree obstruction (Remark 3.4): for $m = 3^8 \cdot 5$ and any
primes $p, q$ with $5 \le p \le q$, $m p q$ is never primitive abundant. -/
theorem not_primitiveAbundant_3_pow_8_mul_5_mul_primes :
    ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → p ≤ q →
      ¬ PrimitiveAbundant (3 ^ 8 * 5 * p * q) := by
  have hm_def : (3 ^ 8 * 5).Deficient := by
    rw [deficient_iff_sigma_one_lt_two_mul, sigma_one_three_pow_eight_mul_five]; norm_num
  have hcm_bnd := center_3_pow_8_mul_5
  intro p q hp hq hp5 hpq
  by_cases hp19 : 19 ≤ p
  · have hm_cop_19 := coprime_three_pow_mul_five_of_gt (e := 8) (by norm_num) (by omega : 5 < 19)
    have hm_cop_p := coprime_three_pow_mul_five_of_gt (e := 8) hp (by omega)
    have hc19_lt : center (3 ^ 8 * 5 * 19) < 18 := by
      rw [center_def, hm_cop_19.sigma_one_mul, sigma_one_three_pow_eight_mul_five,
        sigma_one_prime (by norm_num)]; norm_num
    have h9p : (9 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 9 < p)
    have hmp_def : (3 ^ 8 * 5 * p).Deficient :=
      (deficient_mul_prime_iff hm_def hp hm_cop_p).mpr (hcm_bnd.2.trans h9p)
    have hcmp_lt : center (3 ^ 8 * 5 * p) < 18 := by
      rcases eq_or_lt_of_le hp19 with rfl | hlt19
      · exact hc19_lt
      · exact (center_mul_lt_of_lt hm_def (by norm_num) hp hm_cop_19 hm_cop_p
          (hcm_bnd.2.trans (by norm_num)) hlt19).trans hc19_lt
    rcases eq_or_lt_of_le hpq with rfl | hpq_lt
    · have hfac : (3 ^ 8 * 5 * p).factorization p = 1 := by
        rw [Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
          hp.factorization_self, Finsupp.notMem_support_iff.mp
            (Nat.support_factorization _ ▸ hp.notMem_primeFactors_of_coprime hm_cop_p.symm),
          zero_add]
      have h18_lt : (18 : ℚ) < (p : ℚ) * ((σ 1 p : ℕ) : ℚ) := by
        rw [sigma_one_prime hp]
        have hp19q : (19 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp19
        have hcast : ((p + 1 : ℕ) : ℚ) = (p : ℚ) + 1 := by push_cast; rfl
        rw [hcast]; nlinarith only [hp19q]
      exact not_pa_of_def ((deficient_mul_prime_of_dvd_iff hmp_def hp (dvd_mul_left p _)).mpr
        (by rw [hfac, pow_one]; exact hcmp_lt.trans h18_lt))
    · exact not_pa_of_def ((deficient_mul_prime_iff hmp_def hq
        (coprime_three_pow_mul_five_mul_of_gt hp5 hq hpq_lt)).mpr
        (hcmp_lt.trans_le (Nat.cast_le.mpr (by omega : 18 ≤ q))))
  · have hp_cases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
      have hlt : p < 19 := by omega
      revert hp; interval_cases p <;> decide
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl
    · have hσ3_8 : σ 1 (3 ^ 8) = 9841 := by
        rw [Nat.sigma_one_prime_pow_eq_div (by norm_num)]; norm_num
      have hσ3_7 : σ 1 (3 ^ 7) = 3280 := by
        rw [Nat.sigma_one_prime_pow_eq_div (by norm_num)]; norm_num
      rcases eq_or_lt_of_le hpq with rfl | hpq_lt
      · refine not_pa_of_def ?_
        rw [deficient_iff_sigma_one_lt_two_mul, show 3 ^ 8 * 5 * 5 * 5 = 3 ^ 8 * 5 ^ 3 by ring,
          (by decide : Nat.Coprime (3 ^ 8) (5 ^ 3)).sigma_one_mul, hσ3_8,
          show σ 1 (5 ^ 3) = 156 by decide]; norm_num
      · have hσa : σ 1 (3 ^ 7 * 5 * 5) = 101680 := by
          rw [show 3 ^ 7 * 5 * 5 = 3 ^ 7 * 25 by ring,
            (by decide : Nat.Coprime (3 ^ 7) 25).sigma_one_mul, hσ3_7,
            show σ 1 25 = 31 by decide]
        have hσmp : σ 1 (3 ^ 8 * 5 * 5) = 305071 := by
          rw [show 3 ^ 8 * 5 * 5 = 3 ^ 8 * 25 by ring,
            (by decide : Nat.Coprime (3 ^ 8) 25).sigma_one_mul, hσ3_8,
            show σ 1 25 = 31 by decide]
        exact not_pa_3_pow_8_mul_5_step 5 q 13 17 hq (by omega) hpq_lt
          (by rw [deficient_iff_sigma_one_lt_two_mul, hσa]; norm_num)
          (by rw [deficient_iff_sigma_one_lt_two_mul, hσmp]; norm_num)
          (by rw [center_def, hσa]; norm_num) (by rw [center_def, hσmp]; norm_num)
          (fun n hn _ _ ↦ by interval_cases n <;> norm_num at hn)
    · have h7c : ((7 : ℕ) : ℚ) < center (3 ^ 8 * 5) :=
        (by norm_num : ((7 : ℕ) : ℚ) < 8).trans hcm_bnd.1
      exact not_pa_of_ab_proper
        ((abundant_mul_prime_iff hm_def (by norm_num)
          (by decide : (3 ^ 8 * 5).Coprime 7)).mpr h7c)
        (dvd_mul_right _ _) (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
    · exact not_pa_3_pow_8_mul_5_coprime_case 11 q 53 59 hp hq (by omega) hpq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun n hn _ _ ↦ by interval_cases n <;> norm_num at hn)
    · exact not_pa_3_pow_8_mul_5_coprime_case 13 q 31 37 hp hq (by omega) hpq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun n hn _ _ ↦ by interval_cases n <;> norm_num at hn)
    · exact not_pa_3_pow_8_mul_5_coprime_case 17 q 19 23 hp hq (by omega) hpq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun n hn _ _ ↦ by interval_cases n <;> norm_num at hn)

/-- Witness clarifying the reversed inequality $c(m \cdot p) \ge c(m \cdot 19) > 17$ in Remark 3.4:
$c(3^8 \cdot 5 \cdot 23) < 17 < c(3^8 \cdot 5 \cdot 19) < 18$. -/
theorem erratum_center_3_pow_8_mul_5_mul_primes :
    center (3 ^ 8 * 5 * 23) < 17 ∧ (17 : ℚ) < center (3 ^ 8 * 5 * 19) ∧
      center (3 ^ 8 * 5 * 19) < 18 := by
  have hσ19 : σ 1 (3 ^ 8 * 5 * 19) = 59046 * 20 := by
    rw [(by decide : Nat.Coprime (3 ^ 8 * 5) 19).sigma_one_mul,
      sigma_one_three_pow_eight_mul_five, sigma_one_prime (by norm_num)]
  have hσ23 : σ 1 (3 ^ 8 * 5 * 23) = 59046 * 24 := by
    rw [(by decide : Nat.Coprime (3 ^ 8 * 5) 23).sigma_one_mul,
      sigma_one_three_pow_eight_mul_five, sigma_one_prime (by norm_num)]
  rw [center_def, center_def, hσ19, hσ23]; norm_num

/-- Non-squarefree witness (L573): $3^8 \cdot 5 \cdot 7$ is abundant (whereas no
$3^8 \cdot 5 \cdot p \cdot q$ with $5 \le p \le q$ is primitive abundant). -/
theorem abundant_3_pow_8_mul_5_mul_7 : (3 ^ 8 * 5 * 7).Abundant := by
  rw [abundant_iff_two_mul_lt_sigma_one,
    (by decide : Nat.Coprime (3 ^ 8 * 5) 7).sigma_one_mul,
    sigma_one_three_pow_eight_mul_five, sigma_one_prime (by norm_num)]
  norm_num

end NonSquarefreeObstructions

section CompletenessTheorems

private theorem coprime_finset_prod_primes_of_ne {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).Prime) {q : ℕ} (hq : q.Prime) (hne : ∀ i ∈ s, f i ≠ q) :
    (∏ i ∈ s, f i).Coprime q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (((Nat.coprime_primes (hf a (mem_insert_self a s)) hq).mpr
      (hne a (mem_insert_self a s))).mul_left
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hne i (mem_insert_of_mem hi))))

private theorem squarefree_finset_prod_strictMono {n : ℕ} {s : Finset (Fin n)} {f : Fin n → ℕ}
    (hf : ∀ i ∈ s, (f i).Prime) (hmono : StrictMono f) : Squarefree (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact squarefree_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : (f a).Coprime (∏ i ∈ s, f i) := (coprime_finset_prod_primes_of_ne s f
      (fun i hi ↦ hf i (mem_insert_of_mem hi)) (hf a (mem_insert_self a s))
      (fun i hi heq ↦ ha (hmono.injective heq ▸ hi))).symm
    exact (squarefree_mul hcop).mpr ⟨(hf a (mem_insert_self a s)).prime.squarefree,
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)⟩

/-- Multi-step prime extension when $m > 1$ is deficient with $m.\mathrm{greatestPrimeFactor} \le
c(m)$ and $s \ge 2$: produces strictly increasing primes above `m.greatestPrimeFactor` whose
strict prefixes are deficient and whose full product with $m$ is abundant (and primitive abundant
when $m$ is squarefree). -/
theorem extend_of_center_ge_gpf {m s : ℕ} (hm1 : 1 < m) (hm : m.Deficient)
    (hc : (m.greatestPrimeFactor : ℚ) ≤ center m) (hs2 : 2 ≤ s) :
    ∃ u : Fin s → ℕ, (∀ t, (u t).Prime) ∧ StrictMono u ∧
      m.greatestPrimeFactor < u ⟨0, by omega⟩ ∧
      (∀ t : Fin s, t.1 + 1 < s → (m * ∏ a ∈ Finset.univ.filter (· ≤ t), u a).Deficient) ∧
      (m * ∏ a, u a).Abundant ∧ (Squarefree m → PrimitiveAbundant (m * ∏ a, u a)) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hgt₁, hpq₁, hmp₁_def, hab₁, _⟩ :=
    exists_primes_deficient_mul_abundant hm1 hm hc
  have hgpf₁ : (m * p₁).greatestPrimeFactor = p₁ :=
    greatestPrimeFactor_mul_prime_of_lt hm.pos hp₁ hgt₁
  have hs' : 0 < s - 1 := by omega
  have hgt_q₁ : (m * p₁).greatestPrimeFactor < q₁ := by rw [hgpf₁]; exact hpq₁
  obtain ⟨v, hv_pr, hv_strict, hv_gt, hv_def, hv_ab, hv_pa⟩ :=
    exists_strictMono_primes_extend_abundant (by nlinarith [hp₁.two_le]) hmp₁_def hq₁
      hgt_q₁ hab₁ hs'
  have hv_gt' : p₁ < v ⟨0, hs'⟩ := hgpf₁ ▸ hv_gt
  have hs_eq : (s - 1) + 1 = s := by omega
  let w : Fin ((s - 1) + 1) → ℕ := Fin.cons p₁ v
  have hw_pr : ∀ t, (w t).Prime := Fin.cases hp₁ hv_pr
  have hw_strict : StrictMono w := by
    intro a b hab_lt
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab_lt (lt_irrefl _)
      · simp only [w, Fin.cons_zero, Fin.cons_succ]
        exact hv_gt'.trans_le (hv_strict.monotone (Fin.le_def.mpr (Nat.zero_le _)))
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab_lt (Fin.not_lt_zero _)
      · simp only [w, Fin.cons_succ]; exact hv_strict (Fin.succ_lt_succ_iff.mp hab_lt)
  have hw_prod : ∏ a, w a = p₁ * ∏ a, v a := by rw [Fin.prod_univ_succ]; rfl
  have hw_def : ∀ t : Fin ((s - 1) + 1), t.1 + 1 < (s - 1) + 1 →
      (m * ∏ a ∈ Finset.univ.filter (· ≤ t), w a).Deficient := by
    intro t ht
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
    · have heq : Finset.univ.filter (· ≤ (0 : Fin ((s - 1) + 1))) = {0} := by ext x; simp
      rw [heq, Finset.prod_singleton]; exact hmp₁_def
    · have hsplit : Finset.univ.filter (· ≤ t'.succ) =
          insert 0 ((Finset.univ.filter (· ≤ t')).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩ <;> simp [Fin.succ_le_succ_iff]
      rw [hsplit, Finset.prod_insert (by simp), Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk, w, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
      exact hv_def t' (by simpa using ht)
  let u : Fin s → ℕ := fun t ↦ w (Fin.cast hs_eq.symm t)
  have hu_strict : StrictMono u := fun a b hab ↦
    hw_strict (Fin.lt_def.mpr (by simpa [Fin.val_cast] using Fin.lt_def.mp hab))
  have hu_prod : ∏ a, u a = ∏ a, w a :=
    Fintype.prod_equiv (Fin.castOrderIso hs_eq.symm).toEquiv u w fun _ ↦ rfl
  refine ⟨u, fun t ↦ hw_pr _, hu_strict, by change m.greatestPrimeFactor < p₁; exact hgt₁,
    fun t ht ↦ ?_, by rw [hu_prod, hw_prod, ← mul_assoc]; exact hv_ab, fun hsf ↦ ?_⟩
  · have hmap : ∏ a ∈ Finset.univ.filter (· ≤ t), u a =
        ∏ a ∈ Finset.univ.filter (· ≤ Fin.cast hs_eq.symm t), w a :=
      Finset.prod_bij (fun a _ ↦ Fin.cast hs_eq.symm a)
        (fun a ha ↦ by simp only [mem_filter, mem_univ, true_and, Fin.le_def] at ha ⊢; exact ha)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b hb ↦ ⟨Fin.cast hs_eq b, by
          simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hb ⊢; exact hb, by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hmap]; exact hw_def _ (by simp; omega)
  · have hsf_mp₁ : Squarefree (m * p₁) :=
      (squarefree_mul (coprime_of_gpf_lt hm.pos.ne' hp₁ hgt₁)).mpr ⟨hsf, hp₁.prime.squarefree⟩
    rw [hu_prod, hw_prod, ← mul_assoc]; exact hv_pa hsf_mp₁

/-- Unified completeness core (generalizing Theorems 3.6 and 3.7): if $p_0 \le \dots \le p_{k-1}$
are primes with $\prod_i p_i$ non-deficient, $j + 1 < k$, and $\tilde p_j$ is a prime strictly
between $p_{j-1}$ (when $j > 0$) and $p_j$ such that $(\prod_{i < j} p_i) \tilde p_j$ is deficient,
then replacing $p_j$ by $\tilde p_j$ can be extended by primes
$\tilde p_{j+1} \le \dots \le \tilde p_{k-1}$ above $\tilde p_j$ (strictly increasing when
`StrictMono p`) so that all strict prefixes are deficient and the full product is abundant (and
primitive abundant when `StrictMono p`). -/
theorem complete_nonSquarefree_extend_of_nonDeficient {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : Monotone p) (hm : NonDeficient (∏ i, p i))
    (j : Fin k) (hj : j.1 + 1 < k) {pt : ℕ} (hpt : pt.Prime)
    (hgt_prev : ∀ h : 0 < j.1, p ⟨j.1 - 1, by omega⟩ < pt) (hlt_pj : pt < p j)
    (hdef_j : ((∏ i ∈ Finset.univ.filter (· < j), p i) * pt).Deficient) :
    ∃ p' : Fin k → ℕ, (∀ i, (p' i).Prime) ∧ Monotone p' ∧
      (∀ i : Fin k, i < j → p' i = p i) ∧ p' j = pt ∧
      (∀ r : Fin k, r.1 + 1 < k → (∏ i ∈ Finset.univ.filter (· ≤ r), p' i).Deficient) ∧
      (∏ i, p' i).Abundant ∧
      (StrictMono p → StrictMono p' ∧ PrimitiveAbundant (∏ i, p' i)) := by
  classical
  let q : Fin k → ℕ := fun i ↦ if i = j then pt else p i
  have hq_pr : ∀ i, (q i).Prime := fun i ↦ by dsimp [q]; split_ifs; exacts [hpt, hp i]
  have hq_mono : Monotone q := fun a b hab ↦ by
    dsimp [q]; split_ifs with ha hb hb
    · exact le_rfl
    · subst ha; exact hlt_pj.le.trans (hmono hab)
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact absurd hb ha
      · have hjpos : 0 < j.1 := by have : a.1 < b.1 := hlt; rw [hb] at this; omega
        exact (hmono (Fin.le_def.mpr (by have : a.1 < b.1 := hlt; rw [hb] at this; omega :
          a.1 ≤ j.1 - 1))).trans (hgt_prev hjpos).le
    · exact hmono hab
  have hq_strict : StrictMono p → StrictMono q := fun hsp a b hab ↦ by
    dsimp [q]; split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) hab.ne
    · subst ha; exact hlt_pj.trans (hsp hab)
    · have hjpos : 0 < j.1 := by have : a.1 < b.1 := hab; rw [hb] at this; omega
      exact (hsp.monotone (Fin.le_def.mpr (by have : a.1 < b.1 := hab; rw [hb] at this; omega :
        a.1 ≤ j.1 - 1))).trans_lt (hgt_prev hjpos)
    · exact hsp hab
  have hq_ab : (∏ i, q i).Abundant := by
    let rest := Finset.univ.erase j
    have hprod_p : ∏ i, p i = (∏ i ∈ rest, p i) * p j := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ p (Finset.mem_univ j)]
    have hprod_q : ∏ i, q i = (∏ i ∈ rest, p i) * pt := by
      rw [mul_comm, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ j)]
      simp only [q, ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.ne_of_mem_erase hi)
    have hcop_pt : (∏ i ∈ rest, p i).Coprime pt := by
      refine coprime_finset_prod_primes_of_ne rest p (fun i _ ↦ hp i) hpt fun i hi heq ↦ ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hgt
      · exact ((hmono (Fin.le_def.mpr (by omega : i.1 ≤ j.1 - 1))).trans_lt
          (hgt_prev (by omega))).ne heq
      · exact (hlt_pj.trans_le (hmono hgt.le)).ne' heq
    have hR_pos : 0 < ∏ i ∈ rest, p i := Finset.prod_pos fun i _ ↦ (hp i).pos
    have hle_mul : (∏ i, p i).abundancyIndex ≤
        (∏ i ∈ rest, p i).abundancyIndex * (p j).abundancyIndex := by
      rw [hprod_p]; exact abundancyIndex_mul_le hR_pos.ne' (hp j).ne_zero
    have hlt_pt : (p j).abundancyIndex < pt.abundancyIndex := by
      rw [Nat.abundancyIndex_eq_sigma_one_div, Nat.abundancyIndex_eq_sigma_one_div,
        sigma_one_prime (hp j), sigma_one_prime hpt]
      have hpj_pos : (0 : ℚ) < (p j : ℚ) := Nat.cast_pos.mpr (hp j).pos
      have hpt_pos : (0 : ℚ) < (pt : ℚ) := Nat.cast_pos.mpr hpt.pos
      have hlt_q : (pt : ℚ) < (p j : ℚ) := Nat.cast_lt.mpr hlt_pj
      rw [div_lt_div_iff₀ hpj_pos hpt_pos]; push_cast; linarith
    rw [abundant_iff_two_lt_abundancyIndex, hprod_q, hcop_pt.abundancyIndex_mul]
    exact ((nonDeficient_iff_two_le_abundancyIndex.mp hm).trans hle_mul).trans_lt
      (mul_lt_mul_of_pos_left hlt_pt (Nat.abundancyIndex_pos hR_pos))
  let pref (r : ℕ) : ℕ := ∏ i ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r), q i
  have hpref_pos : ∀ r, 0 < pref r := fun r ↦ Finset.prod_pos fun i _ ↦ (hq_pr i).pos
  have hpref_j : pref j.1 = (∏ i ∈ Finset.univ.filter (· < j), p i) * pt := by
    have hsplit : Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ j.1) =
        insert j (Finset.univ.filter (· < j)) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def]; omega
    rw [show pref j.1 = ∏ i ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ j.1), q i from rfl,
      hsplit, Finset.prod_insert (by simp), mul_comm]
    simp only [q, ↓reduceIte]; congr 1
    exact Finset.prod_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by
      simp only [mem_filter] at hi; exact absurd h hi.2.ne
  have hpref_last : pref (k - 1) = ∏ i, q i := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
    exfalso; simp only [mem_filter, mem_univ, true_and] at hx; omega
  have hex_nd : ∃ r : ℕ, r < k ∧ NonDeficient (pref r) :=
    ⟨k - 1, by omega, hpref_last.symm ▸ abundant_nonDeficient hq_ab⟩
  let r := Nat.find hex_nd
  have hr_spec : r < k ∧ NonDeficient (pref r) := Nat.find_spec hex_nd
  have hr_min : ∀ t < r, (pref t).Deficient := fun t ht ↦ by
    by_contra hnot
    exact Nat.find_min hex_nd ht ⟨ht.trans hr_spec.1, nonDeficient_iff.mpr ⟨hpref_pos t, hnot⟩⟩
  have hr_gt_j : j.1 < r := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hr_spec.2.not_deficient (by rw [heq, hpref_j]; exact hdef_j)
    · have hdvd : pref r ∣ pref j.1 := Finset.prod_dvd_prod_of_subset _ _ _ fun x hx ↦ by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega
      obtain ⟨c, hc⟩ := hdvd
      have hc_pos : 0 < c := by
        have := hpref_pos j.1; rw [hc] at this; exact Nat.pos_of_mul_pos_left this
      have hdef_r : (pref r).Deficient := by
        have := deficient_div_of_dvd (hpref_j ▸ hdef_j) ⟨pref r, by rw [hc, mul_comm]⟩ hc_pos
        rwa [hc, Nat.mul_div_cancel _ hc_pos] at this
      exact hr_spec.2.not_deficient hdef_r
  let r0 : Fin k := ⟨r - 1, by omega⟩
  let r1 : Fin k := ⟨r, hr_spec.1⟩
  have hm_pre_def : (pref (r - 1)).Deficient := hr_min (r - 1) (by omega)
  have hm_pre_gt1 : 1 < pref (r - 1) := by
    have hj_mem : j ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r - 1) := by
      simp only [mem_filter, mem_univ, true_and]; omega
    exact lt_of_lt_of_le (hq_pr j).one_lt
      (Nat.le_of_dvd (hpref_pos _) (Finset.dvd_prod_of_mem _ hj_mem))
  have hpref_succ : pref r = pref (r - 1) * q r1 := by
    have hsplit : Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r) =
        insert r1 (Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r - 1)) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, r1]; omega
    rw [show pref r = ∏ i ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r), q i from rfl,
      hsplit, Finset.prod_insert (by simp [r1]; omega), mul_comm]
  have hgpf_pre : (pref (r - 1)).greatestPrimeFactor = q r0 := by
    have hr0_mem : r0 ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r - 1) := by simp [r0]
    rw [Nat.greatestPrimeFactor_eq_iff (by omega)]
    refine ⟨mem_primeFactors.mpr ⟨hq_pr r0, Finset.dvd_prod_of_mem _ hr0_mem, by omega⟩,
      fun s hs ↦ ?_⟩
    have hs_pr := prime_of_mem_primeFactors hs
    have hex : ∀ A : Finset (Fin k), s ∣ ∏ x ∈ A, q x → ∃ x ∈ A, q x = s := by
      intro A hA; induction A using Finset.induction_on with
      | empty => simp at hA; have := hs_pr.two_le; omega
      | insert a A ha ih =>
        rw [Finset.prod_insert ha] at hA
        rcases hs_pr.dvd_mul.mp hA with h | h
        · exact ⟨a, mem_insert_self a A, ((prime_dvd_prime_iff_eq hs_pr (hq_pr a)).mp h).symm⟩
        · obtain ⟨x, hx, heq⟩ := ih h; exact ⟨x, mem_insert_of_mem hx, heq⟩
    obtain ⟨x, hx, rfl⟩ := hex _ (dvd_of_mem_primeFactors hs)
    exact hq_mono (Fin.le_def.mpr (by simp only [mem_filter, mem_univ, true_and] at hx; exact hx))
  let s := k - r
  have hs_pos : 0 < s := by omega
  have hs1_ab : s = 1 → (pref r).Abundant := fun hs1 ↦ by
    have hrk : r = k - 1 := by omega
    rw [hrk, hpref_last]; exact hq_ab
  have h_ext : ∃ u : Fin s → ℕ, (∀ t, (u t).Prime) ∧ Monotone u ∧ q r0 ≤ u ⟨0, hs_pos⟩ ∧
      (q r0 < q r1 → StrictMono u ∧ q r0 < u ⟨0, hs_pos⟩) ∧
      (∀ t : Fin s, t.1 + 1 < s →
        (pref (r - 1) * ∏ a ∈ Finset.univ.filter (· ≤ t), u a).Deficient) ∧
      (pref (r - 1) * ∏ a, u a).Abundant ∧
      (Squarefree (pref (r - 1)) → q r0 < q r1 →
        PrimitiveAbundant (pref (r - 1) * ∏ a, u a)) := by
    have hr01 : r0 ≤ r1 := Fin.le_def.mpr (by change r - 1 ≤ r; omega)
    rcases lt_or_eq_of_le (hq_mono hr01) with hlt_step | heq_step
    · rcases nonDeficient_iff_perfect_or_abundant.mp hr_spec.2 with hperf | hab_r
      · have hs_ge2 : 2 ≤ s := by
          by_contra! hs1
          exact ((abundant_iff_not_perfect_and_not_deficient (hpref_pos r).ne).mp
            (hs1_ab (by omega))).1 hperf
        have hcop_r1 : (pref (r - 1)).Coprime (q r1) :=
          coprime_of_gpf_lt (hpref_pos _).ne' (hq_pr r1) (hgpf_pre ▸ hlt_step)
        have hcm_eq : (q r1 : ℚ) = center (pref (r - 1)) :=
          (perfect_mul_prime_iff hm_pre_def (hq_pr r1) hcop_r1).mp (hpref_succ ▸ hperf)
        have hc_ge : ((pref (r - 1)).greatestPrimeFactor : ℚ) ≤ center (pref (r - 1)) := by
          rw [← hcm_eq, hgpf_pre]; exact_mod_cast hlt_step.le
        obtain ⟨u, hu_pr, hu_strict, hu_gt, hu_def, hu_ab, hu_pa⟩ :=
          extend_of_center_ge_gpf hm_pre_gt1 hm_pre_def hc_ge hs_ge2
        exact ⟨u, hu_pr, hu_strict.monotone, (hgpf_pre ▸ hu_gt).le,
          fun _ ↦ ⟨hu_strict, hgpf_pre ▸ hu_gt⟩, hu_def, hu_ab, fun hsf _ ↦ hu_pa hsf⟩
      · obtain ⟨u, hu_pr, hu_strict, hu_gt, hu_def, hu_ab, hu_pa⟩ :=
          exists_strictMono_primes_extend_abundant hm_pre_gt1 hm_pre_def (hq_pr r1)
            (hgpf_pre ▸ hlt_step) (hpref_succ ▸ hab_r) hs_pos
        exact ⟨u, hu_pr, hu_strict.monotone, (hgpf_pre ▸ hu_gt).le,
          fun _ ↦ ⟨hu_strict, hgpf_pre ▸ hu_gt⟩, hu_def, hu_ab, fun hsf _ ↦ hu_pa hsf⟩
    · rcases eq_or_lt_of_le (show 1 ≤ s by omega) with hs1 | hs_gt1
      · refine ⟨fun _ ↦ q r1, fun _ ↦ hq_pr r1, fun _ _ _ ↦ le_rfl, heq_step.le,
          fun hlt ↦ absurd heq_step hlt.ne, fun t ht ↦ absurd ht (by omega), ?_,
          fun _ hlt ↦ absurd heq_step hlt.ne⟩
        have h1 : ∏ _ : Fin s, q r1 = q r1 := by simp [← hs1]
        rw [h1, ← hpref_succ]; exact hs1_ab hs1.symm
      · have hr0_dvd : q r0 ∣ pref (r - 1) := Finset.dvd_prod_of_mem _
          (by simp [r0] : r0 ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r - 1))
        have hle_cm : (q r0 : ℚ) * (σ 1 (q r0 ^ (pref (r - 1)).factorization (q r0)) : ℚ) ≤
            center (pref (r - 1)) := by
          rcases nonDeficient_iff_perfect_or_abundant.mp hr_spec.2 with hperf | hab_r
          · exact ((perfect_mul_prime_of_dvd_iff hm_pre_def (hq_pr r0) hr0_dvd).mp
              (by rwa [heq_step, ← hpref_succ])).le
          · exact ((abundant_mul_prime_of_dvd_iff hm_pre_def (hq_pr r0) hr0_dvd).mp
              (by rwa [heq_step, ← hpref_succ])).le
        have hσ_ge1 : (1 : ℚ) ≤ (σ 1 (q r0 ^ (pref (r - 1)).factorization (q r0)) : ℚ) := by
          exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ (hq_pr r0).ne_zero)
        have hc_ge : ((pref (r - 1)).greatestPrimeFactor : ℚ) ≤ center (pref (r - 1)) := by
          rw [hgpf_pre]
          exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hσ_ge1).trans hle_cm
        obtain ⟨u, hu_pr, hu_strict, hu_gt, hu_def, hu_ab, _⟩ :=
          extend_of_center_ge_gpf hm_pre_gt1 hm_pre_def hc_ge (by omega : 2 ≤ s)
        exact ⟨u, hu_pr, hu_strict.monotone, (hgpf_pre ▸ hu_gt).le,
          fun hlt ↦ absurd heq_step hlt.ne, hu_def, hu_ab, fun _ hlt ↦ absurd heq_step hlt.ne⟩
  obtain ⟨u, hu_pr, hu_mono, hu_ge, hu_strict_of, hu_def, hu_ab, hu_pa⟩ := h_ext
  let p' : Fin k → ℕ := fun i ↦ if hi : i.1 < r then q i else u ⟨i.1 - r, by omega⟩
  have hp'_pr : ∀ i, (p' i).Prime := fun i ↦ by
    dsimp [p']; split_ifs; exacts [hq_pr i, hu_pr _]
  have hp'_mono : Monotone p' := fun a b hab ↦ by
    dsimp [p']; split_ifs with ha hb hb
    · exact hq_mono hab
    · exact (hq_mono (Fin.le_def.mpr (by simp [r0]; omega))).trans
        (hu_ge.trans (hu_mono (Fin.le_def.mpr (Nat.zero_le _))))
    · exfalso; have : a.1 ≤ b.1 := hab; omega
    · exact hu_mono (Fin.le_def.mpr (show a.1 - r ≤ b.1 - r by have : a.1 ≤ b.1 := hab; omega))
  have hpre_eq : ∀ t : Fin k, t.1 < r →
      ∏ i ∈ Finset.univ.filter (· ≤ t), p' i = pref t.1 := fun t ht ↦ by
    refine Finset.prod_congr (by ext x; simp only [mem_filter, mem_univ, true_and, Fin.le_def])
      fun x hx ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hx
    exact dite_eq_left_iff.mpr fun hnot ↦ absurd (by have : x.1 ≤ t.1 := hx; omega) hnot
  have hpost_eq : ∀ t : Fin k, r ≤ t.1 →
      ∏ i ∈ Finset.univ.filter (· ≤ t), p' i =
        pref (r - 1) * ∏ a ∈ Finset.univ.filter (· ≤ (⟨t.1 - r, by omega⟩ : Fin s)), u a := by
    intro t ht
    have hsplit : Finset.univ.filter (· ≤ t) =
        Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r - 1) ∪
          Finset.univ.filter (fun x : Fin k ↦ r ≤ x.1 ∧ x.1 ≤ t.1) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_union, Fin.le_def]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun x : Fin k ↦ x.1 ≤ r - 1))
        (Finset.univ.filter (fun x : Fin k ↦ r ≤ x.1 ∧ x.1 ≤ t.1)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun x hx ↦ dite_eq_left_iff.mpr fun hnot ↦ by
        simp only [mem_filter, mem_univ, true_and] at hx; omega
    · refine Finset.prod_bij (fun x hx ↦ ⟨x.1 - r, by
        simp only [mem_filter, mem_univ, true_and] at hx; omega⟩)
        (fun x hx ↦ by simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hx ⊢; omega)
        (fun x1 hx1 x2 hx2 h ↦ Fin.ext (by
          simp only [mem_filter, mem_univ, true_and] at hx1 hx2
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun a ha ↦ ⟨⟨a.1 + r, by omega⟩, by
          simp only [mem_filter, mem_univ, true_and, Fin.le_def] at ha ⊢; omega, by
          ext; simp⟩)
        (fun x hx ↦ by
          dsimp [p']; split_ifs with hlt
          · exfalso; simp only [mem_filter, mem_univ, true_and] at hx; omega
          · rfl)
  have hfull_eq : ∏ i, p' i = pref (r - 1) * ∏ a, u a := by
    let last : Fin k := ⟨k - 1, by omega⟩
    have h1 : Finset.univ = Finset.univ.filter (· ≤ last) := by
      ext x; simp only [mem_univ, mem_filter, true_and, true_iff, Fin.le_def, last]
      have := x.2; omega
    have h2 : Finset.univ = Finset.univ.filter (· ≤ (⟨last.1 - r, by omega⟩ : Fin s)) := by
      ext a; simp only [mem_univ, mem_filter, true_and, true_iff, Fin.le_def, last]
      have := a.2; omega
    rw [h1, hpost_eq last (by change r ≤ k - 1; omega), ← h2]
  refine ⟨p', hp'_pr, hp'_mono, fun i hi ↦ ?_, ?_, fun t ht ↦ ?_, hfull_eq ▸ hu_ab, fun hsp ↦ ?_⟩
  · have hi_lt : i.1 < r := lt_trans hi hr_gt_j
    dsimp [p']; rw [dite_eq_left_iff.mpr fun h ↦ absurd hi_lt h]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne
  · dsimp [p']; rw [dite_eq_left_iff.mpr fun h ↦ absurd hr_gt_j h]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · by_cases htr : t.1 < r
    · rw [hpre_eq t htr]; exact hr_min t.1 htr
    · rw [hpost_eq t (by omega)]; exact hu_def ⟨t.1 - r, by omega⟩ (by dsimp; omega)
  · have hsq := hq_strict hsp
    have hlt_r : q r0 < q r1 := hsq (Fin.lt_def.mpr (by change r - 1 < r; omega))
    obtain ⟨hu_strict, hu_gt⟩ := hu_strict_of hlt_r
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · dsimp [p']; split_ifs with ha hb hb
      · exact hsq hab
      · exact (hsq.monotone (Fin.le_def.mpr (by simp [r0]; omega))).trans_lt
          (hu_gt.trans_le (hu_strict.monotone (Fin.le_def.mpr (Nat.zero_le _))))
      · exfalso; have : a.1 < b.1 := hab; omega
      · exact hu_strict (Fin.lt_def.mpr (show a.1 - r < b.1 - r by
          have : a.1 < b.1 := hab; omega))
    · have hsf_pre : Squarefree (pref (r - 1)) :=
        squarefree_finset_prod_strictMono (fun i _ ↦ hq_pr i) hsq
      rw [hfull_eq]; exact hu_pa hsf_pre hlt_r

/-- Squarefree completeness theorem (Theorem 3.6): replacing $p_j$ by a smaller
prime $\tilde p_j > p_{j-1}$ keeping the prefix deficient can always be extended to a squarefree
primitive abundant number with all strict prefixes deficient. -/
theorem complete_squarefree_extend {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hstrict : StrictMono p) (hm : (∏ i, p i).Abundant) (j : Fin k) (hj : j.1 + 1 < k)
    {pt : ℕ} (hpt : pt.Prime) (hgt_prev : ∀ h : 0 < j.1, p ⟨j.1 - 1, by omega⟩ < pt)
    (hlt_pj : pt < p j) (hdef_j : ((∏ i ∈ Finset.univ.filter (· < j), p i) * pt).Deficient) :
    ∃ p' : Fin k → ℕ, (∀ i, (p' i).Prime) ∧ StrictMono p' ∧
      (∀ i : Fin k, i < j → p' i = p i) ∧ p' j = pt ∧
      (∀ r : Fin k, r.1 + 1 < k → (∏ i ∈ Finset.univ.filter (· ≤ r), p' i).Deficient) ∧
      PrimitiveAbundant (∏ i, p' i) := by
  obtain ⟨p', hp', _, hlt_eq, hj_eq, hpre, _, hsf_out⟩ :=
    complete_nonSquarefree_extend_of_nonDeficient hp hstrict.monotone (abundant_nonDeficient hm)
      j hj hpt hgt_prev hlt_pj hdef_j
  obtain ⟨hstrict', hpa'⟩ := hsf_out hstrict
  exact ⟨p', hp', hstrict', hlt_eq, hj_eq, hpre, hpa'⟩

/-- Non-squarefree completeness theorem (Theorem 3.7): replacing
$p_j$ in a primitive abundant number $p_0 \cdots p_{k-1}$ ($p_0 \le \dots \le p_{k-1}$) by a prime
$\tilde p_j \in (p_{j-1}, p_j)$ keeping the prefix deficient extends to an abundant number with
all strict prefixes deficient. -/
theorem complete_nonSquarefree_extend {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hmono : Monotone p) (hm : PrimitiveAbundant (∏ i, p i)) (j : Fin k) (hj : j.1 + 1 < k)
    {pt : ℕ} (hpt : pt.Prime) (hgt_prev : ∀ h : 0 < j.1, p ⟨j.1 - 1, by omega⟩ < pt)
    (hlt_pj : pt < p j) (hdef_j : ((∏ i ∈ Finset.univ.filter (· < j), p i) * pt).Deficient) :
    ∃ p' : Fin k → ℕ, (∀ i, (p' i).Prime) ∧ Monotone p' ∧
      (∀ i : Fin k, i < j → p' i = p i) ∧ p' j = pt ∧
      (∀ r : Fin k, r.1 + 1 < k → (∏ i ∈ Finset.univ.filter (· ≤ r), p' i).Deficient) ∧
      (∏ i, p' i).Abundant := by
  obtain ⟨p', hp', hmono', hlt_eq, hj_eq, hpre, hab, _⟩ :=
    complete_nonSquarefree_extend_of_nonDeficient hp hmono (abundant_nonDeficient hm.abundant)
      j hj hpt hgt_prev hlt_pj hdef_j
  exact ⟨p', hp', hmono', hlt_eq, hj_eq, hpre, hab⟩

private theorem sigma_one_three_pow_five_mul_five : σ 1 (3 ^ 5 * 5) = 2184 := by
  rw [(by decide : Nat.Coprime (3 ^ 5) 5).sigma_one_mul,
    Nat.sigma_one_prime_pow_eq_div (by norm_num), sigma_one_prime (by norm_num)]; norm_num

private theorem sigma_one_three_pow_six_mul_five : σ 1 (3 ^ 6 * 5) = 6558 := by
  rw [(by decide : Nat.Coprime (3 ^ 6) 5).sigma_one_mul,
    Nat.sigma_one_prime_pow_eq_div (by norm_num), sigma_one_prime (by norm_num)]; norm_num

/-- Non-squarefree witness (L607): $3^6 \cdot 5 \cdot 13 \cdot 31$ is primitive abundant. -/
theorem primitiveAbundant_3_pow_6_mul_5_mul_13_mul_31 :
    PrimitiveAbundant (3 ^ 6 * 5 * 13 * 31) := by
  have hσ3_6 : σ 1 (3 ^ 6) = 1093 := by
    rw [Nat.sigma_one_prime_pow_eq_div (by norm_num)]; norm_num
  have hσ_all : σ 1 (3 ^ 6 * 5 * 13 * 31) = 6558 * 14 * 32 := by
    rw [(by decide : Nat.Coprime (3 ^ 6 * 5 * 13) 31).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 6 * 5) 13).sigma_one_mul,
      sigma_one_three_pow_six_mul_five, sigma_one_prime (by norm_num),
      sigma_one_prime (by norm_num)]
  refine primitiveAbundant_of_forall_prime_dvd_deficient
    (by rw [abundant_iff_two_mul_lt_sigma_one, hσ_all]; norm_num) fun q hq hdvd ↦ ?_
  have hq_cases : q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 31 := by
    rcases hq.dvd_mul.mp hdvd with h1 | h31
    · rcases hq.dvd_mul.mp h1 with h2 | h13
      · rcases hq.dvd_mul.mp h2 with h3 | h5
        · exact Or.inl ((prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3))
        · exact Or.inr (Or.inl ((prime_dvd_prime_iff_eq hq (by norm_num)).mp h5))
      · exact Or.inr (Or.inr (Or.inl ((prime_dvd_prime_iff_eq hq (by norm_num)).mp h13)))
    · exact Or.inr (Or.inr (Or.inr ((prime_dvd_prime_iff_eq hq (by norm_num)).mp h31)))
  rcases hq_cases with rfl | rfl | rfl | rfl
  · rw [show 3 ^ 6 * 5 * 13 * 31 / 3 = 3 ^ 5 * 5 * 13 * 31 by norm_num,
      deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (3 ^ 5 * 5 * 13) 31).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 5 * 5) 13).sigma_one_mul,
      sigma_one_three_pow_five_mul_five, sigma_one_prime (by norm_num),
      sigma_one_prime (by norm_num)]; norm_num
  · rw [show 3 ^ 6 * 5 * 13 * 31 / 5 = 3 ^ 6 * 13 * 31 by norm_num,
      deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (3 ^ 6 * 13) 31).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 6) 13).sigma_one_mul, hσ3_6,
      sigma_one_prime (by norm_num), sigma_one_prime (by norm_num)]; norm_num
  · rw [show 3 ^ 6 * 5 * 13 * 31 / 13 = 3 ^ 6 * 5 * 31 by norm_num,
      deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (3 ^ 6 * 5) 31).sigma_one_mul,
      sigma_one_three_pow_six_mul_five, sigma_one_prime (by norm_num)]; norm_num
  · rw [show 3 ^ 6 * 5 * 13 * 31 / 31 = 3 ^ 6 * 5 * 13 by norm_num,
      deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (3 ^ 6 * 5) 13).sigma_one_mul,
      sigma_one_three_pow_six_mul_five, sigma_one_prime (by norm_num)]; norm_num

/-- Non-squarefree obstruction (L607): no prime $p \ge 11$ makes $3^6 \cdot 5 \cdot 11 \cdot p$
primitive abundant, even though $3^6 \cdot 5 \cdot 13 \cdot 31$ is primitive abundant. -/
theorem not_primitiveAbundant_3_pow_6_mul_5_mul_11_mul :
    ∀ p : ℕ, p.Prime → 11 ≤ p → ¬ PrimitiveAbundant (3 ^ 6 * 5 * 11 * p) := by
  intro p hp hp11
  have hσa : σ 1 (3 ^ 5 * 5 * 11) = 26208 := by
    rw [(by decide : Nat.Coprime (3 ^ 5 * 5) 11).sigma_one_mul,
      sigma_one_three_pow_five_mul_five, sigma_one_prime (by norm_num)]
  have hσm : σ 1 (3 ^ 6 * 5 * 11) = 78696 := by
    rw [(by decide : Nat.Coprime (3 ^ 6 * 5) 11).sigma_one_mul,
      sigma_one_three_pow_six_mul_five, sigma_one_prime (by norm_num)]
  have ha_def : (3 ^ 5 * 5 * 11).Deficient := by
    rw [deficient_iff_sigma_one_lt_two_mul, hσa]; norm_num
  have hm_def : (3 ^ 6 * 5 * 11).Deficient := by
    rw [deficient_iff_sigma_one_lt_two_mul, hσm]; norm_num
  rcases eq_or_lt_of_le hp11 with rfl | hp_gt11
  · refine not_pa_of_def ?_
    rw [deficient_iff_sigma_one_lt_two_mul, show 3 ^ 6 * 5 * 11 * 11 = 3 ^ 6 * 5 * 121 by ring,
      (by decide : Nat.Coprime (3 ^ 6 * 5) 121).sigma_one_mul, sigma_one_three_pow_six_mul_five,
      show σ 1 121 = 133 by decide]; norm_num
  · by_cases hp47 : p ≤ 47
    · have hab : (3 ^ 5 * 5 * 11 * p).Abundant :=
        (abundant_mul_prime_iff ha_def hp
          (coprime_three_pow_mul_five_mul_of_gt (e := 5) (by omega) hp hp_gt11)).mpr
          ((Nat.cast_le.mpr hp47).trans_lt
            (center_gt_of_nat_mul_lt ha_def (by rw [hσa]; norm_num)))
      exact not_pa_of_ab_proper hab ⟨3, by ring⟩ (by nlinarith [hp.pos])
    · have hp53 : 53 ≤ p := by
        by_contra! hlt; have : 47 < p := by omega
        interval_cases p <;> norm_num at hp
      exact not_pa_of_def ((deficient_mul_prime_iff hm_def hp
        (coprime_three_pow_mul_five_mul_of_gt (e := 6) (by omega) hp hp_gt11)).mpr
        ((center_lt_of_nat_lt_mul hm_def (by rw [hσm]; norm_num)).trans_le
          (Nat.cast_le.mpr hp53)))

end CompletenessTheorems

end Papers.arxiv_1802_07178
