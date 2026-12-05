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

public import PaperLib.NumberTheory.ArithmeticFunction.NearPerfect
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.ExactDivisor
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Deficient, Perfect, Abundant, and Primitive Abundant Numbers

This module formalizes Section 2.0 and the center/prime-power results of Section 2.1 of Amato,
Hasler, Melfi, and Parton, *Primitive abundant and weird numbers with many prime factors*,
`arXiv:1802.07178v2`.

## Main declarations

- Abundance, deficiency, and predicates: `Papers.arxiv_1802_07178.abundance`,
  `Papers.arxiv_1802_07178.deficiency`, `Papers.arxiv_1802_07178.NonDeficient`,
  `Papers.arxiv_1802_07178.PrimitiveAbundant`, `Papers.arxiv_1802_07178.center`.
- Divisor-power formulas and submultiplicativity:
  `Papers.arxiv_1802_07178.sigma_eq_prod_primeFactors`,
  `Papers.arxiv_1802_07178.sigma_eq_prod_primeFactors_div`,
  `Papers.arxiv_1802_07178.sigma_prime_pow_le_sigma_pow`,
  `Papers.arxiv_1802_07178.sigma_submultiplicative`,
  `Papers.arxiv_1802_07178.abundancyIndex_mul_le`.
- Elementary structural properties: `Papers.arxiv_1802_07178.NonDeficient.abundant_mul`,
  `Papers.arxiv_1802_07178.primitiveAbundant_of_forall_prime_dvd_deficient`,
  `Papers.arxiv_1802_07178.primitiveAbundant_iff_forall_prime_dvd_deficient`,
  `Papers.arxiv_1802_07178.abundancyIndex_replace_prime_pow_gt_of_lt`,
  `Papers.arxiv_1802_07178.abundant_replace_prime_pow_of_lt`,
  `Papers.arxiv_1802_07178.deficient_replace_prime_pow_of_gt`.
- Adjoining a coprime prime power and center properties:
  `Papers.arxiv_1802_07178.deficiency_mul_prime_pow`,
  `Papers.arxiv_1802_07178.abundant_mul_prime_pow_iff`,
  `Papers.arxiv_1802_07178.perfect_mul_prime_pow_iff`,
  `Papers.arxiv_1802_07178.deficient_mul_prime_pow_iff`,
  `Papers.arxiv_1802_07178.abundant_mul_prime_iff`,
  `Papers.arxiv_1802_07178.perfect_mul_prime_iff`,
  `Papers.arxiv_1802_07178.deficient_mul_prime_iff`,
  `Papers.arxiv_1802_07178.center_eq_two_mul_div_deficiency_sub_one`,
  `Papers.arxiv_1802_07178.center_eq_inv_two_div_abundancyIndex_sub_one`,
  `Papers.arxiv_1802_07178.center_lt_center_mul`,
  `Papers.arxiv_1802_07178.strictMono_center_prime_pow`,
  `Papers.arxiv_1802_07178.tendsto_center_prime_pow`,
  `Papers.arxiv_1802_07178.center_two_pow`,
  `Papers.arxiv_1802_07178.tendsto_center_two_pow_atTop`,
  `Papers.arxiv_1802_07178.not_tendsto_center_two_pow_div_sub_two`,
  `Papers.arxiv_1802_07178.center_mul_lt_of_lt`.

## Source correspondence

`main.tex` (`arXiv:1802.07178v2`, Section 2):
- Equation (1) and submultiplicativity: `sigma_eq_prod_primeFactors`,
  `sigma_eq_prod_primeFactors_div`, `sigma_prime_pow_le_sigma_pow`,
  `sigma_submultiplicative`, `abundancyIndex_mul_le`.
- Proposition 2.1: `NonDeficient.abundant_mul`.
- Corollary 2.2 (perfect numbers are primitive non-deficient): `Nat.Perfect.primitiveNonDeficient`.
- Corollary 2.3: `primitiveAbundant_of_forall_prime_dvd_deficient`,
  `primitiveAbundant_iff_forall_prime_dvd_deficient`.
- Proposition 2.4: `abundancyIndex_replace_prime_pow_gt_of_lt`,
  `abundant_replace_prime_pow_of_lt`, `deficient_replace_prime_pow_of_gt`.
- Proposition 2.5: `deficiency_mul_prime_pow`, `abundant_mul_prime_pow_iff`,
  `perfect_mul_prime_pow_iff`, `deficient_mul_prime_pow_iff`, `abundant_mul_prime_iff`,
  `perfect_mul_prime_iff`, `deficient_mul_prime_iff`.
- Definition 2.6: `center`.
- Proposition 2.7(1)–(4):
  `center_eq_two_mul_div_deficiency_sub_one`, `center_eq_inv_two_div_abundancyIndex_sub_one`,
  `center_lt_center_mul`, `strictMono_center_prime_pow`, `tendsto_center_prime_pow`,
  `center_two_pow`, `tendsto_center_two_pow_atTop`,
  `not_tendsto_center_two_pow_div_sub_two`, `center_mul_lt_of_lt`.

## Formalization notes

In Proposition 2.7(3), the limit $\lim_{e \to \infty} c(p^e) = p / (p - 2)$ requires
$p$ to be an odd prime ($2 < p$). For $p = 2$, $c(2^e) = 2^{e+1} - 1 \to +\infty$
(`center_two_pow`, `tendsto_center_two_pow_atTop`, `not_tendsto_center_two_pow_div_sub_two`,
`tendsto_center_prime_pow`).
-/

public section

namespace Papers.arxiv_1802_07178

open Filter Finset Nat
open scoped ArithmeticFunction.sigma Topology

section DefinitionsAndBasicAPI

/-- The abundance $\Delta(n) = \sigma_1(n) - 2 n$ of a natural number $n$. -/
@[expose] def abundance (n : ℕ) : ℤ := (σ 1 n : ℤ) - 2 * (n : ℤ)

/-- Definitional unfolding of `abundance`. -/
theorem abundance_def (n : ℕ) : abundance n = (σ 1 n : ℤ) - 2 * (n : ℤ) := rfl

/-- The deficiency $d(n) = 2 n - \sigma_1(n)$ of a natural number $n$. -/
@[expose] def deficiency (n : ℕ) : ℤ := 2 * (n : ℤ) - (σ 1 n : ℤ)

/-- Definitional unfolding of `deficiency`. -/
theorem deficiency_def (n : ℕ) : deficiency n = 2 * (n : ℤ) - (σ 1 n : ℤ) := rfl

/-- `deficiency` is the negation of `abundance`. -/
@[simp, grind =]
theorem deficiency_eq_neg_abundance (n : ℕ) : deficiency n = -abundance n := by
  rw [deficiency_def, abundance_def]; ring

/-- `abundance` is the negation of `deficiency`. -/
theorem abundance_eq_neg_deficiency (n : ℕ) : abundance n = -deficiency n := by
  rw [deficiency_def, abundance_def]; ring

@[simp] theorem abundance_zero : abundance 0 = 0 := by rw [abundance_def]; simp
theorem deficiency_zero : deficiency 0 = 0 := by rw [deficiency_def]; simp
@[simp] theorem abundance_one : abundance 1 = -1 := by rw [abundance_def]; simp
theorem deficiency_one : deficiency 1 = 1 := by rw [deficiency_def]; simp

/-- A natural number $n$ is deficient iff its deficiency $d(n)$ is strictly positive. -/
@[grind =]
theorem deficiency_pos_iff_deficient {n : ℕ} : 0 < deficiency n ↔ n.Deficient := by
  rw [deficiency_def, deficient_iff_sigma_one_lt_two_mul]; omega

/-- A natural number $n$ is abundant iff its abundance $\Delta(n)$ is strictly positive. -/
@[simp, grind =]
theorem abundance_pos_iff_abundant {n : ℕ} : 0 < abundance n ↔ n.Abundant := by
  rw [abundance_def, abundant_iff_two_mul_lt_sigma_one]; omega

/-- A positive natural number $n$ is perfect iff its deficiency $d(n)$ equals $0$. -/
theorem deficiency_eq_zero_iff_perfect {n : ℕ} (hn : 0 < n) : deficiency n = 0 ↔ n.Perfect := by
  rw [deficiency_def, ArithmeticFunction.sigma_one_apply, perfect_iff_sum_divisors_eq_two_mul hn]
  omega

/-- A positive natural number $n$ is perfect iff its abundance $\Delta(n)$ equals $0$. -/
theorem abundance_eq_zero_iff_perfect {n : ℕ} (hn : 0 < n) : abundance n = 0 ↔ n.Perfect := by
  rw [← deficiency_eq_zero_iff_perfect hn, deficiency_eq_neg_abundance]; omega

/-- A positive natural number is *non-deficient* if it is not deficient (i.e. perfect or
abundant). -/
@[expose] def NonDeficient (n : ℕ) : Prop := 0 < n ∧ ¬ n.Deficient

/-- Definitional equality for `NonDeficient`. -/
theorem nonDeficient_def (n : ℕ) : NonDeficient n = (0 < n ∧ ¬ n.Deficient) := rfl

/-- Unfolding characterization of `NonDeficient`. -/
@[simp, grind =]
theorem nonDeficient_iff {n : ℕ} : NonDeficient n ↔ 0 < n ∧ ¬ n.Deficient := Iff.rfl

/-- Positivity of a non-deficient natural number. -/
theorem NonDeficient.pos {n : ℕ} (h : NonDeficient n) : 0 < n := (nonDeficient_iff.mp h).1

/-- A non-deficient number is not deficient. -/
theorem NonDeficient.not_deficient {n : ℕ} (h : NonDeficient n) : ¬ n.Deficient :=
  (nonDeficient_iff.mp h).2

/-- A natural number is non-deficient iff it is perfect or abundant. -/
theorem nonDeficient_iff_perfect_or_abundant {n : ℕ} :
    NonDeficient n ↔ n.Perfect ∨ n.Abundant := by
  rw [nonDeficient_iff]
  constructor
  · rintro ⟨hn, hnd⟩
    rcases deficient_or_perfect_or_abundant hn.ne with hd | ha | hp
    · exact absurd hd hnd
    · exact Or.inr ha
    · exact Or.inl hp
  · rintro (hp | ha)
    · exact ⟨hp.2, ((perfect_iff_not_abundant_and_not_deficient hp.2.ne).mp hp).2⟩
    · exact ⟨ha.pos, ((abundant_iff_not_perfect_and_not_deficient ha.pos.ne).mp ha).2⟩

/-- A natural number is non-deficient iff $2 \le I(n)$. -/
theorem nonDeficient_iff_two_le_abundancyIndex {n : ℕ} :
    NonDeficient n ↔ 2 ≤ n.abundancyIndex := by
  rw [nonDeficient_iff]
  exact ⟨fun h ↦ (not_deficient_iff_two_le_abundancyIndex h.1).mp h.2,
    fun h ↦ ⟨pos_of_two_le_abundancyIndex h,
      (not_deficient_iff_two_le_abundancyIndex (pos_of_two_le_abundancyIndex h)).mpr h⟩⟩

/-- Every abundant number is non-deficient. -/
theorem abundant_nonDeficient {n : ℕ} (h : n.Abundant) : NonDeficient n :=
  nonDeficient_iff_perfect_or_abundant.mpr (Or.inr h)

/-- Every perfect number is non-deficient. -/
theorem perfect_nonDeficient {n : ℕ} (h : n.Perfect) : NonDeficient n :=
  nonDeficient_iff_perfect_or_abundant.mpr (Or.inl h)

/-- Scoped computable decidability of `Nat.PrimitiveNonDeficient`. -/
scoped instance instDecidablePrimitiveNonDeficient (n : ℕ) :
    Decidable n.PrimitiveNonDeficient :=
  decidable_of_iff' _ primitiveNonDeficient_iff

/-- A natural number $n$ is *primitive abundant* (PAN) if it is abundant and every proper
divisor of $n$ is deficient. -/
@[expose] def PrimitiveAbundant (n : ℕ) : Prop :=
  n.Abundant ∧ ∀ d ∈ n.properDivisors, d.Deficient

/-- Definitional equality for `PrimitiveAbundant`. -/
theorem primitiveAbundant_def (n : ℕ) :
    PrimitiveAbundant n = (n.Abundant ∧ ∀ d ∈ n.properDivisors, d.Deficient) := rfl

/-- Unfolding characterization of `PrimitiveAbundant`. -/
@[simp, grind =]
theorem primitiveAbundant_iff {n : ℕ} :
    PrimitiveAbundant n ↔ n.Abundant ∧ ∀ d ∈ n.properDivisors, d.Deficient := Iff.rfl

/-- Scoped computable decidability of `PrimitiveAbundant`. -/
scoped instance instDecidablePrimitiveAbundant (n : ℕ) : Decidable (PrimitiveAbundant n) :=
  decidable_of_iff' _ primitiveAbundant_iff

/-- A natural number is primitive abundant iff it is primitive non-deficient and abundant. -/
theorem primitiveAbundant_iff_primitiveNonDeficient_and_abundant {n : ℕ} :
    PrimitiveAbundant n ↔ n.PrimitiveNonDeficient ∧ n.Abundant := by
  rw [primitiveAbundant_iff]
  constructor
  · rintro ⟨ha, hprop⟩
    exact ⟨⟨ha.pos, (abundant_nonDeficient ha).not_deficient, hprop⟩, ha⟩
  · rintro ⟨hpnd, ha⟩
    exact ⟨ha, hpnd.2.2⟩

/-- Every primitive abundant number is abundant. -/
theorem PrimitiveAbundant.abundant {n : ℕ} (h : PrimitiveAbundant n) : n.Abundant :=
  (primitiveAbundant_iff.mp h).1

/-- Every primitive abundant number is primitive non-deficient. -/
theorem PrimitiveAbundant.primitiveNonDeficient {n : ℕ} (h : PrimitiveAbundant n) :
    n.PrimitiveNonDeficient :=
  (primitiveAbundant_iff_primitiveNonDeficient_and_abundant.mp h).1

/-- Every proper divisor of a primitive abundant number is deficient. -/
theorem PrimitiveAbundant.deficient_of_mem_properDivisors {n d : ℕ} (h : PrimitiveAbundant n)
    (hd : d ∈ n.properDivisors) : d.Deficient :=
  (primitiveAbundant_iff.mp h).2 d hd

/-- The *center* $c(m) = \sigma_1(m) / (2 m - \sigma_1(m))$ of a natural number $m$. -/
@[expose] def center (m : ℕ) : ℚ := (σ 1 m : ℚ) / (2 * (m : ℚ) - (σ 1 m : ℚ))

/-- Definitional unfolding of `center`. -/
theorem center_def (m : ℕ) : center m = (σ 1 m : ℚ) / (2 * (m : ℚ) - (σ 1 m : ℚ)) := rfl

/-- Expressing the center via the integer deficiency `deficiency`. -/
theorem center_eq_div_deficiency (m : ℕ) : center m = (σ 1 m : ℚ) / (deficiency m : ℚ) := by
  rw [center_def, deficiency_def]; push_cast; rfl

/-- Every deficient number has strictly positive center. -/
theorem center_pos_of_deficient {m : ℕ} (hm : m.Deficient) : 0 < center m := by
  rw [center_eq_div_deficiency]
  have hσ : (0 : ℚ) < (σ 1 m : ℚ) :=
    Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 m hm.pos.ne')
  have hd : (0 : ℚ) < (deficiency m : ℚ) :=
    Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)
  exact _root_.div_pos hσ hd

/-- Prime-power product formula for $\sigma_\ell(n)$ for nonzero $n \in \mathbb{N}$. -/
theorem sigma_eq_prod_primeFactors {ℓ n : ℕ} (hn : n ≠ 0) :
    σ ℓ n = ∏ p ∈ n.primeFactors, σ ℓ (p ^ n.factorization p) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [ArithmeticFunction.sigma_apply_prime_pow (prime_of_mem_primeFactors hp)]

private theorem sigma_prime_pow_mul_pred_pow {ℓ p e : ℕ} (hℓ : 1 ≤ ℓ) (hp : p.Prime) :
    (p ^ ℓ - 1) * σ ℓ (p ^ e) = p ^ ((e + 1) * ℓ) - 1 := by
  have hpℓ : 1 < p ^ ℓ := one_lt_pow₀ hp.one_lt (by omega)
  have hadd : (p ^ ℓ - 1) * σ ℓ (p ^ e) + 1 = p ^ ((e + 1) * ℓ) := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    induction e with
    | zero =>
      simp [Nat.sub_add_cancel hpℓ.le]
    | succ k ih =>
      rw [sum_range_succ, mul_add]
      calc (p ^ ℓ - 1) * ∑ x ∈ range (k + 1), p ^ (x * ℓ) +
              (p ^ ℓ - 1) * p ^ ((k + 1) * ℓ) + 1
          = ((p ^ ℓ - 1) * ∑ x ∈ range (k + 1), p ^ (x * ℓ) + 1) +
              (p ^ ℓ - 1) * p ^ ((k + 1) * ℓ) := by ring
        _ = p ^ ((k + 1) * ℓ) + (p ^ ℓ - 1) * p ^ ((k + 1) * ℓ) := by rw [ih]
        _ = p ^ ℓ * p ^ ((k + 1) * ℓ) := by
          rw [Nat.sub_mul, one_mul, add_comm,
            Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpℓ.le)]
        _ = p ^ ((k + 1 + 1) * ℓ) := by
          rw [← pow_add]; congr 1; ring
  omega

/-- Geometric-quotient prime-power product formula for $\sigma_\ell(n)$ ($\ell \ge 1$,
$n \ne 0$). -/
theorem sigma_eq_prod_primeFactors_div {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : n ≠ 0) :
    σ ℓ n = ∏ p ∈ n.primeFactors, (p ^ ((n.factorization p + 1) * ℓ) - 1) / (p ^ ℓ - 1) := by
  rw [sigma_eq_prod_primeFactors hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pr : p.Prime := prime_of_mem_primeFactors hp
  have hpℓ_pos : 0 < p ^ ℓ - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp_pr.one_lt (by omega))
  rw [← sigma_prime_pow_mul_pred_pow hℓ hp_pr, Nat.mul_div_cancel_left _ hpℓ_pos]

private theorem sigma_prime_pow_add_le (ℓ p a b : ℕ) (hp : p.Prime) :
    σ ℓ (p ^ (a + b)) ≤ σ ℓ (p ^ a) * σ ℓ (p ^ b) := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hp,
    ArithmeticFunction.sigma_apply_prime_pow hp]
  induction b with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ j ∈ range (a + (k + 1) + 1), p ^ (j * ℓ) =
        (∑ j ∈ range (a + k + 1), p ^ (j * ℓ)) + p ^ ((a + k + 1) * ℓ) := by
      rw [show a + (k + 1) + 1 = a + k + 1 + 1 by omega, sum_range_succ]
    have h2 : ∑ j ∈ range (k + 1 + 1), p ^ (j * ℓ) =
        (∑ j ∈ range (k + 1), p ^ (j * ℓ)) + p ^ ((k + 1) * ℓ) := sum_range_succ _ _
    have h3 : p ^ (a * ℓ) ≤ ∑ j ∈ range (a + 1), p ^ (j * ℓ) :=
      Finset.single_le_sum (f := fun j ↦ p ^ (j * ℓ)) (fun _ _ ↦ Nat.zero_le _)
        (mem_range.mpr (lt_add_one a))
    have h4 : p ^ ((a + k + 1) * ℓ) = p ^ (a * ℓ) * p ^ ((k + 1) * ℓ) := by
      rw [← pow_add, ← add_mul, show a + (k + 1) = a + k + 1 by omega]
    rw [h1, h2, mul_add]
    exact Nat.add_le_add ih (h4 ▸ Nat.mul_le_mul_right _ h3)

/-- Prime-power submultiplicativity bound $\sigma_\ell(p^e) \le \sigma_\ell(p)^e$. -/
theorem sigma_prime_pow_le_sigma_pow (ℓ p e : ℕ) (hp : p.Prime) :
    σ ℓ (p ^ e) ≤ (σ ℓ p) ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    calc σ ℓ (p ^ (k + 1)) ≤ σ ℓ (p ^ k) * σ ℓ (p ^ 1) := sigma_prime_pow_add_le ℓ p k 1 hp
      _ ≤ (σ ℓ p) ^ k * σ ℓ p := by simpa only [pow_one] using Nat.mul_le_mul_right _ ih
      _ = (σ ℓ p) ^ (k + 1) := by ring

/-- The divisor-power sum $\sigma_\ell$ is submultiplicative: $\sigma_\ell(m n) \le \sigma_\ell(m)
\sigma_\ell(n)$ for all $\ell, m, n \in \mathbb{N}$. -/
theorem sigma_submultiplicative (ℓ m n : ℕ) : σ ℓ (m * n) ≤ σ ℓ m * σ ℓ n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [sigma_eq_prod_primeFactors hmn, sigma_eq_prod_primeFactors hm, sigma_eq_prod_primeFactors hn,
    primeFactors_mul hm hn]
  have hm_prod : ∏ p ∈ m.primeFactors, σ ℓ (p ^ m.factorization p) =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors, σ ℓ (p ^ m.factorization p) := by
    refine Finset.prod_subset subset_union_left fun p _ hpm ↦ ?_
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (support_factorization m ▸ hpm)
    simp [h0]
  have hn_prod : ∏ p ∈ n.primeFactors, σ ℓ (p ^ n.factorization p) =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors, σ ℓ (p ^ n.factorization p) := by
    refine Finset.prod_subset subset_union_right fun p _ hpn ↦ ?_
    have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (support_factorization n ▸ hpn)
    simp [h0]
  rw [hm_prod, hn_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpr : p.Prime := (mem_union.mp hp).elim prime_of_mem_primeFactors prime_of_mem_primeFactors
  rw [factorization_mul hm hn, Finsupp.add_apply]
  exact sigma_prime_pow_add_le ℓ p _ _ hpr

/-- Submultiplicativity of the abundancy index: $I(m n) \le I(m) I(n)$ for nonzero $m, n$. -/
theorem abundancyIndex_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m * n).abundancyIndex ≤ m.abundancyIndex * n.abundancyIndex := by
  simp_rw [abundancyIndex_eq_sigma_one_div]
  have hm0 : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hn0 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hle : (σ 1 (m * n) : ℚ) ≤ (σ 1 m : ℚ) * (σ 1 n : ℚ) := by
    exact_mod_cast sigma_submultiplicative 1 m n
  rw [Nat.cast_mul, div_le_iff₀ (mul_pos hm0 hn0)]
  calc (σ 1 (m * n) : ℚ) ≤ (σ 1 m : ℚ) * (σ 1 n : ℚ) := hle
    _ = ((σ 1 m : ℚ) / (m : ℚ) * ((σ 1 n : ℚ) / (n : ℚ))) * ((m : ℚ) * (n : ℚ)) := by
      have hm_ne : (m : ℚ) ≠ 0 := hm0.ne'
      have hn_ne : (n : ℚ) ≠ 0 := hn0.ne'
      field_simp

end DefinitionsAndBasicAPI

section ElementaryProperties

/-- Every proper multiple $m n$ ($n > 1$) of a non-deficient number $m$ is abundant. -/
theorem NonDeficient.abundant_mul {m n : ℕ} (hm : NonDeficient m) (hn : 1 < n) :
    (m * n).Abundant := by
  rw [mul_comm]
  exact abundant_mul_of_two_le_abundancyIndex (nonDeficient_iff_two_le_abundancyIndex.mp hm) hn

/-- If $m$ is abundant and $m / p$ is deficient for every prime $p \mid m$, then $m$ is primitive
abundant. -/
theorem primitiveAbundant_of_forall_prime_dvd_deficient {m : ℕ} (hm : m.Abundant)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ m → (m / p).Deficient) : PrimitiveAbundant m := by
  refine primitiveAbundant_iff_primitiveNonDeficient_and_abundant.mpr ⟨?_, hm⟩
  refine primitiveNonDeficient_iff_div_primeFactors.mpr
    ⟨nonDeficient_iff_two_le_abundancyIndex.mp (abundant_nonDeficient hm), fun p hp ↦ ?_⟩
  exact hdiv p (prime_of_mem_primeFactors hp) (dvd_of_mem_primeFactors hp)

/-- A natural number $m$ is primitive abundant iff $m$ is abundant and $m / p$ is deficient for
every prime $p \mid m$. -/
theorem primitiveAbundant_iff_forall_prime_dvd_deficient {m : ℕ} :
    PrimitiveAbundant m ↔ m.Abundant ∧ ∀ p : ℕ, p.Prime → p ∣ m → (m / p).Deficient := by
  constructor
  · intro h
    refine ⟨h.abundant, fun p hp hpm ↦ h.deficient_of_mem_properDivisors ?_⟩
    exact mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hpm, Nat.div_lt_self h.abundant.pos hp.one_lt⟩
  · rintro ⟨hm, hdiv⟩
    exact primitiveAbundant_of_forall_prime_dvd_deficient hm hdiv

/-- Any positive divisor of a deficient natural number is deficient. -/
theorem deficient_div_of_dvd {m d : ℕ} (hm : m.Deficient) (hd : d ∣ m) (hd0 : 0 < d) :
    (m / d).Deficient := by
  have hpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm.pos hd) hd0
  exact (deficient_iff_abundancyIndex_lt_two hpos).mpr
    ((abundancyIndex_le_of_dvd hm.pos.ne' (Nat.div_dvd_of_dvd hd)).trans_lt
      ((deficient_iff_abundancyIndex_lt_two hm.pos).mp hm))

private theorem abundancyIndex_prime_pow_gt_of_lt {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : 1 ≤ e) (hlt : p < q) : (q ^ e).abundancyIndex < (p ^ e).abundancyIndex := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlt_r : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hlt
  rw [← Rat.cast_lt (K := ℝ), hp.cast_abundancyIndex_pow_eq_geom_sum_real e,
    hq.cast_abundancyIndex_pow_eq_geom_sum_real e]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨1, mem_range.mpr (by omega), ?_⟩
  · exact one_div_le_one_div_of_le (pow_pos hp0 i) (pow_le_pow_left₀ hp0.le hlt_r.le i)
  · simpa only [pow_one] using one_div_lt_one_div_of_lt hp0 hlt_r

/-- Replacing a maximal prime power $q^{v_q(m)}$ of $m$ by $p^{v_q(m)}$ for a prime $p < q$
coprime to $m$ strictly increases the abundancy index. -/
theorem abundancyIndex_replace_prime_pow_gt_of_lt {m p q : ℕ} (hq : q ∈ m.primeFactors)
    (hp : p.Prime) (hcop : m.Coprime p) (hlt : p < q) :
    m.abundancyIndex < (m / q ^ m.factorization q * p ^ m.factorization q).abundancyIndex := by
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  set e := m.factorization q
  have he : 1 ≤ e :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization m ▸ hq))
  have hexact : TauCeti.Nat.IsExactDivisor (q ^ e) m := TauCeti.Nat.isExactDivisor_primePow
  set r := m / q ^ e
  have hcop_qr : (q ^ e).Coprime r := hexact.coprime
  have hm_eq : m = r * q ^ e := by rw [mul_comm, Nat.mul_div_cancel' hexact.dvd]
  have hcop_rp : r.Coprime (p ^ e) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hexact.dvd)).pow_right e
  have hr_pos : 0 < r := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (mem_primeFactors.mp hq).2.2
    exact Nat.div_pos (Nat.le_of_dvd hm_pos hexact.dvd) (pow_pos hq_pr.pos e)
  conv_lhs => rw [hm_eq]
  rw [hcop_qr.symm.abundancyIndex_mul, hcop_rp.abundancyIndex_mul]
  exact mul_lt_mul_of_pos_left (abundancyIndex_prime_pow_gt_of_lt hp hq_pr he hlt)
    (abundancyIndex_pos hr_pos)

/-- Replacing a maximal prime power $q^{v_q(m)}$ of a non-deficient number $m$ by $p^{v_q(m)}$
for a prime $p < q$ coprime to $m$ yields an abundant number. -/
theorem abundant_replace_prime_pow_of_lt {m p q : ℕ} (hm : NonDeficient m)
    (hq : q ∈ m.primeFactors) (hp : p.Prime) (hcop : m.Coprime p) (hlt : p < q) :
    (m / q ^ m.factorization q * p ^ m.factorization q).Abundant := by
  rw [abundant_iff_two_lt_abundancyIndex]
  exact (nonDeficient_iff_two_le_abundancyIndex.mp hm).trans_lt
    (abundancyIndex_replace_prime_pow_gt_of_lt hq hp hcop hlt)

/-- Replacing a maximal prime power $q^{v_q(m)}$ of a deficient or perfect number $m$ by
$p^{v_q(m)}$ for a prime $p > q$ coprime to $m$ yields a deficient number. -/
theorem deficient_replace_prime_pow_of_gt {m p q : ℕ} (hm : m.Deficient ∨ m.Perfect)
    (hq : q ∈ m.primeFactors) (hp : p.Prime) (hcop : m.Coprime p) (hgt : q < p) :
    (m / q ^ m.factorization q * p ^ m.factorization q).Deficient := by
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  set e := m.factorization q
  have he : 1 ≤ e :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization m ▸ hq))
  have hexact : TauCeti.Nat.IsExactDivisor (q ^ e) m := TauCeti.Nat.isExactDivisor_primePow
  set r := m / q ^ e
  have hcop_qr : (q ^ e).Coprime r := hexact.coprime
  have hm_eq : m = r * q ^ e := by rw [mul_comm, Nat.mul_div_cancel' hexact.dvd]
  have hcop_rp : r.Coprime (p ^ e) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hexact.dvd)).pow_right e
  have hr_pos : 0 < r := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (mem_primeFactors.mp hq).2.2
    exact Nat.div_pos (Nat.le_of_dvd hm_pos hexact.dvd) (pow_pos hq_pr.pos e)
  have hnew_pos : 0 < r * p ^ e := mul_pos hr_pos (pow_pos hp.pos e)
  rw [deficient_iff_abundancyIndex_lt_two hnew_pos, hcop_rp.abundancyIndex_mul]
  have hle2 : m.abundancyIndex ≤ 2 := hm.elim
    (fun hd ↦ ((deficient_iff_abundancyIndex_lt_two hd.pos).mp hd).le)
    (fun hpf ↦ hpf.abundancyIndex_eq_two.le)
  have hlt : r.abundancyIndex * (p ^ e).abundancyIndex < m.abundancyIndex := by
    conv_rhs => rw [hm_eq, hcop_qr.symm.abundancyIndex_mul]
    exact mul_lt_mul_of_pos_left (abundancyIndex_prime_pow_gt_of_lt hq_pr hp he hgt)
      (abundancyIndex_pos hr_pos)
  exact hlt.trans_le hle2

end ElementaryProperties

section CoprimePrimePowerAndCenter

/-- Deficiency recurrence for adjoining a coprime prime power $p^e$ ($e \ge 1$):
$d(m p^e) = d(m) p^e - \sigma_1(m) \sigma_1(p^{e-1})$. -/
theorem deficiency_mul_prime_pow {m p e : ℕ} (he : 1 ≤ e) (hp : p.Prime) (hcop : m.Coprime p) :
    deficiency (m * p ^ e) =
      deficiency m * (p ^ e : ℤ) - (σ 1 m : ℤ) * (σ 1 (p ^ (e - 1)) : ℤ) := by
  have heq : e = e - 1 + 1 := by omega
  have hσ_pe : σ 1 (p ^ e) = p ^ e + σ 1 (p ^ (e - 1)) := by
    conv_lhs => rw [heq, ArithmeticFunction.sigma_one_apply_prime_pow hp, sum_range_succ, add_comm]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ← heq]
  rw [deficiency_def, deficiency_def, (hcop.pow_right e).sigma_one_mul, hσ_pe]
  push_cast; ring

/-- Criterion for $m p^e$ to be abundant when $m$ is deficient, $e \ge 1$, $p$ is prime,
and $\gcd(m, p) = 1$. -/
theorem abundant_mul_prime_pow_iff {m p e : ℕ} (hm : m.Deficient) (he : 1 ≤ e) (hp : p.Prime)
    (hcop : m.Coprime p) :
    (m * p ^ e).Abundant ↔ (p ^ e : ℚ) / (σ 1 (p ^ (e - 1)) : ℚ) < center m := by
  have hd_pos : (0 : ℚ) < (deficiency m : ℚ) :=
    Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)
  have hσp_pos : (0 : ℚ) < (σ 1 (p ^ (e - 1)) : ℚ) :=
    Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))
  rw [← abundance_pos_iff_abundant, abundance_eq_neg_deficiency,
    deficiency_mul_prime_pow he hp hcop, center_eq_div_deficiency,
    div_lt_div_iff₀ hσp_pos hd_pos]
  constructor <;> intro h
  · have hq : (deficiency m : ℚ) * (p ^ e : ℚ) < (σ 1 m : ℚ) * (σ 1 (p ^ (e - 1)) : ℚ) := by
      have : deficiency m * (p ^ e : ℤ) < (σ 1 m : ℤ) * (σ 1 (p ^ (e - 1)) : ℤ) := by omega
      exact_mod_cast this
    linarith
  · have hz : deficiency m * (p ^ e : ℤ) < (σ 1 m : ℤ) * (σ 1 (p ^ (e - 1)) : ℤ) := by
      exact_mod_cast (show (deficiency m : ℚ) * (p ^ e : ℚ) <
        (σ 1 m : ℚ) * (σ 1 (p ^ (e - 1)) : ℚ) by linarith)
    omega

/-- Criterion for $m p^e$ to be perfect when $m$ is deficient, $e \ge 1$, $p$ is prime,
and $\gcd(m, p) = 1$. -/
theorem perfect_mul_prime_pow_iff {m p e : ℕ} (hm : m.Deficient) (he : 1 ≤ e) (hp : p.Prime)
    (hcop : m.Coprime p) :
    (m * p ^ e).Perfect ↔ (p ^ e : ℚ) / (σ 1 (p ^ (e - 1)) : ℚ) = center m := by
  have hpos : 0 < m * p ^ e := mul_pos hm.pos (pow_pos hp.pos e)
  have hd_ne : (deficiency m : ℚ) ≠ 0 :=
    (Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)).ne'
  have hσp_ne : (σ 1 (p ^ (e - 1)) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))).ne'
  rw [← deficiency_eq_zero_iff_perfect hpos, deficiency_mul_prime_pow he hp hcop,
    center_eq_div_deficiency, div_eq_div_iff hσp_ne hd_ne]
  constructor <;> intro h
  · have hq : (deficiency m : ℚ) * (p ^ e : ℚ) = (σ 1 m : ℚ) * (σ 1 (p ^ (e - 1)) : ℚ) := by
      have : deficiency m * (p ^ e : ℤ) = (σ 1 m : ℤ) * (σ 1 (p ^ (e - 1)) : ℤ) := by omega
      exact_mod_cast this
    linarith
  · have hz : deficiency m * (p ^ e : ℤ) = (σ 1 m : ℤ) * (σ 1 (p ^ (e - 1)) : ℤ) := by
      exact_mod_cast (show (deficiency m : ℚ) * (p ^ e : ℚ) =
        (σ 1 m : ℚ) * (σ 1 (p ^ (e - 1)) : ℚ) by linarith)
    omega

/-- Criterion for $m p^e$ to be deficient when $m$ is deficient, $e \ge 1$, $p$ is prime,
and $\gcd(m, p) = 1$. -/
theorem deficient_mul_prime_pow_iff {m p e : ℕ} (hm : m.Deficient) (he : 1 ≤ e) (hp : p.Prime)
    (hcop : m.Coprime p) :
    (m * p ^ e).Deficient ↔ center m < (p ^ e : ℚ) / (σ 1 (p ^ (e - 1)) : ℚ) := by
  have hd_pos : (0 : ℚ) < (deficiency m : ℚ) :=
    Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)
  have hσp_pos : (0 : ℚ) < (σ 1 (p ^ (e - 1)) : ℚ) :=
    Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))
  rw [← deficiency_pos_iff_deficient, deficiency_mul_prime_pow he hp hcop,
    center_eq_div_deficiency, div_lt_div_iff₀ hd_pos hσp_pos]
  constructor <;> intro h
  · have hq : (σ 1 m : ℚ) * (σ 1 (p ^ (e - 1)) : ℚ) < (deficiency m : ℚ) * (p ^ e : ℚ) := by
      have : (σ 1 m : ℤ) * (σ 1 (p ^ (e - 1)) : ℤ) < deficiency m * (p ^ e : ℤ) := by omega
      exact_mod_cast this
    linarith
  · have hz : (σ 1 m : ℤ) * (σ 1 (p ^ (e - 1)) : ℤ) < deficiency m * (p ^ e : ℤ) := by
      exact_mod_cast (show (σ 1 m : ℚ) * (σ 1 (p ^ (e - 1)) : ℚ) <
        (deficiency m : ℚ) * (p ^ e : ℚ) by linarith)
    omega

/-- Specialization ($e = 1$): $m p$ is abundant iff $p < c(m)$ when $m$ is deficient and
$\gcd(m, p) = 1$. -/
theorem abundant_mul_prime_iff {m p : ℕ} (hm : m.Deficient) (hp : p.Prime) (hcop : m.Coprime p) :
    (m * p).Abundant ↔ (p : ℚ) < center m := by
  simpa using abundant_mul_prime_pow_iff hm le_rfl hp hcop

/-- Specialization ($e = 1$): $m p$ is perfect iff $p = c(m)$ when $m$ is deficient and
$\gcd(m, p) = 1$. -/
theorem perfect_mul_prime_iff {m p : ℕ} (hm : m.Deficient) (hp : p.Prime) (hcop : m.Coprime p) :
    (m * p).Perfect ↔ (p : ℚ) = center m := by
  simpa using perfect_mul_prime_pow_iff hm le_rfl hp hcop

/-- Specialization ($e = 1$): $m p$ is deficient iff $c(m) < p$ when $m$ is deficient and
$\gcd(m, p) = 1$. -/
theorem deficient_mul_prime_iff {m p : ℕ} (hm : m.Deficient) (hp : p.Prime) (hcop : m.Coprime p) :
    (m * p).Deficient ↔ center m < (p : ℚ) := by
  simpa using deficient_mul_prime_pow_iff hm le_rfl hp hcop

/-- Alternative formula $c(m) = 2 m / d(m) - 1$ for any deficient $m$. -/
theorem center_eq_two_mul_div_deficiency_sub_one {m : ℕ} (hm : m.Deficient) :
    center m = 2 * (m : ℚ) / (deficiency m : ℚ) - 1 := by
  have hd_ne : (deficiency m : ℚ) ≠ 0 :=
    (Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)).ne'
  rw [center_eq_div_deficiency]
  rw [deficiency_def] at hd_ne ⊢
  push_cast at hd_ne ⊢
  field_simp; ring

/-- Alternative formula $c(m) = (2 / I(m) - 1)^{-1}$ for any deficient $m$. -/
theorem center_eq_inv_two_div_abundancyIndex_sub_one {m : ℕ} (hm : m.Deficient) :
    center m = 1 / (2 / m.abundancyIndex - 1) := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  have hσ_ne : (σ 1 m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.sigma_pos 1 m hm.pos.ne').ne'
  have hd_ne : 2 * (m : ℚ) - (σ 1 m : ℚ) ≠ 0 := by
    have hlt := deficient_iff_sigma_one_lt_two_mul.mp hm
    have hltq : (σ 1 m : ℚ) < 2 * (m : ℚ) := by exact_mod_cast hlt
    linarith
  rw [center_def, abundancyIndex_eq_sigma_one_div]
  field_simp

/-- If $n > 1$ and $m n$ is deficient, then $c(m) < c(m n)$. -/
theorem center_lt_center_mul {m n : ℕ} (hn : 1 < n) (hmn : (m * n).Deficient) :
    center m < center (m * n) := by
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_right hmn.pos
  have hI_lt : m.abundancyIndex < (m * n).abundancyIndex :=
    abundancyIndex_lt_mul_right hm_pos.ne' hn
  have hmn_lt : (m * n).abundancyIndex < 2 := (deficient_iff_abundancyIndex_lt_two hmn.pos).mp hmn
  have hm_def : m.Deficient :=
    (deficient_iff_abundancyIndex_lt_two hm_pos).mpr (hI_lt.trans hmn_lt)
  rw [center_eq_inv_two_div_abundancyIndex_sub_one hm_def,
    center_eq_inv_two_div_abundancyIndex_sub_one hmn]
  have hIm_pos : 0 < m.abundancyIndex := abundancyIndex_pos hm_pos
  have hImn_pos : 0 < (m * n).abundancyIndex := abundancyIndex_pos hmn.pos
  have hden_pos : 0 < 2 / (m * n).abundancyIndex - 1 := by
    rw [sub_pos, lt_div_iff₀ hImn_pos]; linarith
  refine one_div_lt_one_div_of_lt hden_pos ?_
  have : 2 / (m * n).abundancyIndex < 2 / m.abundancyIndex :=
    div_lt_div_of_pos_left (by norm_num) hIm_pos hI_lt
  linarith

/-- For any prime $p$, the function $e \mapsto c(p^e)$ is strictly increasing. -/
theorem strictMono_center_prime_pow {p : ℕ} (hp : p.Prime) :
    StrictMono (fun e : ℕ ↦ center (p ^ e)) := by
  refine strictMono_nat_of_lt_succ fun e ↦ ?_
  rw [pow_succ]
  exact center_lt_center_mul hp.one_lt (pow_succ p e ▸ hp.deficient_pow)

/-- For every odd prime $p$ ($2 < p$), $\lim_{e \to \infty} c(p^e) = p / (p - 2)$. -/
theorem tendsto_center_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    Tendsto (fun e : ℕ ↦ (center (p ^ e) : ℝ)) atTop (𝓝 ((p : ℝ) / ((p : ℝ) - 2))) := by
  have hp_r : (2 : ℝ) < (p : ℝ) := Nat.ofNat_lt_cast.mpr hp2
  have hI : Tendsto (fun e : ℕ ↦ ((p ^ e).abundancyIndex : ℝ)) atTop
      (𝓝 ((p : ℝ) / ((p : ℝ) - 1))) := by
    convert tendsto_sigma_one_prime_pow_div hp using 1
    ext e
    rw [abundancyIndex_eq_sigma_one_div]; push_cast; rfl
  have hlim_ne : (p : ℝ) / ((p : ℝ) - 1) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  have hden_ne : (2 : ℝ) / ((p : ℝ) / ((p : ℝ) - 1)) - 1 ≠ 0 := by
    have : (2 : ℝ) / ((p : ℝ) / ((p : ℝ) - 1)) - 1 = ((p : ℝ) - 2) / (p : ℝ) := by
      field_simp; ring
    rw [this]; exact div_ne_zero (by linarith) (by linarith)
  have ht : Tendsto (fun e : ℕ ↦ (1 : ℝ) / (2 / ((p ^ e).abundancyIndex : ℝ) - 1)) atTop
      (𝓝 ((1 : ℝ) / (2 / ((p : ℝ) / ((p : ℝ) - 1)) - 1))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.div hI hlim_ne).sub tendsto_const_nhds) hden_ne
  have hval : (1 : ℝ) / (2 / ((p : ℝ) / ((p : ℝ) - 1)) - 1) = (p : ℝ) / ((p : ℝ) - 2) := by
    have h3 : (p : ℝ) ≠ 0 := by linarith
    rw [div_div_eq_mul_div, div_sub' h3, one_div_div]
    congr 1; ring
  rw [hval] at ht
  refine ht.congr fun e ↦ ?_
  rw [center_eq_inv_two_div_abundancyIndex_sub_one (hp.deficient_pow (m := e))]; push_cast; rfl

/-- Exact formula for $p = 2$: $c(2^e) = 2^{e+1} - 1$. -/
theorem center_two_pow (e : ℕ) : center (2 ^ e) = (2 : ℚ) ^ (e + 1) - 1 := by
  rw [center_def, sigma_one_two_pow_eq]
  have hle : 1 ≤ 2 ^ (e + 1) := one_le_pow₀ (by decide)
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have hden : 2 * (2 : ℚ) ^ e - ((2 : ℚ) ^ (e + 1) - 1) = 1 := by rw [_root_.pow_succ']; ring
  rw [hden, div_one]

/-- For $p = 2$, the sequence $c(2^e) = 2^{e+1} - 1$ diverges to $+\infty$. -/
theorem tendsto_center_two_pow_atTop :
    Tendsto (fun e : ℕ ↦ (center (2 ^ e) : ℝ)) atTop atTop := by
  have heq : (fun e : ℕ ↦ (center (2 ^ e) : ℝ)) = fun e : ℕ ↦ (2 : ℝ) ^ (e + 1) - 1 := by
    ext e; rw [center_two_pow]; push_cast; rfl
  rw [heq]
  have hpow : Tendsto (fun e : ℕ ↦ (2 : ℝ) ^ (e + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
  exact hpow.atTop_add tendsto_const_nhds

/-- Counterexample at $p = 2$: $c(2^e)$ does not converge to $2 / (2 - 2)$ (or any finite real
limit). -/
theorem not_tendsto_center_two_pow_div_sub_two :
    ¬ Tendsto (fun e : ℕ ↦ (center (2 ^ e) : ℝ)) atTop (𝓝 ((2 : ℝ) / ((2 : ℝ) - 2))) :=
  not_tendsto_nhds_of_tendsto_atTop tendsto_center_two_pow_atTop _

/-- If $m$ is deficient and $p, q$ are primes coprime to $m$ with $c(m) < p < q$, then
$c(m q) < c(m p)$. -/
theorem center_mul_lt_of_lt {m p q : ℕ} (hm : m.Deficient) (hp : p.Prime) (hq : q.Prime)
    (hcop_p : m.Coprime p) (hcop_q : m.Coprime q) (hcm : center m < (p : ℚ)) (hpq : p < q) :
    center (m * q) < center (m * p) := by
  have hmp_def : (m * p).Deficient := (deficient_mul_prime_iff hm hp hcop_p).mpr hcm
  have hmq_def : (m * q).Deficient :=
    (deficient_mul_prime_iff hm hq hcop_q).mpr (hcm.trans (Nat.cast_lt.mpr hpq))
  have hd_mp : (0 : ℚ) < (deficiency (m * p) : ℚ) :=
    Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hmp_def)
  have hd_mq : (0 : ℚ) < (deficiency (m * q) : ℚ) :=
    Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hmq_def)
  have hσm_pos : (0 : ℚ) < (σ 1 m : ℚ) :=
    Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 m hm.pos.ne')
  have hdm_pos : (0 : ℚ) < (deficiency m : ℚ) :=
    Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)
  have hσ_mp : (σ 1 (m * p) : ℚ) = (σ 1 m : ℚ) * ((p : ℚ) + 1) := by
    have hsp : σ 1 p = p + 1 := by
      rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      simp [Finset.sum_range_succ, add_comm]
    rw [hcop_p.sigma_one_mul, hsp]; push_cast; ring
  have hσ_mq : (σ 1 (m * q) : ℚ) = (σ 1 m : ℚ) * ((q : ℚ) + 1) := by
    have hsq : σ 1 q = q + 1 := by
      rw [← pow_one q, ArithmeticFunction.sigma_one_apply_prime_pow hq]
      simp [Finset.sum_range_succ, add_comm]
    rw [hcop_q.sigma_one_mul, hsq]; push_cast; ring
  have hd_mp_eq : (deficiency (m * p) : ℚ) = (deficiency m : ℚ) * (p : ℚ) - (σ 1 m : ℚ) := by
    have h := deficiency_mul_prime_pow (e := 1) le_rfl hp hcop_p
    simp only [pow_one, Nat.sub_self, pow_zero, ArithmeticFunction.sigma_one, Nat.cast_one,
      mul_one] at h
    exact_mod_cast h
  have hd_mq_eq : (deficiency (m * q) : ℚ) = (deficiency m : ℚ) * (q : ℚ) - (σ 1 m : ℚ) := by
    have h := deficiency_mul_prime_pow (e := 1) le_rfl hq hcop_q
    simp only [pow_one, Nat.sub_self, pow_zero, ArithmeticFunction.sigma_one, Nat.cast_one,
      mul_one] at h
    exact_mod_cast h
  rw [center_eq_div_deficiency, center_eq_div_deficiency, div_lt_div_iff₀ hd_mq hd_mp,
    hσ_mp, hσ_mq, hd_mp_eq, hd_mq_eq]
  have hpq_q : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq
  have hdiff : ((σ 1 m : ℚ) * ((p : ℚ) + 1)) * ((deficiency m : ℚ) * (q : ℚ) - (σ 1 m : ℚ)) -
      ((σ 1 m : ℚ) * ((q : ℚ) + 1)) * ((deficiency m : ℚ) * (p : ℚ) - (σ 1 m : ℚ)) =
      (σ 1 m : ℚ) * ((deficiency m : ℚ) + (σ 1 m : ℚ)) * ((q : ℚ) - (p : ℚ)) := by ring
  have hpos : 0 < (σ 1 m : ℚ) * ((deficiency m : ℚ) + (σ 1 m : ℚ)) * ((q : ℚ) - (p : ℚ)) := by
    have hsum : 0 < (deficiency m : ℚ) + (σ 1 m : ℚ) := by linarith
    have hqp : 0 < (q : ℚ) - (p : ℚ) := by linarith
    positivity
  linarith

end CoprimePrimePowerAndCenter

end Papers.arxiv_1802_07178
