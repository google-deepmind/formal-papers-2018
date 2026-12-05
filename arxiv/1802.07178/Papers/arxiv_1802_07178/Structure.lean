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

public import Papers.arxiv_1802_07178.Basic

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.ExactDivisor
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Structure Theorems for Primitive Abundant Numbers

This module formalizes the coprime and repeating-prime structure theorems for primitive abundant
numbers (Section 2.1 and Section 2.2) of Amato, Hasler, Melfi, and Parton, *Primitive abundant
and weird numbers with many prime factors*, `arXiv:1802.07178v2`, together with the concrete
examples and Section 2 formalization-note witnesses.

## Main declarations

- Prime quotient center identities: `Papers.arxiv_1802_07178.center_div_prime_eq`,
  `Papers.arxiv_1802_07178.center_div_prime_eq_int_form`.
- Coprime structure theorems: `Papers.arxiv_1802_07178.primitiveAbundant_mul_prime_pow_iff`,
  `Papers.arxiv_1802_07178.primitiveAbundant_mul_prime_of_ge_sigma_sub_one`,
  `Papers.arxiv_1802_07178.primitiveAbundant_mul_prime_of_squarefree`.
- Repeating prime-factor theorems: `Papers.arxiv_1802_07178.abundant_mul_prime_of_dvd_iff`,
  `Papers.arxiv_1802_07178.perfect_mul_prime_of_dvd_iff`,
  `Papers.arxiv_1802_07178.deficient_mul_prime_of_dvd_iff`,
  `Papers.arxiv_1802_07178.primitiveAbundant_mul_prime_of_dvd_iff`.
- Concrete examples and formalization-note witnesses:
  `Papers.arxiv_1802_07178.not_primitiveAbundant_thirty`,
  `Papers.arxiv_1802_07178.not_primitiveAbundant_two_sq_five_seven_103`,
  `Papers.arxiv_1802_07178.primitiveAbundant_three_sq_five_seven_103`,
  `Papers.arxiv_1802_07178.erratum_110_deficient_and_1430_primitiveAbundant`,
  `Papers.arxiv_1802_07178.primitiveAbundant_two_seven_eleven_thirteen`,
  `Papers.arxiv_1802_07178.not_primitiveAbundant_fifty_six`,
  `Papers.arxiv_1802_07178.primitiveAbundant_eighty_eight`,
  `Papers.arxiv_1802_07178.deficient_two_mul_five_sq`,
  `Papers.arxiv_1802_07178.abundant_ex_sixty_one`.

## Source correspondence

`main.tex` (`arXiv:1802.07178v2`, Section 2):
- Equations (2)–(3): `center_div_prime_eq`, `center_div_prime_eq_int_form`.
- Theorem 2.8: `primitiveAbundant_mul_prime_pow_iff`.
- Corollary 2.9: `primitiveAbundant_mul_prime_of_ge_sigma_sub_one`.
- Remark 2.10: `not_primitiveAbundant_fifty_six`, `primitiveAbundant_eighty_eight`.
- Corollary 2.11: `primitiveAbundant_mul_prime_of_squarefree`.
- Proposition 2.12: `abundant_mul_prime_of_dvd_iff`, `perfect_mul_prime_of_dvd_iff`,
  `deficient_mul_prime_of_dvd_iff`.
- Theorem 2.14: `primitiveAbundant_mul_prime_of_dvd_iff`.
- Section 2 text examples (including Example 2.13): `not_primitiveAbundant_thirty`,
  `not_primitiveAbundant_two_sq_five_seven_103`, `primitiveAbundant_three_sq_five_seven_103`,
  `erratum_110_deficient_and_1430_primitiveAbundant`,
  `primitiveAbundant_two_seven_eleven_thirteen`, `deficient_two_mul_five_sq`,
  `abundant_ex_sixty_one`.

## Formalization notes

1. After Proposition 2.4, $2 \cdot 5 \cdot 11 = 110$ is described as abundant and
   $2 \cdot 5 \cdot 11 \cdot 13 = 1430$ as not primitive abundant; in fact $110$ is deficient
   ($\sigma_1(110) = 216 < 220$) and $1430$ is primitive abundant
   (`erratum_110_deficient_and_1430_primitiveAbundant`).
2. In Remark 2.10, $8 \cdot 7 = 56$ is not primitive abundant because its proper
   divisor $28$ is perfect (`not_primitiveAbundant_fifty_six`). Replacing $p = 7$ by $p = 11$
   gives a valid witness $8 \cdot 11 = 88$ with $11 < \sigma_1(8) - 1 = 14$
   (`primitiveAbundant_eighty_eight`).
-/

public section

namespace Papers.arxiv_1802_07178

open Finset Nat
open scoped ArithmeticFunction.sigma
open scoped Papers.arxiv_1802_07178

section StructureTheoremCoprime

private theorem prime_mul_sigma_one_div_prime_eq {m q : ℕ} (hq : q ∈ m.primeFactors) :
    q * σ 1 (m / q) = σ 1 m - σ 1 m / σ 1 (q ^ m.factorization q) := by
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  set α := m.factorization q
  have hα : 1 ≤ α :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization m ▸ hq))
  have hexact : TauCeti.Nat.IsExactDivisor (q ^ α) m := TauCeti.Nat.isExactDivisor_primePow
  set r := m / q ^ α
  have hcop_qr : (q ^ α).Coprime r := hexact.coprime
  have hcop_prev : (q ^ (α - 1)).Coprime r :=
    ((Nat.coprime_pow_left_iff hα q r).mp hcop_qr).pow_left (α - 1)
  have hm_eq : m = q ^ α * r := (Nat.mul_div_cancel' hexact.dvd).symm
  have hmq_eq : m / q = q ^ (α - 1) * r := by
    have hα_eq : α = α - 1 + 1 := by omega
    conv_lhs =>
      rw [hm_eq, hα_eq, pow_succ, mul_assoc, mul_comm q r, ← mul_assoc,
        Nat.mul_div_cancel _ hq_pr.pos]
  have hσ_rec : σ 1 (q ^ α) = q * σ 1 (q ^ (α - 1)) + 1 := by
    have hα_eq : α = α - 1 + 1 := by omega
    conv_lhs => rw [hα_eq, ArithmeticFunction.sigma_prime_pow_succ hq_pr (α - 1), pow_one]
  have hσ_m : σ 1 m = σ 1 (q ^ α) * σ 1 r := by rw [hm_eq, hcop_qr.sigma_one_mul]
  have hσ_mq : σ 1 (m / q) = σ 1 (q ^ (α - 1)) * σ 1 r := by
    rw [hmq_eq, hcop_prev.sigma_one_mul]
  have hσa_pos : 0 < σ 1 (q ^ α) := ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq_pr.ne_zero)
  have hdiv : σ 1 m / σ 1 (q ^ α) = σ 1 r := by
    rw [hσ_m, Nat.mul_div_cancel_left _ hσa_pos]
  rw [hdiv, hσ_m, hσ_mq, hσ_rec, add_mul, one_mul, Nat.add_sub_cancel, mul_assoc]

/-- Center of a prime quotient $m / q$ ($q \in m.\mathrm{primeFactors}$, $\alpha = v_q(m)$) for
deficient $m$: $c(m / q) = \sigma_1(m) / (d(m) + 2 m / (\sigma_1(q^\alpha) - 1))$. -/
theorem center_div_prime_eq {m q : ℕ} (hm : m.Deficient) (hq : q ∈ m.primeFactors) :
    center (m / q) =
      (σ 1 m : ℚ) /
        ((deficiency m : ℚ) + 2 * (m : ℚ) / ((σ 1 (q ^ m.factorization q) : ℚ) - 1)) := by
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  set α := m.factorization q
  have hα : 1 ≤ α :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization m ▸ hq))
  have hσ_rec : σ 1 (q ^ α) = q * σ 1 (q ^ (α - 1)) + 1 := by
    have hα_eq : α = α - 1 + 1 := by omega
    conv_lhs => rw [hα_eq, ArithmeticFunction.sigma_prime_pow_succ hq_pr (α - 1), pow_one]
  have hσ_dvd : σ 1 (q ^ α) ∣ σ 1 m := sigma_one_prime_pow_factorization_dvd hq
  have hmul := prime_mul_sigma_one_div_prime_eq hq
  have hle : σ 1 m / σ 1 (q ^ α) ≤ σ 1 m := Nat.div_le_self _ _
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pr.ne_zero
  have hσa_ne : (σ 1 (q ^ α) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq_pr.ne_zero)).ne'
  have hσsub_pos : (0 : ℚ) < (σ 1 (q ^ α) : ℚ) - 1 := by
    have : (σ 1 (q ^ α) : ℚ) = (q : ℚ) * (σ 1 (q ^ (α - 1)) : ℚ) + 1 := by exact_mod_cast hσ_rec
    have h1 : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pr.pos
    have h2 : (0 : ℚ) < (σ 1 (q ^ (α - 1)) : ℚ) :=
      Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq_pr.ne_zero))
    nlinarith
  have hσ_mq_q : (σ 1 (m / q) : ℚ) =
      ((σ 1 m : ℚ) - (σ 1 m : ℚ) / (σ 1 (q ^ α) : ℚ)) / (q : ℚ) := by
    have hq_cast : (q : ℚ) * (σ 1 (m / q) : ℚ) =
        (σ 1 m : ℚ) - ((σ 1 m / σ 1 (q ^ α) : ℕ) : ℚ) := by
      have : ((q * σ 1 (m / q) : ℕ) : ℚ) = ((σ 1 m - σ 1 m / σ 1 (q ^ α) : ℕ) : ℚ) := by
        exact_mod_cast hmul
      rwa [Nat.cast_mul, Nat.cast_sub hle] at this
    rw [Nat.cast_div hσ_dvd hσa_ne] at hq_cast
    exact eq_div_of_mul_eq hq_ne (by linarith)
  have hmq_cast : ((m / q : ℕ) : ℚ) = (m : ℚ) / (q : ℚ) :=
    Nat.cast_div (dvd_of_mem_primeFactors hq) hq_ne
  have hm_def_q : (deficiency m : ℚ) = 2 * (m : ℚ) - (σ 1 m : ℚ) := by
    rw [deficiency_def]; push_cast; rfl
  have hmq_def : (m / q).Deficient := deficient_div_of_dvd hm (dvd_of_mem_primeFactors hq) hq_pr.pos
  have hden_mq : 2 * ((m / q : ℕ) : ℚ) - (σ 1 (m / q) : ℚ) ≠ 0 := by
    have : (σ 1 (m / q) : ℚ) < 2 * ((m / q : ℕ) : ℚ) := by
      exact_mod_cast deficient_iff_sigma_one_lt_two_mul.mp hmq_def
    linarith
  have hden_rhs : 2 * (m : ℚ) - (σ 1 m : ℚ) + 2 * (m : ℚ) / ((σ 1 (q ^ α) : ℚ) - 1) ≠ 0 := by
    have hdm : (0 : ℚ) < 2 * (m : ℚ) - (σ 1 m : ℚ) := by
      have : (σ 1 m : ℚ) < 2 * (m : ℚ) := by exact_mod_cast deficient_iff_sigma_one_lt_two_mul.mp hm
      linarith
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm.pos
    have hterm : (0 : ℚ) < 2 * (m : ℚ) / ((σ 1 (q ^ α) : ℚ) - 1) := by positivity
    linarith
  rw [center_def, hmq_cast, hσ_mq_q, hm_def_q]
  have hσsub_ne : (σ 1 (q ^ α) : ℚ) - 1 ≠ 0 := hσsub_pos.ne'
  rw [hmq_cast, hσ_mq_q] at hden_mq
  field_simp [hq_ne, hσa_ne, hσsub_ne, hden_mq, hden_rhs]
  ring

/-- Integer-arithmetic variant of `center_div_prime_eq` for $q \in m.\mathrm{primeFactors}$:
$c(m / q) = (\sigma_1(m) - \sigma_1(m) / \sigma_1(q^\alpha)) /
(d(m) + \sigma_1(m) / \sigma_1(q^\alpha))$, where the division $\sigma_1(m) / \sigma_1(q^\alpha)$
is exact in $\mathbb{N}$. -/
theorem center_div_prime_eq_int_form {m q : ℕ} (hq : q ∈ m.primeFactors) :
    center (m / q) =
      ((σ 1 m - σ 1 m / σ 1 (q ^ m.factorization q) : ℕ) : ℚ) /
        ((deficiency m + (σ 1 m / σ 1 (q ^ m.factorization q) : ℕ) : ℤ) : ℚ) := by
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pr.ne_zero
  have hmul := prime_mul_sigma_one_div_prime_eq hq
  have hle : σ 1 m / σ 1 (q ^ m.factorization q) ≤ σ 1 m := Nat.div_le_self _ _
  have hnum : (q : ℚ) * (σ 1 (m / q) : ℚ) =
      ((σ 1 m - σ 1 m / σ 1 (q ^ m.factorization q) : ℕ) : ℚ) := by
    exact_mod_cast hmul
  have hmq_cast : (q : ℚ) * ((m / q : ℕ) : ℚ) = (m : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' (dvd_of_mem_primeFactors hq)
  have hden : (q : ℚ) * (2 * ((m / q : ℕ) : ℚ) - (σ 1 (m / q) : ℚ)) =
      ((deficiency m + (σ 1 m / σ 1 (q ^ m.factorization q) : ℕ) : ℤ) : ℚ) := by
    rw [mul_sub, show (q : ℚ) * (2 * ((m / q : ℕ) : ℚ)) = 2 * ((q : ℚ) * ((m / q : ℕ) : ℚ)) by
      ring, hmq_cast, hnum, Nat.cast_sub hle, Int.cast_add, Int.cast_natCast, deficiency_def]
    push_cast; ring
  rw [center_def, ← hnum, ← hden, mul_div_mul_left _ _ hq_ne]

/-- Structure Theorem for primitive abundant numbers (coprime prime power): for deficient $m$,
$e \ge 1$, and prime $p$ with $\gcd(m, p) = 1$, $m p^e$ is primitive abundant iff
$p^e / \sigma_1(p^{e-1}) < c(m)$,
$\sigma_1(m) / (d(m) + 2 m / (\sigma_1(q^{v_q(m)}) - 1)) < p^e / \sigma_1(p^{e-1})$ for every
$q \in m.\mathrm{primeFactors}$, and either $e = 1$ or
$c(m) < p^{e-1} / \sigma_1(p^{e-2})$. -/
theorem primitiveAbundant_mul_prime_pow_iff {m p e : ℕ} (hm : m.Deficient) (he : 1 ≤ e)
    (hp : p.Prime) (hcop : m.Coprime p) :
    PrimitiveAbundant (m * p ^ e) ↔
      (p ^ e : ℚ) / (σ 1 (p ^ (e - 1)) : ℚ) < center m ∧
      (∀ q ∈ m.primeFactors,
        (σ 1 m : ℚ) /
          ((deficiency m : ℚ) + 2 * (m : ℚ) / ((σ 1 (q ^ m.factorization q) : ℚ) - 1)) <
          (p ^ e : ℚ) / (σ 1 (p ^ (e - 1)) : ℚ)) ∧
      (e = 1 ∨ center m < (p ^ (e - 1) : ℚ) / (σ 1 (p ^ (e - 2)) : ℚ)) := by
  rw [primitiveAbundant_iff_forall_prime_dvd_deficient, abundant_mul_prime_pow_iff hm he hp hcop]
  refine and_congr_right fun _ ↦ ?_
  have hdiv_p : m * p ^ e / p = m * p ^ (e - 1) := by
    have heq : e = e - 1 + 1 := by omega
    conv_lhs => rw [heq, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
  have hdiv_q : ∀ q ∈ m.primeFactors, m * p ^ e / q = m / q * p ^ e := fun q hq ↦
    (Nat.div_mul_right_comm (dvd_of_mem_primeFactors hq) _).symm
  have hq_iff : ∀ q ∈ m.primeFactors, (m * p ^ e / q).Deficient ↔
      (σ 1 m : ℚ) /
        ((deficiency m : ℚ) + 2 * (m : ℚ) / ((σ 1 (q ^ m.factorization q) : ℚ) - 1)) <
        (p ^ e : ℚ) / (σ 1 (p ^ (e - 1)) : ℚ) := fun q hq ↦ by
    have hq_pr : q.Prime := prime_of_mem_primeFactors hq
    have hmq_def : (m / q).Deficient :=
      deficient_div_of_dvd hm (dvd_of_mem_primeFactors hq) hq_pr.pos
    have hmq_cop : (m / q).Coprime p :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (dvd_of_mem_primeFactors hq))
    rw [hdiv_q q hq, deficient_mul_prime_pow_iff hmq_def he hp hmq_cop, center_div_prime_eq hm hq]
  have hp_iff : (m * p ^ e / p).Deficient ↔
      e = 1 ∨ center m < (p ^ (e - 1) : ℚ) / (σ 1 (p ^ (e - 2)) : ℚ) := by
    rw [hdiv_p]
    rcases eq_or_lt_of_le he with rfl | hlt
    · simpa using hm
    · have he1 : 1 ≤ e - 1 := by omega
      have hne : e ≠ 1 := by omega
      rw [deficient_mul_prime_pow_iff hm he1 hp hcop, show e - 1 - 1 = e - 2 by omega]
      simp [hne]
  constructor
  · intro h
    refine ⟨fun q hq ↦ (hq_iff q hq).mp (h q (prime_of_mem_primeFactors hq)
      ((dvd_of_mem_primeFactors hq).trans (dvd_mul_right m _))),
      hp_iff.mp (h p hp (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m))⟩
  · rintro ⟨hq_all, hp_cond⟩ q hq hqdvd
    rcases hq.dvd_mul.mp hqdvd with hqm | hqp
    · exact (hq_iff q (mem_primeFactors.mpr ⟨hq, hqm, hm.pos.ne'⟩)).mpr
        (hq_all q (mem_primeFactors.mpr ⟨hq, hqm, hm.pos.ne'⟩))
    · have heq : q = p := (prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
      exact heq ▸ hp_iff.mpr hp_cond

/-- Sufficient condition for $m p$ to be primitive abundant: $m$ deficient, $p$ prime coprime
to $m$, $p < c(m)$, and $p \ge \sigma_1(q^{v_q(m)}) - 1$ for every
$q \in m.\mathrm{primeFactors}$. -/
theorem primitiveAbundant_mul_prime_of_ge_sigma_sub_one {m p : ℕ} (hm : m.Deficient)
    (hp : p.Prime) (hcop : m.Coprime p) (hlt : (p : ℚ) < center m)
    (hge : ∀ q ∈ m.primeFactors, σ 1 (q ^ m.factorization q) - 1 ≤ p) :
    PrimitiveAbundant (m * p) := by
  have h1 : PrimitiveAbundant (m * p ^ 1) := by
    rw [primitiveAbundant_mul_prime_pow_iff hm le_rfl hp hcop]
    refine ⟨by simpa using hlt, fun q hq ↦ ?_, Or.inl rfl⟩
    simp only [pow_one, Nat.sub_self, pow_zero, ArithmeticFunction.sigma_one, Nat.cast_one, div_one]
    have hq_pr : q.Prime := prime_of_mem_primeFactors hq
    set α := m.factorization q
    have hα : 1 ≤ α :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization m ▸ hq))
    have hσ_gt1 : 1 < σ 1 (q ^ α) := by
      have hα_eq : α = α - 1 + 1 := by omega
      rw [hα_eq, ArithmeticFunction.sigma_prime_pow_succ hq_pr (α - 1), pow_one]
      have : 0 < q * σ 1 (q ^ (α - 1)) :=
        mul_pos hq_pr.pos (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq_pr.ne_zero))
      omega
    have hsub_pos : (0 : ℚ) < (σ 1 (q ^ α) : ℚ) - 1 := by
      have : (1 : ℚ) < (σ 1 (q ^ α) : ℚ) := Nat.one_lt_cast.mpr hσ_gt1
      linarith
    have hdm_pos : (0 : ℚ) < (deficiency m : ℚ) :=
      Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm.pos
    have hσ_eq : (σ 1 m : ℚ) = 2 * (m : ℚ) - (deficiency m : ℚ) := by
      rw [deficiency_def]; push_cast; ring
    have hden_pos : (0 : ℚ) < (deficiency m : ℚ) + 2 * (m : ℚ) / ((σ 1 (q ^ α) : ℚ) - 1) := by
      have : (0 : ℚ) < 2 * (m : ℚ) / ((σ 1 (q ^ α) : ℚ) - 1) := by positivity
      linarith
    have hlt_sub : (σ 1 m : ℚ) /
        ((deficiency m : ℚ) + 2 * (m : ℚ) / ((σ 1 (q ^ α) : ℚ) - 1)) <
        (σ 1 (q ^ α) : ℚ) - 1 := by
      rw [div_lt_iff₀ hden_pos, mul_add, mul_div_cancel₀ _ hsub_pos.ne', hσ_eq]
      nlinarith
    have hle_p : (σ 1 (q ^ α) : ℚ) - 1 ≤ (p : ℚ) := by
      have hnat : ((σ 1 (q ^ α) - 1 : ℕ) : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr (hge q hq)
      rwa [Nat.cast_sub hσ_gt1.le, Nat.cast_one] at hnat
    exact hlt_sub.trans_le hle_p
  simpa using h1

/-- If $m$ is squarefree and deficient, $p$ is a prime strictly larger than every prime factor of
$m$, and $m p$ is abundant, then $m p$ is primitive abundant. -/
theorem primitiveAbundant_mul_prime_of_squarefree {m p : ℕ} (hm : m.Deficient)
    (hsf : Squarefree m) (hp : p.Prime) (hgt : ∀ q ∈ m.primeFactors, q < p)
    (hab : (m * p).Abundant) : PrimitiveAbundant (m * p) := by
  have hcop : m.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    exact lt_irrefl p (hgt p (mem_primeFactors.mpr ⟨hp, hdvd, hm.pos.ne'⟩))
  refine primitiveAbundant_mul_prime_of_ge_sigma_sub_one hm hp hcop
    ((abundant_mul_prime_iff hm hp hcop).mp hab) fun q hq ↦ ?_
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  have hfac_pos : 1 ≤ m.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization m ▸ hq))
  have hfac_lt : m.factorization q < 2 := by
    by_contra! hle
    have hsq : q * q ∣ m := by
      rw [← sq]
      exact (pow_dvd_pow q hle).trans (ordProj_dvd m q)
    exact hq_pr.prime.not_isUnit (hsf q hsq)
  have hfac_eq : m.factorization q = 1 := by omega
  have hσ_q : σ 1 (q ^ m.factorization q) = q + 1 := by
    rw [hfac_eq, pow_one, ← pow_one q, ArithmeticFunction.sigma_one_apply_prime_pow hq_pr]
    simp [Finset.sum_range_succ, add_comm]
  rw [hσ_q, Nat.add_sub_cancel]
  exact (hgt q hq).le

end StructureTheoremCoprime

section RepeatingPrimeFactor

private theorem deficiency_mul_prime_of_dvd_rat {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hm0 : m ≠ 0) :
    (deficiency (m * p) : ℚ) =
      (deficiency m : ℚ) * (p : ℚ) - (σ 1 m : ℚ) / (σ 1 (p ^ m.factorization p) : ℚ) := by
  set α := m.factorization p
  have hp_mem : p ∈ m.primeFactors := mem_primeFactors.mpr ⟨hp, hpm, hm0⟩
  have hσ_dvd : σ 1 (p ^ α) ∣ σ 1 m := sigma_one_prime_pow_factorization_dvd hp_mem
  have hexact : TauCeti.Nat.IsExactDivisor (p ^ α) m := TauCeti.Nat.isExactDivisor_primePow
  set r := m / p ^ α
  have hcop : (p ^ α).Coprime r := hexact.coprime
  have hcop_succ : (p ^ (α + 1)).Coprime r := by
    have hp_cop : p.Coprime r := by
      have hα : 1 ≤ α :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization m ▸ hp_mem))
      exact (Nat.coprime_pow_left_iff hα p r).mp hcop
    exact hp_cop.pow_left (α + 1)
  have hm_eq : m = p ^ α * r := (Nat.mul_div_cancel' hexact.dvd).symm
  have hmp_eq : m * p = p ^ (α + 1) * r := by rw [hm_eq, pow_succ]; ring
  have hσ_m : σ 1 m = σ 1 (p ^ α) * σ 1 r := by rw [hm_eq, hcop.sigma_one_mul]
  have hσ_mp : σ 1 (m * p) = p * σ 1 m + σ 1 r := by
    rw [hmp_eq, hcop_succ.sigma_one_mul, ArithmeticFunction.sigma_prime_pow_succ hp α, pow_one,
      add_mul, one_mul, mul_assoc, hσ_m]
  have hσa_pos : 0 < σ 1 (p ^ α) := ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)
  have hσr_eq : σ 1 r = σ 1 m / σ 1 (p ^ α) := by
    rw [hσ_m, Nat.mul_div_cancel_left _ hσa_pos]
  have hσa_ne : (σ 1 (p ^ α) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hσa_pos.ne'
  have hσr_q : (σ 1 r : ℚ) = (σ 1 m : ℚ) / (σ 1 (p ^ α) : ℚ) := by
    rw [hσr_eq, Nat.cast_div hσ_dvd hσa_ne]
  rw [deficiency_def, deficiency_def, hσ_mp]
  push_cast
  rw [hσr_q]
  ring

/-- Criterion for $m p$ to be abundant when $m$ is deficient and $p$ is a prime dividing $m$:
$m p$ is abundant iff $p \sigma_1(p^{v_p(m)}) < c(m)$. -/
theorem abundant_mul_prime_of_dvd_iff {m p : ℕ} (hm : m.Deficient) (hp : p.Prime) (hpm : p ∣ m) :
    (m * p).Abundant ↔ (p : ℚ) * (σ 1 (p ^ m.factorization p) : ℚ) < center m := by
  have hd_pos : (0 : ℚ) < (deficiency m : ℚ) :=
    Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)
  have hσa_pos : (0 : ℚ) < (σ 1 (p ^ m.factorization p) : ℚ) :=
    Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))
  rw [← abundance_pos_iff_abundant, abundance_eq_neg_deficiency,
    show 0 < -deficiency (m * p) ↔ (deficiency (m * p) : ℚ) < 0 by
      constructor <;> intro h
      · have : deficiency (m * p) < 0 := by omega
        exact_mod_cast this
      · have : deficiency (m * p) < 0 := by exact_mod_cast h
        omega,
    deficiency_mul_prime_of_dvd_rat hp hpm hm.pos.ne', center_eq_div_deficiency,
    lt_div_iff₀ hd_pos, sub_lt_zero, lt_div_iff₀ hσa_pos]
  constructor <;> intro h <;> linarith

/-- Criterion for $m p$ to be perfect when $m$ is deficient and $p$ is a prime dividing $m$:
$m p$ is perfect iff $p \sigma_1(p^{v_p(m)}) = c(m)$. -/
theorem perfect_mul_prime_of_dvd_iff {m p : ℕ} (hm : m.Deficient) (hp : p.Prime) (hpm : p ∣ m) :
    (m * p).Perfect ↔ (p : ℚ) * (σ 1 (p ^ m.factorization p) : ℚ) = center m := by
  have hpos : 0 < m * p := mul_pos hm.pos hp.pos
  have hd_ne : (deficiency m : ℚ) ≠ 0 :=
    (Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)).ne'
  have hσa_ne : (σ 1 (p ^ m.factorization p) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))).ne'
  rw [← deficiency_eq_zero_iff_perfect hpos,
    show deficiency (m * p) = 0 ↔ (deficiency (m * p) : ℚ) = 0 by exact_mod_cast Iff.rfl,
    deficiency_mul_prime_of_dvd_rat hp hpm hm.pos.ne', center_eq_div_deficiency,
    eq_div_iff hd_ne, sub_eq_zero, eq_div_iff hσa_ne]
  constructor <;> intro h <;> linarith

/-- Criterion for $m p$ to be deficient when $m$ is deficient and $p$ is a prime dividing $m$:
$m p$ is deficient iff $c(m) < p \sigma_1(p^{v_p(m)})$. -/
theorem deficient_mul_prime_of_dvd_iff {m p : ℕ} (hm : m.Deficient) (hp : p.Prime) (hpm : p ∣ m) :
    (m * p).Deficient ↔ center m < (p : ℚ) * (σ 1 (p ^ m.factorization p) : ℚ) := by
  have hd_pos : (0 : ℚ) < (deficiency m : ℚ) :=
    Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)
  have hσa_pos : (0 : ℚ) < (σ 1 (p ^ m.factorization p) : ℚ) :=
    Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero))
  rw [← deficiency_pos_iff_deficient,
    show 0 < deficiency (m * p) ↔ (0 : ℚ) < (deficiency (m * p) : ℚ) by exact_mod_cast Iff.rfl,
    deficiency_mul_prime_of_dvd_rat hp hpm hm.pos.ne', center_eq_div_deficiency,
    div_lt_iff₀ hd_pos, sub_pos, div_lt_iff₀ hσa_pos]
  constructor <;> intro h <;> linarith

/-- Structure Theorem for primitive abundant numbers (repeating an existing prime factor):
for deficient $m$ and a prime $p \mid m$, $m p$ is primitive abundant iff
$p \sigma_1(p^{v_p(m)}) < c(m)$ and
$\sigma_1(m) / (d(m) + 2 m / (\sigma_1(q^{v_q(m)}) - 1)) < p \sigma_1(p^{v_p(m)})$
for every $q \in m.\mathrm{primeFactors}$ with $q \ne p$. -/
theorem primitiveAbundant_mul_prime_of_dvd_iff {m p : ℕ} (hm : m.Deficient) (hp : p.Prime)
    (hpm : p ∣ m) :
    PrimitiveAbundant (m * p) ↔
      (p : ℚ) * (σ 1 (p ^ m.factorization p) : ℚ) < center m ∧
      ∀ q ∈ m.primeFactors, q ≠ p →
        (σ 1 m : ℚ) /
          ((deficiency m : ℚ) + 2 * (m : ℚ) / ((σ 1 (q ^ m.factorization q) : ℚ) - 1)) <
          (p : ℚ) * (σ 1 (p ^ m.factorization p) : ℚ) := by
  rw [primitiveAbundant_iff_forall_prime_dvd_deficient, abundant_mul_prime_of_dvd_iff hm hp hpm]
  refine and_congr_right fun _ ↦ ?_
  have hq_iff : ∀ q ∈ m.primeFactors, q ≠ p →
      ((m * p / q).Deficient ↔
        (σ 1 m : ℚ) /
          ((deficiency m : ℚ) + 2 * (m : ℚ) / ((σ 1 (q ^ m.factorization q) : ℚ) - 1)) <
          (p : ℚ) * (σ 1 (p ^ m.factorization p) : ℚ)) := fun q hq hqp ↦ by
    have hq_pr : q.Prime := prime_of_mem_primeFactors hq
    have hqm : q ∣ m := dvd_of_mem_primeFactors hq
    have hmq_def : (m / q).Deficient := deficient_div_of_dvd hm hqm hq_pr.pos
    have hp_dvd_mq : p ∣ m / q := by
      have hcop : p.Coprime q := (hp.coprime_iff_not_dvd.mpr fun h ↦
        hqp ((prime_dvd_prime_iff_eq hp hq_pr).mp h).symm)
      have h1 : p ∣ m / q * q := by rwa [Nat.div_mul_cancel hqm]
      exact (hcop.dvd_of_dvd_mul_right h1)
    have hfac_eq : (m / q).factorization p = m.factorization p := by
      rw [factorization_div hqm, Finsupp.tsub_apply, hq_pr.factorization,
        Finsupp.single_eq_of_ne hqp.symm, Nat.sub_zero]
    rw [(Nat.div_mul_right_comm hqm p).symm, deficient_mul_prime_of_dvd_iff hmq_def hp hp_dvd_mq,
      hfac_eq, center_div_prime_eq hm hq]
  constructor
  · intro h q hq hqp
    exact (hq_iff q hq hqp).mp
      (h q (prime_of_mem_primeFactors hq) ((dvd_of_mem_primeFactors hq).trans (dvd_mul_right m p)))
  · intro h q hq hqdvd
    rcases eq_or_ne q p with rfl | hqp
    · rwa [Nat.mul_div_cancel _ hp.pos]
    · have hqm : q ∣ m := by
        rcases hq.dvd_mul.mp hqdvd with h1 | h2
        · exact h1
        · exact absurd ((prime_dvd_prime_iff_eq hq hp).mp h2) hqp
      have hq_mem : q ∈ m.primeFactors := mem_primeFactors.mpr ⟨hq, hqm, hm.pos.ne'⟩
      exact (hq_iff q hq_mem hqp).mpr (h q hq_mem hqp)

end RepeatingPrimeFactor

section ConcreteExamples

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

/-- $30 = 2 \cdot 3 \cdot 5$ is not primitive abundant because its proper divisor $6$ is perfect. -/
theorem not_primitiveAbundant_thirty : ¬ PrimitiveAbundant 30 := by
  intro h
  have h6_mem : 6 ∈ (30 : ℕ).properDivisors := by decide
  have h6_perf : (6 : ℕ).Perfect := by decide
  exact (perfect_nonDeficient h6_perf).not_deficient (h.deficient_of_mem_properDivisors h6_mem)

/-- $2^2 \cdot 5 \cdot 7 \cdot 103$ is not primitive abundant because $2 \cdot 5 \cdot 7 = 70$
is abundant. -/
theorem not_primitiveAbundant_two_sq_five_seven_103 :
    ¬ PrimitiveAbundant (2 ^ 2 * 5 * 7 * 103) := by
  intro h
  have h70_mem : 70 ∈ (2 ^ 2 * 5 * 7 * 103 : ℕ).properDivisors := by
    rw [mem_properDivisors]
    exact ⟨⟨2 * 103, by ring⟩, by norm_num⟩
  have h70_ab : (70 : ℕ).Abundant := by decide
  exact (abundant_nonDeficient h70_ab).not_deficient (h.deficient_of_mem_properDivisors h70_mem)

/-- $3^2 \cdot 5 \cdot 7 \cdot 103 = 32445$ is primitive abundant. -/
theorem primitiveAbundant_three_sq_five_seven_103 :
    PrimitiveAbundant (3 ^ 2 * 5 * 7 * 103) := by
  have h3 : Nat.Prime 3 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h103 : Nat.Prime 103 := by norm_num
  have hσ9 : σ 1 (3 ^ 2) = 13 := by decide
  have hσ_tot : σ 1 (3 ^ 2 * 5 * 7 * 103) = 13 * 6 * 8 * 104 := by
    rw [(by decide : Nat.Coprime (3 ^ 2 * 5 * 7) 103).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 2 * 5) 7).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 2) 5).sigma_one_mul, hσ9,
      sigma_one_prime h5, sigma_one_prime h7, sigma_one_prime h103]
  refine primitiveAbundant_of_forall_prime_dvd_deficient
    (by rw [abundant_iff_two_mul_lt_sigma_one, hσ_tot]; norm_num) fun p hp hdvd ↦ ?_
  have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 103 := by
    rcases hp.dvd_mul.mp hdvd with h1 | h103'
    · rcases hp.dvd_mul.mp h1 with h2 | h7'
      · rcases hp.dvd_mul.mp h2 with h3' | h5'
        · exact Or.inl ((prime_dvd_prime_iff_eq hp h3).mp (hp.dvd_of_dvd_pow h3'))
        · exact Or.inr (Or.inl ((prime_dvd_prime_iff_eq hp h5).mp h5'))
      · exact Or.inr (Or.inr (Or.inl ((prime_dvd_prime_iff_eq hp h7).mp h7')))
    · exact Or.inr (Or.inr (Or.inr ((prime_dvd_prime_iff_eq hp h103).mp h103')))
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [show 3 ^ 2 * 5 * 7 * 103 / 3 = 3 * 5 * 7 * 103 by norm_num,
      deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (3 * 5 * 7) 103).sigma_one_mul,
      (by decide : Nat.Coprime (3 * 5) 7).sigma_one_mul,
      (by decide : Nat.Coprime 3 5).sigma_one_mul,
      sigma_one_prime h3, sigma_one_prime h5, sigma_one_prime h7, sigma_one_prime h103]
    norm_num
  · rw [show 3 ^ 2 * 5 * 7 * 103 / 5 = 3 ^ 2 * 7 * 103 by norm_num,
      deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (3 ^ 2 * 7) 103).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 2) 7).sigma_one_mul,
      hσ9, sigma_one_prime h7, sigma_one_prime h103]
    norm_num
  · rw [show 3 ^ 2 * 5 * 7 * 103 / 7 = 3 ^ 2 * 5 * 103 by norm_num,
      deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (3 ^ 2 * 5) 103).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 2) 5).sigma_one_mul,
      hσ9, sigma_one_prime h5, sigma_one_prime h103]
    norm_num
  · rw [show 3 ^ 2 * 5 * 7 * 103 / 103 = 3 ^ 2 * 5 * 7 by norm_num,
      deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (3 ^ 2 * 5) 7).sigma_one_mul,
      (by decide : Nat.Coprime (3 ^ 2) 5).sigma_one_mul,
      hσ9, sigma_one_prime h5, sigma_one_prime h7]
    norm_num

/-- $110 = 2 \cdot 5 \cdot 11$ is deficient ($\sigma_1(110) = 216 < 220$) and
$1430 = 2 \cdot 5 \cdot 11 \cdot 13$ is primitive abundant (clarifying the discussion after
Proposition 2.4 in `arXiv:1802.07178v2`). -/
theorem erratum_110_deficient_and_1430_primitiveAbundant :
    (110 : ℕ).Deficient ∧ PrimitiveAbundant 1430 := by
  have h5 : Nat.Prime 5 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h110 : (110 : ℕ).Deficient := by
    rw [deficient_iff_sigma_one_lt_two_mul, show (110 : ℕ) = 2 * 5 * 11 by norm_num,
      (by decide : Nat.Coprime (2 * 5) 11).sigma_one_mul,
      (by decide : Nat.Coprime 2 5).sigma_one_mul,
      sigma_one_prime prime_two, sigma_one_prime h5, sigma_one_prime h11]
    norm_num
  have h1430 : PrimitiveAbundant 1430 := by
    rw [show (1430 : ℕ) = 110 * 13 by norm_num]
    have hsf : Squarefree (110 : ℕ) := by
      rw [show (110 : ℕ) = 2 * 5 * 11 by norm_num]
      exact (squarefree_mul (by decide : Nat.Coprime (2 * 5) 11)).mpr
        ⟨(squarefree_mul (by decide : Nat.Coprime 2 5)).mpr ⟨prime_two.prime.squarefree,
          h5.prime.squarefree⟩, h11.prime.squarefree⟩
    have hgt : ∀ q ∈ (110 : ℕ).primeFactors, q < 13 := by
      intro q hq
      have hdvd : q ∣ 2 * 5 * 11 := by simpa using dvd_of_mem_primeFactors hq
      have hq_pr : q.Prime := prime_of_mem_primeFactors hq
      rcases hq_pr.dvd_mul.mp hdvd with h1 | h11'
      · rcases hq_pr.dvd_mul.mp h1 with h2 | h5'
        · have := (prime_dvd_prime_iff_eq hq_pr prime_two).mp h2; omega
        · have := (prime_dvd_prime_iff_eq hq_pr h5).mp h5'; omega
      · have := (prime_dvd_prime_iff_eq hq_pr h11).mp h11'; omega
    have hab : (110 * 13).Abundant := by
      rw [abundant_iff_two_mul_lt_sigma_one,
        (by decide : Nat.Coprime 110 13).sigma_one_mul,
        show (110 : ℕ) = 2 * 5 * 11 by norm_num,
        (by decide : Nat.Coprime (2 * 5) 11).sigma_one_mul,
        (by decide : Nat.Coprime 2 5).sigma_one_mul,
        sigma_one_prime prime_two, sigma_one_prime h5,
        sigma_one_prime h11, sigma_one_prime h13]
      norm_num
    exact primitiveAbundant_mul_prime_of_squarefree h110 hsf h13 hgt hab
  exact ⟨h110, h1430⟩

/-- $2 \cdot 7 \cdot 11 \cdot 13 = 2002$ is primitive abundant. -/
theorem primitiveAbundant_two_seven_eleven_thirteen :
    PrimitiveAbundant (2 * 7 * 11 * 13) := by
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have hm_def : (2 * 7 * 11).Deficient := by
    rw [deficient_iff_sigma_one_lt_two_mul,
      (by decide : Nat.Coprime (2 * 7) 11).sigma_one_mul,
      (by decide : Nat.Coprime 2 7).sigma_one_mul,
      sigma_one_prime prime_two, sigma_one_prime h7, sigma_one_prime h11]
    norm_num
  have hsf : Squarefree (2 * 7 * 11) :=
    (squarefree_mul (by decide : Nat.Coprime (2 * 7) 11)).mpr
      ⟨(squarefree_mul (by decide : Nat.Coprime 2 7)).mpr ⟨prime_two.prime.squarefree,
        h7.prime.squarefree⟩, h11.prime.squarefree⟩
  have hgt : ∀ q ∈ (2 * 7 * 11).primeFactors, q < 13 := by
    intro q hq
    have hdvd : q ∣ 2 * 7 * 11 := dvd_of_mem_primeFactors hq
    have hq_pr : q.Prime := prime_of_mem_primeFactors hq
    rcases hq_pr.dvd_mul.mp hdvd with h1 | h11'
    · rcases hq_pr.dvd_mul.mp h1 with h2 | h7'
      · have := (prime_dvd_prime_iff_eq hq_pr prime_two).mp h2; omega
      · have := (prime_dvd_prime_iff_eq hq_pr h7).mp h7'; omega
    · have := (prime_dvd_prime_iff_eq hq_pr h11).mp h11'; omega
  have hab : (2 * 7 * 11 * 13).Abundant := by
    rw [abundant_iff_two_mul_lt_sigma_one,
      (by decide : Nat.Coprime (2 * 7 * 11) 13).sigma_one_mul,
      (by decide : Nat.Coprime (2 * 7) 11).sigma_one_mul,
      (by decide : Nat.Coprime 2 7).sigma_one_mul,
      sigma_one_prime prime_two, sigma_one_prime h7,
      sigma_one_prime h11, sigma_one_prime h13]
    norm_num
  exact primitiveAbundant_mul_prime_of_squarefree hm_def hsf h13 hgt hab

/-- Counterexample: $8 \cdot 7 = 56$ is not primitive abundant because its proper divisor $28$
is perfect (hence not deficient). -/
theorem not_primitiveAbundant_fifty_six : ¬ PrimitiveAbundant (8 * 7) := by
  intro h
  have h28_mem : 28 ∈ (8 * 7).properDivisors := by decide
  have h28_perf : (28 : ℕ).Perfect := by decide
  exact (perfect_nonDeficient h28_perf).not_deficient (h.deficient_of_mem_properDivisors h28_mem)

/-- Corrected witness: $8 \cdot 11 = 88$ is primitive abundant even though
$11 < \sigma_1(8) - 1 = 14$, confirming that the hypothesis of
`primitiveAbundant_mul_prime_of_ge_sigma_sub_one` is sufficient but not necessary. -/
theorem primitiveAbundant_eighty_eight : PrimitiveAbundant (8 * 11) := by
  rw [primitiveAbundant_iff]
  decide

/-- For $m = 2 \cdot 5 = 10$, we have $c(10) = 9 < 5 \cdot \sigma_1(5) = 30$, so $10 \cdot 5$
is deficient. -/
theorem deficient_two_mul_five_sq : (2 * 5 * 5).Deficient := by
  have h5 : Nat.Prime 5 := by norm_num
  have h10_def : (2 * 5).Deficient := by decide
  have h5_dvd : 5 ∣ 2 * 5 := dvd_mul_left 5 2
  have hfac : (2 * 5).factorization 5 = 1 := by
    rw [mul_comm, factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      h5.factorization_self, prime_two.factorization, Finsupp.single_eq_of_ne (by decide),
      add_zero]
  rw [deficient_mul_prime_of_dvd_iff h10_def h5 h5_dvd, hfac, pow_one, sigma_one_prime h5,
    center_def]
  have hσ10 : σ 1 (2 * 5) = 18 := by decide
  rw [hσ10]
  norm_num

/-- For $m = 2 \cdot 5 \cdot 13 \cdot 61 \cdot 67$, the product $m \cdot 61$ is abundant
(since $61 \cdot \sigma_1(61) = 3782 < c(m) = 265608 / 47$). -/
theorem abundant_ex_sixty_one : (2 * 5 * 13 * 61 * 67 * 61).Abundant := by
  set m := 2 * 5 * 13 * 61 * 67
  have h5 : Nat.Prime 5 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h67 : Nat.Prime 67 := by norm_num
  have hσm : σ 1 m = 1062432 := by
    have hm1 : σ 1 m = σ 1 (2 * 5 * 13 * 61) * σ 1 67 :=
      (by decide : Nat.Coprime (2 * 5 * 13 * 61) 67).sigma_one_mul
    have hm2 : σ 1 (2 * 5 * 13 * 61) = σ 1 (2 * 5 * 13) * σ 1 61 :=
      (by decide : Nat.Coprime (2 * 5 * 13) 61).sigma_one_mul
    have hm3 : σ 1 (2 * 5 * 13) = σ 1 (2 * 5) * σ 1 13 :=
      (by decide : Nat.Coprime (2 * 5) 13).sigma_one_mul
    have hm4 : σ 1 (2 * 5) = σ 1 2 * σ 1 5 :=
      (by decide : Nat.Coprime 2 5).sigma_one_mul
    rw [hm1, hm2, hm3, hm4, sigma_one_prime prime_two, sigma_one_prime h5,
      sigma_one_prime h13, sigma_one_prime h61, sigma_one_prime h67]
  have hm_def : m.Deficient := by
    rw [deficient_iff_sigma_one_lt_two_mul, hσm]; norm_num [m]
  have h61_dvd : 61 ∣ m := ⟨2 * 5 * 13 * 67, by ring⟩
  have hfac : m.factorization 61 = 1 := by
    have hcop : Nat.Coprime 61 (2 * 5 * 13 * 67) := by decide
    have hmeq : m = 61 * (2 * 5 * 13 * 67) := by ring
    rw [hmeq, factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      h61.factorization_self,
      Finsupp.notMem_support_iff.mp (support_factorization _ ▸
        h61.notMem_primeFactors_of_coprime hcop), add_zero]
  rw [abundant_mul_prime_of_dvd_iff hm_def h61 h61_dvd, hfac, pow_one, sigma_one_prime h61,
    center_def, hσm]
  norm_num [m]

end ConcreteExamples

end Papers.arxiv_1802_07178
