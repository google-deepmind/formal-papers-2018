module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tejas R. Rao, "Effective Primality Test for
   $p2^n+1$, $p$ prime, $n>1$", arXiv:1811.06070, https://arxiv.org/abs/1811.06070. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06070.PrimalityTest

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Factor Forms of Base-3 Generalized Fermat Numbers and Composite Candidates

This module formalizes Theorem 2 and the concluding Corollary of Tejas R. Rao,
*"Effective Primality Test for $p2^n+1$, $p$ prime, $n>1$"* (`arXiv:1811.06070`):

1. **Theorem 2 (`Papers.arxiv_1811_06070.theorem_two`)**: every odd divisor $f$ of
   $GF(3, n) = 3^{2^n} + 1$ has either the form $f = k 2^{n + 1} + 1$ with $k$ odd and
   $3 \nmid k$, or the form $f = 3 m 2^{n + 2} + 1$ (where $m$ is not necessarily odd).
2. **Corollary (`Papers.arxiv_1811_06070.corollary_composite_factors`,
   `Papers.arxiv_1811_06070.corollary_composite_factor_form`)**: for a composite candidate
   $R = p 2^n + 1$ with $p$ prime, $p > 3$, $n > 2$, and $3^{(R - 1) / 2} \equiv -1 \pmod{R}$,
   every factor $f \mid R$ has the form $f = k 2^n + 1$ ($k \in \mathbb{N}$), and every
   nontrivial factor $f > 1$ is primover to base $3$ with $\mathrm{ord}_f(3) = 2^n$.

## Main declarations

- `Papers.arxiv_1811_06070.theorem_two`: classification of all odd divisors of $GF(3, n)$.
- `Papers.arxiv_1811_06070.corollary_composite_factor_form`: linear form $f = k 2^n + 1$ for
  all divisors $f$ of a composite solution $R = p 2^n + 1$.
- `Papers.arxiv_1811_06070.corollary_composite_factors`: full Corollary combining
  $f = k 2^n + 1$, `Nat.IsPrimover f 3`, and $\mathrm{ord}_f(3) = 2^n$ for all divisors $f > 1$.
- `Papers.arxiv_1811_06070.witness_gf_three_one_factor_5`,
  `Papers.arxiv_1811_06070.witness_gf_three_three_factor_193`: concrete divisor witnesses
  illustrating both branches of Theorem 2.

## Source correspondence

- `main.tex` (lines 108–132):
  - Theorem 2 (lines 108–125): `theorem_two`.
  - Corollary (lines 127–132): `corollary_composite_factor_form`, `corollary_composite_factors`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_06070

open PaperLib Nat

/-! ### 1. Theorem 2: Odd Divisors of $GF(3, n) = 3^{2^n} + 1$ -/

/-- **Theorem 2**: every odd factor `f` of `GF(3, n) = 3 ^ (2 ^ n) + 1` has either the form
`f = k * 2 ^ (n + 1) + 1` with `k` odd and `3 ∤ k`, or the form `f = 3 * m * 2 ^ (n + 2) + 1`
(where `m` is not necessarily odd). -/
theorem theorem_two {n f : ℕ} (hf_odd : Odd f) (hf_dvd : f ∣ Nat.genFermatNumber 3 n) :
    (∃ k : ℕ, Odd k ∧ ¬ 3 ∣ k ∧ f = k * 2 ^ (n + 1) + 1) ∨
      (∃ m : ℕ, f = 3 * m * 2 ^ (n + 2) + 1) := by
  by_cases hfeq1 : f = 1
  · subst hfeq1
    exact Or.inr ⟨0, by simp⟩
  have hf1 : 1 < f := by
    have := hf_odd.pos
    omega
  have hf2 : 2 < f := by
    obtain ⟨r, rfl⟩ := hf_odd
    omega
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h4 : f ∣ 4 := by
      unfold Nat.genFermatNumber at hf_dvd
      rw [pow_zero, pow_one] at hf_dvd
      exact hf_dvd
    have hle : f ≤ 4 := Nat.le_of_dvd (by norm_num) h4
    interval_cases f <;>
      first | exact absurd hf_odd (by decide) | exact absurd h4 (by norm_num)
  have hdvd_sub : 2 ^ (n + 1) ∣ f - 1 :=
    Nat.dvd_sub_one_of_dvd_genFermatNumber hf_odd hf1 hf_dvd
  obtain ⟨c, hc⟩ := hdvd_sub
  have hf_eq : f = c * 2 ^ (n + 1) + 1 := by
    rw [mul_comm] at hc
    omega
  have hf_mod4 : f % 4 = 1 := by
    have h4 : 4 ∣ 2 ^ (n + 1) := by
      rw [show n + 1 = 2 + (n - 1) by omega, pow_add]
      exact dvd_mul_right 4 _
    obtain ⟨d, hd⟩ := h4
    rw [hf_eq, hd, show c * (4 * d) + 1 = 1 + 4 * (c * d) by ring, Nat.add_mul_mod_self_left]
  have hprim : Nat.IsPrimover f 3 := Nat.isPrimover_of_dvd_genFermatNumber hf_odd hf1 hf_dvd
  have hej : Nat.EulerJacobiProbablePrime f 3 := hprim.eulerJacobiProbablePrime hf_odd
  have hpow_jac : ((3 : ℕ) : ZMod f) ^ ((f - 1) / 2) = (jacobiSym (3 : ℤ) f : ZMod f) := hej.pow_eq
  have hqr : jacobiSym (3 : ℤ) f = jacobiSym (f : ℤ) 3 :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hf_mod4 (by decide : Odd 3)).symm
  have : Fact (2 < f) := ⟨hf2⟩
  have h3_gf : ((3 : ℕ) : ZMod f) ^ (2 ^ n) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (3 ^ (2 ^ n) + 1) f).mpr hf_dvd
  have hhalf : (f - 1) / 2 = 2 ^ n * c := by
    have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := _root_.pow_succ' 2 n
    have hf1_eq : f - 1 = 2 * (2 ^ n * c) := by
      rw [hf_eq, add_tsub_cancel_right, h2n]
      ring
    rw [hf1_eq, Nat.mul_div_right _ two_pos]
  have hpow_c : ((3 : ℕ) : ZMod f) ^ ((f - 1) / 2) = (-1 : ZMod f) ^ c := by
    rw [hhalf, pow_mul, h3_gf]
  rcases Nat.even_or_odd c with hc_even | hc_odd
  · right
    obtain ⟨m, rfl⟩ := hc_even
    have hpow_one : ((3 : ℕ) : ZMod f) ^ ((f - 1) / 2) = 1 := by
      rw [hpow_c, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
    rw [hpow_one, hqr] at hpow_jac
    have hjac1 : jacobiSym (f : ℤ) 3 = 1 := by
      have hcop3 : Int.gcd (f : ℤ) 3 = 1 := by exact_mod_cast hprim.coprime.symm.gcd_eq_one
      rcases jacobiSym.eq_one_or_neg_one hcop3 with hj | hj
      · exact hj
      · exfalso
        rw [hj, Int.cast_neg, Int.cast_one] at hpow_jac
        exact ZMod.neg_one_ne_one hpow_jac.symm
    have hf_mod3 : f % 3 = 1 := by
      rw [jacobiSym.mod_left (f : ℤ) 3] at hjac1
      have hcast : ((f % 3 : ℕ) : ℤ) = (f : ℤ) % (3 : ℕ) := Int.natCast_mod f 3
      rw [← hcast] at hjac1
      have hmod_lt : f % 3 < 3 := Nat.mod_lt f (by norm_num)
      interval_cases hrem : f % 3 <;> norm_num at hjac1
      rfl
    have h3_dvd_m : 3 ∣ m := by
      have hf_eq' : f = m * 2 ^ (n + 2) + 1 := by
        rw [hf_eq, pow_succ 2 (n + 1)]
        ring
      have h3_mul : 3 ∣ m * 2 ^ (n + 2) := by
        omega
      have hcop : Nat.Coprime 3 (2 ^ (n + 2)) :=
        (by norm_num : Nat.Coprime 3 2).pow_right (n + 2)
      exact hcop.dvd_of_dvd_mul_right h3_mul
    obtain ⟨m', rfl⟩ := h3_dvd_m
    refine ⟨m', ?_⟩
    rw [hf_eq, pow_succ 2 (n + 1)]
    ring
  · left
    have hpow_neg1 : ((3 : ℕ) : ZMod f) ^ ((f - 1) / 2) = -1 := by
      rw [hpow_c, hc_odd.neg_one_pow]
    rw [hpow_neg1, hqr] at hpow_jac
    have hjac_neg1 : jacobiSym (f : ℤ) 3 = -1 := by
      have hcop3 : Int.gcd (f : ℤ) 3 = 1 := by exact_mod_cast hprim.coprime.symm.gcd_eq_one
      rcases jacobiSym.eq_one_or_neg_one hcop3 with hj | hj
      · exfalso
        rw [hj, Int.cast_one] at hpow_jac
        exact ZMod.neg_one_ne_one hpow_jac
      · exact hj
    have hf_mod3 : f % 3 = 2 := by
      rw [jacobiSym.mod_left (f : ℤ) 3] at hjac_neg1
      have hmod_lt : f % 3 < 3 := Nat.mod_lt f (by norm_num)
      have hcast : ((f % 3 : ℕ) : ℤ) = (f : ℤ) % (3 : ℕ) := Int.natCast_mod f 3
      rw [← hcast] at hjac_neg1
      interval_cases hrem : f % 3 <;> norm_num at hjac_neg1
      rfl
    have hc_ndvd3 : ¬ 3 ∣ c := by
      intro h3c
      obtain ⟨q, rfl⟩ := h3c
      rw [hf_eq, show 3 * q * 2 ^ (n + 1) + 1 = 1 + 3 * (q * 2 ^ (n + 1)) by ring,
        Nat.add_mul_mod_self_left] at hf_mod3
      norm_num at hf_mod3
    exact ⟨c, hc_odd, hc_ndvd3, hf_eq⟩

/-! ### 2. Corollary: Factors of Composite Solutions $R = p 2^n + 1$ -/

/-- **Corollary (linear form of all factors)**: every factor `f` (including `f = 1`) of a
composite integer `R = p * 2 ^ n + 1` with `p` prime, `p > 3`, `n > 2`, and
`3 ^ ((R - 1) / 2) ≡ -1 (mod R)` has the form `f = k * 2 ^ n + 1` for some `k : ℕ`. -/
theorem corollary_composite_factor_form {p n f : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hn : 2 < n)
    (hcomp : ¬ (p * 2 ^ n + 1).Prime)
    (h3 : ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1)
    (hf_dvd : f ∣ p * 2 ^ n + 1) :
    ∃ k : ℕ, f = k * 2 ^ n + 1 := by
  have hR_dvd_gf : p * 2 ^ n + 1 ∣ Nat.genFermatNumber 3 (n - 1) :=
    ((theorem_one hp (by omega) (by omega)).mp h3).resolve_left hcomp |>.1
  have hf_dvd_gf : f ∣ Nat.genFermatNumber 3 (n - 1) := hf_dvd.trans hR_dvd_gf
  have hR_odd : Odd (p * 2 ^ n + 1) :=
    (Even.mul_left (even_two.pow_of_ne_zero (by omega)) p).add_one
  have hf_odd : Odd f := hR_odd.of_dvd_nat hf_dvd
  have hn_sub : n - 1 + 1 = n := by omega
  rcases theorem_two hf_odd hf_dvd_gf with ⟨k, -, -, hf_eq⟩ | ⟨m, hf_eq⟩
  · rw [hn_sub] at hf_eq
    exact ⟨k, hf_eq⟩
  · refine ⟨6 * m, ?_⟩
    rw [hf_eq, show n - 1 + 2 = n + 1 by omega, pow_succ]
    ring

/-- **Corollary (full statement)**: all nontrivial factors `f > 1` of a composite
`R = p * 2 ^ n + 1` with `p` prime, `p > 3`, `n > 2`, and `3 ^ ((R - 1) / 2) ≡ -1 (mod R)` are
of the form `f = k * 2 ^ n + 1` (`k : ℕ`) and furthermore are primover to base `3` with
multiplicative order `orderOf ((3 : ℕ) : ZMod f) = 2 ^ n`. -/
theorem corollary_composite_factors {p n f : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hn : 2 < n)
    (hcomp : ¬ (p * 2 ^ n + 1).Prime)
    (h3 : ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1)
    (hf_dvd : f ∣ p * 2 ^ n + 1) (hf1 : 1 < f) :
    (∃ k : ℕ, f = k * 2 ^ n + 1) ∧
      Nat.IsPrimover f 3 ∧
      orderOf ((3 : ℕ) : ZMod f) = 2 ^ n := by
  have hR_dvd_gf : p * 2 ^ n + 1 ∣ Nat.genFermatNumber 3 (n - 1) :=
    ((theorem_one hp (by omega) (by omega)).mp h3).resolve_left hcomp |>.1
  have hf_dvd_gf : f ∣ Nat.genFermatNumber 3 (n - 1) := hf_dvd.trans hR_dvd_gf
  have hR_odd : Odd (p * 2 ^ n + 1) :=
    (Even.mul_left (even_two.pow_of_ne_zero (by omega)) p).add_one
  have hf_odd : Odd f := hR_odd.of_dvd_nat hf_dvd
  have hf2 : 2 < f := by
    obtain ⟨r, rfl⟩ := hf_odd
    omega
  refine ⟨corollary_composite_factor_form hp hp3 hn hcomp h3 hf_dvd,
    Nat.isPrimover_of_dvd_genFermatNumber hf_odd hf1 hf_dvd_gf, ?_⟩
  have h := (Nat.orderOf_zmod_eq_of_dvd_genFermatNumber hf2 hf_dvd_gf).2
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h

/-! ### 3. Concrete Divisor Witnesses for Theorem 2 -/

/-- First-branch witness for Theorem 2: `5` divides `GF(3, 1) = 3 ^ 2 + 1 = 10` and has the form
`5 = 1 * 2 ^ (1 + 1) + 1` with `k = 1` odd and `3 ∤ 1`. -/
theorem witness_gf_three_one_factor_5 :
    5 ∣ Nat.genFermatNumber 3 1 ∧ Odd 1 ∧ ¬ 3 ∣ 1 ∧ 5 = 1 * 2 ^ (1 + 1) + 1 := by
  unfold Nat.genFermatNumber
  refine ⟨⟨2, by norm_num⟩, by decide, by decide, by norm_num⟩

/-- Second-branch witness for Theorem 2: `193` divides `GF(3, 3) = 3 ^ 8 + 1 = 6562` and has the
form `193 = 3 * 2 * 2 ^ (3 + 2) + 1` (`m = 2`). -/
theorem witness_gf_three_three_factor_193 :
    193 ∣ Nat.genFermatNumber 3 3 ∧ 193 = 3 * 2 * 2 ^ (3 + 2) + 1 := by
  unfold Nat.genFermatNumber
  refine ⟨⟨34, by norm_num⟩, by norm_num⟩

end Papers.arxiv_1811_06070
