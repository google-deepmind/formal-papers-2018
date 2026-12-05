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

public import PaperLib.NumberTheory.Divisor.CompositeSequence.GeneralizedFermat
public import PaperLib.NumberTheory.Pseudoprime.Overpseudoprime
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Primality Criterion for $R = p 2^n + 1$ ($p$ Prime, $n > 1$)

This module formalizes the standing candidate notation, quadratic-reciprocity preliminary, main
primality test (Theorem 1), and post-test remarks from Tejas R. Rao,
*"Effective Primality Test for $p2^n+1$, $p$ prime, $n>1$"* (`arXiv:1811.06070`).

## Main declarations

- `Papers.arxiv_1811_06070.prothPrimeCand`: the candidate integer $R = p 2^n + 1$.
- `Papers.arxiv_1811_06070.jacobiSym_three_prothPrimeCand`: for prime $p \ne 3$, $n > 1$, and
  $3 \nmid p 2^n + 1$, the Jacobi symbol satisfies $\left(\frac{3}{p 2^n + 1}\right) = -1$.
- `Papers.arxiv_1811_06070.theorem_one`: for prime $p \ne 3$ and $n > 1$,
  $3^{(R - 1) / 2} \equiv -1 \pmod{R}$ if and only if $R$ is prime or $R$ divides $GF(3, n - 1)$
  and is primover to base $3$.
- `Papers.arxiv_1811_06070.counterexample_theorem_one_p_eq_three`: explicit witness at $p = 3$,
  $n = 2$ ($R = 13$) showing that the hypothesis $p \ne 3$ is required for necessity.
- `Papers.arxiv_1811_06070.remark_one_proth`,
  `Papers.arxiv_1811_06070.remark_one_large_prime`,
  `Papers.arxiv_1811_06070.remark_two_not_fermat_factor`: the Proth-regime, large-$p$, and
  non-Fermat-divisor primality corollaries following Theorem 1.

## Source correspondence

- `main.tex` (lines 66–105):
  - Standing notation $R = p 2^n + 1$, $GF(3, z) = 3^{2^z} + 1$: `prothPrimeCand`,
    `Nat.genFermatNumber 3 z`.
  - Theorem 1 (lines 76–101): `theorem_one` (with $p \ne 3$ repaired; see
    `README.md#formalization-notes`).
  - Remark 1 (line 103): `remark_one_proth`, `remark_one_large_prime`.
  - Remark 2 (line 105): `remark_two_not_fermat_factor`.

## Formalization Notes

- In Theorem 1 and the Proth-regime biconditional of Remark 1
  (`main.tex`, lines 76–82 and 103), the text states the
  biconditional for all primes $p$ and remarks that at $p = 3$ Proth's theorem applies; however,
  at $p = 3$ and $n > 1$ one has $R = 3 \cdot 2^n + 1 \equiv 1 \pmod{12}$, so
  $\left(\frac{3}{R}\right) = +1$ and $3^{(R - 1) / 2} \equiv +1 \not\equiv -1 \pmod{R}$ whenever
  $R$ is prime (for instance at $p = 3$, $n = 2$, $R = 13$; formalized in
  `counterexample_theorem_one_p_eq_three`). Restricting to $p \ne 3$ restores the exact
  equivalence in `theorem_one` and `remark_one_proth`.
-/

@[expose] public section

namespace Papers.arxiv_1811_06070

open PaperLib Nat

/-! ### 1. Standing Candidate Notation and Quadratic-Reciprocity Lemma -/

/-- The candidate integer `R = p * 2 ^ n + 1` studied for `p` prime and `n > 1`. -/
def prothPrimeCand (p n : ℕ) : ℕ :=
  p * 2 ^ n + 1

/-- Definitional equality for `prothPrimeCand`. -/
lemma prothPrimeCand_def (p n : ℕ) : prothPrimeCand p n = p * 2 ^ n + 1 :=
  rfl

/-- Unfolding lemma for `prothPrimeCand`. -/
@[simp]
theorem prothPrimeCand_eq (p n : ℕ) : prothPrimeCand p n = p * 2 ^ n + 1 :=
  rfl

/-- If `p ≠ 3` is prime and `3 ∤ p * 2 ^ n + 1`, then `p * 2 ^ n + 1 ≡ 2 (mod 3)`. -/
theorem prothPrimeCand_mod_three_eq_two {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hndvd3 : ¬ 3 ∣ p * 2 ^ n + 1) :
    (p * 2 ^ n + 1) % 3 = 2 := by
  have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    omega
  have h2n_mod : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
    have h0 : ¬ 3 ∣ 2 ^ n := fun h ↦ by
      have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h
      omega
    have hmod0 : 2 ^ n % 3 ≠ 0 := fun h ↦ h0 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hR_mod0 : (p * 2 ^ n + 1) % 3 ≠ 0 := fun h ↦ hndvd3 (Nat.dvd_of_mod_eq_zero h)
  have hmul_mod : (p * 2 ^ n) % 3 = (p % 3 * (2 ^ n % 3)) % 3 := Nat.mul_mod p (2 ^ n) 3
  rcases hp_mod with hp1 | hp2 <;> rcases h2n_mod with h21 | h22
  · rw [hp1, h21] at hmul_mod
    norm_num at hmul_mod
    omega
  · rw [hp1, h22] at hmul_mod
    norm_num at hmul_mod
    omega
  · rw [hp2, h21] at hmul_mod
    norm_num at hmul_mod
    omega
  · rw [hp2, h22] at hmul_mod
    norm_num at hmul_mod
    omega

/-- For prime `p ≠ 3`, `1 < n`, and `3 ∤ p * 2 ^ n + 1`, the Jacobi symbol `J(3 | p * 2 ^ n + 1)`
equals `-1`. -/
theorem jacobiSym_three_prothPrimeCand {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hn : 1 < n)
    (hndvd3 : ¬ 3 ∣ p * 2 ^ n + 1) :
    jacobiSym 3 (p * 2 ^ n + 1) = -1 := by
  set R := p * 2 ^ n + 1
  have hR_mod4 : R % 4 = 1 := by
    have h4 : 4 ∣ 2 ^ n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_add]
      exact dvd_mul_left 4 (2 ^ k)
    obtain ⟨c, hc⟩ := h4
    dsimp [R]
    rw [hc, show p * (4 * c) + 1 = 1 + 4 * (p * c) by ring, Nat.add_mul_mod_self_left]
  have hqr : jacobiSym (3 : ℤ) R = jacobiSym (R : ℤ) 3 :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hR_mod4 (by decide : Odd 3)).symm
  have hmod3 : R % 3 = 2 := prothPrimeCand_mod_three_eq_two hp hp3 hndvd3
  have hR3 : jacobiSym (R : ℤ) 3 = -1 := by
    rw [jacobiSym.mod_left (R : ℤ) 3]
    have hrem : (R : ℤ) % (3 : ℕ) = 2 := by exact_mod_cast hmod3
    rw [hrem]
    norm_num
  exact hqr.trans hR3

/-! ### 2. Necessity and Sufficiency for Theorem 1 -/

/-- **Theorem 1 (primality necessity)**: if `p ≠ 3` is prime, `1 < n`, and `R = p * 2 ^ n + 1` is
prime, then `3 ^ ((R - 1) / 2) ≡ -1 (mod R)`. -/
theorem prime_prothPrimeCand_pow_half_eq_neg_one {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hn : 1 < n) (hR : (p * 2 ^ n + 1).Prime) :
    ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1 := by
  set R := p * 2 ^ n + 1
  have hR_gt3 : 3 < R := by
    have h4 : 4 ≤ 2 ^ n := by
      have hle : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
      omega
    have hp2 : 2 ≤ p := hp.two_le
    dsimp [R]
    nlinarith
  have hndvd3 : ¬ 3 ∣ R := by
    intro hdvd
    rcases hR.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  have hjac : jacobiSym ((3 : ℕ) : ℤ) R = -1 := jacobiSym_three_prothPrimeCand hp hp3 hn hndvd3
  have : Fact R.Prime := ⟨hR⟩
  have hR_odd : Odd R := hR.odd_of_ne_two (by omega)
  have hdiv : (R - 1) / 2 = R / 2 := by
    obtain ⟨m, hm⟩ := hR_odd
    omega
  rw [hdiv, ← Int.cast_natCast (3 : ℕ), ← legendreSym.eq_pow,
    jacobiSym.legendreSym.to_jacobiSym, hjac, Int.cast_neg, Int.cast_one]

/-- When `p = 2` and `1 < n`, `R = 2 * 2 ^ n + 1 = 2 ^ (n + 1) + 1` never divides
`GF(3, n - 1) = 3 ^ (2 ^ (n - 1)) + 1`. -/
theorem not_dvd_genFermatNumber_three_of_two {n : ℕ} (hn : 1 < n) :
    ¬ (2 * 2 ^ n + 1 ∣ Nat.genFermatNumber 3 (n - 1)) := by
  intro hdvd
  set R := 2 * 2 ^ n + 1
  have hR_eq : R = 2 ^ (n + 1) + 1 := by
    dsimp [R]
    rw [_root_.pow_succ']
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have h3R : 3 ∣ R := by
      rw [hR_eq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one]
      have hn1_odd : Odd (n + 1) := hn_even.add_one
      have h2_neg : (2 : ZMod 3) = -1 := by decide
      rw [h2_neg, hn1_odd.neg_one_pow]
      decide
    have h3_gf : 3 ∣ Nat.genFermatNumber 3 (n - 1) := h3R.trans hdvd
    unfold Nat.genFermatNumber at h3_gf
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at h3_gf
    have h30 : (3 : ZMod 3) = 0 := by decide
    rw [h30, zero_pow (pow_ne_zero (n - 1) two_ne_zero), zero_add] at h3_gf
    exact one_ne_zero h3_gf
  · have hn3 : 3 ≤ n := by
      obtain ⟨k, rfl⟩ := hn_odd
      omega
    have hR_mod3 : R % 3 = 2 := by
      rw [hR_eq]
      have hn1_even : Even (n + 1) := hn_odd.add_one
      obtain ⟨k, hk⟩ := hn1_even
      have hpow : 2 ^ (n + 1) % 3 = 1 := by
        rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
        norm_num
      omega
    have hex_q : ∃ q : ℕ, q.Prime ∧ q ∣ R ∧ q % 3 = 2 := by
      by_contra hall
      push Not at hall
      have hR_ne0 : R ≠ 0 := by dsimp [R]; positivity
      have hprod_mod : (R.primeFactorsList.map (· % 3)).prod % 3 = 1 := by
        have h1 : ∀ x ∈ R.primeFactorsList.map (· % 3), x = 1 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨q, hqm, rfl⟩
          have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hqm
          have hqR : q ∣ R := Nat.dvd_of_mem_primeFactorsList hqm
          have hq_gf : q ∣ Nat.genFermatNumber 3 (n - 1) := hqR.trans hdvd
          have hq_ne3 : q ≠ 3 := by
            rintro rfl
            unfold Nat.genFermatNumber at hq_gf
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
              Nat.cast_one] at hq_gf
            have h30 : (3 : ZMod 3) = 0 := by decide
            rw [h30, zero_pow (pow_ne_zero (n - 1) two_ne_zero), zero_add] at hq_gf
            exact one_ne_zero hq_gf
          have hq_mod0 : q % 3 ≠ 0 := fun h ↦
            hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
              (Nat.dvd_of_mod_eq_zero h)).symm
          have hq_mod2 : q % 3 ≠ 2 := hall q hq hqR
          omega
        rw [List.prod_eq_one h1]
        norm_num
      have hR_mod1 : R % 3 = 1 := by
        have hprod := Nat.prod_primeFactorsList hR_ne0
        have hm : R % 3 = (R.primeFactorsList.map (· % 3)).prod % 3 := by
          conv_lhs => rw [← hprod]
          induction R.primeFactorsList with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.prod_cons]
            rw [Nat.mul_mod, ih]
            simp [Nat.mul_mod]
        omega
      omega
    obtain ⟨q, hq, hqR, hq_mod3⟩ := hex_q
    have hq_odd : Odd q := by
      have hR_odd : Odd R := by dsimp [R]; exact (Even.mul_right even_two (2 ^ n)).add_one
      exact hR_odd.of_dvd_nat hqR
    have hq_gt2 : 2 < q := by
      obtain ⟨r, rfl⟩ := hq_odd
      have := hq.one_lt
      omega
    have : Fact q.Prime := ⟨hq⟩
    have : Fact (2 < q) := ⟨hq_gt2⟩
    have hq_gf : q ∣ Nat.genFermatNumber 3 (n - 1) := hqR.trans hdvd
    have h2n_dvd_q1 : 2 ^ n ∣ q - 1 := by
      have h := Nat.dvd_sub_one_of_dvd_genFermatNumber hq_odd hq.one_lt hq_gf
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h
    have hq_sub_eq : q - 1 = 2 * 2 ^ n := by
      obtain ⟨c, hc⟩ := h2n_dvd_q1
      have hqR' : q ∣ 2 ^ (n + 1) + 1 := hR_eq ▸ hqR
      have hq_le : q ≤ 2 ^ (n + 1) + 1 := Nat.le_of_dvd (by positivity) hqR'
      have h2n1 : 2 ^ (n + 1) = 2 * 2 ^ n := _root_.pow_succ' 2 n
      rw [h2n1] at hq_le
      have hq1 : 1 ≤ q := hq.one_lt.le
      have hq_eq_add : q = 2 ^ n * c + 1 := by omega
      have hc_le : c ≤ 2 := by
        have h2n_pos : 0 < 2 ^ n := pow_pos two_pos n
        nlinarith
      interval_cases c
      · simp at hc
        omega
      · exfalso
        have hq_eq1 : q = 2 ^ n + 1 := by omega
        have h2q : 2 ^ (n + 1) + 1 + 1 = 2 * q := by omega
        have hd1 : q ∣ 1 := by
          have hd_sub : q ∣ 2 * q - (2 ^ (n + 1) + 1) := Nat.dvd_sub (dvd_mul_left q 2) hqR'
          have h1 : 2 * q - (2 ^ (n + 1) + 1) = 1 := by omega
          rwa [h1] at hd_sub
        exact hq.not_dvd_one hd1
      · omega
    have hq_mod4 : q % 4 = 1 := by
      have h4 : 4 ∣ 2 * 2 ^ n := by
        rw [show n = 2 + (n - 2) by omega, pow_add]
        exact dvd_mul_of_dvd_right (dvd_mul_right 4 _) 2
      obtain ⟨c, hc⟩ := h4
      have hq1 : 1 ≤ q := hq.one_lt.le
      omega
    have hjac_q : jacobiSym ((3 : ℕ) : ℤ) q = -1 := by
      rw [(jacobiSym.quadratic_reciprocity_one_mod_four hq_mod4 (by decide : Odd 3)).symm,
        jacobiSym.mod_left (q : ℤ) 3]
      have hrem : (q : ℤ) % (3 : ℕ) = 2 := by exact_mod_cast hq_mod3
      rw [hrem]
      norm_num
    have hpow_neg1 : ((3 : ℕ) : ZMod q) ^ (q / 2) = -1 := by
      rw [← Int.cast_natCast (3 : ℕ), ← legendreSym.eq_pow,
        jacobiSym.legendreSym.to_jacobiSym, hjac_q, Int.cast_neg, Int.cast_one]
    have hpow_one : ((3 : ℕ) : ZMod q) ^ (q / 2) = 1 := by
      have hord_q : orderOf ((3 : ℕ) : ZMod q) = 2 ^ n := by
        have h := (Nat.orderOf_zmod_eq_of_dvd_genFermatNumber hq_gt2 hq_gf).2
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h
      have hdvd_half : 2 ^ n ∣ q / 2 := by
        have hq1 : 1 ≤ q := hq.one_lt.le
        have hhalf_eq : q / 2 = 2 ^ n := by omega
        rw [hhalf_eq]
      rw [← hord_q] at hdvd_half
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd_half
    exact ZMod.neg_one_ne_one (hpow_neg1.symm.trans hpow_one)

/-- **Theorem 1 (Fermat-divisor necessity)**: if `p` is prime, `1 < n`, and
`R = p * 2 ^ n + 1 ∣ GF(3, n - 1)`, then `3 ^ ((R - 1) / 2) ≡ -1 (mod R)`. -/
theorem dvd_genFermatNumber_three_pow_half_eq_neg_one {p n : ℕ} (hp : p.Prime) (hn : 1 < n)
    (hdvd : p * 2 ^ n + 1 ∣ Nat.genFermatNumber 3 (n - 1)) :
    ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1 := by
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact not_dvd_genFermatNumber_three_of_two hn hdvd
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  set R := p * 2 ^ n + 1
  have hR_gt2 : 2 < R := by
    have h4 : 4 ≤ 2 ^ n := by
      have hle : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
      omega
    have hp2 : 2 ≤ p := hp.two_le
    dsimp [R]
    nlinarith
  have : Fact (2 < R) := ⟨hR_gt2⟩
  have h3_gf : ((3 : ℕ) : ZMod R) ^ (2 ^ (n - 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    unfold Nat.genFermatNumber at hdvd
    exact_mod_cast (ZMod.natCast_eq_zero_iff (3 ^ (2 ^ (n - 1)) + 1) R).mpr hdvd
  have hhalf : (R - 1) / 2 = 2 ^ (n - 1) * p := by
    have h2n : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    have hR1 : R - 1 = 2 * (2 ^ (n - 1) * p) := by
      dsimp [R]
      rw [h2n]
      ring
    rw [hR1, Nat.mul_div_right _ two_pos]
  rw [hhalf, pow_mul, h3_gf, hp_odd.neg_one_pow]

/-- **Theorem 1 (sufficiency)**: for any prime `p` and `1 < n`, if
`3 ^ ((R - 1) / 2) ≡ -1 (mod R)` for `R = p * 2 ^ n + 1`, then either `R` is prime or `R`
divides `GF(3, n - 1)` and is primover to base `3`. -/
theorem pow_half_eq_neg_one_imp_prime_or_dvd_genFermatNumber {p n : ℕ} (hp : p.Prime)
    (hn : 1 < n)
    (h3 : ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1) :
    (p * 2 ^ n + 1).Prime ∨
      (p * 2 ^ n + 1 ∣ Nat.genFermatNumber 3 (n - 1) ∧
        Nat.IsPrimover (p * 2 ^ n + 1) 3) := by
  set R := p * 2 ^ n + 1
  have hn1 : 1 ≤ n := by omega
  have hR_gt2 : 2 < R := by
    have h4 : 4 ≤ 2 ^ n := by
      have hle : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
      omega
    have hp2 : 2 ≤ p := hp.two_le
    dsimp [R]
    nlinarith
  have hR_odd : Odd R := by
    dsimp [R]
    exact (Even.mul_left (even_two.pow_of_ne_zero (by omega)) p).add_one
  have hhalf : (R - 1) / 2 = p * 2 ^ (n - 1) := by
    have h2n : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    have hR1 : R - 1 = 2 * (p * 2 ^ (n - 1)) := by
      dsimp [R]
      rw [h2n]
      ring
    rw [hR1, Nat.mul_div_right _ two_pos]
  have h3_half : ((3 : ℕ) : ZMod R) ^ (p * 2 ^ (n - 1)) = -1 := by
    rwa [← hhalf]
  have hord_q_cases : ∀ q : ℕ, q.Prime → q ∣ R →
      orderOf ((3 : ℕ) : ZMod q) = 2 ^ n ∨ orderOf ((3 : ℕ) : ZMod q) = p * 2 ^ n := by
    intro q hq hqR
    have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (hR_odd.ne_two_of_dvd_nat hqR).symm⟩
    have : Fact q.Prime := ⟨hq⟩
    have hq_half : ((3 : ℕ) : ZMod q) ^ (p * 2 ^ (n - 1)) = -1 := by
      have h := congrArg (ZMod.castHom hqR (ZMod q)) h3_half
      simpa only [map_pow, map_natCast, map_neg, map_one] using h
    have hq_full : ((3 : ℕ) : ZMod q) ^ (p * 2 ^ n) = 1 := by
      have h2n : p * 2 ^ n = (p * 2 ^ (n - 1)) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
        ring
      rw [h2n, pow_mul, hq_half, neg_one_sq]
    have hfin : IsOfFinOrder ((3 : ℕ) : ZMod q) :=
      isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p * 2 ^ n, Nat.mul_pos hp.pos (pow_pos two_pos n), hq_full⟩
    have hord_pos : 0 < orderOf ((3 : ℕ) : ZMod q) := orderOf_pos_iff.mpr hfin
    have hord_dvd_full : orderOf ((3 : ℕ) : ZMod q) ∣ p * 2 ^ n :=
      orderOf_dvd_of_pow_eq_one hq_full
    have hord_ndvd_half : ¬ orderOf ((3 : ℕ) : ZMod q) ∣ p * 2 ^ (n - 1) := by
      intro hdvd
      have h1 : ((3 : ℕ) : ZMod q) ^ (p * 2 ^ (n - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
      rw [hq_half] at h1
      exact ZMod.neg_one_ne_one h1
    by_cases hp_dvd : p ∣ orderOf ((3 : ℕ) : ZMod q)
    · right
      obtain ⟨m, hm⟩ := hp_dvd
      have hm_dvd_2n : m ∣ 2 ^ n := by
        rw [hm] at hord_dvd_full
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hord_dvd_full
      obtain ⟨r, hr_le, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd_2n
      have hr_eq : r = n := by
        by_contra hr_ne
        have hr_sub : r ≤ n - 1 := by omega
        have hdvd_h : orderOf ((3 : ℕ) : ZMod q) ∣ p * 2 ^ (n - 1) := by
          rw [hm, hm_eq]
          exact mul_dvd_mul_left p (Nat.pow_dvd_pow 2 hr_sub)
        exact hord_ndvd_half hdvd_h
      rw [hm, hm_eq, hr_eq]
    · left
      have hcop : (orderOf ((3 : ℕ) : ZMod q)).Coprime p :=
        (hp.coprime_iff_not_dvd.mpr hp_dvd).symm
      have hord_dvd_2n : orderOf ((3 : ℕ) : ZMod q) ∣ 2 ^ n :=
        hcop.dvd_of_dvd_mul_left hord_dvd_full
      obtain ⟨r, hr_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd_2n
      have hr_eq : r = n := by
        by_contra hr_ne
        have hr_sub : r ≤ n - 1 := by omega
        have hdvd_h : orderOf ((3 : ℕ) : ZMod q) ∣ p * 2 ^ (n - 1) := by
          rw [hord_eq]
          exact (Nat.pow_dvd_pow 2 hr_sub).trans (dvd_mul_left _ p)
        exact hord_ndvd_half hdvd_h
      rw [hord_eq, hr_eq]
  by_cases hcase : ∃ q : ℕ, q.Prime ∧ q ∣ R ∧ orderOf ((3 : ℕ) : ZMod q) = p * 2 ^ n
  · left
    obtain ⟨q, hq, hqR, hord_q⟩ := hcase
    have : Fact q.Prime := ⟨hq⟩
    have hq_ne3 : q ≠ 3 := by
      rintro rfl
      have h30 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
      have hord3 : orderOf ((3 : ℕ) : ZMod 3) = 0 := by
        rw [h30, orderOf_zero]
      rw [hord3] at hord_q
      have hpos : 0 < p * 2 ^ n := Nat.mul_pos hp.pos (pow_pos two_pos n)
      omega
    have h3_ne0 : ((3 : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h0
      exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3)
    have hord_dvd_q1 : orderOf ((3 : ℕ) : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h3_ne0
    rw [hord_q] at hord_dvd_q1
    have hle1 : p * 2 ^ n ≤ q - 1 := Nat.le_of_dvd (by have := hq.one_lt; omega) hord_dvd_q1
    have hle2 : q ≤ R := Nat.le_of_dvd (by omega) hqR
    have hq_eq_R : q = R := by dsimp [R] at *; omega
    exact hq_eq_R ▸ hq
  · right
    push Not at hcase
    have hall_2n : ∀ q : ℕ, q.Prime → q ∣ R → orderOf ((3 : ℕ) : ZMod q) = 2 ^ n := by
      intro q hq hqR
      exact (hord_q_cases q hq hqR).resolve_right (hcase q hq hqR)
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨q, hq, hqR⟩ := Nat.exists_prime_and_dvd (by omega : R ≠ 1)
      have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (hR_odd.ne_two_of_dvd_nat hqR).symm⟩
      have hq_half : ((3 : ℕ) : ZMod q) ^ (2 * 2 ^ (n - 1)) = -1 := by
        have h := congrArg (ZMod.castHom hqR (ZMod q)) h3_half
        simpa only [map_pow, map_natCast, map_neg, map_one] using h
      have h2n_eq : 2 * 2 ^ (n - 1) = 2 ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn1, _root_.pow_succ']
      rw [h2n_eq] at hq_half
      have hq_one : ((3 : ℕ) : ZMod q) ^ (2 ^ n) = 1 := by
        rw [← hall_2n q hq hqR]
        exact pow_orderOf_eq_one _
      exact ZMod.neg_one_ne_one (hq_half.symm.trans hq_one)
    have hR_dvd_full : R ∣ 3 ^ (p * 2 ^ n) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ 3 (by norm_num)),
        Nat.cast_pow, Nat.cast_one, sub_eq_zero]
      have h2n : p * 2 ^ n = (p * 2 ^ (n - 1)) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
        ring
      rw [h2n, pow_mul, h3_half, neg_one_sq]
    have hsub_dvd : 3 ^ (2 ^ n) - 1 ∣ 3 ^ (p * 2 ^ n) - 1 := by
      rw [mul_comm p (2 ^ n), pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (3 ^ (2 ^ n)) 1 p
    have hR_dvd_2n : R ∣ 3 ^ (2 ^ n) - 1 := by
      obtain ⟨S, hS⟩ := hsub_dvd
      rw [hS] at hR_dvd_full
      have hcop_S : R.Coprime S := by
        refine Nat.coprime_of_dvd fun q hq hqR hqS ↦ ?_
        have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (hR_odd.ne_two_of_dvd_nat hqR).symm⟩
        have : Fact q.Prime := ⟨hq⟩
        have hq_3_2n : ((3 : ℕ) : ZMod q) ^ (2 ^ n) = 1 := by
          rw [← hall_2n q hq hqR]
          exact pow_orderOf_eq_one _
        have hq_3_2n' : (3 : ZMod q) ^ (2 ^ n) = 1 := hq_3_2n
        have h1_le : 1 ≤ (3 ^ (2 ^ n)) ^ p :=
          Nat.one_le_pow p _ (Nat.one_le_pow _ 3 (by norm_num))
        have h1_le' : 1 ≤ 3 ^ (2 ^ n) := Nat.one_le_pow _ 3 (by norm_num)
        have hS' : (3 ^ (2 ^ n)) ^ p - 1 = (3 ^ (2 ^ n) - 1) * S := by
          rw [← pow_mul, mul_comm (2 ^ n) p]
          exact hS
        have hcast : ((3 ^ (2 ^ n) - 1) * S : ZMod q) = ((3 ^ (2 ^ n)) ^ p - 1 : ZMod q) := by
          have hz := congrArg (Nat.cast : ℕ → ZMod q) hS'
          rw [Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
            Nat.cast_sub h1_le', Nat.cast_pow, Nat.cast_one] at hz
          exact hz.symm
        rw [hq_3_2n', one_pow, sub_self, zero_mul] at hcast
        have hsum_mod :
            (∑ i ∈ Finset.range p, ((3 : ℕ) : ZMod q) ^ (2 ^ n * i)) = (p : ZMod q) := by
          simp [pow_mul, hq_3_2n']
        have hgeom : ((3 ^ (2 ^ n)) ^ p - 1 : ℕ) =
            (3 ^ (2 ^ n) - 1) * ∑ i ∈ Finset.range p, (3 ^ (2 ^ n)) ^ i := by
          have h2le : 2 ≤ 3 ^ (2 ^ n) := by
            have : 3 ^ 1 ≤ 3 ^ (2 ^ n) :=
              Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
            omega
          have := Nat.geomSum_eq h2le p
          rw [this, Nat.mul_div_cancel' (by
            simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (3 ^ (2 ^ n)) 1 p)]
        have hS_eq_sum : S = ∑ i ∈ Finset.range p, (3 ^ (2 ^ n)) ^ i := by
          have hpos_sub : 0 < 3 ^ (2 ^ n) - 1 := by
            have : 3 ^ 1 ≤ 3 ^ (2 ^ n) :=
              Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
            omega
          exact Nat.eq_of_mul_eq_mul_left hpos_sub (hS'.symm.trans hgeom)
        have hS_zmod : (S : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff S q).mpr hqS
        have hp_zmod : (p : ZMod q) = 0 := by
          have hcast_sum : (S : ZMod q) =
              ∑ i ∈ Finset.range p, ((3 : ℕ) : ZMod q) ^ (2 ^ n * i) := by
            rw [hS_eq_sum]
            push_cast
            simp [pow_mul]
          rw [← hsum_mod, ← hcast_sum, hS_zmod]
        have hq_dvd_p : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hp_zmod
        have hq_eq_p : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p
        subst hq_eq_p
        have hq1 : q ∣ 1 := by
          have hsub : q ∣ R - q * 2 ^ n := Nat.dvd_sub hqR (dvd_mul_right q _)
          have h1 : R - q * 2 ^ n = 1 := by dsimp [R]; omega
          rwa [h1] at hsub
        exact hq.not_dvd_one hq1
      exact hcop_S.dvd_of_dvd_mul_right hR_dvd_full
    have hsq : 3 ^ (2 ^ n) - 1 = (3 ^ (2 ^ (n - 1)) - 1) * (3 ^ (2 ^ (n - 1)) + 1) := by
      have h2n : 2 ^ n = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
      rw [h2n, pow_mul, mul_comm (_ - 1), ← Nat.sq_sub_sq, one_pow]
    have hR_dvd_mul : R ∣ (3 ^ (2 ^ (n - 1)) - 1) * (3 ^ (2 ^ (n - 1)) + 1) := hsq ▸ hR_dvd_2n
    have hcop_sub : R.Coprime (3 ^ (2 ^ (n - 1)) - 1) := by
      refine Nat.coprime_of_dvd fun q hq hqR hq_sub ↦ ?_
      have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (hR_odd.ne_two_of_dvd_nat hqR).symm⟩
      have hq_one : ((3 : ℕ) : ZMod q) ^ (2 ^ (n - 1)) = 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ 3 (by norm_num)),
          Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hq_sub
        exact hq_sub
      have hord_dvd : orderOf ((3 : ℕ) : ZMod q) ∣ 2 ^ (n - 1) :=
        orderOf_dvd_of_pow_eq_one hq_one
      rw [hall_2n q hq hqR] at hord_dvd
      have hle := Nat.le_of_dvd (pow_pos two_pos _) hord_dvd
      have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right one_lt_two (by omega)
      omega
    have hR_dvd_gf : R ∣ Nat.genFermatNumber 3 (n - 1) := hcop_sub.dvd_of_dvd_mul_left hR_dvd_mul
    exact ⟨hR_dvd_gf, Nat.isPrimover_of_dvd_genFermatNumber hR_odd (by omega) hR_dvd_gf⟩

/-! ### 3. Main Theorem 1, $p = 3$ Counterexample, and Remarks -/

/-- **Theorem 1 (Effective primality test for `p * 2 ^ n + 1`)**: for prime `p ≠ 3` and `n > 1`,
`3 ^ ((R - 1) / 2) ≡ -1 (mod R)` holds for `R = p * 2 ^ n + 1` if and only if either `R` is
prime or `R` divides `GF(3, n - 1) = 3 ^ (2 ^ (n - 1)) + 1` and is primover to base `3`. -/
theorem theorem_one {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hn : 1 < n) :
    ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1 ↔
      (p * 2 ^ n + 1).Prime ∨
        (p * 2 ^ n + 1 ∣ Nat.genFermatNumber 3 (n - 1) ∧
          Nat.IsPrimover (p * 2 ^ n + 1) 3) := by
  refine ⟨pow_half_eq_neg_one_imp_prime_or_dvd_genFermatNumber hp hn, ?_⟩
  rintro (hR | ⟨hdvd, _⟩)
  · exact prime_prothPrimeCand_pow_half_eq_neg_one hp hp3 hn hR
  · exact dvd_genFermatNumber_three_pow_half_eq_neg_one hp hn hdvd

/-- **Counterexample at `p = 3` (`README.md#formalization-notes`)**: for `p = 3` and `n = 2`,
`R = 3 * 2 ^ 2 + 1 = 13`
is prime (so the right-hand side of Theorem 1 holds), yet `3 ^ ((13 - 1) / 2) = 3 ^ 6 ≡ 1 ≠ -1
(mod 13)`. -/
theorem counterexample_theorem_one_p_eq_three :
    Nat.Prime 3 ∧ 1 < (2 : ℕ) ∧ (3 * 2 ^ 2 + 1).Prime ∧
      ¬ (3 * 2 ^ 2 + 1 ∣ Nat.genFermatNumber 3 (2 - 1)) ∧
      ((3 : ℕ) : ZMod (3 * 2 ^ 2 + 1)) ^ ((3 * 2 ^ 2 + 1 - 1) / 2) ≠ -1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold Nat.genFermatNumber
    norm_num
  · decide

/-- **Remark 1 (Proth regime `p < 2 ^ n`)**: when `p ≠ 3` is prime, `1 < n`, and `p < 2 ^ n`,
`3 ^ ((R - 1) / 2) ≡ -1 (mod R)` is equivalent to `R = p * 2 ^ n + 1` being prime. -/
theorem remark_one_proth {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hn : 1 < n) (hlt : p < 2 ^ n) :
    ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1 ↔
      (p * 2 ^ n + 1).Prime := by
  refine ⟨fun h3 ↦ ?_, prime_prothPrimeCand_pow_half_eq_neg_one hp hp3 hn⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · have h2 : 2 * 2 ^ n + 1 = 1 * 2 ^ (n + 1) + 1 := by
      rw [_root_.pow_succ']
      ring
    rw [h2] at h3 ⊢
    exact Nat.proth_primality (k := 1) (n := n + 1) (by decide : Odd 1)
      (by have := Nat.one_le_two_pow (n := n + 1); omega) h3
  · exact Nat.proth_primality (hp.odd_of_ne_two hp2) hlt h3

/-- **Remark 1 (Large-`p` regime `p > (3 ^ (2 ^ n) + 1) / 2`)**: when `p` is prime, `1 < n`,
and `p > GF(3, n) / 2`, `R = p * 2 ^ n + 1` exceeds `GF(3, n - 1)` (and `p > 41`, so `p ≠ 3`),
hence `3 ^ ((R - 1) / 2) ≡ -1 (mod R)` is equivalent to `R` being prime. -/
theorem remark_one_large_prime {p n : ℕ} (hp : p.Prime) (hn : 1 < n)
    (hlarge : Nat.genFermatNumber 3 n / 2 < p) :
    ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1 ↔
      (p * 2 ^ n + 1).Prime := by
  have hp3 : p ≠ 3 := by
    have h82 : 82 ≤ Nat.genFermatNumber 3 n := by
      have hmono := Nat.genFermatNumber_mono (a := 3) (by norm_num) (show 2 ≤ n by omega)
      have h2 : Nat.genFermatNumber 3 2 = 82 := by
        unfold Nat.genFermatNumber
        norm_num
      omega
    omega
  rw [theorem_one hp hp3 hn]
  refine ⟨fun h ↦ h.resolve_right ?_, Or.inl⟩
  rintro ⟨hdvd, _⟩
  have hgt : Nat.genFermatNumber 3 (n - 1) < p * 2 ^ n + 1 := by
    have hle1 : Nat.genFermatNumber 3 (n - 1) ≤ Nat.genFermatNumber 3 n :=
      Nat.genFermatNumber_mono (by norm_num) (by omega)
    have hle2 : Nat.genFermatNumber 3 n ≤ 2 * (Nat.genFermatNumber 3 n / 2) + 1 := by omega
    have h4 : 4 ≤ 2 ^ n := by
      have hle : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
      omega
    nlinarith
  have hle_dvd : p * 2 ^ n + 1 ≤ Nat.genFermatNumber 3 (n - 1) :=
    Nat.le_of_dvd (Nat.genFermatNumber_pos 3 (n - 1)) hdvd
  omega

/-- **Remark 2 (Non-Fermat-divisor primality certificate)**: if `p` is prime, `1 < n`,
`3 ^ ((R - 1) / 2) ≡ -1 (mod R)`, and `R` does not divide `GF(3, n - 1)`, then `R` is prime. -/
theorem remark_two_not_fermat_factor {p n : ℕ} (hp : p.Prime) (hn : 1 < n)
    (h3 : ((3 : ℕ) : ZMod (p * 2 ^ n + 1)) ^ ((p * 2 ^ n + 1 - 1) / 2) = -1)
    (hndvd : ¬ (p * 2 ^ n + 1 ∣ Nat.genFermatNumber 3 (n - 1))) :
    (p * 2 ^ n + 1).Prime :=
  (pow_half_eq_neg_one_imp_prime_or_dvd_genFermatNumber hp hn h3).resolve_right fun h ↦ hndvd h.1

/-- Concrete positive witness in the `p > 2 ^ n` regime: for `p = 13` and `n = 2`,
`R = 13 * 2 ^ 2 + 1 = 53` passes the base-`3` test and is prime. -/
theorem witness_primality_13_two :
    ((3 : ℕ) : ZMod (13 * 2 ^ 2 + 1)) ^ ((13 * 2 ^ 2 + 1 - 1) / 2) = -1 ∧
      (13 * 2 ^ 2 + 1).Prime :=
  ⟨by decide, by norm_num⟩

end Papers.arxiv_1811_06070
