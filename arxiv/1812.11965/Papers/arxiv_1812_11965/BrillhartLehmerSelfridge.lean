module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tejas R. Rao, "Relaxing the size
   constraints on the criterion of Proth", arXiv:1812.11965 (v1),
   https://arxiv.org/abs/1812.11965. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic


/-!
# Brillhart–Lehmer–Selfridge Prime-Power Primality Criterion

This module formalizes the prime-power extension of the Brillhart–Lehmer–Selfridge primality test
(Theorem 1 of Tejas R. Rao, *Relaxing the size constraints on the criterion of Proth*,
`arXiv:1812.11965v1`) together with its sharp parity repair (`Even m`), the classical `z = 1`
Brillhart–Lehmer–Selfridge specialization, intended-domain prime witnesses (both odd `p` and
`p = 2`), and explicit counterexamples showing why `Even m` cannot be omitted or weakened to
`Odd N` alone or `Odd p` alone.

## Main declarations

- `Papers.arxiv_1812_11965.bls_prime_power_criterion`: repaired prime-power
  Brillhart–Lehmer–Selfridge criterion for `N = m * p ^ z + 1` (`p` prime, `m` positive even).
- `Papers.arxiv_1812_11965.bls_criterion`: classical `z = 1` Brillhart–Lehmer–Selfridge
  criterion (`p` prime, `m` positive even).
- `Papers.arxiv_1812_11965.theorem_1_counterexample_p_two`: counterexample
  `N = 15 = 7 * 2 ^ 1 + 1` showing `Odd N` alone without `Even m` is insufficient.
- `Papers.arxiv_1812_11965.theorem_1_counterexample_m_odd`: counterexample
  `N = 66 = 13 * 5 ^ 1 + 1` showing `Odd p` alone without `Even m` is insufficient.
- `Papers.arxiv_1812_11965.witness_bls_37` and
  `Papers.arxiv_1812_11965.witness_bls_even_p_two_41`: intended-domain prime certificates for
  `37 = 4 * 3 ^ 2 + 1` and `41 = 10 * 2 ^ 2 + 1`.

## Source correspondence

- `main.tex` (Theorem 1, lines 79–87):
  `Papers.arxiv_1812_11965.bls_prime_power_criterion`,
  `Papers.arxiv_1812_11965.theorem_1_counterexample_p_two`,
  `Papers.arxiv_1812_11965.theorem_1_counterexample_m_odd`.
- `main.tex` (lines 70–75):
  `Papers.arxiv_1812_11965.bls_criterion`.

## Implementation notes

Theorem 1 in `arXiv:1812.11965v1` omits the parity condition `m` even (equivalently `p` odd and
`N` odd when `p ≠ 2`, while remaining valid for `p = 2` whenever `m` is even); see `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1812_11965

private lemma pow_eq_one_of_forall_primeFactors_cast_eq_one {N k : ℕ} (hN : 0 < N)
    (a : ZMod N)
    (h : ∀ r ∈ N.primeFactors,
      (ZMod.castHom (Nat.ordProj_dvd N r) (ZMod (r ^ N.factorization r)) a) ^ k = 1) :
    a ^ k = 1 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hprod : ∏ r ∈ N.primeFactors, r ^ N.factorization r = N :=
    (Nat.prod_primeFactors_pow_factorization hN.ne').symm
  have hdvd : (N : ℤ) ∣ ((a.val : ℤ) ^ k - 1) := by
    set aval : ℕ := a.val
    rw [← hprod, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime ?_ fun r hr ↦ ?_
    · intro r₁ hr₁ r₂ hr₂ hne
      have hp₁ : r₁.Prime := Nat.prime_of_mem_primeFactors hr₁
      have hp₂ : r₂.Prime := Nat.prime_of_mem_primeFactors hr₂
      exact Nat.isCoprime_iff_coprime.mpr
        (((Nat.coprime_primes hp₁ hp₂).mpr hne).pow (N.factorization r₁) (N.factorization r₂))
    · have hr_eq := h r hr
      have hcast :
          (ZMod.castHom (Nat.ordProj_dvd N r) (ZMod (r ^ N.factorization r)) a) =
            (aval : ZMod (r ^ N.factorization r)) := by
        simp [ZMod.castHom_apply, aval]
      rw [hcast] at hr_eq
      have hsub : (((aval : ℤ) ^ k - 1 : ℤ) : ZMod (r ^ N.factorization r)) = 0 := by
        push_cast
        rw [hr_eq, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((aval : ℤ) ^ k - 1)
        (r ^ N.factorization r)).mp hsub
  have h0 : (((a.val : ℤ) ^ k - 1 : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((a.val : ℤ) ^ k - 1) N).mpr hdvd
  push_cast at h0
  have h1 : (a.val : ZMod N) ^ k = 1 := sub_eq_zero.mp h0
  simpa using h1

private lemma prime_pow_dvd_of_pow_dvd {p z m d : ℕ} (hp : p.Prime) (hz : 1 ≤ z)
    (hm : 0 < m) (hd1 : d ∣ m * p ^ z) (hd2 : ¬ d ∣ m * p ^ (z - 1)) :
    p ^ z ∣ d := by
  have hm1_ne : m * p ^ (z - 1) ≠ 0 := mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)
  have hm_ne : m * p ^ z ≠ 0 := mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)
  have hd_ne : d ≠ 0 := by
    rintro rfl
    exact hm_ne (zero_dvd_iff.mp hd1)
  have hlt : (m * p ^ (z - 1)).factorization p < d.factorization p := by
    by_contra hle
    push Not at hle
    refine hd2 ((Nat.factorization_le_iff_dvd hd_ne hm1_ne).mp fun q ↦ ?_)
    by_cases hqp : q = p
    · subst hqp
      omega
    · have hle1 := (Nat.factorization_le_iff_dvd hd_ne hm_ne).mpr hd1 q
      have hp_fac : (p ^ z).factorization q = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
          Finsupp.single_eq_of_ne hqp, smul_zero]
      have hp1_fac : (p ^ (z - 1)).factorization q = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
          Finsupp.single_eq_of_ne hqp, smul_zero]
      rw [Nat.factorization_mul hm.ne' (pow_ne_zero z hp.ne_zero), Finsupp.add_apply,
        hp_fac, add_zero] at hle1
      rw [Nat.factorization_mul hm.ne' (pow_ne_zero (z - 1) hp.ne_zero), Finsupp.add_apply,
        hp1_fac, add_zero]
      exact hle1
  have hz_le : z ≤ d.factorization p := by
    have hm1_eq : (m * p ^ (z - 1)).factorization p = m.factorization p + (z - 1) := by
      rw [Nat.factorization_mul hm.ne' (pow_ne_zero (z - 1) hp.ne_zero), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
    omega
  exact (hp.pow_dvd_iff_le_factorization hd_ne).mpr hz_le

/-- **Repaired Theorem 1 (Brillhart–Lehmer–Selfridge prime-power test)**:
For `N = m * p ^ z + 1` with `p` prime, `m` a positive even integer, and `z ≥ 1`, if
`Real.sqrt N < 2 * p ^ z + 1`, `a ^ (N - 1) ≡ 1 [MOD N]`, and `a ^ (m * p ^ (z - 1)) ≢ 1 [MOD N]`,
then `N` is prime. -/
theorem bls_prime_power_criterion
    {N m p z : ℕ} {a : ℤ}
    (hp : p.Prime)
    (hm_pos : 0 < m) (hm_even : Even m) (hz : 1 ≤ z)
    (hN : N = m * p ^ z + 1)
    (hbound : Real.sqrt (N : ℝ) < 2 * (p : ℝ) ^ z + 1)
    (ha1 : (a : ZMod N) ^ (N - 1) = 1)
    (ha2 : (a : ZMod N) ^ (m * p ^ (z - 1)) ≠ 1) :
    N.Prime := by
  have hp_pos : 0 < p := hp.pos
  have hpz_pos : 0 < p ^ z := pow_pos hp_pos z
  have hN_pos : 0 < N := by omega
  have hN1 : N - 1 = m * p ^ z := by omega
  have hN_odd : Odd N := by
    rw [hN]
    exact (hm_even.mul_right (p ^ z)).add_one
  have hsq_bound : N < (2 * p ^ z + 1) ^ 2 := by
    have hlt_real : (N : ℝ) < (2 * (p : ℝ) ^ z + 1) ^ 2 := by
      have hpos : (0 : ℝ) < 2 * (p : ℝ) ^ z + 1 := by positivity
      calc (N : ℝ) = (Real.sqrt (N : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
        _ < (2 * (p : ℝ) ^ z + 1) ^ 2 :=
            pow_lt_pow_left₀ hbound (Real.sqrt_nonneg _) (by norm_num)
    exact_mod_cast hlt_real
  have hexists_r : ∃ r ∈ N.primeFactors,
      (ZMod.castHom (Nat.ordProj_dvd N r) (ZMod (r ^ N.factorization r))
        (a : ZMod N)) ^ (m * p ^ (z - 1)) ≠ 1 := by
    by_contra hno
    push Not at hno
    exact ha2 (pow_eq_one_of_forall_primeFactors_cast_eq_one hN_pos (a : ZMod N) hno)
  obtain ⟨r, hr_mem, hr_ne⟩ := hexists_r
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_odd : Odd r := hN_odd.of_dvd_nat hr_dvd
  set e := N.factorization r
  have he_pos : 1 ≤ e := hr_prime.factorization_pos_of_dvd hN_pos.ne' hr_dvd
  let b : ZMod (r ^ e) := ZMod.castHom (Nat.ordProj_dvd N r) (ZMod (r ^ e)) (a : ZMod N)
  have hb1 : b ^ (m * p ^ z) = 1 := by
    have h1 := congr_arg (ZMod.castHom (Nat.ordProj_dvd N r) (ZMod (r ^ e))) ha1
    rw [hN1, map_pow, map_one] at h1
    exact h1
  let u : (ZMod (r ^ e))ˣ :=
    Units.mkOfMulEqOne b (b ^ (m * p ^ z - 1)) (by
      have hm_ne : 1 ≤ m * p ^ z := Nat.mul_pos hm_pos hpz_pos
      calc b * b ^ (m * p ^ z - 1) = b ^ (1 + (m * p ^ z - 1)) := by rw [pow_add, pow_one]
        _ = b ^ (m * p ^ z) := by rw [Nat.add_sub_cancel' hm_ne]
        _ = 1 := hb1)
  have hu : (u : ZMod (r ^ e)) = b := rfl
  have hu1 : u ^ (m * p ^ z) = 1 := by
    ext
    simp [hu, hb1]
  have hu2 : u ^ (m * p ^ (z - 1)) ≠ 1 := by
    intro heq
    apply hr_ne
    have hval := congr_arg Units.val heq
    simpa [b, hu] using hval
  have hord1 : orderOf u ∣ m * p ^ z := orderOf_dvd_of_pow_eq_one hu1
  have hord2 : ¬ orderOf u ∣ m * p ^ (z - 1) :=
    fun hd ↦ hu2 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hre_ne : r ^ e ≠ 0 := pow_ne_zero e hr_prime.ne_zero
  have : NeZero (r ^ e) := ⟨hre_ne⟩
  have hord_dvd_tot : orderOf u ∣ (r ^ e).totient := by
    have hpow := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units_eq_totient] at hpow
  rw [Nat.totient_prime_pow hr_prime he_pos] at hord_dvd_tot
  have hr_ne_p : r ≠ p := by
    intro heq
    have hp_dvd_N : p ∣ N := heq ▸ hr_dvd
    have hp_dvd_pz : p ∣ m * p ^ z :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    exact hp.not_dvd_one ((Nat.dvd_add_right hp_dvd_pz).mp (hN ▸ hp_dvd_N))
  have h2pz_dvd_r1 : 2 * p ^ z ∣ r - 1 := by
    rcases hp.eq_two_or_odd with rfl | hp_odd_mod
    · obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hm_even
      have ht_pos : 0 < t := by omega
      have hmul1 : m * 2 ^ z = t * 2 ^ (z + 1) := by
        rw [ht, pow_succ]
        ring
      have hmul2 : m * 2 ^ (z - 1) = t * 2 ^ z := by
        calc
          m * 2 ^ (z - 1) = t * (2 ^ (z - 1) * 2) := by rw [ht]; ring
          _ = t * 2 ^ z := by rw [← pow_succ, Nat.sub_add_cancel hz]
      have h2z1_dvd_ord : 2 ^ (z + 1) ∣ orderOf u :=
        prime_pow_dvd_of_pow_dvd Nat.prime_two (by omega) ht_pos
          (hmul1 ▸ hord1) (hmul2 ▸ hord2)
      have h2z1_dvd_tot : 2 ^ (z + 1) ∣ r ^ (e - 1) * (r - 1) :=
        h2z1_dvd_ord.trans hord_dvd_tot
      have hcop : Nat.Coprime (2 ^ (z + 1)) (r ^ (e - 1)) :=
        ((Nat.coprime_primes Nat.prime_two hr_prime).mpr hr_ne_p.symm).pow (z + 1) (e - 1)
      have h2z1_dvd_r1 : 2 ^ (z + 1) ∣ r - 1 := hcop.dvd_of_dvd_mul_left h2z1_dvd_tot
      rwa [pow_succ, mul_comm (2 ^ z) 2] at h2z1_dvd_r1
    · have hp_odd : Odd p := Nat.odd_iff.mpr hp_odd_mod
      have hpz_dvd_ord : p ^ z ∣ orderOf u :=
        prime_pow_dvd_of_pow_dvd hp hz hm_pos hord1 hord2
      have hpz_dvd_tot : p ^ z ∣ r ^ (e - 1) * (r - 1) := hpz_dvd_ord.trans hord_dvd_tot
      have hcop : Nat.Coprime (p ^ z) (r ^ (e - 1)) :=
        ((Nat.coprime_primes hp hr_prime).mpr hr_ne_p.symm).pow z (e - 1)
      have hpz_dvd_r1 : p ^ z ∣ r - 1 := hcop.dvd_of_dvd_mul_left hpz_dvd_tot
      have h2_dvd_r1 : 2 ∣ r - 1 := Even.two_dvd (hr_odd.tsub_odd odd_one)
      have hcop2 : Nat.Coprime 2 (p ^ z) := (hp_odd.pow).coprime_two_left
      exact hcop2.mul_dvd_of_dvd_of_dvd h2_dvd_r1 hpz_dvd_r1
  have hr_pos : 2 ≤ r := hr_prime.two_le
  have hr_ge : 2 * p ^ z + 1 ≤ r := by
    have := Nat.le_of_dvd (by omega) h2pz_dvd_r1
    omega
  obtain ⟨q, hq_eq⟩ := hr_dvd
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq_eq
    omega
  have h2pz_dvd_N1 : 2 * p ^ z ∣ r * q - 1 := by
    rw [← hq_eq, hN1]
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hm_even
    rw [ht]
    exact ⟨t, by ring⟩
  have h2pz_dvd_q1 : 2 * p ^ z ∣ q - 1 := by
    obtain ⟨t, ht⟩ := h2pz_dvd_r1
    have hr_eq : r = 2 * p ^ z * t + 1 := by omega
    have hsplit : r * q - 1 = 2 * p ^ z * (t * q) + (q - 1) := by
      rw [hr_eq]
      have : (2 * p ^ z * t + 1) * q = 2 * p ^ z * (t * q) + q := by ring
      omega
    rw [hsplit] at h2pz_dvd_N1
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h2pz_dvd_N1
  have hq_eq_one : q = 1 := by
    by_contra hq_ne1
    have hq_ge : 2 * p ^ z + 1 ≤ q := by
      have := Nat.le_of_dvd (by omega) h2pz_dvd_q1
      omega
    have hN_ge : (2 * p ^ z + 1) ^ 2 ≤ N := by
      rw [hq_eq, sq]
      exact Nat.mul_le_mul hr_ge hq_ge
    omega
  rw [hq_eq, hq_eq_one, mul_one]
  exact hr_prime

/-- **Brillhart–Lehmer–Selfridge criterion (`z = 1` specialization)**:
For `N = m * p + 1` with `p` prime and `m` a positive even integer, if
`Real.sqrt N < 2 * p + 1`, `a ^ (N - 1) ≡ 1 [MOD N]`, and `a ^ m ≢ 1 [MOD N]`, then `N` is prime. -/
theorem bls_criterion
    {N m p : ℕ} {a : ℤ}
    (hp : p.Prime)
    (hm_pos : 0 < m) (hm_even : Even m)
    (hN : N = m * p + 1)
    (hbound : Real.sqrt (N : ℝ) < 2 * (p : ℝ) + 1)
    (ha1 : (a : ZMod N) ^ (N - 1) = 1)
    (ha2 : (a : ZMod N) ^ m ≠ 1) :
    N.Prime :=
  bls_prime_power_criterion hp hm_pos hm_even le_rfl (by simpa using hN)
    (by simpa using hbound) ha1 (by simpa using ha2)

/-- Counterexample showing `Even m` cannot be replaced by `Odd N` when `p = 2`:
`N = 15 = 7 * 2 ^ 1 + 1` is odd and composite, `2 * 2 ^ 1 + 1 = 5 > √15`, `4 ^ 14 ≡ 1 [MOD 15]`,
and `4 ^ 7 ≢ 1 [MOD 15]`. -/
theorem theorem_1_counterexample_p_two :
    ∃ (N m p z : ℕ) (a : ℤ),
      p.Prime ∧ Odd N ∧ 0 < m ∧ 1 ≤ z ∧ N = m * p ^ z + 1 ∧
      Real.sqrt (N : ℝ) < 2 * (p : ℝ) ^ z + 1 ∧
      (a : ZMod N) ^ (N - 1) = 1 ∧
      (a : ZMod N) ^ (m * p ^ (z - 1)) ≠ 1 ∧
      ¬ N.Prime := by
  refine ⟨15, 7, 2, 1, 4, Nat.prime_two, by decide, by decide, by decide, rfl, ?_, by decide,
    by decide, by decide⟩
  norm_num
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Counterexample showing `Even m` cannot be replaced by `Odd p` alone:
`N = 66 = 13 * 5 ^ 1 + 1` is composite, `2 * 5 ^ 1 + 1 = 11 > √66`, `25 ^ 65 ≡ 1 [MOD 66]`, and
`25 ^ 13 ≢ 1 [MOD 66]`. -/
theorem theorem_1_counterexample_m_odd :
    ∃ (N m p z : ℕ) (a : ℤ),
      p.Prime ∧ Odd p ∧ 0 < m ∧ 1 ≤ z ∧ N = m * p ^ z + 1 ∧
      Real.sqrt (N : ℝ) < 2 * (p : ℝ) ^ z + 1 ∧
      (a : ZMod N) ^ (N - 1) = 1 ∧
      (a : ZMod N) ^ (m * p ^ (z - 1)) ≠ 1 ∧
      ¬ N.Prime := by
  refine ⟨66, 13, 5, 1, 25, by decide, by decide, by decide, by decide, rfl, ?_, by decide,
    by decide, by decide⟩
  norm_num
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Intended-domain witness for `bls_prime_power_criterion` with odd prime `p = 3`:
`37 = 4 * 3 ^ 2 + 1` is certified prime via `m = 4`, `p = 3`, `z = 2`, and `a = 2`. -/
theorem witness_bls_37 : (37 : ℕ).Prime := by
  refine bls_prime_power_criterion (m := 4) (p := 3) (z := 2) (a := 2)
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (by decide) (by decide)
  norm_num
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Intended-domain witness for `bls_prime_power_criterion` with `p = 2` and `m` even:
`41 = 10 * 2 ^ 2 + 1` is certified prime via `m = 10`, `p = 2`, `z = 2`, and `a = 3`. -/
theorem witness_bls_even_p_two_41 : (41 : ℕ).Prime := by
  refine bls_prime_power_criterion (m := 10) (p := 2) (z := 2) (a := 3)
    Nat.prime_two (by decide) (by decide) (by decide) rfl ?_ (by decide) (by decide)
  norm_num
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end Papers.arxiv_1812_11965
