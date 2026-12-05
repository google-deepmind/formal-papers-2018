module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sanhan M. S. Khasraw,
"What is the probability that two elements of a finite ring have product zero?",
arXiv:1810.13312 (v1), https://arxiv.org/abs/1810.13312. Original paper copyright (c) 2018
Sanhan M. S. Khasraw, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1810_13312.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Data.ZMod.Count

/-!
# Zero-Product Probability of Integer Residue Rings

This file computes the zero-product pair count and the rational zero-product probability
`Papers.arxiv_1810_13312.Ring.zeroProdProb (ZMod n)` for integer residue rings `ZMod n`. For any
nonzero modulus `n`, each residue `x : ZMod n` has annihilator of cardinality `Nat.gcd x.val n`,
identifying the number of zero-product pairs with Pillai's gcd sum
`∑ x : ZMod n, Nat.gcd x.val n`. Evaluating this count on prime powers `ZMod (p ^ k)` yields
`((k + 1) * p - k) / p ^ (k + 1)`, and the Chinese remainder isomorphism `ZMod.equivPi` /
`ZMod.prodEquivPi` extends the formula multiplicatively to arbitrary positive moduli `n`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1810_13312`:

- `ZMod.card_annihilator_span_singleton`: for `[NeZero n]` and `x : ZMod n`, the annihilator
  ideal `(Ideal.span ({x} : Set (ZMod n))).annihilator` has cardinality `Nat.gcd x.val n`.
- `ZMod.card_zeroProdPairs_eq_sum_gcd`: for `[NeZero n]`, `Nat.card (Ring.zeroProdPairs (ZMod n))`
  equals `∑ x : ZMod n, Nat.gcd x.val n`.
- `ZMod.card_zeroProdPairs_prime_pow`: for prime `p` and `1 ≤ k`, `ZMod (p ^ k)` has
  `((k + 1) * p - k) * p ^ (k - 1)` zero-product pairs.
- `ZMod.zeroProdProb_prime_pow`, `ZMod.zeroProdProb_prime`: prime-power formula
  `Ring.zeroProdProb (ZMod (p ^ k)) = ((k + 1) * p - k) / p ^ (k + 1)` for all `k : ℕ`, and its
  prime-modulus specialization `(2 * p - 1) / p ^ 2`.
- `ZMod.zeroProdProb_mul_of_coprime`, `ZMod.zeroProdProb_prod_of_pairwise_coprime`:
  multiplicativity of `Ring.zeroProdProb (ZMod ·)` across coprime moduli via the Chinese
  remainder theorem.
- `ZMod.zeroProdProb_zmod`, `ZMod.zeroProdProb_eq_prod_of_prod_prime_pow`: explicit product
  formulas for `Ring.zeroProdProb (ZMod n)` over `n.primeFactors` (for `n ≠ 0`) and over any
  indexed factorization `n = ∏ i, p i ^ k i` into powers of distinct primes.
- `ZMod.zeroProdProb_zmod_four`, `ZMod.zeroProdProb_zmod_nine`, `ZMod.zeroProdProb_zmod_six`,
  `ZMod.zeroProdProb_zmod_twelve`: concrete evaluations on `ZMod 4`, `ZMod 9`, `ZMod 6`, and
  `ZMod 12`.

## Source correspondence

- Section 3, Theorem 3.1 (lines 168–174 of `arXiv:1810.13312v1`): element annihilator size
  (`ZMod.card_annihilator_span_singleton`), total zero-product pair count `(k + 1) p^k - k p^{k-1}`
  (`ZMod.card_zeroProdPairs_prime_pow`), and prime-power probability formula
  `P(ℤ_{p^k}) = ((k + 1) p - k) / p^{k + 1}` (`ZMod.zeroProdProb_prime_pow`, generalizing `k ≥ 1`
  to all `k : ℕ`).
- Section 3, Corollary 3.2 (lines 176–181 of `arXiv:1810.13312v1`): Chinese remainder product
  formula `P(ℤ_n) = ∏_{i=1}^r ((k_i + 1) p_i - k_i) / p_i^{k_i + 1}` (`ZMod.zeroProdProb_zmod`,
  `ZMod.zeroProdProb_eq_prod_of_prod_prime_pow`; in line 177 of `main.tex`, the denominator is
  printed without the subscript `i` as `p^{k_i + 1}` where `p_i^{k_i + 1}` is intended, as written
  in its proof on line 180).
-/

public section

open scoped Function

namespace Papers.arxiv_1810_13312

namespace ZMod

/-- Auxiliary characterization: for `[NeZero n]`, `x * y = 0` in `ZMod n` if and only if
`n / Nat.gcd x.val n` divides `y.val`. -/
private lemma mul_eq_zero_iff_div_gcd_dvd_val {n : ℕ} [NeZero n] (x y : _root_.ZMod n) :
    x * y = 0 ↔ n / Nat.gcd x.val n ∣ y.val := by
  have hcast : x * y = ((x.val * y.val : ℕ) : _root_.ZMod n) := by
    push_cast
    rw [_root_.ZMod.natCast_zmod_val, _root_.ZMod.natCast_zmod_val]
  rw [hcast, _root_.ZMod.natCast_eq_zero_iff]
  set g := Nat.gcd x.val n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.val (NeZero.pos n)
  have hg_dvd_x : g ∣ x.val := Nat.gcd_dvd_left x.val n
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right x.val n
  refine ⟨fun hdvd ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hmul : g * (n / g) ∣ g * ((x.val / g) * y.val) := by
      calc g * (n / g) = n := Nat.mul_div_cancel' hg_dvd_n
        _ ∣ x.val * y.val := hdvd
        _ = g * ((x.val / g) * y.val) := by
          nth_rw 1 [← Nat.mul_div_cancel' hg_dvd_x]
          ring
    exact (Nat.coprime_div_gcd_div_gcd hg_pos).symm.dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left hg_pos).mp hmul)
  · obtain ⟨u, hu⟩ := hg_dvd_x
    refine ⟨u * q, ?_⟩
    calc x.val * y.val = (g * u) * ((n / g) * q) := by rw [← hu, ← hq]
      _ = (g * (n / g)) * (u * q) := by ring
      _ = n * (u * q) := by rw [Nat.mul_div_cancel' hg_dvd_n]

/-- For any nonzero modulus `n` and residue class `x : ZMod n`, the annihilator ideal of `{x}`
in `ZMod n` has cardinality `Nat.gcd x.val n`. -/
theorem card_annihilator_span_singleton {n : ℕ} [NeZero n] (x : _root_.ZMod n) :
    Nat.card ↥(Ideal.span ({x} : Set (_root_.ZMod n))).annihilator = Nat.gcd x.val n := by
  classical
  set g := Nat.gcd x.val n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.val (NeZero.pos n)
  have : NeZero g := ⟨hg_pos.ne'⟩
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right x.val n
  have hmem : ∀ y : _root_.ZMod n,
      y ∈ (Ideal.span ({x} : Set (_root_.ZMod n))).annihilator ↔ n / g ∣ y.val := by
    intro y
    rw [Ideal.span, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm,
      mul_eq_zero_iff_div_gcd_dvd_val]
  have heq : Nat.card ↥(Ideal.span ({x} : Set (_root_.ZMod n))).annihilator =
      ∑ y : _root_.ZMod n, if n / g ∣ y.val then 1 else 0 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
  rw [heq, _root_.ZMod.sum_ite_dvd_val hg_dvd_n (fun _ ↦ (1 : ℕ)), Finset.sum_const,
    Finset.card_univ, _root_.ZMod.card, smul_eq_mul, mul_one]

/-- For any nonzero modulus `n`, the number of zero-product pairs in `ZMod n` equals Pillai's
gcd sum `∑ x : ZMod n, Nat.gcd x.val n`. -/
theorem card_zeroProdPairs_eq_sum_gcd (n : ℕ) [NeZero n] :
    Nat.card (Ring.zeroProdPairs (_root_.ZMod n)) = ∑ x : _root_.ZMod n, Nat.gcd x.val n := by
  rw [Ring.card_zeroProdPairs_eq_sum_card_annihilator]
  exact Finset.sum_congr rfl fun x _ ↦ card_annihilator_span_singleton x

/-- Auxiliary identity valid for all `k : ℕ` (avoiding truncated exponent subtraction at `k = 0`):
`p * Nat.card (Ring.zeroProdPairs (ZMod (p ^ k))) = ((k + 1) * p - k) * p ^ k`. -/
private lemma mul_card_zeroProdPairs_prime_pow {p k : ℕ} (hp : p.Prime) :
    p * Nat.card (Ring.zeroProdPairs (_root_.ZMod (p ^ k))) = ((k + 1) * p - k) * p ^ k := by
  induction k with
  | zero =>
    have hcard : Nat.card (Ring.zeroProdPairs (_root_.ZMod (p ^ 0))) = 1 := by
      rw [pow_zero, card_zeroProdPairs_eq_sum_gcd 1]
      simp
    rw [hcard]
    simp
  | succ k ih =>
    classical
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
    have hdiv : p ^ (k + 1) / p ^ k = p := by
      rw [pow_succ, Nat.mul_div_cancel_left p (pow_pos hp.pos k)]
    have hdvd : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : _root_.ZMod (p ^ (k + 1)) ↦ p ∣ x.val)
      (fun x ↦ Nat.gcd x.val (p ^ (k + 1)))).symm
    have hmult :
        (∑ x : _root_.ZMod (p ^ (k + 1)) with p ∣ x.val, Nat.gcd x.val (p ^ (k + 1))) =
          ((k + 1) * p - k) * p ^ k := by
      calc
        (∑ x : _root_.ZMod (p ^ (k + 1)) with p ∣ x.val, Nat.gcd x.val (p ^ (k + 1)))
            = ∑ x : _root_.ZMod (p ^ (k + 1)),
                if p ^ (k + 1) / p ^ k ∣ x.val then
                  p * Nat.gcd (x.val / (p ^ (k + 1) / p ^ k)) (p ^ k)
                else 0 := by
              rw [hdiv, Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              split_ifs with hpx
              · set v := x.val
                calc Nat.gcd v (p ^ (k + 1))
                    = Nat.gcd (p * (v / p)) (p * p ^ k) := by
                      rw [Nat.mul_div_cancel' hpx, pow_succ']
                  _ = p * Nat.gcd (v / p) (p ^ k) := Nat.gcd_mul_left p _ _
              · rfl
        _ = ∑ y : _root_.ZMod (p ^ k), p * Nat.gcd y.val (p ^ k) :=
            _root_.ZMod.sum_ite_dvd_val hdvd (fun u ↦ p * Nat.gcd u (p ^ k))
        _ = p * Nat.card (Ring.zeroProdPairs (_root_.ZMod (p ^ k))) := by
            rw [← Finset.mul_sum, card_zeroProdPairs_eq_sum_gcd]
        _ = ((k + 1) * p - k) * p ^ k := ih
    have hcop_sum :
        (∑ x : _root_.ZMod (p ^ (k + 1)) with ¬ p ∣ x.val, Nat.gcd x.val (p ^ (k + 1))) =
          (p - 1) * p ^ k := by
      have hunit :
          ∀ x : _root_.ZMod (p ^ (k + 1)), ¬ p ∣ x.val → Nat.gcd x.val (p ^ (k + 1)) = 1 :=
        fun x hpx ↦ ((hp.coprime_iff_not_dvd.mpr hpx).symm.pow_right (k + 1)).gcd_eq_one
      have h1 := _root_.ZMod.sum_ite_dvd_val hdvd (fun _ ↦ (1 : ℕ))
      rw [hdiv, Finset.sum_const, Finset.card_univ, _root_.ZMod.card, smul_eq_mul, mul_one,
        ← Finset.sum_filter] at h1
      have htot := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (_root_.ZMod (p ^ (k + 1)))) (fun x ↦ p ∣ x.val) (fun _ ↦ (1 : ℕ))
      rw [h1] at htot
      conv_rhs at htot =>
        rw [Finset.sum_const, Finset.card_univ, _root_.ZMod.card, smul_eq_mul, mul_one]
      calc
        (∑ x : _root_.ZMod (p ^ (k + 1)) with ¬ p ∣ x.val, Nat.gcd x.val (p ^ (k + 1)))
            = ∑ _x : _root_.ZMod (p ^ (k + 1)) with ¬ p ∣ _x.val, 1 :=
              Finset.sum_congr rfl fun x hx ↦ hunit x (Finset.mem_filter.mp hx).2
        _ = p ^ (k + 1) - p ^ k := by omega
        _ = (p - 1) * p ^ k := by rw [Nat.sub_mul, one_mul, pow_succ']
    have hcoeff : ((k + 1) * p - k) + (p - 1) = (k + 1 + 1) * p - (k + 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp.pos
      have h1 : (k + 1) * p = k * p + p := add_one_mul k p
      have h2 : (k + 1 + 1) * p = k * p + p + p := by ring
      omega
    have hsum_step : Nat.card (Ring.zeroProdPairs (_root_.ZMod (p ^ (k + 1)))) =
        ((k + 1 + 1) * p - (k + 1)) * p ^ k := by
      rw [card_zeroProdPairs_eq_sum_gcd, hpart, hmult, hcop_sum, ← add_mul, hcoeff]
    rw [hsum_step]
    calc p * (((k + 1 + 1) * p - (k + 1)) * p ^ k)
        = ((k + 1 + 1) * p - (k + 1)) * (p ^ k * p) := by ring
      _ = ((k + 1 + 1) * p - (k + 1)) * p ^ (k + 1) := by rw [← pow_succ]

/-- For any prime `p` and exponent `k ≥ 1`, the number of ordered pairs in `ZMod (p ^ k)` with
product zero equals `((k + 1) * p - k) * p ^ (k - 1)`. -/
theorem card_zeroProdPairs_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (Ring.zeroProdPairs (_root_.ZMod (p ^ k))) = ((k + 1) * p - k) * p ^ (k - 1) := by
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
  rw [mul_card_zeroProdPairs_prime_pow hp, hpow]
  ring

/-- For any prime `p` and natural number `k`, the zero-product probability of `ZMod (p ^ k)` is
`((k + 1) * p - k) / p ^ (k + 1)`. -/
theorem zeroProdProb_prime_pow {p k : ℕ} (hp : p.Prime) :
    Ring.zeroProdProb (_root_.ZMod (p ^ k)) = ((k + 1 : ℚ) * p - k) / (p : ℚ) ^ (k + 1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hle : k ≤ (k + 1) * p := by
    calc k ≤ k + 1 := Nat.le_succ k
      _ ≤ (k + 1) * p := Nat.le_mul_of_pos_right (k + 1) hp.pos
  have hmul_q : (p : ℚ) * Nat.card (Ring.zeroProdPairs (_root_.ZMod (p ^ k))) =
      ((k + 1 : ℚ) * p - k) * (p : ℚ) ^ k := by
    have hnat := congrArg (Nat.cast (R := ℚ)) (mul_card_zeroProdPairs_prime_pow (k := k) hp)
    push_cast [Nat.cast_sub hle] at hnat
    exact hnat
  rw [Ring.zeroProdProb_def, Nat.card_zmod, Nat.cast_pow]
  field_simp [hp_ne]
  linear_combination (p : ℚ) ^ k * hmul_q

/-- For any prime `p`, the zero-product probability of the prime field `ZMod p` is
`(2 * p - 1) / p ^ 2`. -/
theorem zeroProdProb_prime {p : ℕ} (hp : p.Prime) :
    Ring.zeroProdProb (_root_.ZMod p) = (2 * (p : ℚ) - 1) / (p : ℚ) ^ 2 := by
  have h := zeroProdProb_prime_pow (k := 1) hp
  rw [pow_one] at h
  simpa [one_add_one_eq_two] using h

/-- For coprime moduli `m` and `n`, the zero-product probability of `ZMod (m * n)` splits as the
product `Ring.zeroProdProb (ZMod m) * Ring.zeroProdProb (ZMod n)`. -/
theorem zeroProdProb_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    Ring.zeroProdProb (_root_.ZMod (m * n)) =
      Ring.zeroProdProb (_root_.ZMod m) * Ring.zeroProdProb (_root_.ZMod n) := by
  rw [RingEquiv.zeroProdProb_eq (_root_.ZMod.chineseRemainder h), Ring.zeroProdProb_prod]

/-- For any finite family of pairwise coprime moduli `a : ι → ℕ`, the zero-product probability of
`ZMod (∏ i, a i)` equals `∏ i, Ring.zeroProdProb (ZMod (a i))`. -/
theorem zeroProdProb_prod_of_pairwise_coprime {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on a)) :
    Ring.zeroProdProb (_root_.ZMod (∏ i, a i)) = ∏ i, Ring.zeroProdProb (_root_.ZMod (a i)) := by
  rw [RingEquiv.zeroProdProb_eq (_root_.ZMod.prodEquivPi a hcop), Ring.zeroProdProb_pi]

/-- For any nonzero natural number `n`, the zero-product probability of `ZMod n` is the product
over all prime factors `p ∈ n.primeFactors` of
`((n.factorization p + 1) * p - n.factorization p) / p ^ (n.factorization p + 1)`. -/
theorem zeroProdProb_zmod {n : ℕ} (hn : n ≠ 0) :
    Ring.zeroProdProb (_root_.ZMod n) =
      ∏ p ∈ n.primeFactors,
        ((n.factorization p + 1 : ℚ) * p - n.factorization p) /
          (p : ℚ) ^ (n.factorization p + 1) := by
  rw [RingEquiv.zeroProdProb_eq (_root_.ZMod.equivPi n hn), Ring.zeroProdProb_pi,
    Finset.prod_coe_sort n.primeFactors
      (fun p ↦ Ring.zeroProdProb (_root_.ZMod (p ^ n.factorization p)))]
  exact Finset.prod_congr rfl fun p hp ↦
    zeroProdProb_prime_pow (Nat.prime_of_mem_primeFactors hp)

/-- If `n = ∏ i, p i ^ k i` is a finite product of powers of pairwise distinct primes `p i`, then
`Ring.zeroProdProb (ZMod n)` equals `∏ i, (((k i + 1) * p i - k i) / p i ^ (k i + 1))`. -/
theorem zeroProdProb_eq_prod_of_prod_prime_pow {ι : Type*} [Fintype ι] {p k : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ}
    (hn : n = ∏ i, p i ^ k i) :
    Ring.zeroProdProb (_root_.ZMod n) =
      ∏ i, (((k i + 1 : ℚ) * p i - k i) / (p i : ℚ) ^ (k i + 1)) := by
  subst hn
  have hcop : Pairwise (Nat.Coprime on fun i ↦ p i ^ k i) := fun _ _ hij ↦
    ((Nat.coprime_primes (hp _) (hp _)).mpr (hinj.ne hij)).pow _ _
  rw [zeroProdProb_prod_of_pairwise_coprime _ hcop]
  exact Finset.prod_congr rfl fun i _ ↦ zeroProdProb_prime_pow (hp i)

/-- Concrete evaluation on `ZMod 4`: `Ring.zeroProdProb (ZMod 4) = 1 / 2`. -/
theorem zeroProdProb_zmod_four : Ring.zeroProdProb (_root_.ZMod 4) = 1 / 2 := by
  have h := zeroProdProb_prime_pow (p := 2) (k := 2) Nat.prime_two
  norm_num at h ⊢
  exact h

/-- Concrete evaluation on `ZMod 9`: `Ring.zeroProdProb (ZMod 9) = 7 / 27`. -/
theorem zeroProdProb_zmod_nine : Ring.zeroProdProb (_root_.ZMod 9) = 7 / 27 := by
  have h := zeroProdProb_prime_pow (p := 3) (k := 2) Nat.prime_three
  norm_num at h ⊢
  exact h

/-- Concrete evaluation on `ZMod 6`: `Ring.zeroProdProb (ZMod 6) = 5 / 12`. -/
theorem zeroProdProb_zmod_six : Ring.zeroProdProb (_root_.ZMod 6) = 5 / 12 := by
  have h6 : (6 : ℕ) = ∏ i : Fin 2, (![2, 3] i) ^ (![1, 1] i) := by decide
  have hp : ∀ i : Fin 2, (![2, 3] i).Prime := by decide
  have hinj : Function.Injective ![2, 3] := by decide
  rw [zeroProdProb_eq_prod_of_prod_prime_pow hp hinj h6, Fin.prod_univ_two]
  norm_num

/-- Concrete evaluation on `ZMod 12`: `Ring.zeroProdProb (ZMod 12) = 5 / 18`. -/
theorem zeroProdProb_zmod_twelve : Ring.zeroProdProb (_root_.ZMod 12) = 5 / 18 := by
  have hpf : (12 : ℕ).primeFactors = {2, 3} := by
    change (2 ^ 2 * 3).primeFactors = {2, 3}
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have hf2 : (12 : ℕ).factorization 2 = 2 := by
    change (2 ^ 2 * 3).factorization 2 = 2
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hf3 : (12 : ℕ).factorization 3 = 1 := by
    change (2 ^ 2 * 3).factorization 3 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add,
      Nat.prime_three.factorization_self]
  rw [zeroProdProb_zmod (by decide : (12 : ℕ) ≠ 0), hpf,
    Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), hf2, hf3]
  norm_num

end ZMod

end Papers.arxiv_1810_13312
