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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol


/-!
# Relaxing the Size Constraint in Proth's Criterion to $2^n > N^{1/3}$

This module formalizes Theorems 2 and 3, the semiprime factorization corollary, the classical
Proth reduction, and intended-domain witnesses from Tejas R. Rao, *Relaxing the size constraints
on the criterion of Proth* (`arXiv:1812.11965v1`).

## Main declarations

- `Papers.arxiv_1812_11965.prothDiscriminant`, `Papers.arxiv_1812_11965.prothLowerRoot`,
  `Papers.arxiv_1812_11965.prothUpperRoot`: the quadratic discriminant and roots
  $u, v = \frac{1}{2}((k \bmod 2^n) \mp \sqrt{(k \bmod 2^n)^2 - 4 \lfloor k / 2^n \rfloor})$
  governing the semiprime test, with sum/product API and positive-integer characterization.
- `Papers.arxiv_1812_11965.proth_cubic_prime_or_semiprime`: Theorem 2 showing that for
  $N = k \cdot 2^n + 1$ with $k$ odd and $2^n > N^{1/3}$, $a^{(N-1)/2} \equiv -1 \pmod{N}$
  implies $N$ is prime or semiprime.
- `Papers.arxiv_1812_11965.proth_cubic_iff`: Theorem 3 showing that under the additional
  Jacobi-symbol hypothesis $\left(\frac{a}{N}\right) = -1$, $N$ is prime if and only if
  $a^{(N-1)/2} \equiv -1 \pmod{N}$ and $u \notin \mathbb{Z}_{>0}$.
- `Papers.arxiv_1812_11965.proth_cubic_semiprime_factors`: semiprime factorization corollary
  yielding the two prime factors $2^n u + 1$ and $2^n v + 1$ when $u \in \mathbb{Z}_{>0}$.
- `Papers.arxiv_1812_11965.not_exists_prothLowerRoot_of_sqrt_lt` and
  `Papers.arxiv_1812_11965.proth_criterion_iff`: classical Proth specialization when
  $2^n > N^{1/2}$ (equivalently $2^n > k$).
- `Papers.arxiv_1812_11965.witness_proth_cubic_prime_73` and
  `Papers.arxiv_1812_11965.witness_proth_cubic_semiprime_1649`: concrete intended-domain
  witnesses in the strictly relaxed cubic regime $N^{1/3} < 2^n \le k$.
- `Papers.arxiv_1812_11965.proth_forall_vacuous_nine` and
  `Papers.arxiv_1812_11965.proth_intro_one_counterexample_three`: counterexamples to the
  introductory summary of Proth's theorem (`main.tex`, lines 66–70).

## Source correspondence

- `main.tex` (Theorem 2, lines 100–105):
  `Papers.arxiv_1812_11965.proth_cubic_prime_or_semiprime`.
- `main.tex` (Theorem 3, lines 118–128):
  `Papers.arxiv_1812_11965.prothDiscriminant`, `Papers.arxiv_1812_11965.prothLowerRoot`,
  `Papers.arxiv_1812_11965.proth_cubic_iff`.
- `main.tex` (line 129):
  `Papers.arxiv_1812_11965.prothUpperRoot`,
  `Papers.arxiv_1812_11965.proth_cubic_semiprime_factors`,
  `Papers.arxiv_1812_11965.not_exists_prothLowerRoot_of_sqrt_lt`.
- `main.tex` (lines 66–70):
  `Papers.arxiv_1812_11965.proth_criterion_iff`,
  `Papers.arxiv_1812_11965.proth_forall_vacuous_nine`,
  `Papers.arxiv_1812_11965.proth_intro_one_counterexample_three`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for Theorem 1 (`Even m`) and the introductory Proth
summary (`main.tex`, lines 66–70). Note also that $\mathbb{N}$ in Theorem 3 denotes the positive
integers $\mathbb{Z}_{>0}$ (`ℕ+`).
-/

public section

open scoped ArithmeticFunction.Omega

namespace Papers.arxiv_1812_11965

/-! ### 1. Quadratic Discriminant and Root API -/

/-- Discriminant $(k \bmod 2^n)^2 - 4 \cdot \frac{k - (k \bmod 2^n)}{2^n}$ appearing in the
cubic-range Proth primality test. -/
@[expose] def prothDiscriminant (k n : ℕ) : ℤ :=
  ((k % 2 ^ n : ℕ) : ℤ) ^ 2 - 4 * (((k - k % 2 ^ n) / 2 ^ n : ℕ) : ℤ)

/-- Definitional unfolding of `prothDiscriminant`. -/
lemma prothDiscriminant_def (k n : ℕ) :
    prothDiscriminant k n =
      ((k % 2 ^ n : ℕ) : ℤ) ^ 2 - 4 * (((k - k % 2 ^ n) / 2 ^ n : ℕ) : ℤ) := rfl

/-- The lower quadratic root
$u = \frac{1}{2}\left(k \bmod 2^n - \sqrt{(k \bmod 2^n)^2 - 4\frac{k - (k \bmod 2^n)}{2^n}}\right)$
in $\mathbb{C}$ (choosing the principal square root so negative discriminants lie off $\mathbb{R}$).
-/
@[expose] noncomputable def prothLowerRoot (k n : ℕ) : ℂ :=
  if 0 ≤ prothDiscriminant k n then
    (((k % 2 ^ n : ℕ) : ℂ) - (Real.sqrt (prothDiscriminant k n : ℝ) : ℂ)) / 2
  else
    (((k % 2 ^ n : ℕ) : ℂ) -
      Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) / 2

/-- Definitional unfolding of `prothLowerRoot`. -/
lemma prothLowerRoot_def (k n : ℕ) :
    prothLowerRoot k n =
      if 0 ≤ prothDiscriminant k n then
        (((k % 2 ^ n : ℕ) : ℂ) - (Real.sqrt (prothDiscriminant k n : ℝ) : ℂ)) / 2
      else
        (((k % 2 ^ n : ℕ) : ℂ) -
          Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) / 2 := rfl

/-- The upper quadratic root
$v = \frac{1}{2}\left(k \bmod 2^n + \sqrt{(k \bmod 2^n)^2 - 4\frac{k - (k \bmod 2^n)}{2^n}}\right)$
in $\mathbb{C}$. -/
@[expose] noncomputable def prothUpperRoot (k n : ℕ) : ℂ :=
  if 0 ≤ prothDiscriminant k n then
    (((k % 2 ^ n : ℕ) : ℂ) + (Real.sqrt (prothDiscriminant k n : ℝ) : ℂ)) / 2
  else
    (((k % 2 ^ n : ℕ) : ℂ) +
      Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) / 2

/-- Definitional unfolding of `prothUpperRoot`. -/
lemma prothUpperRoot_def (k n : ℕ) :
    prothUpperRoot k n =
      if 0 ≤ prothDiscriminant k n then
        (((k % 2 ^ n : ℕ) : ℂ) + (Real.sqrt (prothDiscriminant k n : ℝ) : ℂ)) / 2
      else
        (((k % 2 ^ n : ℕ) : ℂ) +
          Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) / 2 := rfl

private lemma sub_mod_div_eq_div (k m : ℕ) : (k - k % m) / m = k / m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hdiv : k - k % m = m * (k / m) := by
      have := Nat.div_add_mod k m
      omega
    rw [hdiv, Nat.mul_div_right _ (Nat.pos_of_ne_zero hm)]

/-- The sum of `prothLowerRoot k n` and `prothUpperRoot k n` equals `k % 2 ^ n`. -/
@[simp]
theorem prothLowerRoot_add_prothUpperRoot (k n : ℕ) :
    prothLowerRoot k n + prothUpperRoot k n = ((k % 2 ^ n : ℕ) : ℂ) := by
  rw [prothLowerRoot_def, prothUpperRoot_def]
  split_ifs <;> ring

/-- The product of `prothLowerRoot k n` and `prothUpperRoot k n` equals
`(k - k % 2 ^ n) / 2 ^ n`. -/
@[simp]
theorem prothLowerRoot_mul_prothUpperRoot (k n : ℕ) :
    prothLowerRoot k n * prothUpperRoot k n = (((k - k % 2 ^ n) / 2 ^ n : ℕ) : ℂ) := by
  rw [prothLowerRoot_def, prothUpperRoot_def]
  split_ifs with hd
  · have hd_nn : (0 : ℝ) ≤ (prothDiscriminant k n : ℝ) := by exact_mod_cast hd
    have hsq : (Real.sqrt (prothDiscriminant k n : ℝ) : ℂ) ^ 2 = (prothDiscriminant k n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hd_nn]
      simp
    calc
      (((k % 2 ^ n : ℕ) : ℂ) - (Real.sqrt (prothDiscriminant k n : ℝ) : ℂ)) / 2 *
          ((((k % 2 ^ n : ℕ) : ℂ) + (Real.sqrt (prothDiscriminant k n : ℝ) : ℂ)) / 2)
        = (((k % 2 ^ n : ℕ) : ℂ) ^ 2 -
            (Real.sqrt (prothDiscriminant k n : ℝ) : ℂ) ^ 2) / 4 := by ring
      _ = (((k % 2 ^ n : ℕ) : ℂ) ^ 2 - (prothDiscriminant k n : ℂ)) / 4 := by rw [hsq]
      _ = (((k - k % 2 ^ n) / 2 ^ n : ℕ) : ℂ) := by
            rw [prothDiscriminant_def, Int.cast_sub, Int.cast_pow, Int.cast_mul,
              Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
            ring
  · have hnd_nn : (0 : ℝ) ≤ ((-prothDiscriminant k n : ℤ) : ℝ) := by
      have : 0 ≤ -prothDiscriminant k n := by omega
      exact_mod_cast this
    have hsq : (Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) ^ 2 =
        (prothDiscriminant k n : ℂ) := by
      have hreal_sq : (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ) ^ 2 =
          (-prothDiscriminant k n : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hnd_nn]
        simp
      calc
        (Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) ^ 2
          = Complex.I ^ 2 * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ) ^ 2 := by ring
        _ = (-1) * (-prothDiscriminant k n : ℂ) := by rw [Complex.I_sq, hreal_sq]
        _ = (prothDiscriminant k n : ℂ) := by ring
    calc
      (((k % 2 ^ n : ℕ) : ℂ) -
            Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) / 2 *
          ((((k % 2 ^ n : ℕ) : ℂ) +
            Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) / 2)
        = (((k % 2 ^ n : ℕ) : ℂ) ^ 2 -
            (Complex.I * (Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) : ℂ)) ^ 2) / 4 := by ring
      _ = (((k % 2 ^ n : ℕ) : ℂ) ^ 2 - (prothDiscriminant k n : ℂ)) / 4 := by rw [hsq]
      _ = (((k - k % 2 ^ n) / 2 ^ n : ℕ) : ℂ) := by
            rw [prothDiscriminant_def, Int.cast_sub, Int.cast_pow, Int.cast_mul,
              Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
            ring

/-- Positive-integer characterization of `prothLowerRoot k n`: `u : ℕ+` equals
`prothLowerRoot k n` if and only if `u ≤ v` and `(u, v)` solves `u + v = k % 2 ^ n` and
`u * v = (k - k % 2 ^ n) / 2 ^ n` (with `v = k % 2 ^ n - u`). -/
theorem exists_pnat_eq_prothLowerRoot_iff (k n : ℕ) (u : ℕ+) :
    (u : ℂ) = prothLowerRoot k n ↔
      2 * (u : ℕ) ≤ k % 2 ^ n ∧
        (u : ℕ) * (k % 2 ^ n - u) = (k - k % 2 ^ n) / 2 ^ n := by
  set s := k % 2 ^ n
  set p := (k - k % 2 ^ n) / 2 ^ n
  rw [prothLowerRoot_def]
  constructor
  · intro hu
    split_ifs at hu with hd
    · have hre := congr_arg Complex.re hu
      simp only [Complex.natCast_re, Complex.div_ofNat_re, Complex.sub_re,
        Complex.ofReal_re] at hre
      have hsqrt : Real.sqrt (prothDiscriminant k n : ℝ) = (s : ℝ) - 2 * ((u : ℕ) : ℝ) := by
        linarith
      have hsqrt_nn : 0 ≤ (s : ℝ) - 2 * ((u : ℕ) : ℝ) := by
        rw [← hsqrt]
        exact Real.sqrt_nonneg _
      have hle_real : 2 * ((u : ℕ) : ℝ) ≤ (s : ℝ) := by linarith
      have hle : 2 * (u : ℕ) ≤ s := by exact_mod_cast hle_real
      have hd_eq : (prothDiscriminant k n : ℝ) = ((s : ℝ) - 2 * ((u : ℕ) : ℝ)) ^ 2 := by
        have hd_nn : (0 : ℝ) ≤ (prothDiscriminant k n : ℝ) := by exact_mod_cast hd
        rw [← Real.sq_sqrt hd_nn, hsqrt]
      rw [prothDiscriminant_def, Int.cast_sub, Int.cast_pow, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast] at hd_eq
      have hp_eq : (p : ℝ) = ((u : ℕ) : ℝ) * ((s : ℝ) - ((u : ℕ) : ℝ)) := by
        change (s : ℝ) ^ 2 - 4 * (p : ℝ) = ((s : ℝ) - 2 * ((u : ℕ) : ℝ)) ^ 2 at hd_eq
        linarith
      have hp_nat : (u : ℕ) * (s - u) = p := by
        have hsub : ((s - (u : ℕ) : ℕ) : ℝ) = (s : ℝ) - ((u : ℕ) : ℝ) :=
          Nat.cast_sub (by omega)
        have hreal : (((u : ℕ) * (s - u) : ℕ) : ℝ) = (p : ℝ) := by
          push_cast
          rw [hsub]
          linarith
        exact_mod_cast hreal
      exact ⟨hle, hp_nat⟩
    · have him_eq := congr_arg Complex.im hu
      simp only [Complex.natCast_im, Complex.div_ofNat_im, Complex.sub_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, one_mul, zero_add] at him_eq
      have hsqrt0 : Real.sqrt ((-prothDiscriminant k n : ℤ) : ℝ) = 0 := by linarith
      have hneg_pos : (0 : ℝ) < ((-prothDiscriminant k n : ℤ) : ℝ) := by
        have : 0 < -prothDiscriminant k n := by omega
        exact_mod_cast this
      exact ((Real.sqrt_pos.mpr hneg_pos).ne' hsqrt0).elim
  · rintro ⟨hle, hprod⟩
    have hd_eq : prothDiscriminant k n = (((s - 2 * (u : ℕ) : ℕ) : ℤ)) ^ 2 := by
      have hsub1 : ((s - (u : ℕ) : ℕ) : ℤ) = (s : ℤ) - (u : ℤ) := Int.ofNat_sub (by omega)
      have hsub2 : ((s - 2 * (u : ℕ) : ℕ) : ℤ) = (s : ℤ) - 2 * (u : ℤ) := Int.ofNat_sub hle
      have hp_z : (p : ℤ) = (u : ℤ) * ((s : ℤ) - (u : ℤ)) := by
        have hcast : (((u : ℕ) * (s - u) : ℕ) : ℤ) = (p : ℤ) := congrArg Nat.cast hprod
        rw [Nat.cast_mul, hsub1] at hcast
        exact hcast.symm
      rw [prothDiscriminant_def]
      have hcast_s : ((s : ℕ) : ℤ) ^ 2 - 4 * (p : ℤ) =
          ((k % 2 ^ n : ℕ) : ℤ) ^ 2 - 4 * (((k - k % 2 ^ n) / 2 ^ n : ℕ) : ℤ) := rfl
      rw [← hcast_s, hsub2, hp_z]
      ring
    have hd_nn : 0 ≤ prothDiscriminant k n := by
      rw [hd_eq]
      exact sq_nonneg _
    simp only [hd_nn, ↓reduceIte]
    have hsqrt : Real.sqrt (prothDiscriminant k n : ℝ) = ((s - 2 * (u : ℕ) : ℕ) : ℝ) := by
      rw [hd_eq]
      push_cast
      exact Real.sqrt_sq (Nat.cast_nonneg _)
    rw [hsqrt]
    have hsub : ((s - 2 * (u : ℕ) : ℕ) : ℂ) = (s : ℂ) - 2 * ((u : ℕ) : ℂ) := by
      have hreal : ((s - 2 * (u : ℕ) : ℕ) : ℝ) = (s : ℝ) - 2 * ((u : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]
        push_cast
        ring
      exact_mod_cast hreal
    change ((u : ℕ) : ℂ) = ((s : ℂ) - ((s - 2 * (u : ℕ) : ℕ) : ℂ)) / 2
    rw [hsub]
    ring

/-- If `u : ℕ+` equals `prothLowerRoot k n`, then `v = k % 2 ^ n - u` is positive, equals
`prothUpperRoot k n`, and yields the factorization
`(2 ^ n * u + 1) * (2 ^ n * v + 1) = k * 2 ^ n + 1`. -/
theorem proth_factorization_of_pnat {k n : ℕ} {u : ℕ+}
    (hu : (u : ℂ) = prothLowerRoot k n) :
    0 < k % 2 ^ n - u ∧
      ((k % 2 ^ n - u : ℕ) : ℂ) = prothUpperRoot k n ∧
      (2 ^ n * (u : ℕ) + 1) * (2 ^ n * (k % 2 ^ n - u) + 1) = k * 2 ^ n + 1 := by
  obtain ⟨hle, hprod⟩ := (exists_pnat_eq_prothLowerRoot_iff k n u).mp hu
  set v := k % 2 ^ n - u
  have hv_pos : 0 < v := by
    have hu_pos : 0 < (u : ℕ) := u.pos
    omega
  have hv_root : (v : ℂ) = prothUpperRoot k n := by
    have hsum := prothLowerRoot_add_prothUpperRoot k n
    rw [← hu] at hsum
    have hv_cast : (v : ℂ) = ((k % 2 ^ n : ℕ) : ℂ) - ((u : ℕ) : ℂ) := by
      have hle' : (u : ℕ) ≤ k % 2 ^ n := by omega
      have hsub : (v : ℝ) = ((k % 2 ^ n : ℕ) : ℝ) - ((u : ℕ) : ℝ) := Nat.cast_sub hle'
      exact_mod_cast hsub
    rw [hv_cast]
    linear_combination -hsum
  refine ⟨hv_pos, hv_root, ?_⟩
  have hk_eq : k = 2 ^ n * ((u : ℕ) * v) + ((u : ℕ) + v) := by
    have h1 : k = 2 ^ n * (k / 2 ^ n) + k % 2 ^ n := (Nat.div_add_mod k (2 ^ n)).symm
    have h2 : k / 2 ^ n = (u : ℕ) * v := by
      rw [← sub_mod_div_eq_div, hprod]
    have h3 : k % 2 ^ n = (u : ℕ) + v := by omega
    rw [h1, h2, h3]
  rw [hk_eq]
  ring

/-! ### 2. Theorems 2 and 3 (Cubic-Bound Proth Criterion) -/

private lemma one_le_exp_of_cbrt_lt {N k n : ℕ} (hk : Odd k) (hN : N = k * 2 ^ n + 1)
    (hbound : (N : ℝ) ^ ((1 : ℝ) / 3) < (2 : ℝ) ^ n) :
    1 ≤ n ∧ N < (2 ^ n) ^ 3 := by
  have hk_pos : 1 ≤ k := hk.pos
  have hN_ge2 : 2 ≤ N := by
    have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [hN]
    nlinarith
  have hr_lt : (N : ℝ) < ((2 : ℝ) ^ n) ^ 3 := by
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpow := pow_lt_pow_left₀ hbound (Real.rpow_nonneg hN_nn _) (by norm_num : 3 ≠ 0)
    have hrpow : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hN_nn]
      norm_num
    rwa [hrpow] at hpow
  have hN_lt : N < (2 ^ n) ^ 3 := by exact_mod_cast hr_lt
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    simp only [pow_zero, mul_one, one_pow] at hN hN_lt
    omega
  exact ⟨hn_pos, hN_lt⟩

private lemma two_pow_dvd_prime_sub_one {N k n q : ℕ} {a : ℤ}
    (hk : Odd k) (hn : 1 ≤ n) (hN : N = k * 2 ^ n + 1)
    (hq : q.Prime) (hqN : q ∣ N)
    (ha : (a : ZMod N) ^ ((N - 1) / 2) = -1) :
    2 ^ n ∣ q - 1 := by
  have hN_odd : Odd N := by
    rw [hN]
    have h2n_even : Even (2 ^ n) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact (h2n_even.mul_left k).add_one
  have hq_odd : Odd q := hN_odd.of_dvd_nat hqN
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    exact absurd hq_odd (by decide)
  have hdiv2 : (N - 1) / 2 = k * 2 ^ (n - 1) := by
    have hN1 : N - 1 = k * 2 ^ n := by omega
    rw [hN1, ← Nat.sub_add_cancel hn, pow_succ, ← mul_assoc]
    simp
  have : Fact q.Prime := ⟨hq⟩
  let b : ZMod q := ZMod.castHom hqN (ZMod q) (a : ZMod N)
  have hb_neg : b ^ (k * 2 ^ (n - 1)) = -1 := by
    have h1 := congr_arg (ZMod.castHom hqN (ZMod q)) ha
    rw [hdiv2, map_pow, map_neg, map_one] at h1
    exact h1
  have hb_one : b ^ (k * 2 ^ n) = 1 := by
    have hexp : k * 2 ^ n = k * 2 ^ (n - 1) * 2 := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hexp, pow_mul, hb_neg]
    ring
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = 1 + (-1) := by rw [h]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    have : q ≤ 2 := Nat.le_of_dvd (by decide) hq2
    have := hq.two_le
    omega
  have hb_ne_one : b ^ (k * 2 ^ (n - 1)) ≠ 1 := by
    rw [hb_neg]
    exact hneg_ne
  have hb_ne_zero : b ≠ 0 := by
    intro hb0
    have hne0 : k * 2 ^ n ≠ 0 := mul_ne_zero hk.pos.ne' (pow_ne_zero _ (by decide))
    rw [hb0, zero_pow hne0] at hb_one
    exact zero_ne_one hb_one
  have hord_dvd : orderOf b ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one hb_one
  have hord_ndvd : ¬ orderOf b ∣ k * 2 ^ (n - 1) :=
    fun hd ↦ hb_ne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hord_ne : orderOf b ≠ 0 := by
    rintro h0
    have hne0 : k * 2 ^ n ≠ 0 := mul_ne_zero hk.pos.ne' (pow_ne_zero _ (by decide))
    exact hne0 (zero_dvd_iff.mp (h0 ▸ hord_dvd))
  have hk_ne : k ≠ 0 := hk.pos.ne'
  have hkn_ne : k * 2 ^ n ≠ 0 := mul_ne_zero hk_ne (pow_ne_zero _ (by decide))
  have hkn1_ne : k * 2 ^ (n - 1) ≠ 0 := mul_ne_zero hk_ne (pow_ne_zero _ (by decide))
  have hlt_fac : (k * 2 ^ (n - 1)).factorization 2 < (orderOf b).factorization 2 := by
    by_contra hle
    push Not at hle
    refine hord_ndvd ((Nat.factorization_le_iff_dvd hord_ne hkn1_ne).mp fun r ↦ ?_)
    by_cases hr2 : r = 2
    · subst hr2
      exact hle
    · have h1 := (Nat.factorization_le_iff_dvd hord_ne hkn_ne).mpr hord_dvd r
      have h2n_r : (2 ^ n).factorization r = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
          Finsupp.single_eq_of_ne hr2, smul_zero]
      have h2n1_r : (2 ^ (n - 1)).factorization r = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
          Finsupp.single_eq_of_ne hr2, smul_zero]
      rw [Nat.factorization_mul hk_ne (pow_ne_zero n (by decide)), Finsupp.add_apply,
        h2n_r, add_zero] at h1
      rw [Nat.factorization_mul hk_ne (pow_ne_zero (n - 1) (by decide)), Finsupp.add_apply,
        h2n1_r, add_zero]
      exact h1
  have hn_le : n ≤ (orderOf b).factorization 2 := by
    have hk_fac2 : k.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ (Nat.not_odd_iff_even.mpr
        (Nat.even_iff.mpr (Nat.mod_eq_zero_of_dvd h))) hk)
    have h_eq : (k * 2 ^ (n - 1)).factorization 2 = n - 1 := by
      rw [Nat.factorization_mul hk_ne (pow_ne_zero (n - 1) (by decide)), Finsupp.add_apply,
        hk_fac2, zero_add, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.prime_two.factorization_self, smul_eq_mul, mul_one]
    omega
  have h2n_dvd_ord : 2 ^ n ∣ orderOf b :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hord_ne).mpr hn_le
  have hfermat : b ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_ne_zero
  exact h2n_dvd_ord.trans (orderOf_dvd_of_pow_eq_one hfermat)

/-- **Theorem 2 (`arXiv:1812.11965v1`)**:
For `N = k * 2 ^ n + 1` with `k` odd and `2 ^ n > N ^ (1 / 3)`, if
`a ^ ((N - 1) / 2) ≡ -1 [MOD N]`, then `N` is either prime or semiprime. -/
theorem proth_cubic_prime_or_semiprime
    {N k n : ℕ} {a : ℤ}
    (hk : Odd k)
    (hN : N = k * 2 ^ n + 1)
    (hbound : (N : ℝ) ^ ((1 : ℝ) / 3) < (2 : ℝ) ^ n)
    (ha : (a : ZMod N) ^ ((N - 1) / 2) = -1) :
    N.Prime ∨ N.IsSemiprime := by
  obtain ⟨hn, hN_lt⟩ := one_le_exp_of_cbrt_lt hk hN hbound
  have hk_pos : 1 ≤ k := hk.pos
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hN_pos : 0 < N := by
    rw [hN]
    exact Nat.succ_pos (k * 2 ^ n)
  have hN_gt1 : 1 < N := by
    rw [hN]
    nlinarith
  have hfac_ge : ∀ q ∈ N.primeFactorsList, 2 ^ n + 1 ≤ q := by
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    have hqN : q ∣ N := Nat.dvd_of_mem_primeFactorsList hq_mem
    have hdvd := two_pow_dvd_prime_sub_one hk hn hN hq hqN ha
    have hq_pos : 2 ≤ q := hq.two_le
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hlist_pos : 1 ≤ N.primeFactorsList.length := by
    by_contra h0
    have hlen : N.primeFactorsList.length = 0 := by omega
    have hnil : N.primeFactorsList = [] := List.length_eq_zero_iff.mp hlen
    have hprod := Nat.prod_primeFactorsList hN_pos.ne'
    rw [hnil, List.prod_nil] at hprod
    omega
  have hlist_le2 : N.primeFactorsList.length ≤ 2 := by
    by_contra h3
    have hge3 : 3 ≤ N.primeFactorsList.length := by omega
    have hprod_ge : (2 ^ n + 1) ^ N.primeFactorsList.length ≤ N.primeFactorsList.prod := by
      calc (2 ^ n + 1) ^ N.primeFactorsList.length
          = (N.primeFactorsList.map (fun _ ↦ 2 ^ n + 1)).prod := by simp
        _ ≤ (N.primeFactorsList.map id).prod :=
            List.prod_le_prod (fun q hq ↦ hfac_ge q hq)
        _ = N.primeFactorsList.prod := by simp
    rw [Nat.prod_primeFactorsList hN_pos.ne'] at hprod_ge
    have hpow_mono : (2 ^ n + 1) ^ 3 ≤ (2 ^ n + 1) ^ N.primeFactorsList.length :=
      Nat.pow_le_pow_right (by omega) hge3
    have hpow_lt : (2 ^ n) ^ 3 < (2 ^ n + 1) ^ 3 :=
      Nat.pow_lt_pow_left (by omega) (by decide)
    have hle_N : (2 ^ n + 1) ^ 3 ≤ N := hpow_mono.trans hprod_ge
    omega
  have hcases : N.primeFactorsList.length = 1 ∨ N.primeFactorsList.length = 2 := by omega
  rcases hcases with h1 | h2
  · exact Or.inl <| ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
      (by simpa [ArithmeticFunction.cardFactors_apply] using h1)
  · exact Or.inr ⟨hN_pos.ne', by simpa [ArithmeticFunction.cardFactors_apply] using h2⟩

private lemma u_add_v_lt_two_pow_of_prod_lt {n u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hprod : (2 ^ n * u + 1) * (2 ^ n * v + 1) < (2 ^ n) ^ 3) :
    u + v < 2 ^ n := by
  have h2n_pos : 0 < 2 ^ n := pow_pos (by decide) n
  rcases eq_or_lt_of_le hu with rfl | hu2
  · have hlt : 2 ^ n * (2 ^ n * v) + 2 ^ n * (v + 1) + 1 < 2 ^ n * (2 ^ n * 2 ^ n) := by
      calc 2 ^ n * (2 ^ n * v) + 2 ^ n * (v + 1) + 1
          = (2 ^ n * 1 + 1) * (2 ^ n * v + 1) := by ring
        _ < (2 ^ n) ^ 3 := hprod
        _ = 2 ^ n * (2 ^ n * 2 ^ n) := by ring
    by_contra hge
    have hv_ge : 2 ^ n - 1 ≤ v := by omega
    have h1 : 2 ^ n * (2 ^ n * (2 ^ n - 1)) ≤ 2 ^ n * (2 ^ n * v) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv_ge)
    have h2 : 2 ^ n * (2 ^ n) ≤ 2 ^ n * (v + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h_eq : 2 ^ n * (2 ^ n * (2 ^ n - 1)) + 2 ^ n * 2 ^ n =
        2 ^ n * (2 ^ n * 2 ^ n) := by
      have hsub : 2 ^ n * (2 ^ n - 1) + 2 ^ n = 2 ^ n * 2 ^ n := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
        exact Nat.le_mul_self (2 ^ n)
      calc 2 ^ n * (2 ^ n * (2 ^ n - 1)) + 2 ^ n * 2 ^ n
          = 2 ^ n * (2 ^ n * (2 ^ n - 1) + 2 ^ n) := by ring
        _ = 2 ^ n * (2 ^ n * 2 ^ n) := by rw [hsub]
    omega
  · rcases eq_or_lt_of_le hv with rfl | hv2
    · have hlt : 2 ^ n * (2 ^ n * u) + 2 ^ n * (u + 1) + 1 < 2 ^ n * (2 ^ n * 2 ^ n) := by
        calc 2 ^ n * (2 ^ n * u) + 2 ^ n * (u + 1) + 1
            = (2 ^ n * u + 1) * (2 ^ n * 1 + 1) := by ring
          _ < (2 ^ n) ^ 3 := hprod
          _ = 2 ^ n * (2 ^ n * 2 ^ n) := by ring
      by_contra hge
      have hu_ge : 2 ^ n - 1 ≤ u := by omega
      have h1 : 2 ^ n * (2 ^ n * (2 ^ n - 1)) ≤ 2 ^ n * (2 ^ n * u) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu_ge)
      have h2 : 2 ^ n * (2 ^ n) ≤ 2 ^ n * (u + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h_eq : 2 ^ n * (2 ^ n * (2 ^ n - 1)) + 2 ^ n * 2 ^ n =
          2 ^ n * (2 ^ n * 2 ^ n) := by
        have hsub : 2 ^ n * (2 ^ n - 1) + 2 ^ n = 2 ^ n * 2 ^ n := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
          exact Nat.le_mul_self (2 ^ n)
        calc 2 ^ n * (2 ^ n * (2 ^ n - 1)) + 2 ^ n * 2 ^ n
            = 2 ^ n * (2 ^ n * (2 ^ n - 1) + 2 ^ n) := by ring
          _ = 2 ^ n * (2 ^ n * 2 ^ n) := by rw [hsub]
      omega
    · have huv_le : u + v ≤ u * v := by
        have hpos : 0 < (u - 1) * (v - 1) := Nat.mul_pos (by omega) (by omega)
        nlinarith
      have h2n_uv : (2 ^ n) ^ 2 * (u * v) < (2 ^ n) ^ 3 := by
        calc (2 ^ n) ^ 2 * (u * v)
            < (2 ^ n * u + 1) * (2 ^ n * v + 1) := by nlinarith
          _ < (2 ^ n) ^ 3 := hprod
      have huv_lt : u * v < 2 ^ n := by
        have hmul : (2 ^ n) ^ 2 * (u * v) < (2 ^ n) ^ 2 * 2 ^ n := by
          calc (2 ^ n) ^ 2 * (u * v) < (2 ^ n) ^ 3 := h2n_uv
            _ = (2 ^ n) ^ 2 * 2 ^ n := by ring
        exact (Nat.mul_lt_mul_left (pow_pos h2n_pos 2)).mp hmul
      omega

private lemma proth_cubic_semiprime_absurd
    {N k n : ℕ} {a : ℤ}
    (hk : Odd k) (hn : 1 ≤ n) (hN : N = k * 2 ^ n + 1) (hN_lt : N < (2 ^ n) ^ 3)
    (ha : (a : ZMod N) ^ ((N - 1) / 2) = -1)
    (hnot_u : ¬ ∃ u : ℕ+, (u : ℂ) = prothLowerRoot k n)
    (hsemi : N.IsSemiprime) : False := by
  obtain ⟨hN_ne0, hOmega⟩ := hsemi
  rw [ArithmeticFunction.cardFactors_apply] at hOmega
  obtain ⟨p₁, p₂, hlist⟩ := List.length_eq_two.mp hOmega
  have hprod : p₁ * p₂ = N := by
    have hp := Nat.prod_primeFactorsList hN_ne0
    rw [hlist, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hp
    exact hp
  have hp₁ : p₁.Prime :=
    Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_self)
  have hp₂ : p₂.Prime :=
    Nat.prime_of_mem_primeFactorsList
      (hlist ▸ List.mem_cons_of_mem p₁ List.mem_cons_self)
  have hd₁ : 2 ^ n ∣ p₁ - 1 :=
    two_pow_dvd_prime_sub_one hk hn hN hp₁ ⟨p₂, hprod.symm⟩ ha
  have hd₂ : 2 ^ n ∣ p₂ - 1 :=
    two_pow_dvd_prime_sub_one hk hn hN hp₂ ⟨p₁, by rw [← hprod, mul_comm]⟩ ha
  obtain ⟨u₀, hu₀⟩ := hd₁
  obtain ⟨v₀, hv₀⟩ := hd₂
  have hp₁_eq : p₁ = 2 ^ n * u₀ + 1 := by
    have := hp₁.pos
    omega
  have hp₂_eq : p₂ = 2 ^ n * v₀ + 1 := by
    have := hp₂.pos
    omega
  have hu₀_pos : 1 ≤ u₀ := by
    by_contra h0
    have : u₀ = 0 := by omega
    rw [this, mul_zero, zero_add] at hp₁_eq
    have := hp₁.two_le
    omega
  have hv₀_pos : 1 ≤ v₀ := by
    by_contra h0
    have : v₀ = 0 := by omega
    rw [this, mul_zero, zero_add] at hp₂_eq
    have := hp₂.two_le
    omega
  let u₁ : ℕ := min u₀ v₀
  let v₁ : ℕ := max u₀ v₀
  have hu₁_pos : 1 ≤ u₁ := le_min hu₀_pos hv₀_pos
  have hv₁_pos : 1 ≤ v₁ := le_max_of_le_left hu₀_pos
  have hu₁v₁ : u₁ ≤ v₁ := min_le_max
  have hsum_uv : u₁ + v₁ = u₀ + v₀ := min_add_max u₀ v₀
  have hmul_uv : u₁ * v₁ = u₀ * v₀ := min_mul_max u₀ v₀
  have hN_fac : (2 ^ n * u₁ + 1) * (2 ^ n * v₁ + 1) = N := by
    calc (2 ^ n * u₁ + 1) * (2 ^ n * v₁ + 1)
        = (2 ^ n) ^ 2 * (u₁ * v₁) + 2 ^ n * (u₁ + v₁) + 1 := by ring
      _ = (2 ^ n) ^ 2 * (u₀ * v₀) + 2 ^ n * (u₀ + v₀) + 1 := by rw [hmul_uv, hsum_uv]
      _ = (2 ^ n * u₀ + 1) * (2 ^ n * v₀ + 1) := by ring
      _ = p₁ * p₂ := by rw [← hp₁_eq, ← hp₂_eq]
      _ = N := hprod
  have huv_lt : u₁ + v₁ < 2 ^ n :=
    u_add_v_lt_two_pow_of_prod_lt hu₁_pos hv₁_pos (hN_fac.symm ▸ hN_lt)
  have hk_eq : k = 2 ^ n * (u₁ * v₁) + (u₁ + v₁) := by
    have hmul : k * 2 ^ n + 1 = (2 ^ n * (u₁ * v₁) + (u₁ + v₁)) * 2 ^ n + 1 := by
      calc k * 2 ^ n + 1 = N := hN.symm
        _ = (2 ^ n * u₁ + 1) * (2 ^ n * v₁ + 1) := hN_fac.symm
        _ = (2 ^ n * (u₁ * v₁) + (u₁ + v₁)) * 2 ^ n + 1 := by ring
    have h2n_pos : 0 < 2 ^ n := pow_pos (by decide) n
    nlinarith
  have hmod_eq : k % 2 ^ n = u₁ + v₁ := by
    rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt huv_lt]
  have hdiv_eq : (k - k % 2 ^ n) / 2 ^ n = u₁ * v₁ := by
    rw [sub_mod_div_eq_div, hk_eq, Nat.mul_add_div (pow_pos (by decide) n),
      Nat.div_eq_of_lt huv_lt, add_zero]
  let u_pnat : ℕ+ := ⟨u₁, hu₁_pos⟩
  refine hnot_u ⟨u_pnat, ?_⟩
  refine (exists_pnat_eq_prothLowerRoot_iff k n u_pnat).mpr ⟨?_, ?_⟩
  · change 2 * u₁ ≤ k % 2 ^ n
    omega
  · change u₁ * (k % 2 ^ n - u₁) = (k - k % 2 ^ n) / 2 ^ n
    rw [hdiv_eq, hmod_eq, show u₁ + v₁ - u₁ = v₁ by omega]

/-- **Theorem 3 (`arXiv:1812.11965v1`)**:
For `N = k * 2 ^ n + 1` with `k` odd, `jacobiSym a N = -1`, and `2 ^ n > N ^ (1 / 3)`,
`N` is prime if and only if `a ^ ((N - 1) / 2) ≡ -1 [MOD N]` and `prothLowerRoot k n` is not a
positive integer. -/
theorem proth_cubic_iff
    {N k n : ℕ} {a : ℤ}
    (hk : Odd k)
    (hN : N = k * 2 ^ n + 1)
    (hjac : jacobiSym a N = -1)
    (hbound : (N : ℝ) ^ ((1 : ℝ) / 3) < (2 : ℝ) ^ n) :
    N.Prime ↔
      (a : ZMod N) ^ ((N - 1) / 2) = -1 ∧
      ¬ ∃ u : ℕ+, (u : ℂ) = prothLowerRoot k n := by
  obtain ⟨hn, hN_lt⟩ := one_le_exp_of_cbrt_lt hk hN hbound
  have hN_odd : Odd N := by
    rw [hN]
    have h2n_even : Even (2 ^ n) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact (h2n_even.mul_left k).add_one
  constructor
  · intro hprime
    refine ⟨?_, ?_⟩
    · have : Fact N.Prime := ⟨hprime⟩
      have hleg : legendreSym N a = -1 := by
        rwa [jacobiSym.legendreSym.to_jacobiSym]
      have hpow := legendreSym.eq_pow N a
      rw [hleg, Int.cast_neg, Int.cast_one] at hpow
      have hdiv : N / 2 = (N - 1) / 2 := by
        obtain ⟨t, ht⟩ := hN_odd
        omega
      rw [← hdiv, ← hpow]
    · rintro ⟨u, hu⟩
      obtain ⟨hv_pos, -, hfac⟩ := proth_factorization_of_pnat hu
      rw [← hN] at hfac
      have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have h1 : 1 < 2 ^ n * (u : ℕ) + 1 := by
        have := u.pos
        nlinarith
      have h2 : 1 < 2 ^ n * (k % 2 ^ n - u) + 1 := by nlinarith
      rcases hprime.eq_one_or_self_of_dvd _ ⟨_, hfac.symm⟩ with heq | heq
      · omega
      · nlinarith
  · rintro ⟨ha, hnot_u⟩
    rcases proth_cubic_prime_or_semiprime hk hN hbound ha with hprime | hsemi
    · exact hprime
    · exact (proth_cubic_semiprime_absurd hk hn hN hN_lt ha hnot_u hsemi).elim

/-- **Semiprime factorization corollary (`arXiv:1812.11965v1`, line 129)**:
Under `N = k * 2 ^ n + 1` with `k` odd, `2 ^ n > N ^ (1 / 3)`, and `a ^ ((N - 1) / 2) ≡ -1 [MOD N]`,
if `u : ℕ+` satisfies `(u : ℂ) = prothLowerRoot k n`, then `N` is semiprime and its two prime
factors are `2 ^ n * u + 1` and `2 ^ n * (k % 2 ^ n - u) + 1`. -/
theorem proth_cubic_semiprime_factors
    {N k n : ℕ} {a : ℤ} {u : ℕ+}
    (hk : Odd k)
    (hN : N = k * 2 ^ n + 1)
    (hbound : (N : ℝ) ^ ((1 : ℝ) / 3) < (2 : ℝ) ^ n)
    (ha : (a : ZMod N) ^ ((N - 1) / 2) = -1)
    (hu : (u : ℂ) = prothLowerRoot k n) :
    N.IsSemiprime ∧ (2 ^ n * (u : ℕ) + 1).Prime ∧
      (2 ^ n * (k % 2 ^ n - u) + 1).Prime ∧
      (2 ^ n * (u : ℕ) + 1) * (2 ^ n * (k % 2 ^ n - u) + 1) = N := by
  obtain ⟨hv_pos, -, hfac⟩ := proth_factorization_of_pnat hu
  rw [← hN] at hfac
  set p₁ := 2 ^ n * (u : ℕ) + 1
  set p₂ := 2 ^ n * (k % 2 ^ n - u) + 1
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hp₁_gt1 : 1 < p₁ := by
    have := u.pos
    dsimp [p₁]
    nlinarith
  have hp₂_gt1 : 1 < p₂ := by
    dsimp [p₂]
    nlinarith
  have hsemi : N.IsSemiprime := by
    rcases proth_cubic_prime_or_semiprime hk hN hbound ha with hprime | hsemi
    · exfalso
      rcases hprime.eq_one_or_self_of_dvd p₁ ⟨p₂, hfac.symm⟩ with h1 | hself
      · omega
      · nlinarith
    · exact hsemi
  have hOmega_N : Ω N = 2 := hsemi.2
  have hOmega_mul : Ω p₁ + Ω p₂ = 2 := by
    rw [← ArithmeticFunction.cardFactors_mul (by omega) (by omega), hfac, hOmega_N]
  have hOmega_p₁_pos : 1 ≤ Ω p₁ := by
    by_contra h0
    have hz : Ω p₁ = 0 := by omega
    rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hz with h | h <;> omega
  have hOmega_p₂_pos : 1 ≤ Ω p₂ := by
    by_contra h0
    have hz : Ω p₂ = 0 := by omega
    rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hz with h | h <;> omega
  have hp₁_prime : p₁.Prime :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)
  have hp₂_prime : p₂.Prime :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)
  exact ⟨hsemi, hp₁_prime, hp₂_prime, hfac⟩

/-! ### 3. Classical Proth Reduction and Biconditional -/

/-- When $2^n > N^{1/2}$ (so $k < 2^n$), `prothLowerRoot k n = 0` and thus no positive integer
`u : ℕ+` satisfies `(u : ℂ) = prothLowerRoot k n` (`arXiv:1812.11965v1`, line 129). -/
theorem not_exists_prothLowerRoot_of_sqrt_lt
    {N k n : ℕ} (hk : Odd k) (hN : N = k * 2 ^ n + 1)
    (hbound : (N : ℝ) ^ ((1 : ℝ) / 2) < (2 : ℝ) ^ n) :
    prothLowerRoot k n = 0 ∧ ¬ ∃ u : ℕ+, (u : ℂ) = prothLowerRoot k n := by
  have hk_pos : 1 ≤ k := hk.pos
  have hN_lt : N < (2 ^ n) ^ 2 := by
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpow := pow_lt_pow_left₀ hbound (Real.rpow_nonneg hN_nn _) (by norm_num : 2 ≠ 0)
    have hrpow : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hN_nn]
      norm_num
    rw [hrpow] at hpow
    exact_mod_cast hpow
  have hk_lt : k < 2 ^ n := by
    have h1 : k * 2 ^ n < 2 ^ n * 2 ^ n := by
      rw [hN, sq] at hN_lt
      omega
    exact (Nat.mul_lt_mul_right (pow_pos (by decide) n)).mp h1
  have hmod : k % 2 ^ n = k := Nat.mod_eq_of_lt hk_lt
  have hdiv : (k - k % 2 ^ n) / 2 ^ n = 0 := by simp [hmod]
  have hroot0 : prothLowerRoot k n = 0 := by
    rw [prothLowerRoot_def, prothDiscriminant_def]
    rw [hmod]
    have hsub0 : (k - k) / 2 ^ n = 0 := by simp
    rw [hsub0]
    have hd_nn : (0 : ℤ) ≤ ((k : ℤ) ^ 2 - 4 * ((0 : ℕ) : ℤ)) := by norm_num
    simp only [hd_nn, ↓reduceIte]
    have hsqrt : Real.sqrt ((((k : ℤ) ^ 2 - 4 * ((0 : ℕ) : ℤ)) : ℤ) : ℝ) = (k : ℝ) := by
      push_cast
      simp [Real.sqrt_sq (Nat.cast_nonneg k)]
    rw [hsqrt]
    push_cast
    ring
  refine ⟨hroot0, ?_⟩
  rintro ⟨u, hu⟩
  rw [hroot0] at hu
  have : (u : ℕ) = 0 := by exact_mod_cast hu
  exact u.pos.ne' this

/-- **Classical Proth criterion (`arXiv:1812.11965v1`, lines 66–70)**:
For `N = k * 2 ^ n + 1` with `k` odd and `k < 2 ^ n`, `N` is prime if and only if there exists
`a : ℤ` with `jacobiSym a N = -1` and `a ^ ((N - 1) / 2) ≡ -1 [MOD N]`. -/
theorem proth_criterion_iff
    {N k n : ℕ} (hk : Odd k) (hN : N = k * 2 ^ n + 1) (hk_lt : k < 2 ^ n) :
    N.Prime ↔
      ∃ a : ℤ, jacobiSym a N = -1 ∧ (a : ZMod N) ^ ((N - 1) / 2) = -1 := by
  have hk_pos : 0 < k := hk.pos
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this
    simp at hk_lt
    omega
  have hN_odd : Odd N := by
    rw [hN]
    have h2n_even : Even (2 ^ n) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact (h2n_even.mul_left k).add_one
  constructor
  · intro hprime
    have : Fact N.Prime := ⟨hprime⟩
    have hN_ne2 : N ≠ 2 := by
      rintro rfl
      exact absurd hN_odd (by decide)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod N)ˣ)
    have hnsq : ¬ IsSquare ((g : ZMod N)) := by
      rintro ⟨x, hx⟩
      have hx_ne : x ≠ 0 := by
        intro hx0
        rw [hx0, mul_zero] at hx
        exact g.ne_zero hx
      let ux : (ZMod N)ˣ := Units.mk0 x hx_ne
      have hux_mem : ux ∈ Subgroup.zpowers g := hg ux
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hux_mem
      have hg_pow : g ^ (2 * m) = g := by
        have hsq : ux * ux = g := by
          ext
          simpa [ux] using hx.symm
        rw [← hm, ← zpow_two, ← zpow_mul, mul_comm m 2] at hsq
        exact hsq
      have hord_dvd : (orderOf g : ℤ) ∣ 2 * m - 1 := by
        rw [orderOf_dvd_iff_zpow_eq_one]
        calc g ^ (2 * m - 1) = g ^ (2 * m) * g⁻¹ := by rw [zpow_sub_one]
          _ = g * g⁻¹ := by rw [hg_pow]
          _ = 1 := mul_inv_cancel g
      have hord_eq : orderOf g = N - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hprime]
      have h2_dvd_ord : (2 : ℤ) ∣ (orderOf g : ℤ) := by
        rw [hord_eq]
        exact_mod_cast Even.two_dvd (hN_odd.tsub_odd odd_one)
      have h2_dvd_odd : (2 : ℤ) ∣ 2 * m - 1 := h2_dvd_ord.trans hord_dvd
      omega
    let a : ℤ := ((g : ZMod N).val : ℤ)
    have ha_cast : (a : ZMod N) = (g : ZMod N) := by
      dsimp [a]
      simp
    have hleg : legendreSym N a = -1 := by
      rw [legendreSym.eq_neg_one_iff, ha_cast]
      exact hnsq
    have hjac : jacobiSym a N = -1 := by
      rwa [← jacobiSym.legendreSym.to_jacobiSym]
    have hpow := legendreSym.eq_pow N a
    rw [hleg, Int.cast_neg, Int.cast_one] at hpow
    have hdiv : N / 2 = (N - 1) / 2 := by
      obtain ⟨t, ht⟩ := hN_odd
      omega
    exact ⟨a, hjac, by rw [← hdiv, ← hpow]⟩
  · rintro ⟨a, hjac, ha⟩
    have h2n_ge2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn_pos
    have hN_lt_sq : N < (2 ^ n) ^ 2 := by
      rw [hN, sq]
      nlinarith
    have hN_lt_cube : N < (2 ^ n) ^ 3 := by
      have hsq_lt : (2 ^ n) ^ 2 < (2 ^ n) ^ 3 := by
        rw [pow_succ]
        nlinarith
      exact hN_lt_sq.trans hsq_lt
    have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hsqrt : (N : ℝ) ^ ((1 : ℝ) / 2) < (2 : ℝ) ^ n := by
      have hr : (N : ℝ) < ((2 : ℝ) ^ n) ^ (2 : ℕ) := by exact_mod_cast hN_lt_sq
      calc (N : ℝ) ^ ((1 : ℝ) / 2)
          < (((2 : ℝ) ^ n) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_lt_rpow (Nat.cast_nonneg N) hr (by norm_num)
        _ = (2 : ℝ) ^ n := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ n) 2, ← Real.rpow_mul h2n_nn]
            norm_num
    have hcbrt : (N : ℝ) ^ ((1 : ℝ) / 3) < (2 : ℝ) ^ n := by
      have hr : (N : ℝ) < ((2 : ℝ) ^ n) ^ (3 : ℕ) := by exact_mod_cast hN_lt_cube
      calc (N : ℝ) ^ ((1 : ℝ) / 3)
          < (((2 : ℝ) ^ n) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow (Nat.cast_nonneg N) hr (by norm_num)
        _ = (2 : ℝ) ^ n := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ n) 3, ← Real.rpow_mul h2n_nn]
            norm_num
    have hnot_u := (not_exists_prothLowerRoot_of_sqrt_lt hk hN hsqrt).2
    exact (proth_cubic_iff hk hN hjac hcbrt).mpr ⟨ha, hnot_u⟩

/-! ### 4. Intended-Domain Witnesses in the Strictly Relaxed Cubic Regime -/

/-- Intended-domain prime witness in the strictly relaxed cubic regime ($N^{1/3} < 2^n \le k$):
`73 = 9 * 2 ^ 3 + 1` has `k = 9 > 2 ^ 3` (outside classical Proth), `jacobiSym 5 73 = -1`,
`73 ^ (1 / 3) < 2 ^ 3`, `5 ^ 36 ≡ -1 [MOD 73]`, and discriminant `-3 < 0`
(`prothLowerRoot 9 3 ∉ ℕ+`), certifying `73.Prime` via `proth_cubic_iff`. -/
theorem witness_proth_cubic_prime_73 : (73 : ℕ).Prime := by
  have hjac : jacobiSym 5 73 = -1 := by norm_num
  have hbound : ((73 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) < (2 : ℝ) ^ 3 := by
    have hlt : (73 : ℝ) < ((2 : ℝ) ^ 3) ^ 3 := by norm_num
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 3 := by positivity
    calc ((73 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
        < (((2 : ℝ) ^ 3) ^ 3) ^ ((1 : ℝ) / 3) := by
          exact Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
      _ = (2 : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ 3) 3, ← Real.rpow_mul hpos]
          norm_num
  refine (proth_cubic_iff (N := 73) (k := 9) (n := 3) (a := 5)
    (by decide) rfl hjac hbound).mpr ⟨by decide, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨hle, -⟩ := (exists_pnat_eq_prothLowerRoot_iff 9 3 u).mp hu
  have hu_pos : 1 ≤ (u : ℕ) := u.pos
  norm_num at hle
  omega

/-- Intended-domain semiprime witness in the strictly relaxed cubic regime:
`1649 = 103 * 2 ^ 4 + 1` has `k = 103` odd, `jacobiSym 105 1649 = -1`, `1649 ^ (1 / 3) < 2 ^ 4`,
`105 ^ 824 ≡ -1 [MOD 1649]`, and `prothLowerRoot 103 4 = 1 ∈ ℕ+`, certifying `1649.IsSemiprime`
with prime factors `17` and `97` via `proth_cubic_semiprime_factors`. -/
theorem witness_proth_cubic_semiprime_1649 :
    (1649 : ℕ).IsSemiprime ∧ (17 : ℕ).Prime ∧ (97 : ℕ).Prime ∧ 17 * 97 = 1649 := by
  have hbound : ((1649 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) < (2 : ℝ) ^ 4 := by
    have hlt : (1649 : ℝ) < ((2 : ℝ) ^ 4) ^ 3 := by norm_num
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 4 := by positivity
    calc ((1649 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
        < (((2 : ℝ) ^ 4) ^ 3) ^ ((1 : ℝ) / 3) := by
          exact Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
      _ = (2 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ 4) 3, ← Real.rpow_mul hpos]
          norm_num
  have hu : ((1 : ℕ+) : ℂ) = prothLowerRoot 103 4 := by
    rw [exists_pnat_eq_prothLowerRoot_iff]
    norm_num
  have hres := proth_cubic_semiprime_factors (N := 1649) (k := 103) (n := 4) (a := 105)
    (u := 1) (by decide) rfl hbound (by decide) hu
  simpa using hres

/-! ### 5. Introductory Proth Summary Counterexamples (`main.tex`, lines 66–70) -/

/-- Counterexample showing that universal quantification over `a` with `jacobiSym a N = -1` in the
introductory summary of Proth's test (`main.tex`, lines 66–70) holds vacuously for the odd
composite Proth number `N = 9 = 1 * 2 ^ 3 + 1` (`k = 1 < 8 = 2 ^ 3`), since `jacobiSym a 9 ≠ -1`
for every integer `a`. -/
theorem proth_forall_vacuous_nine :
    ∃ (N k n : ℕ),
      Odd k ∧ N = k * 2 ^ n + 1 ∧ k < 2 ^ n ∧ ¬ N.Prime ∧
      ∀ a : ℤ, jacobiSym a N = -1 → (a : ZMod N) ^ ((N - 1) / 2) = 1 := by
  refine ⟨9, 1, 3, by decide, rfl, by decide, by decide, fun a ha ↦ ?_⟩
  have hsq : jacobiSym a (3 * 3) = jacobiSym a 3 * jacobiSym a 3 :=
    jacobiSym.mul_right a 3 3
  have hmul : jacobiSym a 9 = jacobiSym a 3 * jacobiSym a 3 := by
    simpa using hsq
  rcases jacobiSym.trichotomy a 3 with h0 | h1 | hn1
  · simp [hmul, h0] at ha
  · simp [hmul, h1] at ha
  · simp [hmul, hn1] at ha

/-- Counterexample to the sign typo `$a^{(N-1)/2} \equiv 1 \pmod{N}$` in the introductory
summary of Proth's test (`main.tex`, line 68): at the prime `N = 3 = 1 * 2 ^ 1 + 1`
(`k = 1 < 2 = 2 ^ 1`) and `a = 2`, `jacobiSym 2 3 = -1` yet `(2 : ZMod 3) ^ 1 = 2 ≠ 1`. -/
theorem proth_intro_one_counterexample_three :
    ∃ (N k n : ℕ) (a : ℤ),
      Odd k ∧ N = k * 2 ^ n + 1 ∧ k < 2 ^ n ∧ N.Prime ∧
      jacobiSym a N = -1 ∧ (a : ZMod N) ^ ((N - 1) / 2) ≠ 1 := by
  refine ⟨3, 1, 1, 2, by decide, rfl, by decide, by decide, ?_, by decide⟩
  norm_num

end Papers.arxiv_1812_11965
