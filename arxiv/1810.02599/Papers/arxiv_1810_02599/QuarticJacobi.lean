module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minglong Qi, Shenwu Xiong, "On a Theorem of
   Kyureghyan and Pott", arXiv:1810.02599, https://arxiv.org/abs/1810.02599. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_02599.QuadCharSums

import Papers.arxiv_1810_02599.Zeta12Jacobi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quartic Jacobi Sums and Lucas Non-Vanishing for arXiv:1810.02599

This module proves the Lucas-type non-divisibility of $\binom{(p^m-1)/2}{(p^m-1)/4} \bmod p$
for primes $p \equiv 1 \pmod 4$ and deduces the exact order-4 SLCE coset-count theorem
`quartic_coset_counts_of_mod_eight` for any finite field $\mathbb{F}_q$ with $q = 8f + 1$,
linking the coset counts directly to the proper representation $q = x^2 + 4y^2$.
-/

public section

namespace Papers.arxiv_1810_02599

open Finset Polynomial

/-! ### 4. Lucas binomial non-vanishing and quartic Jacobi sums for $q = 8f + 1$ -/

section QuarticAndLucas

/-- Coefficient of a finite sum of polynomials. -/
private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Frobenius identity `(X + 1) ^ p = X ^ p + 1` in `(ZMod p)[X]` for prime `p`. -/
private lemma zmod_poly_X_add_one_pow_prime {p : ℕ} (hp : p.Prime) :
    (Polynomial.X + 1 : (ZMod p)[X]) ^ p = Polynomial.X ^ p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one]
  have hmid : ∑ k ∈ Finset.range (p - 1),
      (Polynomial.X : (ZMod p)[X]) ^ (k + 1) * (p.choose (k + 1) : (ZMod p)[X]) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
    have hz : (p.choose (k + 1) : (ZMod p)[X]) = 0 := by
      rw [← Polynomial.C_eq_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, map_zero]
    rw [hz, mul_zero]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [show Finset.range p = Finset.range (p - 1 + 1) by rw [hp1]]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  rw [hmid, zero_add]
  ring

/-- Lucas recursion for central-like binomial coefficients mod prime $p = 4t + 1$:
`((p ^ m - 1) / 2).choose ((p ^ m - 1) / 4)` is not divisible by `p`. -/
private lemma prime_not_dvd_choose_quarter {p m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hm : 1 ≤ m) :
    ¬ p ∣ ((p ^ m - 1) / 2).choose ((p ^ m - 1) / 4) := by
  have : Fact p.Prime := ⟨hp⟩
  set t : ℕ := (p - 1) / 4
  have hpt : p = 4 * t + 1 := by omega
  have hbase : ¬ p ∣ (2 * t).choose t := by
    intro hdvd
    have hmul : (2 * t).choose t * t.factorial * t.factorial = (2 * t).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
      rwa [show 2 * t - t = t by omega] at h
    have hfac : p ∣ (2 * t).factorial := by
      rw [← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    have hle : p ≤ 2 * t := (hp.dvd_factorial).mp hfac
    omega
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (((p ^ k - 1) / 2).choose ((p ^ k - 1) / 4) : ZMod p) =
        (((2 * t).choose t : ZMod p) ^ k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp only [Nat.zero_add, pow_one]
        have h1 : (p - 1) / 2 = 2 * t := by omega
        have h2 : (p - 1) / 4 = t := by omega
        rw [h1, h2]
      · have hk1 : 1 ≤ k + 1 := by omega
        have hih := ih hk1
        have hpm_mod : p ^ (k + 1) % 4 = 1 := by
          have : p ^ (k + 1) ≡ 1 ^ (k + 1) [MOD 4] :=
            Nat.ModEq.pow (k + 1) (show p ≡ 1 [MOD 4] by exact hp4)
          simpa [Nat.ModEq] using this
        set A : ℕ := (p ^ (k + 1) - 1) / 2
        set B : ℕ := (p ^ (k + 1) - 1) / 4
        have hsub : p ^ (k + 2) - 1 = (p - 1) + p * (p ^ (k + 1) - 1) := by
          have h1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
          have h2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
          zify [h1, h2, hp.one_le]
          ring
        have hA_eq : (p ^ (k + 2) - 1) / 2 = 2 * t + p * A := by
          have h2A : 2 * A = p ^ (k + 1) - 1 := by omega
          have h2eq : p ^ (k + 2) - 1 = 2 * (2 * t + p * A) := by
            rw [hsub, ← h2A]
            have : p - 1 = 4 * t := by omega
            rw [this]; ring
          omega
        have hB_eq : (p ^ (k + 2) - 1) / 4 = t + p * B := by
          have h4B : 4 * B = p ^ (k + 1) - 1 := by omega
          have h4eq : p ^ (k + 2) - 1 = 4 * (t + p * B) := by
            rw [hsub, ← h4B]
            have : p - 1 = 4 * t := by omega
            rw [this]; ring
          omega
        have hpoly_eq : (Polynomial.X + 1 : (ZMod p)[X]) ^ (2 * t + p * A) =
            (Polynomial.X + 1) ^ (2 * t) * (Polynomial.X ^ p + 1) ^ A := by
          rw [pow_add, pow_mul (Polynomial.X + 1) p A, zmod_poly_X_add_one_pow_prime hp]
        have hcoeff_lhs :
            ((Polynomial.X + 1 : (ZMod p)[X]) ^ (2 * t + p * A)).coeff (t + p * B) =
              ((2 * t + p * A).choose (t + p * B) : ZMod p) := by
          rw [add_pow, poly_finset_sum_coeff]
          simp only [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
            Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single (t + p * B)]
          · simp
          · intro j _ hne; simp [hne.symm]
          · intro hnot
            rw [Finset.mem_range] at hnot
            have hle : t + p * B ≤ 2 * t + p * A := by omega
            omega
        have hcoeff_rhs :
            ((Polynomial.X + 1 : (ZMod p)[X]) ^ (2 * t) *
              (Polynomial.X ^ p + 1) ^ A).coeff (t + p * B) =
              ((2 * t).choose t : ZMod p) * (A.choose B : ZMod p) := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hc1 : ∀ a : ℕ, ((Polynomial.X + 1 : (ZMod p)[X]) ^ (2 * t)).coeff a =
              if a ≤ 2 * t then ((2 * t).choose a : ZMod p) else 0 := by
            intro a
            rw [add_pow, poly_finset_sum_coeff]
            simp only [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
              Polynomial.coeff_X_pow]
            by_cases ha : a ≤ 2 * t
            · rw [ite_eq_left ha, Finset.sum_eq_single a]
              · simp
              · intro j _ hne; simp [hne.symm]
              · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
            · rw [ite_eq_right ha]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              have hne : a ≠ j := by omega
              simp [hne]
          have hc2 : ∀ b : ℕ, ((Polynomial.X ^ p + 1 : (ZMod p)[X]) ^ A).coeff b =
              if p ∣ b then (A.choose (b / p) : ZMod p) else 0 := by
            intro b
            rw [add_pow, poly_finset_sum_coeff]
            simp only [one_pow, mul_one, ← pow_mul, ← Polynomial.C_eq_natCast,
              Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
            by_cases hpb : p ∣ b
            · rw [ite_eq_left hpb]
              obtain ⟨q, rfl⟩ := hpb
              rw [Nat.mul_div_cancel_left q hp.pos]
              by_cases hqA : q ≤ A
              · rw [Finset.sum_eq_single q]
                · simp [mul_comm]
                · intro j _ hne
                  have hne' : p * q ≠ p * j := fun h ↦ hne (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)
                  simp [hne']
                · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
              · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
                refine Finset.sum_eq_zero fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                have hne : p * q ≠ p * j := fun h ↦ by
                  have := Nat.eq_of_mul_eq_mul_left hp.pos h; omega
                simp [hne]
            · rw [ite_eq_right hpb]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : b ≠ p * j := fun h ↦ hpb ⟨j, h⟩
              simp [hne]
          rw [Finset.sum_eq_single t]
          · rw [hc1 t, ite_eq_left (by omega), hc2 (t + p * B - t)]
            have hsub : t + p * B - t = p * B := by omega
            rw [hsub, ite_eq_left ⟨B, rfl⟩, Nat.mul_div_cancel_left B hp.pos]
          · intro a ha hne
            rw [Finset.mem_range] at ha
            rw [hc1 a, hc2 (t + p * B - a)]
            by_cases ha2 : a ≤ 2 * t
            · rw [ite_eq_left ha2]
              have hndvd : ¬ p ∣ (t + p * B - a) := by
                intro ⟨q, hq⟩
                have hdiff : t + p * B = a + p * q := by omega
                have hmod := congrArg (· % p) hdiff
                rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
                exact hne hmod.symm
              rw [ite_eq_right hndvd, mul_zero]
            · rw [ite_eq_right ha2, zero_mul]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hstep_eq := congrArg (fun P : (ZMod p)[X] ↦ P.coeff (t + p * B)) hpoly_eq
        rw [hcoeff_lhs, hcoeff_rhs] at hstep_eq
        rw [hA_eq, hB_eq, hstep_eq, hih]
        ring
  intro hdvd
  have hz : (((p ^ m - 1) / 2).choose ((p ^ m - 1) / 4) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [hstep m hm] at hz
  have hz0 : ((2 * t).choose t : ZMod p) = 0 := eq_zero_of_pow_eq_zero hz
  exact hbase ((ZMod.natCast_eq_zero_iff _ _).mp hz0)

/-- Exact quartic coset-count theorem for any finite field $\mathbb{F}_q$ with $q = 8f + 1$:
produces integers $x_0, y_0$ with $q = x_0^2 + 4y_0^2$, $x_0 \equiv 1 \pmod 4$, $2 \mid y_0$,
giving all four order-4 coset counts, and shows $(x_0, y_0)$ is a proper representation whenever
$p \equiv 1 \pmod 4$ (and hence matches any given proper representation $(x, y)$ up to sign of $y$).
-/
theorem quartic_coset_counts_of_mod_eight {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {f : ℕ}
    (hq : Fintype.card F = 8 * f + 1) :
    ∃ x₀ y₀ : ℤ,
      (Fintype.card F : ℤ) = x₀ ^ 2 + 4 * y₀ ^ 2 ∧
      x₀ % 4 = 1 ∧
      Even y₀ ∧
      (cosetNegCount α 4 (2 * f) 0 : ℤ) = f + (x₀ - 1) / 4 ∧
      (cosetNegCount α 4 (2 * f) 2 : ℤ) = f - (x₀ - 1) / 4 ∧
      (cosetNegCount α 4 (2 * f) 1 : ℤ) = f - y₀ / 2 ∧
      (cosetNegCount α 4 (2 * f) 3 : ℤ) = f + y₀ / 2 ∧
      Even (cosetNegCount α 4 (2 * f) 0) ∧
      Even (cosetNegCount α 4 (2 * f) 2) ∧
      (∀ x y : ℤ, IsProperRep (Fintype.card F) x y → x = x₀ ∧ (y = y₀ ∨ y = -y₀)) := by
  have hodd : Odd (Fintype.card F) := ⟨4 * f, by omega⟩
  have hq4 : Fintype.card F = 4 * (2 * f) + 1 := by omega
  have h2f_even : Even (2 * f) := ⟨f, by ring⟩
  let S : ℕ → ℤ := fun j ↦ ∑ k ∈ Finset.range (2 * f), quadraticChar F (α ^ (j + k * 4) + 1)
  have hS_eq : ∀ j < 4,
      S j = (2 * f : ℤ) - (if j = 0 then 1 else 0) - 2 * (cosetNegCount α 4 (2 * f) j : ℤ) := by
    intro j hj
    simpa [S] using coset_sum_quadraticChar_eq hα hq4 h2f_even hj
  have hS_sum : S 0 + S 1 + S 2 + S 3 = -1 := by
    have hsplit := sum_units_powChar_split hα hq4 (r := (1 : Zeta12Int)) (one_pow 4)
      (fun u ↦ (quadraticChar F (u + 1) : Zeta12Int))
    have hlhs : (∑ u : Fˣ, powChar hα ⟨2 * f, by omega⟩ (one_pow 4) u *
        (quadraticChar F ((u : F) + 1) : Zeta12Int)) = ((-1 : ℤ) : Zeta12Int) := by
      simp_rw [z12_powChar_one, one_mul, ← Int.cast_sum]
      have hbij : ∑ u : Fˣ, quadraticChar F ((u : F) + 1) =
          ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (u + 1) := by
        refine Finset.sum_bij (fun u _ ↦ (u : F)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij, sum_quadraticChar_erase_zero_add_one hodd]
    rw [hlhs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hsplit
    simp only [one_pow, one_mul, ← Int.cast_sum] at hsplit
    have hc0 := congrArg Zeta12Int.c0 hsplit
    rw [z12_intCast_c0, z12_sum4_one_c0] at hc0
    exact hc0.symm
  have hS_alt : S 0 - S 1 + S 2 - S 3 = -1 := by
    have hneg1 : (-1 : Zeta12Int) ^ 4 = 1 := z12_neg_one_pow_four
    have hsplit := sum_units_powChar_split hα hq4 (r := (-1 : Zeta12Int)) hneg1
      (fun u ↦ (quadraticChar F (u + 1) : Zeta12Int))
    have hη_char : ∀ u : Fˣ, powChar hα ⟨2 * f, by omega⟩ hneg1 u =
        (quadraticChar F (u : F) : Zeta12Int) := by
      intro u
      obtain ⟨n, _, hn⟩ := primitiveRoot_exists_pow_eq hα u.ne_zero
      have hu : u = Units.mk0 α (primitiveRoot_ne_zero hα) ^ n := Units.ext (by simpa using hn.symm)
      rw [hu, powChar_pow, Units.val_pow_eq_pow_val, Units.val_mk0,
        quadraticChar_pow_primitiveRoot hα hodd]
      simp
    simp_rw [hη_char] at hsplit
    have hlhs : (∑ u : Fˣ, (quadraticChar F (u : F) : Zeta12Int) *
        (quadraticChar F ((u : F) + 1) : Zeta12Int)) = ((-1 : ℤ) : Zeta12Int) := by
      simp_rw [← Int.cast_mul, ← Int.cast_sum]
      have hbij : ∑ u : Fˣ, quadraticChar F (u : F) * quadraticChar F ((u : F) + 1) =
          ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F u * quadraticChar F (u + 1) := by
        refine Finset.sum_bij (fun u _ ↦ (u : F)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij, sum_quadraticChar_mul_add_one hodd]
    rw [hlhs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hsplit
    simp only [← Int.cast_sum] at hsplit
    have hc0 := congrArg Zeta12Int.c0 hsplit
    rw [z12_intCast_c0, z12_sum4_neg_one_c0] at hc0
    exact hc0.symm
  -- Now compute J(χ₄, η) in Zeta12Int!
  let ψ4 : Fˣ →* Zeta12Int := powChar hα ⟨2 * f, by omega⟩ imagUnit_pow_four
  have hψ4_unit : ∀ u : Fˣ, ψ4 u * Zeta12Int.conj (ψ4 u) = 1 := by
    intro u
    obtain ⟨n, _, hn⟩ := primitiveRoot_exists_pow_eq hα u.ne_zero
    have hu : u = Units.mk0 α (primitiveRoot_ne_zero hα) ^ n := Units.ext (by simpa using hn.symm)
    rw [hu, powChar_pow, map_pow, ← mul_pow, imagUnit_mul_conj, one_pow]
  have hψ4_sum1 : ∑ u : Fˣ, ψ4 u = 0 := by
    have h := sum_units_powChar_split hα hq4 imagUnit_pow_four (fun _ ↦ (1 : Zeta12Int))
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [h, ← Finset.sum_mul, zeta12_sum_range_four_i, zero_mul]
  have hψ4_sumη : ∑ u : Fˣ, ψ4 u * (quadraticChar F (u : F) : Zeta12Int) = 0 := by
    have h := sum_units_powChar_split hα hq4 imagUnit_pow_four
      (fun u ↦ (quadraticChar F u : Zeta12Int))
    rw [h]
    have hinner : ∀ j < 4, ∑ k ∈ Finset.range (2 * f),
        (quadraticChar F (α ^ (j + k * 4)) : Zeta12Int) =
        ((2 * f : ℕ) : Zeta12Int) * (-1 : Zeta12Int) ^ j := by
      intro j _
      have hterm : ∀ k ∈ Finset.range (2 * f),
          (quadraticChar F (α ^ (j + k * 4)) : Zeta12Int) = (-1 : Zeta12Int) ^ j := by
        intro k _
        rw [quadraticChar_pow_primitiveRoot hα hodd, pow_add, mul_comm k 4, pow_mul]
        have h4 : (-1 : ℤ) ^ 4 = 1 := by decide
        rw [h4, one_pow, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrew : ∀ j ∈ Finset.range 4,
        imagUnit ^ j * ∑ k ∈ Finset.range (2 * f),
          (quadraticChar F (α ^ (j + k * 4)) : Zeta12Int) =
        ((2 * f : ℕ) : Zeta12Int) * (imagUnit * (-1 : Zeta12Int)) ^ j := by
      intro j hj
      rw [hinner j (Finset.mem_range.mp hj), mul_pow]
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, zeta12_sum_range_four_neg_i, mul_zero]
  have hJ_split : (∑ u : Fˣ, ψ4 u * (quadraticChar F ((u : F) + 1) : Zeta12Int)) =
      ⟨S 0 - S 2, 0, 0, S 1 - S 3⟩ := by
    rw [sum_units_powChar_split hα hq4 imagUnit_pow_four
      (fun u ↦ (quadraticChar F (u + 1) : Zeta12Int))]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [← Int.cast_sum]
    exact z12_sum4_imagUnit (S 0) (S 1) (S 2) (S 3)
  have hnorm := jacobiSum_mul_conj_eq_card hodd ψ4 hψ4_unit hψ4_sum1 hψ4_sumη
  rw [hJ_split] at hnorm
  have hnorm_c0 : (S 0 - S 2) ^ 2 + (S 1 - S 3) ^ 2 = (Fintype.card F : ℤ) := by
    have hc := congrArg Zeta12Int.c0 hnorm
    rw [z12_mul_conj_gauss_c0, z12_natCast_c0] at hc
    exact hc
  have hS0 := hS_eq 0 (by omega)
  have hS1 := hS_eq 1 (by omega)
  have hS2 := hS_eq 2 (by omega)
  have hS3 := hS_eq 3 (by omega)
  simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (3 : ℕ) ≠ 0 by omega] at hS0 hS1 hS2 hS3
  set x₀ : ℤ := -(S 0 - S 2)
  set B : ℤ := S 1 - S 3
  -- From S0 + S2 = -1 and S1 + S3 = 0:
  have hS02 : S 0 + S 2 = -1 := by linarith
  have hS13 : S 1 + S 3 = 0 := by linarith
  -- Notice S0 - S2 = 2 * S0 + 1 = 4 * f - 1 - 4 * a0 => x0 = 1 + 4 * (a0 - f)!
  have hx₀_form : x₀ = 1 + 4 * ((cosetNegCount α 4 (2 * f) 0 : ℤ) - f) := by omega
  have hx₀_mod4 : x₀ % 4 = 1 := by omega
  have ha0 : (cosetNegCount α 4 (2 * f) 0 : ℤ) = f + (x₀ - 1) / 4 := by omega
  have ha2 : (cosetNegCount α 4 (2 * f) 2 : ℤ) = f - (x₀ - 1) / 4 := by omega
  -- Notice S1 - S3 = 2 * S1 = 4 * f - 4 * a1, so 4 ∣ B!
  have hB_form : B = 4 * ((f : ℤ) - (cosetNegCount α 4 (2 * f) 1 : ℤ)) := by omega
  set y₀ : ℤ := B / 2
  have hB_eq : B = 2 * y₀ := by omega
  have hy₀_even : Even y₀ := ⟨(f : ℤ) - (cosetNegCount α 4 (2 * f) 1 : ℤ), by omega⟩
  have ha1 : (cosetNegCount α 4 (2 * f) 1 : ℤ) = f - y₀ / 2 := by omega
  have ha3 : (cosetNegCount α 4 (2 * f) 3 : ℤ) = f + y₀ / 2 := by omega
  have hq_rep : (Fintype.card F : ℤ) = x₀ ^ 2 + 4 * y₀ ^ 2 := by
    have : x₀ ^ 2 + 4 * y₀ ^ 2 = (S 0 - S 2) ^ 2 + B ^ 2 := by
      rw [hB_eq]; simp [x₀]; ring
    linarith
  -- Parity of a0 and a2 from x₀^2 + 4 y₀^2 = 8 f + 1 (mod 16)!
  have ha0_even : Even (cosetNegCount α 4 (2 * f) 0) := by
    obtain ⟨l, hl⟩ := hy₀_even
    set k : ℤ := (x₀ - 1) / 4
    have hx_eq : x₀ = 1 + 4 * k := by omega
    have h16 : (8 * (f : ℤ) + 1) = (1 + 4 * k) ^ 2 + 4 * (l + l) ^ 2 := by
      rw [← hx_eq, ← hl, ← hq_rep]; omega
    have hfk : (f : ℤ) % 2 = k % 2 := by
      set M : ℤ := k ^ 2 + l ^ 2
      have : 8 * ((f : ℤ) - k) = 16 * M := by dsimp only [M]; linarith
      omega
    have hev : ((cosetNegCount α 4 (2 * f) 0 : ℤ)) % 2 = 0 := by omega
    exact ⟨cosetNegCount α 4 (2 * f) 0 / 2, by omega⟩
  have ha2_even : Even (cosetNegCount α 4 (2 * f) 2) := by
    obtain ⟨r, hr⟩ := ha0_even
    refine ⟨f - r, ?_⟩
    omega
  refine ⟨x₀, y₀, hq_rep, hx₀_mod4, hy₀_even, ha0, ha2, ha1, ha3, ha0_even, ha2_even, ?_⟩
  -- Uniqueness against any proper representation (x, y) via Lucas's theorem!
  intro x y hprop
  obtain ⟨p, hcp, m, hp, hcard_pm⟩ := FiniteField.card' (K := F)
  have hm1 : 1 ≤ (m : ℕ) := m.pos
  have hp4 : p % 4 = 1 := IsProperRep.prime_mod_four_eq_one hprop hp hm1 hcard_pm
  -- Prove p ∤ x₀ via ring hom φ : ℤ[i] → F sending i ↦ α^(3*(q-1)/4)!
  have hpx₀ : ¬ (p : ℤ) ∣ x₀ := by
    intro hpdvd
    have hpy₀ : (p : ℤ) ∣ y₀ := by
      have hpm : (p : ℤ) ∣ (Fintype.card F : ℤ) := by
        rw [hcard_pm]; exact_mod_cast dvd_pow_self p (by omega : (m : ℕ) ≠ 0)
      have h4y : (p : ℤ) ∣ 4 * y₀ ^ 2 := by
        have : 4 * y₀ ^ 2 = (Fintype.card F : ℤ) - x₀ * x₀ := by linarith
        rw [this]
        exact dvd_sub hpm (dvd_mul_of_dvd_left hpdvd x₀)
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnot4 : ¬ (p : ℤ) ∣ 4 := by
        intro hd
        have hle : p ≤ 4 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) hd)
        have hp2 : 2 ≤ p := hp.two_le
        omega
      exact hp_int.dvd_of_dvd_pow ((hp_int.dvd_or_dvd h4y).resolve_left hnot4)
    -- Evaluate sum_{u ∈ F^*} u^(3*(q-1)/4) * (u + 1)^((q-1)/2) in F in TWO ways!
    set Q : ℕ := Fintype.card F - 1
    set ι : F := α ^ (3 * (2 * f))
    have hQ : Q = 8 * f := by omega
    have hι_sq : ι ^ 2 = -1 := by
      have hpow : ι ^ 2 = α ^ (4 * f) := by
        dsimp only [ι]
        rw [← pow_mul]
        have heq : 3 * (2 * f) * 2 = 8 * f + 4 * f := by ring
        rw [heq, pow_add, ← hQ, hα.pow_eq_one, one_mul]
      rw [hpow]
      have h4f_sq : (α ^ (4 * f)) ^ 2 = 1 := by
        rw [← pow_mul, show 4 * f * 2 = Q by omega, hα.pow_eq_one]
      have h4f_ne1 : α ^ (4 * f) ≠ 1 := by
        intro h1
        have hdvd := hα.dvd_of_pow_eq_one _ h1
        have hpos : 0 < 4 * f := by
          have := Fintype.one_lt_card (α := F); omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      have hfac : (α ^ (4 * f) - 1) * (α ^ (4 * f) + 1) = 0 := by linear_combination h4f_sq
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd (sub_eq_zero.mp h) h4f_ne1
      · exact eq_neg_of_add_eq_zero_left h
    -- Way 1: sum equals (-x₀) + (2 * y₀) * ι = 0 in F (since p ∣ x₀ and p ∣ y₀)!
    have hway1 : ∑ u ∈ (Finset.univ : Finset F).erase 0,
        u ^ (3 * (2 * f)) * (u + 1) ^ (4 * f) = (-x₀ : F) + (2 * y₀ : F) * ι := by
      have hbij : ∑ u ∈ (Finset.univ : Finset F).erase 0,
          u ^ (3 * (2 * f)) * (u + 1) ^ (4 * f) =
          ∑ n ∈ Finset.range (4 * (2 * f)), (α ^ n) ^ (3 * (2 * f)) * (α ^ n + 1) ^ (4 * f) := by
        symm
        refine Finset.sum_bij (fun n _ ↦ α ^ n) ?_ ?_ ?_ ?_
        · intro n _; exact Finset.mem_erase.mpr ⟨pow_ne_zero n (primitiveRoot_ne_zero hα),
            Finset.mem_univ _⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          exact primitiveRoot_pow_inj hα (by rw [Finset.mem_range] at hn₁; omega)
            (by rw [Finset.mem_range] at hn₂; omega) heq
        · intro u hu
          obtain ⟨n, hn, rfl⟩ := primitiveRoot_exists_pow_eq hα (Finset.mem_erase.mp hu).1
          exact ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have hterm : ∀ n : ℕ, (α ^ n) ^ (3 * (2 * f)) * (α ^ n + 1) ^ (4 * f) =
          ι ^ n * (quadraticChar F (α ^ n + 1) : F) := by
        intro n
        rw [← pow_mul, mul_comm n, pow_mul]
        congr 1
        have hrc : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hodd
        have hpow := quadraticChar_eq_pow_of_char_ne_two' hrc (α ^ n + 1)
        have hhalf : Fintype.card F / 2 = 4 * f := by omega
        rw [hhalf] at hpow
        exact hpow.symm
      simp_rw [hterm]
      have hcard_split : Finset.range (4 * (2 * f)) =
          (Finset.range 4 ×ˢ Finset.range (2 * f)).image (fun p ↦ p.1 + p.2 * 4) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
        constructor
        · intro hn
          refine ⟨n % 4, n / 4, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨j, k, ⟨hj, hk⟩, rfl⟩; omega
      rw [hcard_split, Finset.sum_image, Finset.sum_product]
      · have hι4 : ι ^ 4 = 1 := by
          calc ι ^ 4 = (ι ^ 2) ^ 2 := by ring
            _ = (-1) ^ 2 := by rw [hι_sq]
            _ = 1 := by ring
        have hinner : ∀ j ∈ Finset.range 4,
            ∑ k ∈ Finset.range (2 * f),
              ι ^ (j + k * 4) * (quadraticChar F (α ^ (j + k * 4) + 1) : F) =
              ι ^ j * (S j : F) := by
          intro j _
          simp only [S, Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_add, mul_comm k 4, pow_mul, hι4, one_pow, mul_one]
        rw [Finset.sum_congr rfl hinner, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        have hι3 : ι ^ 3 = -ι := by
          calc ι ^ 3 = ι ^ 2 * ι := by ring
            _ = -1 * ι := by rw [hι_sq]
            _ = -ι := by ring
        rw [pow_zero, pow_one, hι_sq, hι3]
        have hx0_cast : (-x₀ : F) = (S 0 : F) - (S 2 : F) := by
          have h := congrArg (Int.cast (R := F)) (show -x₀ = S 0 - S 2 by omega)
          simpa using h
        have hy0_cast : (2 * y₀ : F) = (S 1 : F) - (S 3 : F) := by
          have h := congrArg (Int.cast (R := F)) (show 2 * y₀ = S 1 - S 3 by omega)
          simpa using h
        rw [hx0_cast, hy0_cast]
        ring
      · intro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
        ext <;> omega
    have hway1_zero : (-x₀ : F) + (2 * y₀ : F) * ι = 0 := by
      have hzero_of_dvd : ∀ z : ℤ, (p : ℤ) ∣ z → (z : F) = 0 := by
        rintro z ⟨k, rfl⟩
        rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero F p, zero_mul]
      have hx_z : (x₀ : F) = 0 := hzero_of_dvd x₀ hpdvd
      have hy_z : (y₀ : F) = 0 := hzero_of_dvd y₀ hpy₀
      simp [hx_z, hy_z]
    -- Way 2: binomial expansion gives -((4*f).choose (2*f) : F) ≠ 0 by Lucas!
    have hway2 : ∑ u ∈ (Finset.univ : Finset F).erase 0,
        u ^ (3 * (2 * f)) * (u + 1) ^ (4 * f) = -(((4 * f).choose (2 * f) : ℕ) : F) := by
      have hexp : ∀ u : F, u ^ (3 * (2 * f)) * (u + 1) ^ (4 * f) =
          ∑ r ∈ Finset.range (4 * f + 1), (((4 * f).choose r : ℕ) : F) * u ^ (6 * f + r) := by
        intro u
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [one_pow, mul_one, show 3 * (2 * f) = 6 * f by ring, pow_add]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hfpos : 0 < f := by
        have := Fintype.one_lt_card (α := F); omega
      have hQpos : 0 < Q := by omega
      have hpow_sum : ∀ e : ℕ, 0 < e → e < 2 * Q →
          ∑ u ∈ (Finset.univ : Finset F).erase 0, u ^ e = if e = Q then (-1 : F) else 0 := by
        intro e he0 he2Q
        by_cases heQ : e = Q
        · rw [ite_eq_left heQ, heQ]
          have h1 : ∀ u ∈ (Finset.univ : Finset F).erase 0, u ^ Q = (1 : F) := by
            intro u hu
            exact FiniteField.pow_card_sub_one_eq_one u (Finset.mem_erase.mp hu).1
          rw [Finset.sum_congr rfl h1, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, nsmul_eq_mul,
            mul_one]
          have hq0 : (Fintype.card F : F) = 0 := by
            rw [hcard_pm, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (by omega)]
          have h1le : 1 ≤ Fintype.card F := Fintype.card_pos
          rw [Nat.cast_sub h1le, hq0, Nat.cast_one, zero_sub]
        · rw [ite_eq_right heQ]
          have hndvd : ¬ Q ∣ e := by
            rintro ⟨k, rfl⟩
            have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left (a := Q) (by omega)
            have hk : k = 0 ∨ k = 1 := by omega
            rcases hk with rfl | rfl
            · simp at he0
            · exact heQ (mul_one Q)
          have hαe : α ^ e ≠ 1 := fun h1 ↦ hndvd (hα.dvd_of_pow_eq_one e h1)
          have hmul : α ^ e * ∑ u ∈ (Finset.univ : Finset F).erase 0, u ^ e =
              ∑ u ∈ (Finset.univ : Finset F).erase 0, u ^ e := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun u _ ↦ α * u) ?_ ?_ ?_ ?_
            · intro u hu
              exact Finset.mem_erase.mpr
                ⟨mul_ne_zero (primitiveRoot_ne_zero hα) (Finset.mem_erase.mp hu).1,
                  Finset.mem_univ _⟩
            · intro u₁ _ u₂ _ h; exact mul_left_cancel₀ (primitiveRoot_ne_zero hα) h
            · intro v hv
              refine ⟨α⁻¹ * v, Finset.mem_erase.mpr
                ⟨mul_ne_zero (inv_ne_zero (primitiveRoot_ne_zero hα)) (Finset.mem_erase.mp hv).1,
                  Finset.mem_univ _⟩, mul_inv_cancel_left₀ (primitiveRoot_ne_zero hα) v⟩
            · intro u _; rw [mul_pow]
          have hfac : (α ^ e - 1) * ∑ u ∈ (Finset.univ : Finset F).erase 0, u ^ e = 0 := by
            linear_combination hmul
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hαe)
      rw [Finset.sum_eq_single (2 * f)]
      · rw [hpow_sum (6 * f + 2 * f) (by omega) (by omega), ite_eq_left (by omega)]
        ring
      · intro r hr hne
        rw [Finset.mem_range] at hr
        rw [hpow_sum (6 * f + r) (by omega) (by omega), ite_eq_right (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hch_zero : (((4 * f).choose (2 * f) : ℕ) : F) = 0 := by
      have hcomb : -(((4 * f).choose (2 * f) : ℕ) : F) = 0 := by
        rw [← hway2, hway1, hway1_zero]
      exact neg_eq_zero.mp hcomb
    have hpdvd_ch : p ∣ (4 * f).choose (2 * f) := (CharP.cast_eq_zero_iff F p _).mp hch_zero
    have h4f : (p ^ (m : ℕ) - 1) / 2 = 4 * f := by rw [← hcard_pm]; omega
    have h2f : (p ^ (m : ℕ) - 1) / 4 = 2 * f := by rw [← hcard_pm]; omega
    rw [← h4f, ← h2f] at hpdvd_ch
    exact prime_not_dvd_choose_quarter hp hp4 hm1 hpdvd_ch
  have hcop₀ : IsCoprime x₀ (Fintype.card F : ℤ) := by
    rw [hcard_pm, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpx₀).symm.pow_right
  have hprop₀ : IsProperRep (Fintype.card F) x₀ y₀ :=
    (isProperRep_iff _ _ _).mpr ⟨hq_rep, hcop₀, hx₀_mod4⟩
  rw [hcard_pm] at hprop hprop₀
  exact isProperRep_unique_prime_pow hp hm1 hprop hprop₀

end QuarticAndLucas


end Papers.arxiv_1810_02599
