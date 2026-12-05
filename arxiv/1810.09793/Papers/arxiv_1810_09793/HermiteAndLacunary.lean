module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Behr, Giuseppe Dattoli, Gérard H.
   E. Duchamp, Silvia Licciardi, Karol A. Penson, "Operational Methods in the Study of
   Sobolev-Jacobi Polynomials", arXiv:1810.09793 (v2), https://arxiv.org/abs/1810.09793, DOI:
   https://doi.org/10.3390/math7020124. Original paper copyright (c) 2019 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09793.UmbralIntegral
public import Papers.arxiv_1810_09793.UmbralExamples
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Bivariate Hermite Polynomials and Lacunary Generating Functions

Formalization of bivariate Hermite polynomials (Sec. 5.3, Eqs. (68)–(71); Table A1),
operational lacunary generating functions (Sec. 5.4, Def. 3, Lemma 3), and Appendix C
(Theorem A1, Eqs. (A9)–(A12)) of *Operational Methods in the Study of Sobolev-Jacobi
Polynomials* (`arXiv:1810.09793v2`, `umbral-SJ-BDDLP-arXivV2.tex`), proved from scratch under
standard Lean axioms.

## Main declarations

- Bivariate Hermite: `hermiteMatchingCoeff`, `bivHermite`, `bivHermitePoly`, `bivHermitePolyZ`,
  `bivHermite_eq_field`, `bivHermitePoly_eq_exp_deriv_sq`, `derivative_bivHermitePoly`,
  `derivative_sq_bivHermitePoly`, `deriv_z_bivHermite`, `bivHermitePoly_succ`, `hermiteEGF`,
  `hermiteEGF_eq_exp`, `bivHermitePoly_neg_half_eq_hermite`, `bivHermite_table1`.
- Lacunary calculus (Section 5.4): `egfOfSeq`, `lacunaryEGF`, `lacunaryEGF_of_series`,
  `rootOfUnity`, `rootOfUnity_sum_eq_ite`, `umbralEval_lacunary_monomial`, `lacunaryDilatationTerm`,
  `lacunaryDilatationUM`, `lacunaryDilatation`, `iter_deriv_egfOfSeq`,
  `lacunaryDilatation_egfOfSeq`, `lacunaryEGF_eq_dilatation_comp_deriv`,
  `iter_deriv_comp_lacunaryDilatation`.
- Appendix C (Theorem A1): `hermiteLacunaryEGF`, `hermiteShiftLacunaryEGF`, `psSwap`,
  `hermiteShiftLacunaryEGF_eq`, `hermiteLacunaryLower`, `hermiteLacunaryEvenTerm`,
  `coeff_hermiteLacunaryEGF_even`, `hermiteLacunaryEGF_even`, `hermiteLacunaryOddTerm`,
  `coeff_hermiteLacunaryEGF_odd`, `hermiteLacunaryEGF_odd`.
-/

public section

namespace Papers.arxiv_1810_09793

open Finset
open scoped BigOperators

/-! ### Bivariate Hermite Polynomials (Section 5.3, Eqs. (68)–(71); Table A1) -/

/-- Divisibility `(n - 2k)! * k! ∣ n!` for `2k ≤ n`. -/
theorem factorial_mul_factorial_dvd_factorial_two_mul {n k : ℕ} (hk : 2 * k ≤ n) :
    (n - 2 * k).factorial * k.factorial ∣ n.factorial := by
  have h2 := Nat.factorial_mul_factorial_dvd_factorial hk; rw [mul_comm] at h2
  exact (mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))).trans h2

/-- Matching coefficients `\tilde{h}_{n,k}` (Eq. (94), Eq. (A13)). -/
def hermiteMatchingCoeff (n k : ℕ) : ℕ :=
  if 2 * k ≤ n then n.factorial / ((n - 2 * k).factorial * k.factorial) else 0

theorem hermiteMatchingCoeff_of_le {n k : ℕ} (hk : 2 * k ≤ n) :
    hermiteMatchingCoeff n k = n.factorial / ((n - 2 * k).factorial * k.factorial) := by
  rw [hermiteMatchingCoeff, ite_eq_left hk]
theorem hermiteMatchingCoeff_of_gt {n k : ℕ} (hk : n < 2 * k) : hermiteMatchingCoeff n k = 0 := by
  rw [hermiteMatchingCoeff, ite_eq_right (by omega)]
theorem hermiteMatchingCoeff_mul_denom {n k : ℕ} (hk : 2 * k ≤ n) :
    hermiteMatchingCoeff n k * ((n - 2 * k).factorial * k.factorial) = n.factorial := by
  rw [hermiteMatchingCoeff_of_le hk]
  exact Nat.div_mul_cancel (factorial_mul_factorial_dvd_factorial_two_mul hk)
theorem hermiteMatchingCoeff_cast {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : 2 * k ≤ n) :
    (hermiteMatchingCoeff n k : K) =
      (n.factorial : K) / (((n - 2 * k).factorial : K) * (k.factorial : K)) := by
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (n - 2 * k).factorial_ne_zero)
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero))]; exact_mod_cast hermiteMatchingCoeff_mul_denom hk

/-- Bivariate Hermite polynomials `H_n(x, z)` (Eq. (68)) over any commutative ring. -/
def bivHermite {R : Type*} [CommRing R] (n : ℕ) (x z : R) : R :=
  ∑ m ∈ range (n / 2 + 1),
    ((n.factorial / (m.factorial * (n - 2 * m).factorial) : ℕ) : R) * x ^ (n - 2 * m) * z ^ m
@[simp] theorem bivHermite_zero {R : Type*} [CommRing R] (x z : R) : bivHermite 0 x z = 1 := by
  simp [bivHermite]
@[simp] theorem bivHermite_one {R : Type*} [CommRing R] (x z : R) : bivHermite 1 x z = x := by
  simp [bivHermite]

/-- Expression of `H_n(x, z)` via matching coefficients `\tilde{h}_{n,m}`. -/
theorem bivHermite_eq_sum_matchingCoeff {R : Type*} [CommRing R] (n : ℕ) (x z : R) :
    bivHermite n x z = ∑ m ∈ range (n / 2 + 1),
      (hermiteMatchingCoeff n m : R) * x ^ (n - 2 * m) * z ^ m := by
  rw [bivHermite]; exact sum_congr rfl fun m hm ↦ by
    rw [mem_range] at hm; rw [hermiteMatchingCoeff_of_le (by omega), mul_comm m.factorial]

/-- Closed-form factorial expansion (Eq. (68)) over a characteristic-zero field `K`. -/
theorem bivHermite_eq_field {K : Type*} [Field K] [CharZero K] (n : ℕ) (x z : K) :
    bivHermite n x z = (n.factorial : K) * ∑ m ∈ range (n / 2 + 1),
      x ^ (n - 2 * m) * z ^ m / ((m.factorial : K) * ((n - 2 * m).factorial : K)) := by
  rw [bivHermite_eq_sum_matchingCoeff, mul_sum]; exact sum_congr rfl fun m hm ↦ by
    rw [mem_range] at hm; rw [hermiteMatchingCoeff_cast (by omega)]; ring

section HermitePoly
open Polynomial

/-- Bivariate Hermite polynomial `H_n(X, z)` as a polynomial in `x`. -/
noncomputable def bivHermitePoly {R : Type*} [CommRing R] (n : ℕ) (z : R) : Polynomial R :=
  ∑ m ∈ range (n / 2 + 1), C ((hermiteMatchingCoeff n m : R) * z ^ m) * X ^ (n - 2 * m)
@[simp] theorem bivHermitePoly_eval {R : Type*} [CommRing R] (n : ℕ) (x z : R) :
    (bivHermitePoly n z).eval x = bivHermite n x z := by
  rw [bivHermitePoly, bivHermite_eq_sum_matchingCoeff, ← coe_evalRingHom, map_sum]
  exact sum_congr rfl fun _ _ ↦ by
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]; ring

/-- Bivariate Hermite polynomial `H_n(x, Z)` as a polynomial in `z`. -/
noncomputable def bivHermitePolyZ {R : Type*} [CommRing R] (n : ℕ) (x : R) : Polynomial R :=
  ∑ m ∈ range (n / 2 + 1), C ((hermiteMatchingCoeff n m : R) * x ^ (n - 2 * m)) * X ^ m
@[simp] theorem bivHermitePolyZ_eval {R : Type*} [CommRing R] (n : ℕ) (x z : R) :
    (bivHermitePolyZ n x).eval z = bivHermite n x z := by
  rw [bivHermitePolyZ, bivHermite_eq_sum_matchingCoeff, ← coe_evalRingHom, map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]

private lemma coeff_bivHermitePoly {R : Type*} [CommRing R] (n : ℕ) (z : R) (d : ℕ) :
    (bivHermitePoly n z).coeff d = if d ≤ n ∧ 2 ∣ (n - d) then
      (hermiteMatchingCoeff n ((n - d) / 2) : R) * z ^ ((n - d) / 2) else 0 := by
  rw [bivHermitePoly, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single ((n - d) / 2)
      (fun m hm hne ↦ by rw [mem_range] at hm; exact ite_eq_right (by omega))
      (fun hn ↦ (hn (mem_range.mpr (by omega))).elim)]
    exact ite_eq_left (by omega)
  · exact sum_eq_zero fun m hm ↦ by
      rw [mem_range] at hm; exact ite_eq_right fun heq ↦ h ⟨by omega, ⟨m, by omega⟩⟩

private lemma coeff_bivHermitePolyZ {R : Type*} [CommRing R] (n : ℕ) (x : R) (m : ℕ) :
    (bivHermitePolyZ n x).coeff m =
      if m ≤ n / 2 then (hermiteMatchingCoeff n m : R) * x ^ (n - 2 * m) else 0 := by
  rw [bivHermitePolyZ, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single m (fun _ _ hj ↦ ite_eq_right hj.symm)
      (fun hn ↦ (hn (mem_range.mpr (by omega))).elim), ite_eq_left rfl]
  · exact sum_eq_zero fun j hj ↦ by rw [mem_range] at hj; exact ite_eq_right (by omega)

private lemma iterate_derivative_X_pow {R : Type*} [CommRing R] (n k : ℕ) :
    derivative^[k] (X ^ n : Polynomial R) = C (n.descFactorial k : R) * X ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul,
      Nat.sub_sub, Nat.descFactorial_succ]; congr 2; push_cast; ring

/-- Operational identity `H_n(x, z) = e^{z ∂_x^2} x^n` (L854) over a characteristic-zero field. -/
theorem bivHermitePoly_eq_exp_deriv_sq {K : Type*} [Field K] [CharZero K] (n : ℕ) (z : K) :
    bivHermitePoly n z = ∑ m ∈ range (n / 2 + 1),
      (z ^ m / (m.factorial : K)) • (derivative^[2 * m] (X ^ n)) := by
  rw [bivHermitePoly]; refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm; have hle : 2 * m ≤ n := by omega
  rw [iterate_derivative_X_pow, smul_eq_C_mul, ← mul_assoc, ← C_mul, hermiteMatchingCoeff_cast hle]
  congr 2
  have hdesc : ((n - 2 * m).factorial : K) * (n.descFactorial (2 * m) : K) = (n.factorial : K) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hle
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - 2 * m).factorial_ne_zero]; linear_combination -z ^ m * hdesc

private lemma hermiteMatchingCoeff_mul_sub {k m : ℕ} (hm : 2 * m ≤ k) :
    hermiteMatchingCoeff (k + 1) m * (k + 1 - 2 * m) = (k + 1) * hermiteMatchingCoeff k m := by
  refine Nat.cast_injective (R := ℚ) ?_; push_cast
  rw [hermiteMatchingCoeff_cast (by omega), hermiteMatchingCoeff_cast hm,
    show k + 1 - 2 * m = (k - 2 * m) + 1 by omega, Nat.factorial_succ (k - 2 * m),
    Nat.factorial_succ k]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (k - 2 * m).factorial_ne_zero,
    Nat.cast_ne_zero.mpr m.factorial_ne_zero]

private lemma hermiteMatchingCoeff_mul_succ {k m : ℕ} (hm : 2 * m ≤ k) :
    hermiteMatchingCoeff (k + 2) (m + 1) * (m + 1) =
      (k + 2) * (k + 1) * hermiteMatchingCoeff k m := by
  refine Nat.cast_injective (R := ℚ) ?_; push_cast
  rw [hermiteMatchingCoeff_cast (by omega), hermiteMatchingCoeff_cast hm,
    show k + 2 - 2 * (m + 1) = k - 2 * m by omega, Nat.factorial_succ m,
    Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (k - 2 * m).factorial_ne_zero,
    Nat.cast_ne_zero.mpr m.factorial_ne_zero]; ring

private lemma hermiteMatchingCoeff_rec {k m : ℕ} (hm : 2 * m ≤ k) :
    hermiteMatchingCoeff (k + 2) (m + 1) =
      hermiteMatchingCoeff (k + 1) (m + 1) + 2 * (k + 1) * hermiteMatchingCoeff k m := by
  refine Nat.cast_injective (R := ℚ) ?_; push_cast
  rw [hermiteMatchingCoeff_cast (by omega), hermiteMatchingCoeff_cast hm,
    show k + 2 - 2 * (m + 1) = k - 2 * m by omega, Nat.factorial_succ (k + 1), Nat.factorial_succ m]
  by_cases h1 : 2 * (m + 1) ≤ k + 1
  · rw [hermiteMatchingCoeff_cast h1, show k - 2 * m = (k + 1 - 2 * (m + 1)) + 1 by omega,
      Nat.factorial_succ (k + 1 - 2 * (m + 1)), Nat.factorial_succ k, Nat.factorial_succ m]
    push_cast; field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (k + 1 - 2 * (m + 1)).factorial_ne_zero]
    rw [show (k : ℚ) = ((k + 1 - 2 * (m + 1) : ℕ) : ℚ) + 2 * (m : ℚ) + 1 by
      exact_mod_cast (show k = k + 1 - 2 * (m + 1) + 2 * m + 1 by omega)]; ring
  · rw [hermiteMatchingCoeff_of_gt (by omega), Nat.factorial_succ k, show k = 2 * m by omega]
    push_cast; field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]; ring

/-- Lowering derivative identity `∂_x H_n(x, z) = n H_{n-1}(x, z)` over any commutative ring. -/
theorem derivative_bivHermitePoly {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    (bivHermitePoly n z).derivative = n • bivHermitePoly (n - 1) z := by
  cases n with
  | zero => simp [bivHermitePoly]
  | succ k =>
    ext d; rw [coeff_derivative, AddMonoidAlgebra.coeff_smul_apply, Nat.add_sub_cancel,
      coeff_bivHermitePoly, coeff_bivHermitePoly, nsmul_eq_mul]
    simp only [show (d + 1 ≤ k + 1 ∧ 2 ∣ k + 1 - (d + 1)) ↔ (d ≤ k ∧ 2 ∣ k - d) by
      rw [show k + 1 - (d + 1) = k - d by omega]; omega]
    split_ifs with h
    · rw [show (k + 1 - (d + 1)) / 2 = (k - d) / 2 by omega]
      have hmul := congrArg (Nat.cast (R := R)) (show hermiteMatchingCoeff (k + 1) ((k - d) / 2) *
        (d + 1) = (k + 1) * hermiteMatchingCoeff k ((k - d) / 2) by
          rw [show d + 1 = k + 1 - 2 * ((k - d) / 2) by omega]
          exact hermiteMatchingCoeff_mul_sub (by omega))
      push_cast at hmul ⊢; linear_combination hmul * z ^ ((k - d) / 2)
    · simp

/-- Second-order `x`-derivative identity `∂_x^2 H_n(x, z) = n(n - 1) H_{n-2}(x, z)` (Eq. (71)). -/
theorem derivative_sq_bivHermitePoly {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    (bivHermitePoly n z).derivative.derivative = (n * (n - 1)) • bivHermitePoly (n - 2) z := by
  rw [derivative_bivHermitePoly, derivative_smul, derivative_bivHermitePoly, smul_smul, Nat.sub_sub]

/-- Algebraic derivative in `z`: `∂_z H_n(x, z) = n(n - 1) H_{n-2}(x, z)` (Eq. (71)). -/
theorem derivative_bivHermitePolyZ {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (bivHermitePolyZ n x).derivative = (n * (n - 1)) • bivHermitePolyZ (n - 2) x := by
  match n with
  | 0 | 1 => simp [bivHermitePolyZ]
  | k + 2 =>
    ext m; rw [coeff_derivative, AddMonoidAlgebra.coeff_smul_apply, Nat.add_sub_cancel,
      coeff_bivHermitePolyZ, coeff_bivHermitePolyZ, nsmul_eq_mul, show k + 2 - 1 = k + 1 by omega]
    simp only [show (m + 1 ≤ (k + 2) / 2) ↔ (m ≤ k / 2) by omega]
    split_ifs with h
    · rw [show k + 2 - 2 * (m + 1) = k - 2 * m by omega]
      have hmul := congrArg (Nat.cast (R := R)) (hermiteMatchingCoeff_mul_succ (k := k) (m := m)
        (by omega)); push_cast at hmul ⊢; linear_combination hmul * x ^ (k - 2 * m)
    · simp

/-- Heat equation identity in `z` (Eq. (71)): `∂_z H_n(x, z) = n(n - 1) H_{n-2}(x, z)`. -/
theorem deriv_z_bivHermite {R : Type*} [CommRing R] (n : ℕ) (x z : R) :
    (bivHermitePolyZ n x).derivative.eval z = (n * (n - 1)) • bivHermite (n - 2) x z := by
  rw [derivative_bivHermitePolyZ, eval_smul, bivHermitePolyZ_eval]

/-- Three-term recurrence `H_{n+1}(X, z) = X H_n(X, z) + 2z ∂_X H_n(X, z)` over any `CommRing`. -/
theorem bivHermitePoly_succ {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    bivHermitePoly (n + 1) z =
      X * bivHermitePoly n z + C (2 * z) * (bivHermitePoly n z).derivative := by
  cases n with
  | zero => simp [bivHermitePoly, hermiteMatchingCoeff]
  | succ k =>
    ext d; rw [derivative_bivHermitePoly, Nat.add_sub_cancel, coeff_add, coeff_C_mul,
      AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul, coeff_bivHermitePoly, coeff_bivHermitePoly]
    cases d with
    | zero =>
      rw [coeff_X_mul_zero]
      simp only [zero_le, true_and, Nat.sub_zero, zero_add, show (2 ∣ k + 1 + 1) ↔ (2 ∣ k) by omega]
      split_ifs with h
      · obtain ⟨m, hm⟩ := h
        have hrec := hermiteMatchingCoeff_rec (k := k) (m := m) (by omega)
        rw [hermiteMatchingCoeff_of_gt (n := k + 1) (by omega), zero_add] at hrec
        rw [show k + 1 + 1 = k + 2 by omega, show (k + 2) / 2 = m + 1 by omega,
          show k / 2 = m by omega, hrec, pow_succ]; push_cast; ring
      · simp
    | succ d =>
      rw [coeff_X_mul, coeff_bivHermitePoly]
      simp only [show (d + 1 ≤ k + 1 + 1 ∧ 2 ∣ k + 1 + 1 - (d + 1)) ↔ (d ≤ k + 1 ∧ 2 ∣ k + 1 - d)
        by rw [show k + 1 + 1 - (d + 1) = k + 1 - d by omega]; omega]
      split_ifs with h1 h3 h3
      · set m := (k - (d + 1)) / 2
        have hrec := hermiteMatchingCoeff_rec (k := k) (m := m) (by omega)
        rw [show k + 1 + 1 = k + 2 by omega, show (k + 2 - (d + 1)) / 2 = m + 1 by omega,
          show (k + 1 - d) / 2 = m + 1 by omega, hrec, pow_succ]; push_cast; ring
      · have hd : d = k + 1 := by omega
        subst hd; simp [hermiteMatchingCoeff, Nat.div_self (Nat.factorial_pos _)]
      · exfalso; exact h1 ⟨by omega, by obtain ⟨m, hm⟩ := h3.2; exact ⟨m + 1, by omega⟩⟩
      · simp

/-- Specialization at `z = -1/2` recovers Mathlib's probabilists' Hermite polynomials. -/
theorem bivHermitePoly_neg_half_eq_hermite {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    bivHermitePoly n (-(1 / 2 : K)) = (hermite n).map (Int.castRingHom K) := by
  induction n with
  | zero => simp [bivHermitePoly, hermiteMatchingCoeff]
  | succ n ih =>
    rw [bivHermitePoly_succ, ih, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X,
      derivative_map, show 2 * (-(1 / 2 : K)) = -1 by ring, map_neg, map_one]; ring

/-- Evaluation bridge `H_n(x, -1/2) = He_n(x)` to Mathlib's `Polynomial.hermite`. -/
theorem bivHermite_neg_half_eq_aeval_hermite {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    bivHermite n x (-(1 / 2 : K)) = aeval x (hermite n) := by
  simpa [bivHermitePoly_eval, aeval_def, eval_map] using
    congrArg (eval x) (bivHermitePoly_neg_half_eq_hermite (K := K) n)

end HermitePoly

/-- Table A1: explicit formulas for `H_n(x, y)` for `n = 0, ..., 10`. -/
theorem bivHermite_table1 {R : Type*} [CommRing R] (x y : R) :
    bivHermite 0 x y = 1 ∧ bivHermite 1 x y = x ∧ bivHermite 2 x y = x ^ 2 + 2 * y ∧
    bivHermite 3 x y = x ^ 3 + 6 * x * y ∧ bivHermite 4 x y = x ^ 4 + 12 * x ^ 2 * y + 12 * y ^ 2 ∧
    bivHermite 5 x y = x ^ 5 + 20 * x ^ 3 * y + 60 * x * y ^ 2 ∧
    bivHermite 6 x y = x ^ 6 + 30 * x ^ 4 * y + 180 * x ^ 2 * y ^ 2 + 120 * y ^ 3 ∧
    bivHermite 7 x y = x ^ 7 + 42 * x ^ 5 * y + 420 * x ^ 3 * y ^ 2 + 840 * x * y ^ 3 ∧
    bivHermite 8 x y = x ^ 8 + 56 * x ^ 6 * y + 840 * x ^ 4 * y ^ 2 + 3360 * x ^ 2 * y ^ 3 +
      1680 * y ^ 4 ∧
    bivHermite 9 x y = x ^ 9 + 72 * x ^ 7 * y + 1512 * x ^ 5 * y ^ 2 + 10080 * x ^ 3 * y ^ 3 +
      15120 * x * y ^ 4 ∧
    bivHermite 10 x y = x ^ 10 + 90 * x ^ 8 * y + 2520 * x ^ 6 * y ^ 2 + 25200 * x ^ 4 * y ^ 3 +
      75600 * x ^ 2 * y ^ 4 + 30240 * y ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bivHermite, sum_range_succ, Nat.factorial]

section PowerSeriesPart
open PowerSeries

private lemma eq_of_deriv_eq_mul {K : Type*} [Field K] [CharZero K] {f g h : PowerSeries K}
    (hf : derivative f = f * h) (hg : derivative g = g * h) (h0 : f.constantCoeff = g.constantCoeff)
    : f = g := by
  ext n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    | succ m =>
      have hdm : coeff m (derivative f) = coeff m (derivative g) := by
        rw [hf, hg, coeff_mul, coeff_mul]
        exact sum_congr rfl fun p hp ↦ by rw [mem_antidiagonal] at hp; rw [ih p.1 (by omega)]
      rw [coeff_derivative, coeff_derivative] at hdm
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m) hdm

private lemma coeff_subst_C_mul_X_pow {K : Type*} [Field K] (f : PowerSeries K) (d : K)
    {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    coeff m (f.subst (C d * X ^ k)) = if k ∣ m then d ^ (m / k) * coeff (m / k) f else 0 := by
  have harg : C d * X ^ k = (d • X : PowerSeries K).subst (X ^ k) := by
    rw [subst_smul (HasSubst.X_pow hk), subst_X (HasSubst.X_pow hk), smul_eq_C_mul]
  rw [harg, ← subst_comp_subst_apply (HasSubst.smul_X' d) (HasSubst.X_pow hk), ← rescale_eq_subst,
    coeff_subst_X_pow hk]; split_ifs <;> simp [coeff_rescale]

/-- Exponential generating function `ℋ(λ; x, z) = ∑ (λ^r / r!) H_r(x, z)` (Eq. (69)). -/
noncomputable def hermiteEGF {K : Type*} [Field K] (x z : K) : PowerSeries K :=
  mk fun n ↦ bivHermite n x z / (n.factorial : K)
@[simp] theorem coeff_hermiteEGF {K : Type*} [Field K] (x z : K) (n : ℕ) :
    coeff n (hermiteEGF x z) = bivHermite n x z / (n.factorial : K) := by simp [hermiteEGF]

private lemma deriv_hermiteEGF {K : Type*} [Field K] [CharZero K] (x z : K) :
    derivative (hermiteEGF x z) = hermiteEGF x z * (C x + 2 * C z * X) := by
  ext n
  conv_rhs =>
    rw [mul_add, map_add, mul_comm (hermiteEGF x z) (C x), coeff_C_mul, coeff_hermiteEGF,
      show hermiteEGF x z * (2 * C z * X) = C (2 * z) * (X * hermiteEGF x z) by
        rw [map_mul, map_ofNat]; ring, coeff_C_mul]
  rw [coeff_derivative, coeff_hermiteEGF]
  have hrec := congrArg (Polynomial.eval x) (bivHermitePoly_succ n z)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    bivHermitePoly_eval, derivative_bivHermitePoly, Polynomial.eval_smul] at hrec
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ m =>
    rw [Nat.add_sub_cancel, nsmul_eq_mul] at hrec
    rw [coeff_succ_X_mul, coeff_hermiteEGF, hrec, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
      show ((m : K) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m,
      show ((m : K) + 1 + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (m + 1)]

/-- Exponential generating function identity (Eq. (69)): `ℋ(λ; x, z) = exp(λx + λ^2 z)`. -/
theorem hermiteEGF_eq_exp {K : Type*} [Field K] [CharZero K] (x z : K) :
    hermiteEGF x z = (exp K).subst (C x * X + C z * X ^ 2) := by
  have h0 : (C x * X + C z * X ^ 2 : PowerSeries K).constantCoeff = 0 := by simp
  refine eq_of_deriv_eq_mul (deriv_hermiteEGF x z) ?_ ?_
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' h0), derivative_exp, map_add,
      derivative.leibniz, derivative.leibniz, derivative_C, derivative_C, derivative_X,
      derivative_pow, derivative_X]; simp only [smul_eq_mul, mul_one, Nat.cast_ofNat]; ring
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_hermiteEGF, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero h0, constantCoeff_exp]; simp

/-! ### Lacunary Generating Functions and Dilatation Operator (Section 5.4, L889–967) -/

/-- Exponential generating function `∑_{n≥0} (λ^n / n!) p_n` (Eq. (74a)). -/
noncomputable def egfOfSeq {R : Type*} [CommRing R] [Algebra ℂ R] (p : ℕ → R) : PowerSeries R :=
  mk fun n ↦ ((n.factorial : ℂ)⁻¹) • p n
@[simp] theorem coeff_egfOfSeq {R : Type*} [CommRing R] [Algebra ℂ R] (p : ℕ → R) (n : ℕ) :
    coeff n (egfOfSeq p) = ((n.factorial : ℂ)⁻¹) • p n := by simp [egfOfSeq]

/-- `K`-tuple `L`-shifted lacunary generating function `G_{K,L}` (Definition 3, Eq. (75)). -/
noncomputable def lacunaryEGF {R : Type*} [CommRing R] [Algebra ℂ R]
    (K L : ℕ) (p : ℕ → R) : PowerSeries R := egfOfSeq fun n ↦ p (K * n + L)
@[simp] theorem coeff_lacunaryEGF {R : Type*} [CommRing R] [Algebra ℂ R]
    (K L : ℕ) (p : ℕ → R) (n : ℕ) :
    coeff n (lacunaryEGF K L p) = ((n.factorial : ℂ)⁻¹) • p (K * n + L) := by simp [lacunaryEGF]
/-- `G_{1,0} = G` (L907). -/
theorem lacunaryEGF_one_zero {R : Type*} [CommRing R] [Algebra ℂ R] (p : ℕ → R) :
    lacunaryEGF 1 0 p = egfOfSeq p := by ext n; simp

/-- Action of `(K, L)`-lacunary extraction directly on an EGF `G = ∑ (λ^n / n!) p_n`. -/
noncomputable def lacunaryEGF_of_series {R : Type*} [CommRing R] [Algebra ℂ R]
    (K L : ℕ) (G : PowerSeries R) : PowerSeries R :=
  mk fun n ↦ (((K * n + L).factorial : ℂ) / (n.factorial : ℂ)) • coeff (K * n + L) G
@[simp] theorem coeff_lacunaryEGF_of_series {R : Type*} [CommRing R] [Algebra ℂ R]
    (K L : ℕ) (G : PowerSeries R) (n : ℕ) : coeff n (lacunaryEGF_of_series K L G) =
      (((K * n + L).factorial : ℂ) / (n.factorial : ℂ)) • coeff (K * n + L) G := by
  simp [lacunaryEGF_of_series]
theorem lacunaryEGF_of_series_egfOfSeq {R : Type*} [CommRing R] [Algebra ℂ R]
    (K L : ℕ) (p : ℕ → R) : lacunaryEGF_of_series K L (egfOfSeq p) = lacunaryEGF K L p := by
  ext n; rw [coeff_lacunaryEGF_of_series, coeff_egfOfSeq, coeff_lacunaryEGF, smul_smul]; congr 1
  field_simp [Nat.cast_ne_zero.mpr (K * n + L).factorial_ne_zero]

/-- Primitive `K`-th root of unity `η_K = exp(2πi / K)` (L915). -/
noncomputable def rootOfUnity (K : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))

/-- Discrete Fourier orthogonality (L943–947): `(1/K) ∑_{j=0}^{K-1} (η_K^n)^j = δ_{K ∣ n}`. -/
theorem rootOfUnity_sum_eq_ite {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    (K : ℂ)⁻¹ * ∑ j ∈ range K, (rootOfUnity K ^ n) ^ j = if K ∣ n then 1 else 0 := by
  have hK0 : K ≠ 0 := by omega
  have hpow : ∀ m : ℕ, rootOfUnity K ^ m =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (K : ℂ)) := fun m ↦ by
    rw [rootOfUnity, ← Complex.exp_nat_mul]; congr 1; ring
  have hiff : rootOfUnity K ^ n = 1 ↔ K ∣ n := by
    rw [hpow]; exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hK0
  split_ifs with hd
  · rw [hiff.mpr hd]; simp [Nat.cast_ne_zero.mpr hK0]
  · rw [geom_sum_eq (fun h ↦ hd (hiff.mp h)), ← pow_mul, mul_comm n K, pow_mul, hpow,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hK0), Complex.exp_two_pi_mul_I, one_pow,
      sub_self, zero_div, mul_zero]

/-- Umbral Gamma ratio identity (L952): `Î(u^{n+1} v^{n/K + 1}) = Γ(n + 1) / Γ(n/K + 1)`. -/
theorem umbralEval_lacunary_monomial {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    umbralEval (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () ((n : ℂ) + 1) *
        vVar () ((n : ℂ) / (K : ℂ) + 1)) =
      Complex.Gamma ((n : ℂ) + 1) / Complex.Gamma ((n : ℂ) / (K : ℂ) + 1) := by
  have hdisj : Disjoint (Finsupp.single (Sum.inl () : Unit ⊕ Unit ⊕ Empty) ((n : ℂ) + 1)).support
      (Finsupp.single (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Empty)
        ((n : ℂ) / (K : ℂ) + 1)).support :=
    disjoint_left.mpr fun _ h1 h2 ↦ by
      have e1 := mem_singleton.mp (Finsupp.support_single_subset h1)
      have e2 := mem_singleton.mp (Finsupp.support_single_subset h2); rw [e1] at e2; cases e2
  have hv_re : 0 < ((n : ℂ) / (K : ℂ) + 1).re := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Complex.add_re, show ((n : ℂ) / (K : ℂ)).re = (n : ℝ) / (K : ℝ) by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re], Complex.one_re]; positivity
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, umbralEval_genMonomial,
    umbralMonomialWeight_add_of_disjoint hdisj, umbralMonomialWeight_single_u,
    umbralMonomialWeight_single_v,
    ite_eq_right (isNotNonposInt_ne_zero (isNotNonposInt_nat_add_one n)),
    ite_eq_right (isNotNonposInt_ne_zero (isNotNonposInt_of_re_pos hv_re)), ← div_eq_mul_inv]

/-- Specialization of `umbralEval_lacunary_monomial` at `n = K * r`: `Î(...) = (Kr)! / r!`. -/
theorem umbralEval_lacunary_monomial_mul {K : ℕ} (hK : 1 ≤ K) (r : ℕ) :
    umbralEval (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (((K * r : ℕ) : ℂ) + 1) *
        vVar () (((K * r : ℕ) : ℂ) / (K : ℂ) + 1)) =
      ((K * r).factorial : ℂ) / (r.factorial : ℂ) := by
  rw [umbralEval_lacunary_monomial hK, Complex.Gamma_nat_eq_factorial,
    show ((K * r : ℕ) : ℂ) / (K : ℂ) = (r : ℂ) by
      push_cast; exact mul_div_cancel_left₀ (r : ℂ) (Nat.cast_ne_zero.mpr (by omega)),
    Complex.Gamma_nat_eq_factorial]

/-- The `n`-th umbral multisection term `(a/K)(∑_{j<K} (η_K^n)^j) u^{n+1} v^{n/K+1}` (L925). -/
noncomputable def lacunaryDilatationTerm (K : ℕ) (a : ℂ) (n : ℕ) :
    AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ) :=
  (a * ((K : ℂ)⁻¹ * ∑ j ∈ range K, (rootOfUnity K ^ n) ^ j)) •
    (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () ((n : ℂ) + 1) *
      vVar () ((n : ℂ) / (K : ℂ) + 1))

theorem inUmbralDomain_lacunaryDilatationTerm (K : ℕ) (a : ℂ) (n : ℕ) :
    InUmbralDomain (lacunaryDilatationTerm K a n) := by
  rw [inUmbralDomain_iff, lacunaryDilatationTerm]; intro α hα
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hα
  have hmem : α ∈ (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () ((n : ℂ) + 1) *
      vVar () ((n : ℂ) / (K : ℂ) + 1)).coeff.support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hα)
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, genMonomial_def,
    AddMonoidAlgebra.coeff_single] at hmem
  have hαeq := mem_singleton.mp (Finsupp.support_single_subset hmem); subst hαeq
  rw [isAdmissibleExp_iff]; intro u _; cases u
  simpa [Finsupp.single_apply] using isNotNonposInt_nat_add_one n

theorem umbralEval_lacunaryDilatationTerm {K : ℕ} (hK : 1 ≤ K) (a : ℂ) (n : ℕ) :
    umbralEval (lacunaryDilatationTerm K a n) =
      if K ∣ n then a * (Complex.Gamma ((n : ℂ) + 1) / Complex.Gamma ((n : ℂ) / (K : ℂ) + 1))
      else 0 := by
  rw [lacunaryDilatationTerm, map_smul, smul_eq_mul, rootOfUnity_sum_eq_ite hK n,
    umbralEval_lacunary_monomial hK n]; split_ifs <;> ring

/-- Umbral power series for Eq. (78), grouping blocks `n = Kr + m` (`0 ≤ m < K`). -/
noncomputable def lacunaryDilatationUM (K : ℕ) (F : PowerSeries ℂ) :
    PowerSeries (AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
  mk fun r ↦ ∑ m ∈ range K, lacunaryDilatationTerm K (coeff (K * r + m) F) (K * r + m)

theorem inUmbralPSDomain_lacunaryDilatationUM (K : ℕ) (F : PowerSeries ℂ) :
    InUmbralPSDomain (lacunaryDilatationUM K F) := by
  classical
  rw [inUmbralPSDomain_iff]; intro r
  rw [lacunaryDilatationUM, coeff_mk, inUmbralDomain_iff]; intro α hα
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.mem_support_iff] at hα
  change (Finsupp.applyAddHom α) _ ≠ 0 at hα
  rw [map_sum] at hα; simp only [Finsupp.applyAddHom_apply] at hα
  rcases exists_ne_zero_of_sum_ne_zero hα with ⟨m, _, hne⟩
  exact (inUmbralDomain_iff _).mp (inUmbralDomain_lacunaryDilatationTerm K _ _) α
    (Finsupp.mem_support_iff.mpr hne)

/-- The lacunary dilatation operator `𝕃_K` (Eq. (78)) via `umbralEvalPS`. -/
noncomputable def lacunaryDilatation (K : ℕ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  umbralEvalPS (lacunaryDilatationUM K F)

/-- Coefficient formula for `𝕃_K F` (L961–962). -/
theorem coeff_lacunaryDilatation {K : ℕ} (hK : 1 ≤ K) (F : PowerSeries ℂ) (r : ℕ) :
    coeff r (lacunaryDilatation K F) =
      ((K * r).factorial : ℂ) / (r.factorial : ℂ) * coeff (K * r) F := by
  rw [lacunaryDilatation, coeff_umbralEvalPS, lacunaryDilatationUM, coeff_mk, map_sum,
    sum_eq_single 0]
  · rw [add_zero, umbralEval_lacunaryDilatationTerm hK, ite_eq_left (dvd_mul_right K r),
      Complex.Gamma_nat_eq_factorial, show ((K * r : ℕ) : ℂ) / (K : ℂ) = (r : ℂ) by
        push_cast; exact mul_div_cancel_left₀ (r : ℂ) (Nat.cast_ne_zero.mpr (by omega)),
      Complex.Gamma_nat_eq_factorial]; ring
  · intro m hm hm0; rw [mem_range] at hm
    rw [umbralEval_lacunaryDilatationTerm hK, ite_eq_right fun hd ↦
      hm0 (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_mul_right K r)).mp hd) hm)]
  · intro h0; exact (h0 (mem_range.mpr (by omega))).elim

/-- Iterated differentiation shifts an EGF (L936): `(∂/∂λ)^L G = G_{1,L}`. -/
theorem iter_deriv_egfOfSeq {R : Type*} [CommRing R] [Algebra ℂ R] (L : ℕ) (p : ℕ → R) :
    derivative^[L] (egfOfSeq p) = lacunaryEGF 1 L p := by
  ext n; rw [coeff_iterate_derivative, coeff_egfOfSeq, coeff_lacunaryEGF, one_mul, Algebra.smul_def,
    Algebra.smul_def, ← map_natCast (algebraMap ℂ R), ← mul_assoc, ← map_mul]; congr 2
  have hfac : (n.factorial : ℂ) * ((n + 1).ascFactorial L : ℂ) = ((n + L).factorial : ℂ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial n L
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n + L).factorial_ne_zero]; linear_combination hfac

/-- Action of `𝕃_K` on an EGF (L958–963): `𝕃_K G = G_{K,0}`. -/
theorem lacunaryDilatation_egfOfSeq {K : ℕ} (hK : 1 ≤ K) (p : ℕ → ℂ) :
    lacunaryDilatation K (egfOfSeq p) = lacunaryEGF K 0 p := by
  ext r; rw [coeff_lacunaryDilatation hK, coeff_egfOfSeq, coeff_lacunaryEGF, add_zero, smul_eq_mul,
    smul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr (K * r).factorial_ne_zero]

/-- Operational factorization (Lemma 3, Eq. (77)): `G_{K,L} = 𝕃_K ∘ (∂/∂λ)^L G`. -/
theorem lacunaryEGF_eq_dilatation_comp_deriv {K : ℕ} (hK : 1 ≤ K) (L : ℕ) (p : ℕ → ℂ) :
    lacunaryEGF K L p = lacunaryDilatation K (derivative^[L] (egfOfSeq p)) := by
  rw [iter_deriv_egfOfSeq]; unfold lacunaryEGF; rw [lacunaryDilatation_egfOfSeq hK]; ext n; simp

/-- Commutation relation (Lemma 3, Eq. (79)): `(∂/∂λ)^L ∘ 𝕃_K = 𝕃_K ∘ (∂/∂λ)^{KL}`. -/
theorem iter_deriv_comp_lacunaryDilatation {K : ℕ} (hK : 1 ≤ K) (L : ℕ) (F : PowerSeries ℂ) :
    derivative^[L] (lacunaryDilatation K F) = lacunaryDilatation K (derivative^[K * L] F) := by
  ext r; rw [coeff_iterate_derivative, coeff_lacunaryDilatation hK, coeff_lacunaryDilatation hK,
    coeff_iterate_derivative, mul_add]
  have h1 : (r.factorial : ℂ) * ((r + 1).ascFactorial L : ℂ) = ((r + L).factorial : ℂ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial r L
  have h2 : ((K * r).factorial : ℂ) * ((K * r + 1).ascFactorial (K * L) : ℂ) =
      ((K * r + K * L).factorial : ℂ) := by exact_mod_cast Nat.factorial_mul_ascFactorial (K * r) _
  have hmul : ((r + 1).ascFactorial L : ℂ) * (((K * r + K * L).factorial : ℂ) / ((r + L).factorial :
      ℂ)) = (((K * r).factorial : ℂ) / (r.factorial : ℂ)) * ((K * r + 1).ascFactorial (K * L) : ℂ)
      := by
    field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (r + L).factorial_ne_zero]
    linear_combination ((K * r + K * L).factorial : ℂ) * h1 - ((r + L).factorial : ℂ) * h2
  linear_combination coeff (K * r + K * L) F * hmul

/-! ### Lacunary Generating Functions of Bivariate Hermite Polynomials (Appendix C, L1568–1605) -/

/-- The `(K, L)`-lacunary EGF `ℋ_{K,L}(λ; x, z)` of `H_n(x, z)` (L1572). -/
noncomputable def hermiteLacunaryEGF (K L : ℕ) (x z : ℂ) : PowerSeries ℂ :=
  lacunaryEGF K L fun n ↦ bivHermite n x z
@[simp] theorem coeff_hermiteLacunaryEGF (K L : ℕ) (x z : ℂ) (n : ℕ) :
    coeff n (hermiteLacunaryEGF K L x z) = bivHermite (K * n + L) x z / (n.factorial : ℂ) := by
  simp [hermiteLacunaryEGF, div_eq_inv_mul]

/-- Shift EGF `ℋ_K(μ; λ; x, z) = ∑_{L≥0} (μ^L / L!) ℋ_{K,L}(λ; x, z)` (`μ` outer, `λ` inner). -/
noncomputable def hermiteShiftLacunaryEGF (K : ℕ) (x z : ℂ) : PowerSeries (PowerSeries ℂ) :=
  egfOfSeq fun L ↦ hermiteLacunaryEGF K L x z
theorem coeff_coeff_hermiteShiftLacunaryEGF (K : ℕ) (x z : ℂ) (L n : ℕ) :
    coeff n (coeff L (hermiteShiftLacunaryEGF K x z)) =
      bivHermite (K * n + L) x z / ((L.factorial : ℂ) * (n.factorial : ℂ)) := by
  rw [hermiteShiftLacunaryEGF, coeff_egfOfSeq, map_smul, coeff_hermiteLacunaryEGF, smul_eq_mul]
  ring

/-- Variable-swap map on iterated formal power series `(R⟦λ⟧)⟦μ⟧ → (R⟦μ⟧)⟦λ⟧`. -/
noncomputable def psSwap {R : Type*} [CommRing R] (f : PowerSeries (PowerSeries R)) :
    PowerSeries (PowerSeries R) := mk fun L ↦ mk fun n ↦ coeff L (coeff n f)
@[simp] theorem coeff_coeff_psSwap {R : Type*} [CommRing R]
    (f : PowerSeries (PowerSeries R)) (L n : ℕ) :
    coeff n (coeff L (psSwap f)) = coeff L (coeff n f) := by simp [psSwap]

private lemma deriv_aeval_powerSeries (g : PowerSeries ℂ) (p : Polynomial ℂ) :
    derivative (Polynomial.aeval g p) = Polynomial.aeval g p.derivative * derivative g := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, add_mul, ihp, ihq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      algebraMap_eq, derivative.leibniz, derivative_C, derivative_pow]
    simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]; ring

private lemma iter_deriv_hermiteEGF (m : ℕ) (x z : ℂ) :
    derivative^[m] (hermiteEGF x z) =
      hermiteEGF x z * bivHermite m (C x + 2 * C z * X) (C z) := by
  set g : PowerSeries ℂ := C x + 2 * C z * X
  have hg' : derivative g = C (2 * z) := by
    rw [show g = C x + C (2 * z) * X by simp [g, map_mul, map_ofNat], map_add, derivative_C,
      zero_add, derivative.leibniz, derivative_C, derivative_X]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
  have haeval : ∀ r, Polynomial.aeval g (bivHermitePoly r z) = bivHermite r g (C z) := fun r ↦ by
    rw [bivHermitePoly, bivHermite_eq_sum_matchingCoeff, map_sum]; exact sum_congr rfl fun _ _ ↦ by
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
        map_natCast]; ring
  induction m with
  | zero => simp
  | succ m ih =>
    have hsucc := congrArg (Polynomial.aeval g) (bivHermitePoly_succ m z)
    rw [map_add, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
      haeval (m + 1), haeval m] at hsucc
    rw [Function.iterate_succ_apply', ih, derivative.leibniz, deriv_hermiteEGF, ← haeval m,
      deriv_aeval_powerSeries, haeval m, hg', hsucc]; simp only [g, smul_eq_mul]; ring

/-- Shift-EGF factorization (Theorem A1, Eq. (A10)):
`∑_{L≥0} (μ^L / L!) ℋ_{K,L}(λ; x, z) = e^{μx + μ^2 z} ℋ_{K,0}(λ; x + 2μz, z)`. -/
theorem hermiteShiftLacunaryEGF_eq (K : ℕ) (x z : ℂ) :
    hermiteShiftLacunaryEGF K x z = PowerSeries.map C (hermiteEGF x z) *
      psSwap (lacunaryEGF K 0 fun n ↦ bivHermite n (C x + 2 * C z * X) (C z)) := by
  ext L n; rw [coeff_coeff_hermiteShiftLacunaryEGF, coeff_mul, map_sum]
  have hid := congrArg (coeff L) (iter_deriv_hermiteEGF (K * n) x z)
  have hegf : hermiteEGF x z = egfOfSeq fun r ↦ bivHermite r x z := by ext r; simp [div_eq_inv_mul]
  rw [hegf, iter_deriv_egfOfSeq, coeff_lacunaryEGF, one_mul, add_comm L (K * n), smul_eq_mul,
    ← hegf, coeff_mul] at hid
  rw [show bivHermite (K * n + L) x z / ((L.factorial : ℂ) * (n.factorial : ℂ)) =
      ((L.factorial : ℂ)⁻¹ * bivHermite (K * n + L) x z) / (n.factorial : ℂ) by ring, hid, sum_div]
  exact sum_congr rfl fun _ _ ↦ by
    rw [coeff_map, coeff_C_mul, coeff_coeff_psSwap, coeff_lacunaryEGF, add_zero, map_smul,
      smul_eq_mul]; ring

/-! #### Closed Forms for Even and Odd `K` (Theorem A1, Eqs. (A11)–(A12)) -/

/-- Shared lower hypergeometric parameters `((β + ℓ + 1) / m)_{0 ≤ ℓ < m, ℓ ≠ m - 1 - β}`. -/
noncomputable def hermiteLacunaryLower (m β : ℕ) : List ℂ :=
  ((List.range m).filter (· ≠ m - 1 - β)).map fun (ℓ : ℕ) ↦ ((β : ℂ) + (ℓ : ℂ) + 1) / (m : ℂ)

theorem hermiteLacunaryLower_def (m β : ℕ) :
    hermiteLacunaryLower m β =
      ((List.range m).filter (· ≠ m - 1 - β)).map
        fun (ℓ : ℕ) ↦ ((β : ℂ) + (ℓ : ℂ) + 1) / (m : ℂ) := by rfl

private lemma coeff_C_mul_X_pow_mul_subst (a d : ℂ) (s : ℕ) {p : ℕ} (hp : p ≠ 0)
    (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (C a * X ^ s * f.subst (C d * X ^ p)) =
      if s ≤ n ∧ p ∣ (n - s) then a * d ^ ((n - s) / p) * coeff ((n - s) / p) f else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hs : s ≤ n
  · rw [ite_eq_left hs, coeff_subst_C_mul_X_pow f d hp]
    by_cases hd : p ∣ (n - s)
    · rw [ite_eq_left hd, ite_eq_left ⟨hs, hd⟩]; ring
    · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd h.2), mul_zero]
  · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs h.1), mul_zero]

private lemma ascPochhammer_eval_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (r : ℕ) :
    (ascPochhammer ℂ r).eval z ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_succ_eval]; refine mul_ne_zero ih fun h ↦ ?_
    have hre : (z + (r : ℂ)).re = 0 := by rw [h, Complex.zero_re]
    rw [Complex.add_re, Complex.natCast_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma prod_map_filter_ne_range {m a : ℕ} (ha : a < m) (f : ℕ → ℂ) :
    (((List.range m).filter (· ≠ a)).map f).prod * f a = ∏ j ∈ range m, f j := by
  rw [← List.prod_toFinset _ (List.nodup_range.filter _),
    show ((List.range m).filter (· ≠ a)).toFinset = (range m).erase a by ext j; simp [and_comm],
    mul_comm, mul_prod_erase _ _ (mem_range.mpr ha)]

private lemma prod_range_pochhammer_shift {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (a : ℂ) :
    ∏ j ∈ range m, (ascPochhammer ℂ r).eval ((a + (j : ℂ) + 1) / (m : ℂ)) =
      (ascPochhammer ℂ (m * r)).eval (a + 1) / (m : ℂ) ^ (m * r) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := ascPochhammer_mul_eq_prod hm r ((a + 1) / (m : ℂ))
  rw [show (m : ℂ) * ((a + 1) / (m : ℂ)) = a + 1 by field_simp [hmc],
    show ∏ j ∈ range m, (ascPochhammer ℂ r).eval ((a + 1) / (m : ℂ) + (j : ℂ) / (m : ℂ)) =
      ∏ j ∈ range m, (ascPochhammer ℂ r).eval ((a + (j : ℂ) + 1) / (m : ℂ)) from
        prod_congr rfl fun _ _ ↦ by congr 1; ring] at hmul
  rw [eq_div_iff (pow_ne_zero _ hmc), mul_comm, ← hmul]

private lemma prod_lower_filter_pochhammer {m β r : ℕ} (hβ : β < m) :
    ((hermiteLacunaryLower m β).map fun α ↦ (ascPochhammer ℂ r).eval α).prod * (r.factorial : ℂ) =
      ((m * r + β).factorial : ℂ) / ((β.factorial : ℂ) * (m : ℂ) ^ (m * r)) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : (ascPochhammer ℂ r).eval (((β : ℂ) + ((m - 1 - β : ℕ) : ℂ) + 1) / (m : ℂ)) =
      (r.factorial : ℂ) := by
    rw [show (β : ℂ) + ((m - 1 - β : ℕ) : ℂ) + 1 = (m : ℂ) by
      exact_mod_cast (show β + (m - 1 - β) + 1 = m by omega), div_self hmc, ascPochhammer_eval_one]
  rw [hermiteLacunaryLower, List.map_map, ← hval]
  change (((List.range m).filter (· ≠ m - 1 - β)).map fun (ℓ : ℕ) ↦
    (ascPochhammer ℂ r).eval (((β : ℂ) + (ℓ : ℂ) + 1) / (m : ℂ))).prod * _ = _
  rw [prod_map_filter_ne_range (a := m - 1 - β) (by omega),
    prod_range_pochhammer_shift (by omega) r (β : ℂ)]
  have hpoch : (β.factorial : ℂ) * (ascPochhammer ℂ (m * r)).eval ((β : ℂ) + 1) =
      ((m * r + β).factorial : ℂ) := by
    rw [add_comm (m * r) β]; exact_mod_cast factorial_mul_ascPochhammer ℂ β (m * r)
  field_simp [Nat.cast_ne_zero.mpr β.factorial_ne_zero, pow_ne_zero (m * r) hmc]
  linear_combination hpoch

private lemma hypergeomCoeff_lacunary_eval {K p m β s r : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hKm : 2 * m = K * p) (hβ : β < m) (U : List ℂ)
    (hU : (U.map fun α ↦ (ascPochhammer ℂ r).eval α).prod *
        ((ascPochhammer ℂ (p * r)).eval ((s : ℂ) + 1) / (p : ℂ) ^ (p * r)) =
      (ascPochhammer ℂ (K * p * r)).eval (((K * s : ℕ) : ℂ) + 1) /
        ((K * p : ℕ) : ℂ) ^ (K * p * r)) :
    (((2 * (p : ℂ) * (K : ℂ)) ^ m / (p : ℂ) ^ p) ^ r) *
      hypergeomCoeff U (hermiteLacunaryLower m β) r =
      ((K * (s + p * r)).factorial : ℂ) * (s.factorial : ℂ) * (β.factorial : ℂ) /
        (((K * s).factorial : ℂ) * ((s + p * r).factorial : ℂ) * ((m * r + β).factorial : ℂ)) := by
  have hK0 : K ≠ 0 := fun h ↦ by rw [h, zero_mul] at hKm; omega
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKpc : ((K * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hK0 (by omega))
  have hpr_ne : (ascPochhammer ℂ (p * r)).eval ((s : ℂ) + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_re_pos
      (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity) _
  have hup' : (U.map fun α ↦ (ascPochhammer ℂ r).eval α).prod =
      (p : ℂ) ^ (p * r) * (ascPochhammer ℂ (K * p * r)).eval (((K * s : ℕ) : ℂ) + 1) /
        (((K * p : ℕ) : ℂ) ^ (K * p * r) * (ascPochhammer ℂ (p * r)).eval ((s : ℂ) + 1)) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hKpc) hpr_ne)]
    have h := congrArg (· * ((p : ℂ) ^ (p * r) * ((K * p : ℕ) : ℂ) ^ (K * p * r))) hU
    field_simp [pow_ne_zero _ hpc, pow_ne_zero _ hKpc] at h; linear_combination h
  have hpoch1 : ((K * s).factorial : ℂ) * (ascPochhammer ℂ (K * p * r)).eval
      (((K * s : ℕ) : ℂ) + 1) = ((K * (s + p * r)).factorial : ℂ) := by
    rw [show K * (s + p * r) = K * s + K * p * r by ring]
    exact_mod_cast factorial_mul_ascPochhammer ℂ (K * s) (K * p * r)
  have hpoch2 : (s.factorial : ℂ) * (ascPochhammer ℂ (p * r)).eval ((s : ℂ) + 1) =
      ((s + p * r).factorial : ℂ) := by exact_mod_cast factorial_mul_ascPochhammer ℂ s (p * r)
  have hpow : (2 * (p : ℂ) * (K : ℂ)) ^ (m * r) * (m : ℂ) ^ (m * r) =
      ((K * p : ℕ) : ℂ) ^ (K * p * r) := by
    have h2m : 2 * (m : ℂ) = ((K * p : ℕ) : ℂ) := by exact_mod_cast hKm
    rw [← mul_pow, show 2 * (p : ℂ) * (K : ℂ) * (m : ℂ) = ((K * p : ℕ) : ℂ) ^ 2 by
      rw [show 2 * (p : ℂ) * (K : ℂ) * (m : ℂ) = (2 * (m : ℂ)) * ((K * p : ℕ) : ℂ) by
        push_cast; ring, h2m, sq], ← pow_mul, show 2 * (m * r) = K * p * r by rw [← mul_assoc, hKm]]
  rw [hypergeomCoeff_def, prod_lower_filter_pochhammer hβ, hup', div_pow, ← pow_mul, ← pow_mul]
  field_simp [pow_ne_zero _ hpc, pow_ne_zero _ hKpc, pow_ne_zero _ hmc, hpr_ne,
    Nat.cast_ne_zero.mpr (K * s).factorial_ne_zero, Nat.cast_ne_zero.mpr β.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (s + p * r).factorial_ne_zero,
    Nat.cast_ne_zero.mpr (m * r + β).factorial_ne_zero]
  have heq : ((2 * (p : ℂ) * (K : ℂ)) ^ (m * r) * (m : ℂ) ^ (m * r)) *
      (((K * s).factorial : ℂ) * (ascPochhammer ℂ (K * p * r)).eval (((K * s : ℕ) : ℂ) + 1)) *
      ((s + p * r).factorial : ℂ) = ((K * p : ℕ) : ℂ) ^ (K * p * r) *
      ((K * (s + p * r)).factorial : ℂ) * ((s.factorial : ℂ) *
      (ascPochhammer ℂ (p * r)).eval ((s : ℂ) + 1)) := by rw [hpow, hpoch1, ← hpoch2]
  push_cast at heq ⊢
  linear_combination heq

private lemma coeff_hermiteLacunaryEGF_unified {K p m : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hKm : 2 * m = K * p) (U : ℕ → List ℂ)
    (hU : ∀ s r, ((U s).map fun α ↦ (ascPochhammer ℂ r).eval α).prod *
        ((ascPochhammer ℂ (p * r)).eval ((s : ℂ) + 1) / (p : ℂ) ^ (p * r)) =
      (ascPochhammer ℂ (K * p * r)).eval (((K * s : ℕ) : ℂ) + 1) /
        ((K * p : ℕ) : ℂ) ^ (K * p * r))
    (x z : ℂ) (n : ℕ) (term : ℕ → ℕ → PowerSeries ℂ)
    (hterm : ∀ β s, coeff n (term β s) = if s ≤ n ∧ p ∣ (n - s) then
        (s.factorial : ℂ)⁻¹ * x ^ (K * s - 2 * β) * z ^ β * (hermiteMatchingCoeff (K * s) β : ℂ) *
          (((2 * (p : ℂ) * z * (K : ℂ)) ^ m / (p : ℂ) ^ p) ^ ((n - s) / p)) *
          hypergeomCoeff (U s) (hermiteLacunaryLower m β) ((n - s) / p) else 0) :
    coeff n (hermiteLacunaryEGF K 0 x z) =
      ∑ β ∈ range m, ∑ s ∈ range (n + 1), coeff n (term β s) := by
  have hpr : ∀ k, 2 * k ≤ K * n → p * (k / m) ≤ n := fun k hk ↦
    Nat.le_of_mul_le_mul_left (by nlinarith [Nat.mul_div_le k m]) (by omega : 0 < 2 * m)
  have hKn : ∀ k, 2 * k ≤ K * n → K * (n - p * (k / m)) + 2 * (m * (k / m)) = K * n := fun k hk ↦ by
    calc K * (n - p * (k / m)) + 2 * (m * (k / m))
        = K * (n - p * (k / m)) + K * (p * (k / m)) := by rw [← mul_assoc, hKm]; ring
      _ = K * n := by rw [← mul_add, Nat.sub_add_cancel (hpr k hk)]
  rw [coeff_hermiteLacunaryEGF, add_zero, bivHermite_eq_sum_matchingCoeff, sum_div, ← sum_product',
    ← sum_subset (filter_subset (fun q : ℕ × ℕ ↦ p ∣ (n - q.2) ∧ 2 * q.1 ≤ K * q.2)
      ((range m) ×ˢ (range (n + 1)))) (fun q hq hnot ↦ by
        simp only [mem_filter, hq, true_and] at hnot; rw [hterm]
        by_cases hd : p ∣ (n - q.2)
        · split_ifs <;> simp [hermiteMatchingCoeff_of_gt (by omega : K * q.2 < 2 * q.1)]
        · simp [hd])]
  refine sum_nbij' (fun k ↦ (k % m, n - p * (k / m))) (fun q ↦ m * ((n - q.2) / p) + q.1)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk; have h2k : 2 * k ≤ K * n := by omega
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨Nat.mod_lt k (by omega), Nat.lt_succ_of_le (Nat.sub_le n _)⟩,
      ⟨k / m, Nat.sub_sub_self (hpr k h2k)⟩, by linarith [hKn k h2k, Nat.div_add_mod k m]⟩
  · intro q hq; simp only [mem_filter, mem_product, mem_range] at hq
    rw [mem_range]; obtain ⟨r, hr⟩ := hq.2.1; rw [hr, Nat.mul_div_right r (by omega)]
    have h2 : 2 * (m * r + q.1) ≤ K * n := by nlinarith [hq.2.2, show q.2 + p * r = n by omega]
    omega
  · intro k hk; rw [mem_range] at hk
    rw [Nat.sub_sub_self (hpr k (by omega)), Nat.mul_div_right _ (by omega), Nat.div_add_mod]
  · intro q hq; simp only [mem_filter, mem_product, mem_range] at hq
    obtain ⟨r, hr⟩ := hq.2.1; rw [hr, Nat.mul_div_right r (by omega)]; ext
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq.1.1]
    · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq.1.1, add_zero]; omega
  · intro k hk; rw [mem_range] at hk; have h2k : 2 * k ≤ K * n := by omega
    have hdiv := hpr k h2k; set β := k % m; set r := k / m; set s := n - p * r
    have hk_eq : m * r + β = k := Nat.div_add_mod k m
    have hsr : s + p * r = n := Nat.sub_add_cancel hdiv
    have hKn' : K * s + 2 * (m * r) = K * n := hKn k h2k
    have h2 : 2 * β ≤ K * s := by linarith
    have hsub : K * n - 2 * k = K * s - 2 * β := by omega
    rw [hterm, ite_eq_left ⟨Nat.sub_le n _, ⟨r, Nat.sub_sub_self hdiv⟩⟩,
      Nat.sub_sub_self hdiv, Nat.mul_div_right r (by omega)]
    have hev := hypergeomCoeff_lacunary_eval hm hp hKm (Nat.mod_lt k (by omega)) (U s) (hU s r)
    rw [hsr, hk_eq] at hev
    have hzpow : z ^ β * ((2 * (p : ℂ) * z * (K : ℂ)) ^ m / (p : ℂ) ^ p) ^ r =
        z ^ k * ((2 * (p : ℂ) * (K : ℂ)) ^ m / (p : ℂ) ^ p) ^ r := by
      rw [show (2 * (p : ℂ) * z * (K : ℂ)) ^ m / (p : ℂ) ^ p = z ^ m * ((2 * (p : ℂ) * (K : ℂ)) ^ m
        / (p : ℂ) ^ p) by rw [show 2 * (p : ℂ) * z * (K : ℂ) = z * (2 * (p : ℂ) * (K : ℂ)) by ring,
          mul_pow, mul_div_assoc], mul_pow, ← pow_mul, ← hk_eq, pow_add]; ring
    have hcancel : (s.factorial : ℂ)⁻¹ * x ^ (K * s - 2 * β) * (hermiteMatchingCoeff (K * s) β : ℂ)
        * z ^ k * (((2 * (p : ℂ) * (K : ℂ)) ^ m / (p : ℂ) ^ p) ^ r *
          hypergeomCoeff (U s) (hermiteLacunaryLower m β) r) =
        (hermiteMatchingCoeff (K * n) k : ℂ) * x ^ (K * n - 2 * k) * z ^ k / (n.factorial : ℂ) := by
      rw [hermiteMatchingCoeff_cast h2, hermiteMatchingCoeff_cast h2k, hsub, hev]
      field_simp [Nat.cast_ne_zero.mpr (K * s).factorial_ne_zero,
        Nat.cast_ne_zero.mpr s.factorial_ne_zero, Nat.cast_ne_zero.mpr β.factorial_ne_zero,
        Nat.cast_ne_zero.mpr n.factorial_ne_zero, Nat.cast_ne_zero.mpr k.factorial_ne_zero,
        Nat.cast_ne_zero.mpr (K * s - 2 * β).factorial_ne_zero]; dsimp only [β]; ring
    rw [← hcancel]; linear_combination -((s.factorial : ℂ)⁻¹ * x ^ (K * s - 2 * β) *
      (hermiteMatchingCoeff (K * s) β : ℂ) * hypergeomCoeff (U s) (hermiteLacunaryLower m β) r) *
      hzpow

/-- Upper parameters `(s + (j + 1) / K)_{0 ≤ j ≤ K - 2}` in Eq. (A11). -/
noncomputable def hermiteLacunaryEvenUpper (K s : ℕ) : List ℂ :=
  (List.range (K - 1)).map fun (j : ℕ) ↦ (s : ℂ) + ((j : ℂ) + 1) / (K : ℂ)

theorem hermiteLacunaryEvenUpper_def (K s : ℕ) :
    hermiteLacunaryEvenUpper K s =
      (List.range (K - 1)).map fun (j : ℕ) ↦ (s : ℂ) + ((j : ℂ) + 1) / (K : ℂ) := by rfl

/-- The `(β, s)` summand power series of `ℋ_{2T,0}(λ; x, z)` (Eq. (A11)). -/
noncomputable def hermiteLacunaryEvenTerm (T : ℕ) (x z : ℂ) (β s : ℕ) : PowerSeries ℂ :=
  C ((s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) * z ^ β *
      (hermiteMatchingCoeff (2 * T * s) β : ℂ)) * X ^ s *
    (hypergeomSeries (hermiteLacunaryEvenUpper (2 * T) s) (hermiteLacunaryLower T β)).subst
      (C ((2 * z * ((2 * T : ℕ) : ℂ)) ^ T) * X)

theorem coeff_hermiteLacunaryEvenTerm (T : ℕ) (x z : ℂ) (β s n : ℕ) :
    coeff n (hermiteLacunaryEvenTerm T x z β s) = if s ≤ n then
        (s.factorial : ℂ)⁻¹ * x ^ (2 * T * s - 2 * β) * z ^ β *
          (hermiteMatchingCoeff (2 * T * s) β : ℂ) * ((2 * z * ((2 * T : ℕ) : ℂ)) ^ T) ^ (n - s) *
          hypergeomCoeff (hermiteLacunaryEvenUpper (2 * T) s) (hermiteLacunaryLower T β) (n - s)
      else 0 := by
  rw [hermiteLacunaryEvenTerm, show C ((2 * z * ((2 * T : ℕ) : ℂ)) ^ T) * X =
    C ((2 * z * ((2 * T : ℕ) : ℂ)) ^ T) * X ^ 1 by rw [pow_one],
    coeff_C_mul_X_pow_mul_subst _ _ _ one_ne_zero]
  simp only [one_dvd, and_true, Nat.div_one, coeff_hypergeomSeries]

/-- Coefficient-level form of Theorem A1 for even `K = 2T` (Eq. (A11)). -/
theorem coeff_hermiteLacunaryEGF_even {T : ℕ} (hT : 1 ≤ T) (x z : ℂ) (n : ℕ) :
    coeff n (hermiteLacunaryEGF (2 * T) 0 x z) =
      ∑ β ∈ range T, ∑ s ∈ range (n + 1), coeff n (hermiteLacunaryEvenTerm T x z β s) := by
  refine coeff_hermiteLacunaryEGF_unified hT le_rfl (mul_one _).symm
    (hermiteLacunaryEvenUpper (2 * T)) (fun s r ↦ ?_) x z n (hermiteLacunaryEvenTerm T x z)
    (fun β s ↦ by rw [coeff_hermiteLacunaryEvenTerm]; simp)
  have hKc : ((2 * T : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTc : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [one_mul, mul_one, Nat.cast_one, one_pow, div_one]
  rw [← prod_range_pochhammer_shift (m := 2 * T) (by omega) r ((2 * T * s : ℕ) : ℂ),
    hermiteLacunaryEvenUpper, List.map_map, ← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range]
  have hKeq : 2 * T = (2 * T - 1) + 1 := by omega
  have h1 : (((2 * T - 1 : ℕ) : ℂ) + 1) / ((2 * T : ℕ) : ℂ) = 1 := by
    rw [show (((2 * T - 1 : ℕ) : ℂ) + 1) = ((2 * T : ℕ) : ℂ) by exact_mod_cast hKeq.symm,
      div_self hKc]
  change (∏ j ∈ range (2 * T - 1),
    (ascPochhammer ℂ r).eval ((s : ℂ) + ((j : ℂ) + 1) / ((2 * T : ℕ) : ℂ))) * _ = _
  rw [show (s : ℂ) + 1 = (s : ℂ) + (((2 * T - 1 : ℕ) : ℂ) + 1) / ((2 * T : ℕ) : ℂ) by rw [h1],
    ← prod_range_succ, ← hKeq]
  exact prod_congr rfl fun _ _ ↦ by congr 1; push_cast; field_simp [hTc]; ring

/-- Upper parameters `(s/2 + (j + 1) / (2K))_{0 ≤ j ≤ 2K - 2, j ≠ K - 1}` in Eq. (A12). -/
noncomputable def hermiteLacunaryOddUpper (K s : ℕ) : List ℂ :=
  ((List.range (2 * K - 1)).filter (· ≠ K - 1)).map fun (j : ℕ) ↦
    (s : ℂ) / 2 + ((j : ℂ) + 1) / (2 * (K : ℂ))

theorem hermiteLacunaryOddUpper_def (K s : ℕ) :
    hermiteLacunaryOddUpper K s =
      ((List.range (2 * K - 1)).filter (· ≠ K - 1)).map fun (j : ℕ) ↦
        (s : ℂ) / 2 + ((j : ℂ) + 1) / (2 * (K : ℂ)) := by rfl

/-- The `(β, s)` summand power series of `ℋ_{2T+1,0}(λ; x, z)` (Eq. (A12)). -/
noncomputable def hermiteLacunaryOddTerm (T : ℕ) (x z : ℂ) (β s : ℕ) : PowerSeries ℂ :=
  C ((s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s - 2 * β) * z ^ β *
      (hermiteMatchingCoeff ((2 * T + 1) * s) β : ℂ)) * X ^ s *
    (hypergeomSeries (hermiteLacunaryOddUpper (2 * T + 1) s)
      (hermiteLacunaryLower (2 * T + 1) β)).subst
      (C ((4 * z * ((2 * T + 1 : ℕ) : ℂ)) ^ (2 * T + 1) / 4) * X ^ 2)

theorem coeff_hermiteLacunaryOddTerm (T : ℕ) (x z : ℂ) (β s n : ℕ) :
    coeff n (hermiteLacunaryOddTerm T x z β s) = if s ≤ n ∧ 2 ∣ (n - s) then
        (s.factorial : ℂ)⁻¹ * x ^ ((2 * T + 1) * s - 2 * β) * z ^ β *
          (hermiteMatchingCoeff ((2 * T + 1) * s) β : ℂ) *
          (((4 * z * ((2 * T + 1 : ℕ) : ℂ)) ^ (2 * T + 1) / 4) ^ ((n - s) / 2)) *
          hypergeomCoeff (hermiteLacunaryOddUpper (2 * T + 1) s)
            (hermiteLacunaryLower (2 * T + 1) β) ((n - s) / 2) else 0 := by
  rw [hermiteLacunaryOddTerm, coeff_C_mul_X_pow_mul_subst _ _ _ two_ne_zero]
  simp only [coeff_hypergeomSeries]

/-- Coefficient-level form of Theorem A1 for odd `K = 2T + 1` (Eq. (A12)),
holding for all `T : ℕ` (including `T = 0`, i.e. `K = 1`). -/
theorem coeff_hermiteLacunaryEGF_odd (T : ℕ) (x z : ℂ) (n : ℕ) :
    coeff n (hermiteLacunaryEGF (2 * T + 1) 0 x z) =
      ∑ β ∈ range (2 * T + 1), ∑ s ∈ range (n + 1), coeff n (hermiteLacunaryOddTerm T x z β s) := by
  refine coeff_hermiteLacunaryEGF_unified (by omega : 1 ≤ 2 * T + 1) (by omega : 1 ≤ 2)
    (mul_comm 2 (2 * T + 1)) (hermiteLacunaryOddUpper (2 * T + 1)) (fun s r ↦ ?_) x z n
    (hermiteLacunaryOddTerm T x z) (fun β s ↦ by
      rw [coeff_hermiteLacunaryOddTerm]; simp only [Nat.cast_ofNat,
        show (2 : ℂ) * 2 * z = 4 * z by ring, show (2 : ℂ) ^ 2 = 4 by norm_num])
  set K := 2 * T + 1
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2Kc : (2 * (K : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hKc
  have htwo : (ascPochhammer ℂ r).eval ((s : ℂ) / 2 + 1 / 2) *
      (ascPochhammer ℂ r).eval ((s : ℂ) / 2 + 1) =
      (ascPochhammer ℂ (2 * r)).eval ((s : ℂ) + 1) / (2 : ℂ) ^ (2 * r) := by
    have hr := prod_range_pochhammer_shift (m := 2) (by omega) r (s : ℂ)
    rw [prod_range_succ, prod_range_one] at hr
    simpa only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
      show ((s : ℂ) + 1) / 2 = (s : ℂ) / 2 + 1 / 2 by ring,
      show ((s : ℂ) + 1 + 1) / 2 = (s : ℂ) / 2 + 1 by ring] using hr
  have hr := prod_range_pochhammer_shift (m := 2 * K) (by omega) r ((K * s : ℕ) : ℂ)
  rw [Nat.cast_ofNat, show K * 2 = 2 * K by ring, ← htwo, ← mul_assoc, ← hr,
    hermiteLacunaryOddUpper, List.map_map]
  have hlast : 2 * K = (2 * K - 1) + 1 := by omega
  have h1 : (((2 * K - 1 : ℕ) : ℂ) + 1) / (2 * (K : ℂ)) = 1 := by
    rw [show (((2 * K - 1 : ℕ) : ℂ) + 1) = 2 * (K : ℂ) by exact_mod_cast hlast.symm, div_self h2Kc]
  have h2 : (((K - 1 : ℕ) : ℂ) + 1) / (2 * (K : ℂ)) = 1 / 2 := by
    rw [show (((K - 1 : ℕ) : ℂ) + 1) = (K : ℂ) by exact_mod_cast (show K - 1 + 1 = K by omega)]
    field_simp [hKc]
  have hfil := prod_map_filter_ne_range (m := 2 * K - 1) (a := K - 1) (by omega)
    (fun (j : ℕ) ↦ (ascPochhammer ℂ r).eval ((s : ℂ) / 2 + ((j : ℂ) + 1) / (2 * (K : ℂ))))
  rw [h2] at hfil
  change (((List.range (2 * K - 1)).filter (· ≠ K - 1)).map fun (j : ℕ) ↦
    (ascPochhammer ℂ r).eval ((s : ℂ) / 2 + ((j : ℂ) + 1) / (2 * (K : ℂ)))).prod * _ * _ = _
  rw [hfil, show (s : ℂ) / 2 + 1 = (s : ℂ) / 2 + (((2 * K - 1 : ℕ) : ℂ) + 1) / (2 * (K : ℂ))
    by rw [h1], ← prod_range_succ, ← hlast]
  exact prod_congr rfl fun _ _ ↦ by congr 1; push_cast; field_simp [hKc]; ring

open scoped PowerSeries.WithPiTopology

private lemma tsum_coeff_of_vanish {f : ℕ → PowerSeries ℂ}
    (hf : ∀ s n, n < s → coeff n (f s) = 0) (n : ℕ) :
    coeff n (∑' s, f s) = ∑ s ∈ range (n + 1), coeff n (f s) := by
  have hfin : ∀ m, ∀ s ∉ range (m + 1), coeff m (f s) = 0 := fun m s hs ↦
    hf s m (by rw [mem_range] at hs; omega)
  have hsum : Summable f := (WithPiTopology.summable_iff_summable_coeff ℂ).mpr fun m ↦
    summable_of_ne_finset_zero (s := range (m + 1)) (hfin m)
  rw [hsum.map_tsum _ (WithPiTopology.continuous_coeff ℂ n),
    tsum_eq_sum (s := range (n + 1)) (hfin n)]

/-- Formal power series form of Theorem A1 for even `K = 2T` (Eq. (A11)). -/
theorem hermiteLacunaryEGF_even {T : ℕ} (hT : 1 ≤ T) (x z : ℂ) :
    hermiteLacunaryEGF (2 * T) 0 x z =
      ∑ β ∈ range T, ∑' s : ℕ, hermiteLacunaryEvenTerm T x z β s := by
  ext n; rw [coeff_hermiteLacunaryEGF_even hT, map_sum]
  exact sum_congr rfl fun _ _ ↦ (tsum_coeff_of_vanish (fun s m hm ↦ by
    rw [coeff_hermiteLacunaryEvenTerm, ite_eq_right (by omega)]) n).symm

/-- Formal power series form of Theorem A1 for odd `K = 2T + 1` (Eq. (A12)),
holding for all `T : ℕ`. -/
theorem hermiteLacunaryEGF_odd (T : ℕ) (x z : ℂ) :
    hermiteLacunaryEGF (2 * T + 1) 0 x z =
      ∑ β ∈ range (2 * T + 1), ∑' s : ℕ, hermiteLacunaryOddTerm T x z β s := by
  ext n; rw [coeff_hermiteLacunaryEGF_odd, map_sum]
  exact sum_congr rfl fun _ _ ↦ (tsum_coeff_of_vanish (fun s m hm ↦ by
    rw [coeff_hermiteLacunaryOddTerm, ite_eq_right (fun h ↦ by omega)]) n).symm

end PowerSeriesPart

end Papers.arxiv_1810_09793
