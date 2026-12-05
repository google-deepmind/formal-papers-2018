module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Common Divisors of Values
   Polynomials and common factors of indices in a Number Field", arXiv:1801.02231v1,
   https://arxiv.org/abs/1801.02231. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Papers.arxiv_1801_02231.Defs

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Papers.arxiv_1801_02231.HenselCriterion
import Papers.arxiv_1801_02231.LocalCriteria
import Papers.arxiv_1801_02231.LocalTheory
import Papers.arxiv_1801_02231.PadicBridge
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Cubic Number Fields: Llorente–Nart Criterion, Pure Cubics, and Simplest Cubics

This module formalizes the cubic number field results in Section 1 of `arXiv:1801.02231v1`
(`main.tex` L193–258): cubic $v_2(i(K))$ and $v_3(i(K))$ formulas, $I(K) \in \{1, 2\}$, the
Llorente–Nart criterion, Theorem 1.2, Corollary 1.1, and Theorem 1.3.

## Main declarations

- `Papers.arxiv_1801_02231.factorization_fieldPolyValGcd_cubic_two`
- `Papers.arxiv_1801_02231.factorization_fieldPolyValGcd_cubic_three`
- `Papers.arxiv_1801_02231.cubic_fieldIndex_eq_one_or_two`
- `Papers.arxiv_1801_02231.cubic_fieldIndex_eq_two_iff`
- `Papers.arxiv_1801_02231.cubic_fieldPolyValGcd`
- `Papers.arxiv_1801_02231.pure_cubic_fieldPolyValGcd`
- `Papers.arxiv_1801_02231.simplest_cubic_fieldIndex_and_fieldPolyValGcd`

## Source correspondence

- `main.tex` (`arXiv:1801.02231v1`, Section 1):
  - Llorente–Nart criterion (L200–202): `cubic_fieldIndex_eq_one_or_two`,
    `cubic_fieldIndex_eq_two_iff`
  - Theorem 1.2 (L203–222): `cubic_fieldPolyValGcd`
  - Corollary 1.1 (L233–242): `pure_cubic_fieldPolyValGcd`
  - Theorem 1.3 (L247–258): `simplest_cubic_fieldIndex_and_fieldPolyValGcd`

## Formalization notes

None.
-/

public section
noncomputable section

open Ideal Polynomial Module NumberField TauCeti.NumberField
open scoped NumberField

namespace Papers.arxiv_1801_02231

/-! ### Finite `ZMod`, `padicValInt`, and `PadicInt` arithmetic helpers -/
private lemma zmod2_facts :
    (2 : ZMod 2) = 0 ∧ (∀ y : ZMod 2, y ^ 3 - y + 1 = 0 → False) ∧
    (∀ x m : ZMod 2, x ^ 3 - m * x ^ 2 - (m + 3) * x - 1 = 0 → False) := by decide
private lemma zmod3_facts :
    (3 : ZMod 3) = 0 ∧ (9 : ZMod 3) = 0 ∧ (4 : ZMod 3) = 1 ∧
    (∀ u d : ZMod 3, d ≠ 0 → u ^ 2 = d → d = 1) ∧
    (∀ a b : ZMod 3, b ≠ 0 → 4 * a ^ 3 - b ^ 2 = 0 → a = 1) ∧ (∀ y : ZMod 3, y ^ 3 = y) ∧
    (∀ b : ZMod 3, b ≠ 0 → b ^ 2 = 1) ∧ (∀ a : ZMod 3, a ^ 3 = 1 → a = 1) ∧
    (∀ z k b m : ZMod 3, k + k ^ 2 + k ^ 3 - m = 1 → b ≠ 0 →
      z ^ 3 + -b * z ^ 2 + (1 + 2 * k) * z + -(b * m) = 0 → False) := by decide
private lemma zmod3_simplest_facts :
    (∀ y m : ZMod 3, y ^ 3 + -(2 * m) * m ^ 2 = 0 → y - 2 * m = 0) ∧
    (∀ w m : ZMod 3, m ≠ 0 → w ^ 3 + 2 * m * w ^ 2 + m ^ 2 * w + -(2 * m) = 0 → False) ∧
    (∀ z k : ZMod 3, z ^ 3 + -(2 * k + 1) * (k ^ 2 + k + 1) = 0 → z - (2 * k + 1) = 0) ∧
    (∀ w s : ZMod 3, w ^ 3 + 4 * 5 * w + -(2 * s + 1) = 0 → s = 1) := by decide
private lemma zmod3_exists_simple (k b m : ZMod 3) (hb : b ≠ 0)
    (hkm : k + k ^ 2 + k ^ 3 - m = 0) :
    ∃ y : ZMod 3, y ^ 3 + -b * y ^ 2 + (1 + 2 * k) * y + -(b * m) = 0 ∧
      2 * -b * y + (1 + 2 * k) ≠ 0 := by revert k b m hb hkm; decide
private lemma zmod8_facts :
    (∀ y m : ZMod 8, 4 * m ≠ 0 → y ^ 2 = m → m = 1) ∧
    (∀ a b : ZMod 8, 4 * b ≠ 0 → 2 * a ^ 3 - 27 * b ^ 2 - 1 = 0 → False) ∧
    (∀ a b : ZMod 8, 4 * (2 * a) ^ 3 - 27 * b ^ 2 - 1 = 0 → False) ∧
    (∀ c1 c2 : ZMod 8, 8 + c2 * 4 + c1 * 2 = 0 → 1 + c2 + c1 = 0 →
      c2 ^ 2 * c1 ^ 2 - 4 * c1 ^ 3 = 0 → False) := by decide
private lemma zmod8_four_mul_ne {m : ℤ} (h : ¬ (2 : ℤ) ∣ m) : 4 * (m : ZMod 8) ≠ 0 := fun h0 ↦
  h (by have := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * m) 8).mp (by push_cast; exact h0); omega)
private lemma zmod_of_dvd {m : ℤ} {n : ℕ} (h : (n : ℤ) ∣ m) : (m : ZMod n) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mpr h
private lemma dvd_of_zmod0 {m : ℤ} {n : ℕ} (h : (m : ZMod n) = 0) : (n : ℤ) ∣ m :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mp h
private lemma zmod_eq1_dvd {m : ℤ} {n : ℕ} (h : (m : ZMod n) = 1) : (n : ℤ) ∣ m - 1 :=
  dvd_of_zmod0 (by push_cast; exact sub_eq_zero.mpr h)
private lemma zmod_eq1_of_dvd {m : ℤ} {n : ℕ} (h : (n : ℤ) ∣ m - 1) : (m : ZMod n) = 1 :=
  sub_eq_zero.mp (by simpa using zmod_of_dvd h)
private lemma le_val_dvd {p : ℕ} [Fact p.Prime] {d : ℤ} {k : ℕ} (hd : d ≠ 0)
    (h : (p : ℤ) ^ k ∣ d) : k ≤ padicValInt p d := ((padicValInt_dvd_iff k d).mp h).resolve_left hd
private lemma pow_dvd_val {p : ℕ} [Fact p.Prime] {d : ℤ} {k : ℕ}
    (h : k ≤ padicValInt p d) : (p : ℤ) ^ k ∣ d := (padicValInt_dvd_iff k d).mpr (Or.inr h)
private lemma not_dvd_ediv_val {p : ℕ} [Fact p.Prime] {d : ℤ} (hd : d ≠ 0) :
    ¬ (p : ℤ) ∣ d / (p : ℤ) ^ padicValInt p d := fun ⟨t, ht⟩ ↦ by
  have := le_val_dvd (p := p) (k := padicValInt p d + 1) hd
    ⟨t, by rw [pow_succ, mul_assoc, ← ht, Int.mul_ediv_cancel' (padicValInt_dvd (p := p) d)]⟩; omega
private lemma val_eq_factor {p k : ℕ} [Fact p.Prime] {d q : ℤ}
    (h : d = (p : ℤ) ^ k * q) (hq : ¬ (p : ℤ) ∣ q) : padicValInt p d = k := by
  have hp0 : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have := le_val_dvd (p := p) (k := k) (h ▸ mul_ne_zero hp0 fun h0 ↦ hq (h0 ▸ dvd_zero _)) ⟨q, h⟩
  by_contra hne; obtain ⟨t, ht⟩ := pow_dvd_val (p := p) (d := d) (k := k + 1) (by omega)
  exact hq ⟨t, mul_left_cancel₀ hp0 (by rw [← h, ht, pow_succ, mul_assoc])⟩
private lemma unpack_val2_one_lt {a b : ℤ}
    (hva : padicValInt 2 a = 1) (hvb : 1 < padicValInt 2 b) :
    ∃ a1 b2 : ℤ, a = 2 * a1 ∧ ¬ (2 : ℤ) ∣ a1 ∧ b = 4 * b2 := by
  obtain ⟨a1, ha1⟩ := pow_dvd_val (p := 2) (k := 1) (d := a) (by omega)
  obtain ⟨b2, hb2⟩ := pow_dvd_val (p := 2) (k := 2) (d := b) (by omega)
  norm_num at ha1 hb2; refine ⟨a1, b2, ha1, fun ⟨a2, ha2⟩ ↦ ?_, hb2⟩
  have := le_val_dvd (p := 2) (k := 2) (fun h0 ↦ by simp [h0] at hva)
    (⟨a2, by rw [ha1, ha2]; ring⟩ : (2 : ℤ) ^ 2 ∣ a); omega
private lemma aeval_cubic_eq {R : Type*} [CommRing R] (r : R) (a b : ℤ) :
    aeval r (X ^ 3 - C a * X + C b : ℤ[X]) = r ^ 3 - (a : R) * r + (b : R) := by simp
private lemma aeval_simplest_eq {R : Type*} [CommRing R] (r : R) (m : ℤ) :
    aeval r (X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]) =
      r ^ 3 - (m : R) * r ^ 2 - ((m : R) + 3) * r - 1 := by simp [map_ofNat]
private lemma pInt_dvd_zmod {p : ℕ} [Fact p.Prime] {y : ℤ_[p]}
    (h : PadicInt.toZMod y = 0) : (p : ℤ_[p]) ∣ y := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
private lemma pInt_zero_mul {p : ℕ} [Fact p.Prime] {c : ℕ} {x : ℤ_[p]}
    (hc : c ≠ 0) (h : (c : ℤ_[p]) * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hc)
private lemma pInt_cubic_mod {p : ℕ} [Fact p.Prime] {a b : ℤ} {y : ℤ_[p]}
    (h : y ^ 3 - (a : ℤ_[p]) * y + (b : ℤ_[p]) = 0) :
    (PadicInt.toZMod y) ^ 3 - (a : ZMod p) * PadicInt.toZMod y + (b : ZMod p) = 0 := by
  simpa using congrArg PadicInt.toZMod h
private lemma pInt_zmod_cubic {p c : ℕ} [Fact p.Prime] (w : ℤ_[p]) (c2 c1 c0 : ℤ) (hc : c ≠ 0)
    (h : (c : ℤ_[p]) * (w ^ 3 + (c2 : ℤ_[p]) * w ^ 2 + (c1 : ℤ_[p]) * w + (c0 : ℤ_[p])) = 0) :
    (PadicInt.toZMod w) ^ 3 + (c2 : ZMod p) * (PadicInt.toZMod w) ^ 2 +
      (c1 : ZMod p) * PadicInt.toZMod w + (c0 : ZMod p) = 0 := by
  simpa using congrArg PadicInt.toZMod (pInt_zero_mul hc h)
private lemma exists_padic_cubic {p : ℕ} [Fact p.Prime] (c3 c2 c1 c0 x0 : ℤ)
    (hf : (p : ℤ) ∣ c3 * x0 ^ 3 + c2 * x0 ^ 2 + c1 * x0 + c0)
    (hd : ¬ (p : ℤ) ∣ 3 * c3 * x0 ^ 2 + 2 * c2 * x0 + c1) :
    ∃ y : ℚ_[p], (c3 : ℚ_[p]) * y ^ 3 + (c2 : ℚ_[p]) * y ^ 2 + (c1 : ℚ_[p]) * y + c0 = 0 := by
  let g : ℤ[X] := C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  obtain ⟨z, hz⟩ := exists_padicInt_root_of_simple_mod (p := p) g x0 (by simpa [g] using hf) (by
    rw [show g.derivative = C (3 * c3) * X ^ 2 + C (2 * c2) * X + C c1 by
      simp [g, derivative_add, derivative_mul, derivative_pow, derivative_X]; ring]
    simpa using hd)
  exact ⟨(z : ℚ_[p]), by simpa [g] using (show aeval (algebraMap ℤ_[p] ℚ_[p] z) g = 0 by
    rw [Polynomial.aeval_algebraMap_apply, hz, map_zero])⟩
private lemma pInt_pow_dvd {p n : ℕ} [Fact p.Prime] {x : ℤ_[p]} {c : ℤ}
    (h : ((p : ℤ_[p]) ^ n) * x + (c : ℤ_[p]) = 0) : (p : ℤ) ^ n ∣ c := by
  have hm := congrArg (PadicInt.toZModPow n) h
  rw [map_add, map_mul, map_pow, map_natCast, map_intCast, map_zero, ← Nat.cast_pow,
    ZMod.natCast_self, zero_mul, zero_add] at hm; exact_mod_cast dvd_of_zmod0 hm
private lemma cubic_root_pInt {p : ℕ} [Fact p.Prime] {a b : ℤ} {r : ℚ_[p]}
    (hr : aeval r (X ^ 3 - C a * X + C b : ℤ[X]) = 0) :
    ∃ y : ℤ_[p], y ^ 3 - (a : ℤ_[p]) * y + (b : ℤ_[p]) = 0 := by
  rw [aeval_cubic_eq] at hr; refine ⟨⟨r, by
    change ‖r‖ ≤ 1; by_contra hgt; push Not at hgt
    have h3 : ‖r‖ < ‖r‖ ^ 3 := by simpa using pow_lt_pow_right₀ hgt (by decide : 1 < 3)
    have hlt := (Padic.nonarchimedean ((a : ℚ_[p]) * r) (-(b : ℚ_[p]))).trans_lt (max_lt
      (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg r)
        (Padic.norm_int_le_one a)).trans_lt h3)
      (by rw [norm_neg]; exact (Padic.norm_int_le_one b).trans_lt (hgt.trans h3)))
    rw [show (a : ℚ_[p]) * r + -(b : ℚ_[p]) = r ^ 3 by linear_combination -hr, norm_pow] at hlt
    exact lt_irrefl _ hlt⟩, Subtype.ext (show r ^ 3 - (a : ℚ_[p]) * r + (b : ℚ_[p]) = 0 from hr)⟩
private lemma cubic_root_dvd_descent {p : ℕ} [Fact p.Prime] {a b : ℤ} {y : ℤ_[p]}
    (hy : y ^ 3 - (a : ℤ_[p]) * y + (b : ℤ_[p]) = 0)
    (hmin : ¬ ((p : ℤ) ^ 2 ∣ a ∧ (p : ℤ) ^ 3 ∣ b)) (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) :
    ∃ a1 b2 : ℤ, a = p * a1 ∧ ¬ (p : ℤ) ∣ a1 ∧ b = p ^ 2 * b2 := by
  obtain ⟨z, rfl⟩ := pInt_dvd_zmod (eq_zero_of_pow_eq_zero (by
    have h := pInt_cubic_mod hy
    rwa [zmod_of_dvd ha, zmod_of_dvd hb, zero_mul, sub_zero, add_zero] at h))
  obtain ⟨a1, ha1⟩ := ha
  obtain ⟨b2, hb2⟩ : (p : ℤ) ^ 2 ∣ b := pInt_pow_dvd (p := p) (n := 2)
    (x := (p : ℤ_[p]) * z ^ 3 - (a1 : ℤ_[p]) * z) (c := b)
    (by rw [ha1] at hy; push_cast at hy ⊢; linear_combination hy)
  have hred := pInt_zero_mul (c := p ^ 2) (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
    (x := (p : ℤ_[p]) * z ^ 3 - (a1 : ℤ_[p]) * z + (b2 : ℤ_[p]))
    (by rw [ha1, hb2] at hy; push_cast at hy ⊢; linear_combination hy)
  refine ⟨a1, b2, ha1, fun ⟨a2, ha2⟩ ↦ ?_, hb2⟩
  obtain ⟨b3, hb3⟩ : (p : ℤ) ∣ b2 := by
    simpa using pInt_pow_dvd (p := p) (n := 1) (x := z ^ 3 - (a2 : ℤ_[p]) * z) (c := b2)
      (by rw [ha2] at hred; push_cast at hred ⊢; linear_combination hred)
  exact hmin ⟨⟨a2, by rw [ha1, ha2]; ring⟩, ⟨b3, by rw [hb2, hb3]; ring⟩⟩
private lemma not_root_irr_cubic {f : ℤ[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (q : ℚ) (hr : aeval q f = 0) : False := by
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr
    (show (f.map (Int.castRingHom ℚ)).IsRoot q by rwa [Polynomial.IsRoot.def, Polynomial.eval_map])
  exact (hirr.isUnit_or_isUnit hg).elim (Polynomial.irreducible_X_sub_C q).not_isUnit fun hu ↦ by
    have hd := congrArg Polynomial.natDegree hg
    rw [hf.natDegree_map, hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero q)
      (fun h0 ↦ hirr.ne_zero (by rw [hg, h0, mul_zero])), Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_eq_zero_of_isUnit hu] at hd; omega
private lemma nat_eq_prod_subset {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : n.factorization.support ⊆ s) : n = ∏ p ∈ s, p ^ n.factorization p :=
  (Nat.prod_factorization_pow_eq_self hn).symm.trans (Finset.prod_subset hs fun _ _ hp ↦ by
    dsimp only; rw [Finsupp.notMem_support_iff.mp hp, pow_zero])

/-! ### `2`-adic and `3`-adic splitting criteria for cubics `X^3 - a X + b` and `l_m` -/
private lemma isSquare_padic_two {d : ℤ} (hd : d ≠ 0) :
    IsSquare (d : ℚ_[2]) ↔
      Even (padicValInt 2 d) ∧ (d / (2 : ℤ) ^ padicValInt 2 d) % 8 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := padicValInt 2 d; set m : ℤ := d / (2 : ℤ) ^ k
  have hnd : ¬ (2 : ℤ) ∣ m := not_dvd_ediv_val hd; have hm0 : m ≠ 0 := fun h ↦ hnd (h ▸ dvd_zero _)
  have hdm' : (d : ℚ_[2]) = (2 : ℚ_[2]) ^ k * m := by
    exact_mod_cast (Int.mul_ediv_cancel' (padicValInt_dvd (p := 2) d)).symm
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun h0 ↦ (Int.cast_ne_zero.mpr hd) (by rw [hx, h0, mul_zero])
    have h2v : (k : ℤ) = 2 * Padic.valuation x := by
      rw [← Padic.valuation_intCast (p := 2) d, hx, Padic.valuation_mul hx0 hx0]; ring
    obtain ⟨t, ht⟩ : Even k := ⟨(Padic.valuation x).toNat, by omega⟩
    have hy_eq : (x / (2 : ℚ_[2]) ^ t) ^ 2 = m := by
      rw [div_pow, sq x, ← hx, ← pow_mul, show t * 2 = k by omega, hdm']
      exact mul_div_cancel_left₀ _ (pow_ne_zero k (by norm_num))
    let y : ℤ_[2] := ⟨x / (2 : ℚ_[2]) ^ t, by
      change ‖x / (2 : ℚ_[2]) ^ t‖ ≤ 1
      have hsq : ‖x / (2 : ℚ_[2]) ^ t‖ ^ 2 = 1 := by
        rw [← norm_pow, hy_eq, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hm0),
          Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hnd]; simp
      nlinarith [norm_nonneg (x / (2 : ℚ_[2]) ^ t)]⟩
    have := zmod_eq1_dvd (zmod8_facts.1 _ (m : ZMod 8) (zmod8_four_mul_ne hnd)
      (by simpa using congrArg (PadicInt.toZModPow 3) (Subtype.ext hy_eq : y ^ 2 = (m : ℤ_[2]))))
    exact ⟨⟨t, ht⟩, by omega⟩
  · rintro ⟨⟨t, ht⟩, hm8⟩; let g : ℤ[X] := X ^ 2 - C m
    have hfa : ‖aeval (1 : ℤ_[2]) g‖ ≤ (2 : ℝ) ^ (-3 : ℤ) :=
      (show aeval (1 : ℤ_[2]) g = ((1 - m : ℤ) : ℤ_[2]) by simp [g]) ▸
        (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := 1 - m) (n := 3)).mpr (by omega)
    obtain ⟨y, hy, -⟩ := hensels_lemma (a := (1 : ℤ_[2])) (F := g) (by
      rw [show g.derivative = 2 * X by simp [g, derivative_sub, derivative_pow, derivative_X],
        map_mul, map_ofNat, aeval_X, mul_one,
        show ‖(2 : ℤ_[2])‖ = 2⁻¹ by simpa using PadicInt.norm_p (p := 2)]
      norm_num at hfa ⊢; linarith)
    have hy_sq : (y : ℚ_[2]) ^ 2 = m := by
      simpa using congrArg Subtype.val (sub_eq_zero.mp (by simpa [g] using hy) : y ^ 2 = m)
    exact ⟨(2 : ℚ_[2]) ^ t * y, by rw [hdm', ← hy_sq, ht, pow_add]; ring⟩
private lemma cubic_b_and_disc_ne_zero {a b : ℤ}
    (hirr : Irreducible ((X ^ 3 - C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ))) :
    b ≠ 0 ∧ 4 * a ^ 3 - 27 * b ^ 2 ≠ 0 := by
  have hno : ∀ q : ℚ, q ^ 3 - (a : ℚ) * q + (b : ℚ) ≠ 0 := fun q hq ↦
    not_root_irr_cubic (by monicity!) (by compute_degree!) hirr q (by rwa [aeval_cubic_eq])
  refine ⟨fun hb0 ↦ hno 0 (by simp [hb0]), fun hd0 ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; exact hno 0 (by simp [show b = 0 by nlinarith])
  · have : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    have hdq : 4 * (a : ℚ) ^ 3 - 27 * (b : ℚ) ^ 2 = 0 := by exact_mod_cast hd0
    exact hno ((3 * (b : ℚ)) / (2 * (a : ℚ))) (by field_simp; linear_combination -(b : ℚ) * hdq)
private lemma cubic_has_padic2_root_iff {a b : ℤ} (hb0 : b ≠ 0)
    (hmin2 : ¬ ((4 : ℤ) ∣ a ∧ (8 : ℤ) ∣ b)) :
    (∃ r : ℚ_[2], aeval r (X ^ 3 - C a * X + C b : ℤ[X]) = 0) ↔
      (padicValInt 2 a = 1 ∧ 1 < padicValInt 2 b) ∨ ¬ (a ≡ b [ZMOD 2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨r, hr⟩; obtain ⟨y, hy⟩ := cubic_root_pInt hr
    by_cases hpar : a ≡ b [ZMOD 2]
    · left; have hab_mod : a % 2 = b % 2 := hpar
      by_cases ha_odd : a % 2 = 1
      · exfalso; have h := pInt_cubic_mod hy
        rw [zmod_eq1_of_dvd (n := 2) (m := a) (by omega),
          zmod_eq1_of_dvd (n := 2) (m := b) (by omega), one_mul] at h; exact zmod2_facts.2.1 _ h
      · obtain ⟨a1, b2, ha1, ha1_odd, hb2⟩ :=
          cubic_root_dvd_descent (p := 2) hy (by simpa using hmin2) (by omega) (by omega)
        have := le_val_dvd (p := 2) (k := 2) hb0 ⟨b2, hb2⟩
        exact ⟨val_eq_factor (p := 2) (k := 1) (by omega) ha1_odd, by omega⟩
    · exact Or.inr hpar
  · rintro (⟨hva, hvb⟩ | hpar)
    · obtain ⟨a1, b2, ha1, ha1_odd, hb2⟩ := unpack_val2_one_lt hva hvb
      obtain ⟨z, hz⟩ := exists_padic_cubic (p := 2) 2 0 (-a1) b2 b2
        (by rw [show 2 * b2 ^ 3 + 0 * b2 ^ 2 + -a1 * b2 + b2 = 2 * b2 ^ 3 + (1 - a1) * b2 by ring]
            exact dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_left (by omega) _))
        (fun ⟨t, ht⟩ ↦ ha1_odd ⟨3 * b2 ^ 2 - t, by norm_num at ht; linarith⟩)
      exact ⟨2 * z, by rw [aeval_cubic_eq, ha1, hb2]; push_cast at hz ⊢; linear_combination 4 * hz⟩
    · have hne : a % 2 ≠ b % 2 := hpar; let x0 : ℤ := if a % 2 = 1 then 0 else 1
      obtain ⟨y, hy⟩ := exists_padic_cubic (p := 2) 1 0 (-a) b x0
        (by dsimp only [x0]; split_ifs <;> omega) (by dsimp only [x0]; split_ifs <;> omega)
      exact ⟨y, by rw [aeval_cubic_eq]; push_cast at hy; linear_combination hy⟩
private lemma cubic_splits_padic3_iff {a b : ℤ} (hΔ : 4 * a ^ 3 - 27 * b ^ 2 ≠ 0)
    (hmin3 : ¬ ((9 : ℤ) ∣ a ∧ (27 : ℤ) ∣ b)) :
    let Δ := 4 * a ^ 3 - 27 * b ^ 2; let s₃ := padicValInt 3 Δ
    ((∃ r : ℚ_[3], aeval r (X ^ 3 - C a * X + C b : ℤ[X]) = 0) ∧ IsSquare (Δ : ℚ_[3])) ↔
      (a ≡ 3 [ZMOD 9] ∧ b ^ 2 ≡ a + 1 [ZMOD 27] ∧ 6 < s₃ ∧ Even s₃ ∧ (Δ / (3 : ℤ) ^ s₃) % 3 = 1) ∨
      (a ≡ 1 [ZMOD 3] ∧ (3 : ℤ) ∣ b) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set Δ : ℤ := 4 * a ^ 3 - 27 * b ^ 2; set s₃ := padicValInt 3 Δ; set Δ₃ := Δ / (3 : ℤ) ^ s₃
  obtain ⟨h3z, h9z, h41, h3_sq, h3_4a3, h3_ferm, h3_b2, h3_a3, h3_s6⟩ := zmod3_facts
  have hsq3 : IsSquare (Δ : ℚ_[3]) ↔ Even s₃ ∧ Δ₃ % 3 = 1 := by
    rw [isSquare_padic_of_odd_prime (p := 3) (by decide) hΔ]
    refine ⟨fun ⟨hev, u, hu⟩ ↦ ⟨hev, by
      have := zmod_eq1_dvd (h3_sq u Δ₃ (fun h ↦ not_dvd_ediv_val hΔ (dvd_of_zmod0 h)) hu); omega⟩,
      fun ⟨hev, hm⟩ ↦ ⟨hev, 1, (one_pow 2).trans
        (zmod_eq1_of_dvd (n := 3) (m := Δ₃) (by omega)).symm⟩⟩
  have hΔ729_id : ∀ k m : ℤ, a = 3 + 9 * k → b ^ 2 = a + 1 + 27 * m →
      Δ = 729 * (k + 4 * k ^ 2 + 4 * k ^ 3 - m) := fun k m hk hm ↦ by
    simp only [Δ]; linear_combination
      (4 * a ^ 2 + 4 * a * (3 + 9 * k) + 4 * (3 + 9 * k) ^ 2) * hk - 27 * hm - 27 * hk
  constructor
  · rintro ⟨⟨r, hr⟩, hsq⟩
    obtain ⟨hs3_ev, hΔ3_mod⟩ := hsq3.mp hsq; obtain ⟨y, hy⟩ := cubic_root_pInt hr
    by_cases h3a : (3 : ℤ) ∣ a
    · left
      have h3b_not : ¬ (3 : ℤ) ∣ b := fun h3b ↦ by
        obtain ⟨a1, b2, ha1, h3a1, hb2⟩ :=
          cubic_root_dvd_descent (p := 3) hy (by simpa using hmin3) h3a h3b
        have : s₃ = 3 := val_eq_factor (p := 3) (k := 3) (q := 4 * a1 ^ 3 - 81 * b2 ^ 2)
          (by simp only [Δ]; rw [ha1, hb2]; ring)
          (fun h ↦ h3a1 (Int.prime_three.dvd_of_dvd_pow (by omega : (3 : ℤ) ∣ a1 ^ 3)))
        obtain ⟨t, ht⟩ := hs3_ev; omega
      have hb0z : (b : ZMod 3) ≠ 0 := fun h ↦ h3b_not (dvd_of_zmod0 h)
      have ha_mod9 : a % 9 = 3 := by
        obtain ⟨a1, ha1⟩ := h3a; obtain ⟨u, hu⟩ := hs3_ev
        have hge3 := le_val_dvd (p := 3) (k := 3) hΔ ⟨4 * a1 ^ 3 - b ^ 2, by simp [Δ, ha1]; ring⟩
        obtain ⟨t, ht⟩ := pow_dvd_val (p := 3) (k := 4) (d := Δ) (by change s₃ = u + u at hu; omega)
        have hz := zmod_of_dvd (n := 3) (m := 4 * a1 ^ 3 - b ^ 2)
          ⟨t, by norm_num at ht ⊢; simp only [Δ] at ht; rw [ha1] at ht; linarith⟩
        push_cast at hz; have := zmod_eq1_dvd (h3_4a3 _ _ hb0z hz); omega
      obtain ⟨z, hz⟩ := pInt_dvd_zmod (y := y + (b : ℤ_[3])) (by
        have hm := pInt_cubic_mod hy; rw [zmod_of_dvd (n := 3) h3a, zero_mul, sub_zero] at hm
        rwa [map_add, map_intCast, ← h3_ferm (PadicInt.toZMod y)])
      have h27 : (27 : ℤ_[3]) * (z ^ 3 - (b : ℤ_[3]) * z ^ 2) +
          ((3 * (3 * b ^ 2 - a) : ℤ) : ℤ_[3]) * z + ((-b * (b ^ 2 - a - 1) : ℤ) : ℤ_[3]) = 0 := by
        rw [show y = -(b : ℤ_[3]) + 3 * z by linear_combination hz] at hy
        push_cast; linear_combination hy
      obtain ⟨c, hc⟩ : (27 : ℤ) ∣ 3 * (3 * b ^ 2 - a) := by
        have := zmod_eq1_dvd (m := b ^ 2) (n := 3) (by push_cast; exact h3_b2 _ hb0z); omega
      have hb2_mod27 : (27 : ℤ) ∣ b ^ 2 - (a + 1) := by
        have hdvd := pInt_pow_dvd (p := 3) (n := 3)
          (x := -(z ^ 3 - (b : ℤ_[3]) * z ^ 2 + (c : ℤ_[3]) * z)) (c := b * (b ^ 2 - a - 1))
          (by rw [hc] at h27; push_cast at h27 ⊢; linear_combination -h27)
        have hcop : IsCoprime b 27 := Int.isCoprime_iff_gcd_eq_one.mpr (by
          simpa [Int.gcd, show (27 : ℕ) = 3 ^ 3 by decide] using ((Nat.Prime.coprime_iff_not_dvd
            Nat.prime_three).mpr fun h ↦ h3b_not (Int.ofNat_dvd_left.mpr h)).symm.pow_right 3)
        norm_num at hdvd; simpa [sub_sub] using hcop.symm.dvd_of_dvd_mul_left hdvd
      obtain ⟨k, hk⟩ : ∃ k : ℤ, a = 3 + 9 * k := ⟨(a - 3) / 9, by omega⟩
      obtain ⟨m, hm'⟩ := hb2_mod27; have hm : b ^ 2 = a + 1 + 27 * m := by linarith
      have hs3_ge6 := le_val_dvd (p := 3) (k := 6) hΔ (by simpa using ⟨_, hΔ729_id k m hk hm⟩)
      have hs3_gt6 : 6 < s₃ := by
        by_contra hle6; have h6 : s₃ = 6 := by omega
        have hΔ3_eq : Δ₃ = k + 4 * k ^ 2 + 4 * k ^ 3 - m := by
          simp only [Δ₃, h6, hΔ729_id k m hk hm, show (3 : ℤ) ^ 6 = 729 by decide]
          exact Int.mul_ediv_cancel_left _ (by decide)
        have hmod3 := pInt_zmod_cubic (p := 3) (c := 27) z (-b) (1 + 2 * k + 9 * m) (-(b * m))
          (by decide) (by rw [hm, hk] at h27; push_cast at h27 ⊢; linear_combination h27)
        have h1 : ((k + 4 * k ^ 2 + 4 * k ^ 3 - m : ℤ) : ZMod 3) = 1 :=
          zmod_eq1_of_dvd (by rw [← hΔ3_eq]; omega)
        push_cast at hmod3 h1; rw [h9z, zero_mul, add_zero] at hmod3
        rw [h41, one_mul, one_mul] at h1; exact h3_s6 _ _ _ _ h1 hb0z hmod3
      exact ⟨by change a % 9 = 3 % 9; omega, Int.modEq_iff_dvd.mpr ⟨-m, by linarith⟩,
        hs3_gt6, hs3_ev, hΔ3_mod⟩
    · right
      have hΔmod : (3 : ℤ) ∣ Δ - a ^ 3 := ⟨a ^ 3 - 9 * b ^ 2, by simp only [Δ]; ring⟩
      have hs3_0 : s₃ = 0 := padicValInt.eq_zero_of_not_dvd fun h3Δ ↦
        h3a (Int.prime_three.dvd_of_dvd_pow (by simpa using dvd_sub h3Δ hΔmod : (3 : ℤ) ∣ a ^ 3))
      rw [show Δ₃ = Δ by simp [Δ₃, hs3_0]] at hΔ3_mod
      have ha_mod3 : a % 3 = 1 := by
        have h2 := zmod_of_dvd (n := 3) hΔmod; push_cast at h2
        have := zmod_eq1_dvd (h3_a3 (a : ZMod 3)
          (by linear_combination zmod_eq1_of_dvd (n := 3) (m := Δ) (by omega) - h2)); omega
      have h := pInt_cubic_mod hy
      rw [zmod_eq1_of_dvd (n := 3) (m := a) (by omega), one_mul, h3_ferm, sub_self, zero_add] at h
      exact ⟨by change a % 3 = 1 % 3; omega, dvd_of_zmod0 h⟩
  · rintro (⟨ha, hb27, hs3_gt6, hs3_ev, hΔ3_mod⟩ | ⟨ha3, h3b⟩)
    · refine ⟨?_, hsq3.mpr ⟨hs3_ev, hΔ3_mod⟩⟩
      obtain ⟨k, hk⟩ : ∃ k : ℤ, a = 3 + 9 * k := ⟨(a - 3) / 9, by change a % 9 = 3 % 9 at ha; omega⟩
      obtain ⟨m, hm'⟩ := Int.modEq_iff_dvd.mp hb27.symm
      have hm : b ^ 2 = a + 1 + 27 * m := by linarith
      have hb0z : (b : ZMod 3) ≠ 0 := fun h ↦ by
        obtain ⟨t, ht⟩ := dvd_of_zmod0 h; have : (9 : ℤ) ∣ b ^ 2 := ⟨t ^ 2, by rw [ht]; ring⟩; omega
      have hkmz : (k : ZMod 3) + (k : ZMod 3) ^ 2 + (k : ZMod 3) ^ 3 - (m : ZMod 3) = 0 := by
        obtain ⟨t, ht⟩ := pow_dvd_val (p := 3) (k := 7) (d := Δ) (by omega)
        have h1 := zmod_of_dvd (n := 3) (m := k + 4 * k ^ 2 + 4 * k ^ 3 - m)
          ⟨t, by norm_num at ht ⊢; linarith [hΔ729_id k m hk hm]⟩
        push_cast at h1; rwa [h41, one_mul, one_mul] at h1
      obtain ⟨yz, hyz1, hyz2⟩ := zmod3_exists_simple _ _ _ hb0z hkmz
      obtain ⟨z, hz⟩ := exists_padic_cubic (p := 3) 1 (-b) (1 + 2 * k + 9 * m) (-(b * m)) yz.val
        (dvd_of_zmod0 (by push_cast; simpa [h9z, ZMod.natCast_zmod_val] using hyz1))
        (fun h3d ↦ hyz2 (by have h0 := zmod_of_dvd (n := 3) h3d; push_cast at h0
                            simpa [h3z, h9z, ZMod.natCast_zmod_val] using h0))
      have haq : (a : ℚ_[3]) = 3 + 9 * k := by exact_mod_cast hk
      have hbq : (b : ℚ_[3]) ^ 2 = a + 1 + 27 * m := by exact_mod_cast hm
      refine ⟨-(b : ℚ_[3]) + 3 * z, ?_⟩; rw [aeval_cubic_eq]; push_cast at hz
      linear_combination 27 * hz - (b : ℚ_[3]) * hbq + 9 * z * hbq + 6 * z * haq
    · obtain ⟨t, ht⟩ : (3 : ℤ) ∣ a - 1 := by change a % 3 = 1 % 3 at ha3; omega
      obtain ⟨y, hy⟩ := exists_padic_cubic (p := 3) 1 0 (-a) b 0 (by simpa using h3b)
        (by simp; omega)
      have hΔ1 : (3 : ℤ) ∣ Δ - 1 := ⟨4 * (9 * t ^ 3 + 9 * t ^ 2 + 3 * t) + 1 - 9 * b ^ 2, by
        simp only [Δ]; rw [show a = 3 * t + 1 by linarith]; ring⟩
      have hs0 : s₃ = 0 := padicValInt.eq_zero_of_not_dvd (by rcases hΔ1 with ⟨q, hq⟩; omega)
      exact ⟨⟨y, by rw [aeval_cubic_eq]; push_cast at hy; linear_combination hy⟩,
        hsq3.mpr ⟨by rw [hs0]; exact ⟨0, rfl⟩, by simp [Δ₃, hs0]; rcases hΔ1 with ⟨q, hq⟩; omega⟩⟩
private lemma simplest_cubic_irreducible_zmod2 (m : ℤ) :
    Irreducible ((X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]).map
      (Int.castRingHom (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by
    rw [(by monicity! : (X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]).Monic).natDegree_map,
      (by compute_degree! : (X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]).natDegree = 3)]
    decide) fun x hx ↦ zmod2_facts.2.2 x (m : ZMod 2)
      (by rw [← aeval_simplest_eq]; rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at hx)
private lemma simplest_cubic_padic3_root_iff (m : ℤ) :
    (∃ r : ℚ_[3], aeval r (X ^ 3 - C (3 * (m ^ 2 + 3 * m + 9)) * X +
        C (-(2 * m + 3) * (m ^ 2 + 3 * m + 9)) : ℤ[X]) = 0) ↔
      m % 243 = 39 ∨ m % 243 = 120 ∨ m % 243 = 201 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨h3z, h9z, -⟩ := zmod3_facts; obtain ⟨hs1, hs2, hs3, hs4⟩ := zmod3_simplest_facts
  rw [show (m % 243 = 39 ∨ m % 243 = 120 ∨ m % 243 = 201) ↔ m % 81 = 39 by omega]
  set D : ℤ := m ^ 2 + 3 * m + 9
  constructor
  · rintro ⟨r, hr⟩; obtain ⟨y, hy⟩ := cubic_root_pInt hr
    by_cases h3m : (3 : ℤ) ∣ m
    · obtain ⟨k, rfl⟩ := h3m; obtain ⟨z, rfl⟩ := pInt_dvd_zmod (y := y) (by
        have h := pInt_cubic_mod hy; simp only [D] at h; push_cast at h; simpa [h3z, h9z] using h)
      have hz := pInt_zero_mul (c := 27) (by decide)
        (x := z ^ 3 - ((3 * (k ^ 2 + k + 1) : ℤ) : ℤ_[3]) * z +
          ((-(2 * k + 1) * (k ^ 2 + k + 1) : ℤ) : ℤ_[3]))
        (by simp only [D] at hy; push_cast at hy ⊢; linear_combination hy)
      obtain ⟨w, hw⟩ := pInt_dvd_zmod (y := z - ((2 * k + 1 : ℤ) : ℤ_[3])) (by
        have h := pInt_cubic_mod hz; push_cast at h; simp only [h3z, zero_mul, sub_zero] at h
        rw [map_sub, map_intCast]; push_cast; exact hs3 (PadicInt.toZMod z) (k : ZMod 3) h)
      have h9 := pInt_zero_mul (c := 3) (by decide)
        (x := ((3 : ℤ_[3]) ^ 2) * (w ^ 3 + ((2 * k + 1 : ℤ) : ℤ_[3]) * w ^ 2 +
          ((k * (k + 1) : ℤ) : ℤ_[3]) * w) + ((-(2 * k + 1) : ℤ) : ℤ_[3])) (by
        rw [show z = ((2 * k + 1 : ℤ) : ℤ_[3]) + 3 * w by linear_combination hw] at hz
        push_cast at hz ⊢; linear_combination hz)
      obtain ⟨s, rfl⟩ : ∃ s : ℤ, k = 9 * s + 4 :=
        ⟨(k - 4) / 9, by have := pInt_pow_dvd (p := 3) (n := 2) h9; norm_num at this; omega⟩
      have hmod := pInt_zmod_cubic (p := 3) (c := 9) w (9 * (2 * s + 1)) ((9 * s + 4) * (9 * s + 5))
        (-(2 * s + 1)) (by decide) (by push_cast at h9 ⊢; linear_combination h9)
      push_cast at hmod; simp only [h9z, zero_mul, zero_add, add_zero] at hmod
      have := zmod_eq1_dvd (hs4 (PadicInt.toZMod w) (s : ZMod 3) hmod); omega
    · exfalso
      obtain ⟨w, hw⟩ := pInt_dvd_zmod (y := y - ((2 * m + 3 : ℤ) : ℤ_[3])) (by
        have h := pInt_cubic_mod hy; simp only [D] at h; push_cast at h
        simp only [h3z, h9z, zero_mul, add_zero, sub_zero] at h
        rw [map_sub, map_intCast]; push_cast; rw [h3z, add_zero]; exact hs1 _ _ h)
      have hmod := pInt_zmod_cubic (p := 3) (c := 27) w (2 * m + 3) (m ^ 2 + 3 * m) (-(2 * m + 3))
        (by decide) (by
          rw [show y = ((2 * m + 3 : ℤ) : ℤ_[3]) + 3 * w by linear_combination hw] at hy
          simp only [D] at hy; push_cast at hy ⊢; linear_combination hy)
      push_cast at hmod; simp only [h3z, zero_mul, add_zero] at hmod
      exact hs2 _ _ (fun hm0 ↦ h3m (dvd_of_zmod0 hm0)) hmod
  · intro hm81; obtain ⟨s, hs⟩ : ∃ s : ℤ, m = 27 * s + 12 := ⟨(m - 12) / 27, by omega⟩
    obtain ⟨w, hw⟩ := exists_padic_cubic (p := 3) 1 (9 * (2 * s + 1)) ((9 * s + 4) * (9 * s + 5))
      (-(2 * s + 1)) 0 (by simp; omega) (fun h3 ↦ by
        simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h3
        rcases Int.prime_three.dvd_or_dvd h3 with h1 | h2 <;> omega)
    exact ⟨3 * (((2 * (9 * s + 4) + 1 : ℤ) : ℚ_[3]) + 3 * w), by
      rw [aeval_cubic_eq]; simp only [D]; rw [hs]; push_cast at hw ⊢; linear_combination 729 * hw⟩

/-! ### Cubic `v_2(i(K))`, `v_3(i(K))`, `I(K)`, Llorente–Nart, pure cubics, and simplest cubics -/
variable {K : Type*} [Field K] [NumberField K]
private lemma card_le_sum_ef {p : ℕ} (hp : p.Prime)
    (S : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))) :
    S.card ≤ ∑ P ∈ S, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ :=
  (by simp : S.card = ∑ _P ∈ S, 1).trans_le (Finset.sum_le_sum fun P _ ↦ Nat.mul_pos
    (ramificationIdx_pos_of_mem_primesOver hp P.2) (inertiaDeg_pos_of_mem_primesOver hp P.2))
private lemma cubic_primesOver_card_le_and_split (hdeg : Module.finrank ℚ K = 3)
    {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ≤ 3 ∧
      (((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 3 →
        ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1) := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  have hsum := hdeg ▸ sum_ramification_inertia_nat (K := K) hp
  have hfc : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard =
      Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (Nat.card_coe_set_eq _).symm.trans Nat.card_eq_fintype_card
  refine ⟨by have := card_le_sum_ef (K := K) hp Finset.univ
             rwa [Finset.card_univ, ← hfc, hsum] at this, fun h3 P hP ↦ ?_⟩
  have hsplit := (Finset.add_sum_erase Finset.univ (fun Q : (Ideal.span {(p : ℤ)}).primesOver
    (𝓞 K) ↦ Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ) (Finset.mem_univ ⟨P, hP⟩)).trans hsum
  dsimp only at hsplit; have hrest := card_le_sum_ef (K := K) hp (Finset.univ.erase ⟨P, hP⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← hfc, h3] at hrest
  have := Nat.mul_pos (ramificationIdx_pos_of_mem_primesOver hp hP)
    (inertiaDeg_pos_of_mem_primesOver hp hP)
  exact mul_eq_one.mp (by omega)

/-- For a cubic field `K`, `v_2(i(K)) = 1` iff `2` has at least `2` prime ideals in `𝓞 K`. -/
theorem factorization_fieldPolyValGcd_cubic_two (hdeg : Module.finrank ℚ K = 3) :
    (fieldPolyValGcd K).factorization 2 =
      if 2 ≤ ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard then 1 else 0 := by
  classical
  have hp : Nat.Prime 2 := Nat.prime_two; have hpos := (fieldPolyValGcd_pos K).ne'
  let : Fintype ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  by_cases h2 : 2 ≤ ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard
  · simp only [h2, ↓reduceIte]
    have hge1 := (hp.dvd_iff_one_le_factorization hpos).mp
      ((prime_dvd_fieldPolyValGcd_iff_le_ncard_primesOver hp).mpr h2)
    have hlt2 : (fieldPolyValGcd K).factorization 2 < 2 := Nat.lt_of_not_ge fun hge2 ↦ by
      obtain ⟨θ, hθ⟩ := (prime_pow_dvd_fieldPolyValGcd_iff hp 2).mp
        ((hp.pow_dvd_iff_le_factorization hpos).mpr hge2)
      let S : Fin 2 → Finset ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) :=
        fun c ↦ Finset.univ.filter fun P ↦ ((c : ℕ) : 𝓞 K) - θ.1 ∈ P.1
      have hdisj : Disjoint (S 0) (S 1) := Finset.disjoint_left.mpr fun P h0 h1 ↦
        absurd ((intCast_mem_primesOver_iff P.2 1).mp (by
          simpa using P.1.sub_mem (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2))
          (by decide)
      have hsum_ef : ∑ P ∈ S 0, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ +
          ∑ P ∈ S 1, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ ≤ 3 := by
        rw [← Finset.sum_union hdisj, ← hdeg, ← sum_ramification_inertia_nat (K := K) hp]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      obtain ⟨c, hc⟩ : ∃ c : Fin 2, ∑ P ∈ S c, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ ≤ 1 := by
        by_contra h; push Not at h; have := h 0; have := h 1; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((card_le_sum_ef hp (S c)).trans hc) with h0 | h1
      · exact not_prime_dvd_elemPolyValGcd_of_empty_fiber hp θ.1 c (fun P hP hm ↦
          Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp h0) ⟨P, hP⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
          ((dvd_pow_self 2 (by decide : 2 ≠ 0)).trans hθ)
      · obtain ⟨P₀, hP₀⟩ := Finset.card_eq_one.mp h1
        have := Nat.mul_pos (ramificationIdx_pos_of_mem_primesOver hp P₀.2)
          (inertiaDeg_pos_of_mem_primesOver hp P₀.2)
        have hef1 : P₀.1.ramificationIdx ℤ * P₀.1.inertiaDeg ℤ = 1 := by
          rw [hP₀, Finset.sum_singleton] at hc; omega
        exact (hef1 ▸ not_pow_dvd_elemPolyValGcd_of_singleton hp θ.1 c P₀ fun Q hQ ↦
          Finset.mem_singleton.mp (hP₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ⟩)) hθ
    omega
  · simp only [h2, ↓reduceIte]; by_contra hne0
    exact h2 ((prime_dvd_fieldPolyValGcd_iff_le_ncard_primesOver hp).mp
      ((hp.dvd_iff_one_le_factorization hpos).mpr (Nat.pos_of_ne_zero hne0)))

/-- For a cubic field `K`, `v_3(i(K)) = 1` iff `3` splits completely (`r_3 = 3`) in `𝓞 K`. -/
theorem factorization_fieldPolyValGcd_cubic_three (hdeg : Module.finrank ℚ K = 3) :
    (fieldPolyValGcd K).factorization 3 =
      if ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 3 then 1 else 0 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  obtain ⟨hle3, hsplit⟩ := cubic_primesOver_card_le_and_split hdeg hp
  by_cases h3 : ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 3
  · simp only [h3, ↓reduceIte]
    exact factorization_fieldPolyValGcd_eq_of_card_eq_uniform hp h3 fun P hP ↦ by
      obtain ⟨he, hf⟩ := hsplit (by simpa using h3) P (by simpa using hP); rw [he, hf]
  · simp only [h3, ↓reduceIte]; by_contra hne0
    exact not_prime_dvd_fieldPolyValGcd_of_ncard_lt (K := K) hp
      (lt_of_le_of_ne (by simpa using hle3) (by simpa using h3))
      ((hp.dvd_iff_one_le_factorization (fieldPolyValGcd_pos K).ne').mpr (Nat.pos_of_ne_zero hne0))
private lemma cubic_fieldPolyValGcd_eq_pow (hdeg : Module.finrank ℚ K = 3) :
    fieldPolyValGcd K =
      2 ^ (fieldPolyValGcd K).factorization 2 * 3 ^ (fieldPolyValGcd K).factorization 3 :=
  (nat_eq_prod_subset (fieldPolyValGcd_pos K).ne' (s := {2, 3}) fun p hp ↦ by
    have hprime := Nat.prime_of_mem_primeFactors hp; have := hprime.two_le
    have : p ≤ 3 := by
      by_contra h; exact not_prime_dvd_fieldPolyValGcd_of_finrank_lt hprime (by omega)
        (Nat.dvd_of_mem_primeFactors hp)
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega).trans
      (Finset.prod_pair (by decide : (2 : ℕ) ≠ 3))
private lemma two_dvd_fieldIndex_cubic_iff (hdeg : Module.finrank ℚ K = 3) :
    2 ∣ fieldIndex K ↔ ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 3 := by
  classical
  have hp : Nat.Prime 2 := Nat.prime_two; have : Fact (Nat.Prime 2) := ⟨hp⟩
  let : Fintype ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  have hsum := hdeg ▸ sum_ramification_inertia_nat (K := K) hp
  have hfc : ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard =
      Fintype.card ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) :=
    (Nat.card_coe_set_eq _).symm.trans Nat.card_eq_fintype_card
  have hcard_d : ∀ d : ℕ, (primesOverOfInertiaDeg K 2 d).ncard = (Finset.univ.filter fun
      P : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K) ↦ P.1.inertiaDeg ℤ = d).card := fun d ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext P; simp [mem_primesOverOfInertiaDeg_iff (K := K) 2]
  have hN1 : (monicIrreduciblesOfDegree (ZMod 2) 1).ncard = 2 := by
    rw [Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_zmod]
  obtain ⟨hle3, hsplit⟩ := cubic_primesOver_card_le_and_split hdeg hp
  rw [prime_dvd_fieldIndex_iff (K := K) (p := 2)]
  constructor
  · rintro ⟨d, hlt⟩
    obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero
      (by omega : (primesOverOfInertiaDeg K 2 d).ncard ≠ 0)
    have hd_pos : 1 ≤ d := (mem_primesOverOfInertiaDeg_iff 2).mp hP ▸
      inertiaDeg_pos_of_mem_primesOver hp P.2
    have hmul : d * (primesOverOfInertiaDeg K 2 d).ncard ≤ 3 := by
      rw [hcard_d d, ← hsum]
      set S := Finset.univ.filter fun P : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K) ↦
        P.1.inertiaDeg ℤ = d
      exact (by rw [Finset.sum_const, smul_eq_mul, mul_comm] : d * S.card = ∑ _P ∈ S, d).trans_le
        ((Finset.sum_le_sum fun P hP ↦ (Finset.mem_filter.mp hP).2 ▸ Nat.le_mul_of_pos_left d
          (ramificationIdx_pos_of_mem_primesOver hp P.2)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _))
    have hd1 : d = 1 := by
      have := ncard_monicIrreduciblesOfDegree_two_two
      have := two_le_ncard_monicIrreduciblesOfDegree_two_three
      by_contra hne1; rcases (by omega : d = 2 ∨ d = 3 ∨ 4 ≤ d) with rfl | rfl | h4 <;> nlinarith
    subst hd1
    have : (primesOverOfInertiaDeg K 2 1).ncard ≤ ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard :=
      by rw [hcard_d 1, hfc]; exact Finset.card_le_univ _
    have : ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard ≤ 3 := by simpa using hle3
    omega
  · intro h3; refine ⟨1, ?_⟩
    rw [hN1, hcard_d 1, Finset.filter_eq_self.mpr fun P _ ↦
      (hsplit (by simpa using h3) P.1 P.2).2, Finset.card_univ]; omega
private lemma not_four_dvd_fieldIndex_cubic (hdeg : Module.finrank ℚ K = 3) :
    ¬ 4 ∣ fieldIndex K := by
  classical
  have hp : Nat.Prime 2 := Nat.prime_two; intro h4
  let U := (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)
  let : Fintype U := (finite_primesOver_nat (K := K) hp).fintype
  have h3 := (two_dvd_fieldIndex_cubic_iff hdeg).mp ((by decide : 2 ∣ 4).trans h4)
  have hsplit := (cubic_primesOver_card_le_and_split hdeg hp).2 (by simpa using h3)
  have hfc : Fintype.card U = 3 := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h3]
  let e := (Fintype.equivFin U).trans (finCongr hfc)
  let target : U → 𝓞 K := fun P ↦ if P = e.symm 0 then 0 else if P = e.symm 1 then 2 else 1
  obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj (fun P Q hne ↦
    (Ideal.isCoprime_iff_sup_eq.mpr ((isMaximal_of_mem_primesOver hp P.2).coprime_of_ne
      (isMaximal_of_mem_primesOver hp Q.2) (fun h ↦ hne (Subtype.ext h)))).pow_left.pow_right)
    (fun P ↦ Ideal.Quotient.mk (P.1 ^ 3) (target P))
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨θ, c, hc⟩ := exists_primitive_congruent β (by decide : 0 < 8)
  have hθ_cong : ∀ P : U, θ.1 - target P ∈ P.1 ^ 3 := fun P ↦ by
    have h1 : β - target P ∈ P.1 ^ 3 := by
      have hP := congrFun hy P; rwa [Ideal.quotientInfToPiQuotient_mk', Ideal.Quotient.eq] at hP
    have h2 : θ.1 - β ∈ P.1 ^ 3 := hc ▸ (P.1 ^ 3).mul_mem_right c
      ((show ((8 : ℕ) : 𝓞 K) = ((2 : ℕ) : 𝓞 K) ^ 3 by norm_num).symm ▸
        Ideal.pow_mem_pow (natCast_mem_of_mem_primesOver P.2) 3)
    simpa [sub_add_sub_cancel] using (P.1 ^ 3).add_mem h2 h1
  set f : ℤ[X] := charpolyInt θ.1; have hf_mon := charpolyInt_monic θ.1
  have hf_deg : f.natDegree = 3 := (charpolyInt_natDegree θ.1).trans hdeg
  have hf_c3 : f.coeff 3 = 1 := hf_deg ▸ hf_mon.leadingCoeff
  set c0 := f.coeff 0; set c1 := f.coeff 1; set c2 := f.coeff 2
  have hfe : ∀ a : ℤ, f.eval a = a ^ 3 + c2 * a ^ 2 + c1 * a + c0 := fun a ↦ by
    rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < 4)]
    simp [Finset.sum_range_succ, hf_c3, c0, c1, c2]; ring
  have h8 : ∀ (i : Fin 3) (a : ℤ), target (e.symm i) = (a : 𝓞 K) →
      ((a ^ 3 + c2 * a ^ 2 + c1 * a + c0 : ℤ) : ZMod 8) = 0 := fun i a ht ↦ by
    rw [← hfe a]; apply zmod_of_dvd; by_cases h0 : f.eval a = 0; · simp [h0]
    have hne : (a : 𝓞 K) ≠ θ.1 := fun heq ↦ h0 (by simp [f, charpolyInt_eval, heq])
    let P := e.symm i; let J := Ideal.span {(a : 𝓞 K) - θ.1}
    have hm := (mem_prime_pow_iff_le_multiplicity hp P.2 (sub_ne_zero.mpr hne) 3).mp
      (by simpa [neg_sub, P, ht] using (P.1 ^ 3).neg_mem (hθ_cong P))
    exact Int.ofNat_dvd_left.mpr (by simpa [show (2 : ℕ) ^ 3 = 8 by decide] using
      (hp.pow_dvd_iff_le_factorization (k := 3) (Int.natAbs_ne_zero.mpr h0)).mpr (by
        rw [show f.eval a = (charpolyInt θ.1).eval a from rfl,
          factorization_natAbs_charpolyInt_eval hp θ.1 hne]
        exact (by rw [(hsplit _ P.2).2, one_mul]; exact hm :
          3 ≤ P.1.inertiaDeg ℤ * multiplicity P.1 J).trans (Finset.single_le_sum (f := fun Q : U ↦
            Q.1.inertiaDeg ℤ * multiplicity Q.1 J) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))))
  have hc0z : (c0 : ZMod 8) = 0 := by simpa using h8 0 0 (by simp [target])
  have hsum1z : (8 : ZMod 8) + (c2 : ZMod 8) * 4 + (c1 : ZMod 8) * 2 = 0 := by
    simpa [hc0z] using h8 1 2 (by simp [target, e.symm.injective.ne (by decide : (1 : Fin 3) ≠ 0)])
  have hsum2z : 1 + (c2 : ZMod 8) + (c1 : ZMod 8) = 0 := by
    simpa [hc0z] using h8 2 1 (by simp [target, e.symm.injective.ne (by decide : (2 : Fin 3) ≠ 0),
      e.symm.injective.ne (by decide : (2 : Fin 3) ≠ 1)])
  have hdisc0 := zmod_of_dvd (n := 8) (m := f.discr) (by
    rw [show f.discr = (charpolyInt θ.1).discr from rfl, discr_charpolyInt_eq_index_sq_mul_discr θ]
    obtain ⟨t, ht⟩ := Int.natCast_dvd_natCast.mpr (h4.trans (fieldIndex_dvd_index θ))
    exact ⟨2 * t ^ 2 * NumberField.discr K, by norm_num at ht; rw [ht]; ring⟩)
  rw [Polynomial.discr_of_degree_eq_three
    (by rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]; rfl), hf_c3] at hdisc0
  push_cast at hdisc0; change _ = 0 at hdisc0
  simp only [show (f.coeff 0 : ZMod 8) = 0 from hc0z, mul_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero] at hdisc0
  exact zmod8_facts.2.2.2 (c1 : ZMod 8) (c2 : ZMod 8) hsum1z hsum2z hdisc0

/-- For any cubic number field `K`, `fieldIndex K = 1` or `fieldIndex K = 2`. -/
theorem cubic_fieldIndex_eq_one_or_two (hdeg : Module.finrank ℚ K = 3) :
    fieldIndex K = 1 ∨ fieldIndex K = 2 := by
  have hpos : fieldIndex K ≠ 0 := (fieldIndex_pos K).ne'
  have heq : fieldIndex K = 2 ^ (fieldIndex K).factorization 2 :=
    (nat_eq_prod_subset hpos (s := {2}) fun p hp ↦ by
      have hprime := Nat.prime_of_mem_primeFactors hp; have := hprime.two_le
      have := lt_finrank_of_dvd_fieldIndex hprime (Nat.dvd_of_mem_primeFactors hp)
      simp only [Finset.mem_singleton]; omega).trans (Finset.prod_singleton _ _)
  have hlt2 : (fieldIndex K).factorization 2 < 2 := Nat.lt_of_not_ge fun h ↦
    not_four_dvd_fieldIndex_cubic hdeg ((Nat.prime_two.pow_dvd_iff_le_factorization hpos).mpr h)
  rcases (by omega : (fieldIndex K).factorization 2 = 0 ∨ (fieldIndex K).factorization 2 = 1) with
    h | h <;> [left; right] <;> (rw [heq, h]; norm_num)
private lemma cubic_fieldIndex_eq_two_iff_ncard (hdeg : Module.finrank ℚ K = 3) :
    fieldIndex K = 2 ↔ ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 3 := by
  rw [← two_dvd_fieldIndex_cubic_iff hdeg]
  rcases cubic_fieldIndex_eq_one_or_two hdeg with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide

/-- **Llorente–Nart criterion**: for a cubic field `K` generated by a root `θ ∈ 𝓞 K` of
irreducible `X^3 - a X + b` minimal at `2`, `I(K) = 2` iff `a` is odd, `b` is even,
`s₂ = v₂(4 a^3 - 27 b^2)` is even, and `Δ₂ ≡ 1 (mod 8)`. -/
theorem cubic_fieldIndex_eq_two_iff {a b : ℤ} (hdeg : Module.finrank ℚ K = 3)
    (hirr : Irreducible ((X ^ 3 - C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ)))
    {θ : 𝓞 K} (hroot : aeval θ (X ^ 3 - C a * X + C b : ℤ[X]) = 0)
    (hmin2 : ¬ ((4 : ℤ) ∣ a ∧ (8 : ℤ) ∣ b)) :
    fieldIndex K = 2 ↔
      Odd a ∧ Even b ∧ Even (padicValInt 2 (4 * a ^ 3 - 27 * b ^ 2)) ∧
      ((4 * a ^ 3 - 27 * b ^ 2) / (2 : ℤ) ^ padicValInt 2 (4 * a ^ 3 - 27 * b ^ 2)) % 8 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; obtain ⟨hb0, hΔ0⟩ := cubic_b_and_disc_ne_zero hirr
  rw [cubic_fieldIndex_eq_two_iff_ncard hdeg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    (ncard_primesOver_cubic_iff_padic (p := 2) hdeg hirr hroot).2,
    cubic_has_padic2_root_iff hb0 hmin2, isSquare_padic_two hΔ0]
  set Δ : ℤ := 4 * a ^ 3 - 27 * b ^ 2; set s₂ := padicValInt 2 Δ; set Δ₂ := Δ / (2 : ℤ) ^ s₂
  constructor
  · rintro ⟨(⟨hva, hvb⟩ | hpar), hs2_ev, hΔ2_mod⟩
    · exfalso; obtain ⟨a1, b2, ha1, ha1_odd, hb2⟩ := unpack_val2_one_lt hva hvb
      have hΔ16 : Δ = 16 * (2 * a1 ^ 3 - 27 * b2 ^ 2) := by simp only [Δ]; rw [ha1, hb2]; ring
      by_cases hb2_even : (2 : ℤ) ∣ b2
      · obtain ⟨b3, rfl⟩ := hb2_even
        have : s₂ = 5 := val_eq_factor (p := 2) (k := 5) (q := a1 ^ 3 - 54 * b3 ^ 2)
          (by rw [hΔ16]; ring)
          (fun h ↦ ha1_odd (Int.prime_two.dvd_of_dvd_pow (by omega : (2 : ℤ) ∣ a1 ^ 3)))
        obtain ⟨t, ht⟩ := hs2_ev; omega
      · have hs4 : s₂ = 4 := val_eq_factor (p := 2) (k := 4)
          (q := 2 * a1 ^ 3 - 27 * b2 ^ 2) (by rw [hΔ16]; ring)
          (fun h ↦ hb2_even (Int.prime_two.dvd_of_dvd_pow (by omega : (2 : ℤ) ∣ b2 ^ 2)))
        have h2 : Δ₂ = 2 * a1 ^ 3 - 27 * b2 ^ 2 := by
          simp only [Δ₂, hs4, hΔ16, show (2 : ℤ) ^ 4 = 16 by decide]
          exact Int.mul_ediv_cancel_left _ (by decide)
        have h := zmod_of_dvd (n := 8) (m := 2 * a1 ^ 3 - 27 * b2 ^ 2 - 1) (by rw [← h2]; omega)
        push_cast at h; exact zmod8_facts.2.1 _ _ (zmod8_four_mul_ne hb2_even) h
    · have hne : a % 2 ≠ b % 2 := hpar
      by_cases ha_odd : a % 2 = 1
      · exact ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩, hs2_ev, hΔ2_mod⟩
      · exfalso
        have hs2_0 : s₂ = 0 := padicValInt.eq_zero_of_not_dvd fun ⟨t, ht⟩ ↦
          (by omega : ¬ (2 : ℤ) ∣ b) (Int.prime_two.dvd_of_dvd_pow (⟨2 * a ^ 3 - 13 * b ^ 2 - t,
            by simp only [Δ] at ht; push_cast at ht; linarith⟩ : (2 : ℤ) ∣ b ^ 2))
        rw [show Δ₂ = Δ by simp [Δ₂, hs2_0]] at hΔ2_mod; obtain ⟨a1, ha1⟩ : (2 : ℤ) ∣ a := by omega
        have h8 := zmod_of_dvd (n := 8) (m := 4 * (2 * a1) ^ 3 - 27 * b ^ 2 - 1)
          (by rw [← ha1]; simp only [Δ] at hΔ2_mod; omega)
        push_cast at h8; exact zmod8_facts.2.2.1 (a1 : ZMod 8) (b : ZMod 8) h8
  · rintro ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, hs2_ev, hΔ2_mod⟩
    exact ⟨Or.inr (by change ¬ (a % 2 = b % 2); omega), hs2_ev, hΔ2_mod⟩

/-- For a cubic field `K` generated by a root `θ ∈ 𝓞 K` of irreducible `X^3 - a X + b` minimal at
`2` and `3`, `i(K) = 2 ^ α * 3 ^ β` with exact exponents `α, β ∈ {0, 1}`. -/
theorem cubic_fieldPolyValGcd {a b : ℤ} (hdeg : Module.finrank ℚ K = 3)
    (hirr : Irreducible ((X ^ 3 - C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ)))
    {θ : 𝓞 K} (hroot : aeval θ (X ^ 3 - C a * X + C b : ℤ[X]) = 0)
    (hmin2 : ¬ ((4 : ℤ) ∣ a ∧ (8 : ℤ) ∣ b)) (hmin3 : ¬ ((9 : ℤ) ∣ a ∧ (27 : ℤ) ∣ b)) :
    let Δ := 4 * a ^ 3 - 27 * b ^ 2
    let s₃ := padicValInt 3 Δ
    let Δ₃ := Δ / (3 : ℤ) ^ s₃
    fieldPolyValGcd K =
      2 ^ (if (padicValInt 2 a = 1 ∧ 1 < padicValInt 2 b) ∨ ¬ (a ≡ b [ZMOD 2]) then 1 else 0) *
      3 ^ (if (a ≡ 3 [ZMOD 9] ∧ b ^ 2 ≡ a + 1 [ZMOD 27] ∧ 6 < s₃ ∧ Even s₃ ∧ Δ₃ % 3 = 1) ∨
              (a ≡ 1 [ZMOD 3] ∧ (3 : ℤ) ∣ b) then 1 else 0) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hb0, hΔ0⟩ := cubic_b_and_disc_ne_zero hirr
  have h2iff : 2 ≤ ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard ↔ _ :=
    (ncard_primesOver_cubic_iff_padic (p := 2) hdeg hirr hroot).1.trans
      (cubic_has_padic2_root_iff hb0 hmin2)
  have h3iff : ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 3 ↔ _ :=
    (ncard_primesOver_cubic_iff_padic (p := 3) hdeg hirr hroot).2.trans
      (cubic_splits_padic3_iff hΔ0 hmin3)
  rw [cubic_fieldPolyValGcd_eq_pow hdeg, factorization_fieldPolyValGcd_cubic_two hdeg,
    factorization_fieldPolyValGcd_cubic_three hdeg]; simp only [h2iff, h3iff]

/-- For a pure cubic field `K` generated by `θ^3 = d` with cube-free `d` and `X^3 - d` irreducible
over `ℚ`, `i(K) = 2` if `d` is odd and `1` if `d` is even, and `I(K) = 1`. -/
theorem pure_cubic_fieldPolyValGcd {d : ℤ} (hdeg : Module.finrank ℚ K = 3)
    (hirr : Irreducible ((X ^ 3 - C d : ℤ[X]).map (Int.castRingHom ℚ)))
    (hcubefree : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ d)
    {θ : 𝓞 K} (hroot : θ ^ 3 = (d : 𝓞 K)) :
    fieldPolyValGcd K = (if Odd d then 2 else 1) ∧ fieldIndex K = 1 := by
  have hp : (X ^ 3 - C (0 : ℤ) * X + C (-d) : ℤ[X]) = X ^ 3 - C d := by simp [sub_eq_add_neg]
  have hroot' : aeval θ (X ^ 3 - C (0 : ℤ) * X + C (-d) : ℤ[X]) = 0 := by rw [hp]; simp [hroot]
  have hmin2 : ¬ ((4 : ℤ) ∣ (0 : ℤ) ∧ (8 : ℤ) ∣ (-d)) := fun ⟨_, h8⟩ ↦
    hcubefree 2 Nat.prime_two (by simpa [show (2 : ℤ) ^ 3 = 8 by decide] using dvd_neg.mp h8)
  have hmin3 : ¬ ((9 : ℤ) ∣ (0 : ℤ) ∧ (27 : ℤ) ∣ (-d)) := fun ⟨_, h27⟩ ↦
    hcubefree 3 Nat.prime_three (by simpa [show (3 : ℤ) ^ 3 = 27 by decide] using dvd_neg.mp h27)
  have h5 := cubic_fieldPolyValGcd hdeg (hp.symm ▸ hirr) hroot' hmin2 hmin3
  refine ⟨?_, (cubic_fieldIndex_eq_one_or_two hdeg).resolve_right fun h2 ↦
    Int.not_odd_zero ((cubic_fieldIndex_eq_two_iff hdeg (hp.symm ▸ hirr) hroot' hmin2).mp h2).1⟩
  dsimp only at h5; rw [h5]
  simp only [show ((padicValInt 2 (0 : ℤ) = 1 ∧ 1 < padicValInt 2 (-d)) ∨
      ¬ ((0 : ℤ) ≡ -d [ZMOD 2])) ↔ Odd d by
    simp only [padicValInt.zero, zero_ne_one, false_and, false_or]
    exact ⟨fun h ↦ ⟨d / 2, by change ¬ ((0 : ℤ) % 2 = (-d) % 2) at h; omega⟩,
      fun ⟨k, hk⟩ ↦ by change ¬ ((0 : ℤ) % 2 = (-d) % 2); omega⟩]
  split_ifs with h1 h2 h2 <;>
    first | (exfalso; rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> revert h <;> decide) | norm_num

/-- For a simplest cubic field `K = L_m` generated by a root of `X^3 - m X^2 - (m + 3) X - 1`,
`I(K) = 1`, and `i(K) = 3` if `m ≡ 39, 120, 201 (mod 243)` and `1` otherwise. -/
theorem simplest_cubic_fieldIndex_and_fieldPolyValGcd (m : ℤ) (hdeg : Module.finrank ℚ K = 3)
    {θ : 𝓞 K} (hroot : aeval θ (X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1 : ℤ[X]) = 0) :
    fieldIndex K = 1 ∧
      fieldPolyValGcd K =
        if m % 243 = 39 ∨ m % 243 = 120 ∨ m % 243 = 201 then 3 else 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set l : ℤ[X] := X ^ 3 - C m * X ^ 2 - C (m + 3) * X - 1
  have hl_mon : l.Monic := by dsimp only [l]; monicity!
  have hl_deg : l.natDegree = Module.finrank ℚ K := by rw [hdeg]; dsimp only [l]; compute_degree!
  have h2_inert : ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 1 :=
    (ncard_primesOver_eq_one_of_irreducible_zmod (p := 2) hl_mon hl_deg
      (simplest_cubic_irreducible_zmod2 m) hroot).1
  refine ⟨(cubic_fieldIndex_eq_one_or_two hdeg).resolve_right fun h2 ↦ by
    have := (cubic_fieldIndex_eq_two_iff_ncard hdeg).mp h2; omega, ?_⟩
  set D : ℤ := m ^ 2 + 3 * m + 9; set g : ℤ[X] := X ^ 3 - C (3 * D) * X + C (-(2 * m + 3) * D)
  have hφ_root : aeval (3 * θ - (m : 𝓞 K)) g = 0 := by
    rw [aeval_simplest_eq] at hroot; rw [aeval_cubic_eq]; simp only [D]; push_cast
    linear_combination 27 * hroot
  have hg_irrQ : Irreducible (g.map (Int.castRingHom ℚ)) := by
    refine Polynomial.Monic.irreducible_map_of_natDegree_eq_three
      (by dsimp only [g]; monicity!) (by dsimp only [g]; compute_degree!) fun y hy ↦
      not_root_irr_cubic hl_mon (by rw [hl_deg, hdeg])
        ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
          hl_mon.isPrimitive).mp (Polynomial.Monic.irreducible_of_irreducible_map
            (Int.castRingHom (ZMod 2)) l hl_mon (simplest_cubic_irreducible_zmod2 m)))
        (((y : ℚ) + m) / 3) ?_
    have hyq : ((y ^ 3 - (3 * D) * y + (-(2 * m + 3) * D) : ℤ) : ℚ) = 0 := by
      exact_mod_cast (by simpa [g] using hy : y ^ 3 - (3 * D) * y + (-(2 * m + 3) * D) = 0)
    simp only [D] at hyq; push_cast at hyq; rw [aeval_simplest_eq]; linear_combination hyq / 27
  have hdisc_sq : IsSquare ((4 * (3 * D) ^ 3 - 27 * (-(2 * m + 3) * D) ^ 2 : ℤ) : ℚ_[3]) :=
    ⟨(27 * D : ℚ_[3]), by exact_mod_cast (show 4 * (3 * D) ^ 3 - 27 * (-(2 * m + 3) * D) ^ 2 =
      (27 * D) * (27 * D) by simp only [D]; ring)⟩
  have hr3 : ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 3 ↔ _ :=
    (ncard_primesOver_cubic_iff_padic (p := 3) hdeg hg_irrQ hφ_root).2.trans
      ((and_iff_left hdisc_sq).trans (simplest_cubic_padic3_root_iff m))
  rw [cubic_fieldPolyValGcd_eq_pow hdeg, factorization_fieldPolyValGcd_cubic_two hdeg,
    factorization_fieldPolyValGcd_cubic_three hdeg, h2_inert]
  simp only [hr3, show ¬ (2 ≤ 1) by decide, ↓reduceIte]; split_ifs <;> norm_num

private lemma zmod3_witness_ne_zero : ∀ y : ZMod 3, y ^ 3 - y + 2 ≠ 0 := by decide

private lemma exists_cubic_adjoinRoot {f : ℤ[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = 3)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Module.finrank ℚ K = 3 ∧ aeval θ f = 0 := by
  have : Fact (Irreducible (f.map (Int.castRingHom ℚ))) := ⟨hf_irr⟩
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let K : Type := AdjoinRoot fQ
  have hdeg : Module.finrank ℚ K = 3 := by
    rw [(AdjoinRoot.powerBasis hf_irr.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, hf_mon.natDegree_map, hf_deg]
  have hα_eval : f.eval₂ (algebraMap ℤ K) (AdjoinRoot.root fQ) = 0 := by
    rw [RingHom.ext_int (algebraMap ℤ K) ((AdjoinRoot.of fQ).comp (Int.castRingHom ℚ)),
      ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root fQ
  let θ : 𝓞 K := ⟨AdjoinRoot.root fQ, ⟨f, hf_mon, hα_eval⟩⟩
  have hroot : aeval θ f = 0 := NumberField.RingOfIntegers.coe_injective (by
    simpa [θ, Polynomial.aeval_def] using
      (Polynomial.aeval_algebraMap_apply K θ f).symm.trans hα_eval)
  exact ⟨K, inferInstance, inferInstance, θ, hdeg, hroot⟩

/-- Unconditional non-vacuity witness for `cubic_fieldIndex_eq_two_iff` and
`cubic_fieldPolyValGcd` via `K = ℚ[X]/(X^3 - X + 2)`. -/
theorem cubic_hypotheses_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Module.finrank ℚ K = 3 ∧
      Irreducible ((X ^ 3 - C 1 * X + C 2 : ℤ[X]).map (Int.castRingHom ℚ)) ∧
      aeval θ (X ^ 3 - C 1 * X + C 2 : ℤ[X]) = 0 ∧
      ¬ ((4 : ℤ) ∣ 1 ∧ (8 : ℤ) ∣ 2) ∧
      ¬ ((9 : ℤ) ∣ 1 ∧ (27 : ℤ) ∣ 2) ∧
      fieldPolyValGcd K = 2 ∧ fieldIndex K = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f : ℤ[X] := X ^ 3 - C 1 * X + C 2
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hf_irr3 : Irreducible (f.map (Int.castRingHom (ZMod 3))) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hf_mon.natDegree_map, hf_deg]; decide) fun x hx ↦ ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hx
    exact zmod3_witness_ne_zero x (by simpa [f] using hx)
  have hf_irrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hf_mon.isPrimitive).mp (Polynomial.Monic.irreducible_of_irreducible_map
        (Int.castRingHom (ZMod 3)) f hf_mon hf_irr3)
  obtain ⟨K, _, _, θ, hdeg, hroot⟩ := exists_cubic_adjoinRoot hf_mon hf_deg hf_irrQ
  have hmin2 : ¬ ((4 : ℤ) ∣ 1 ∧ (8 : ℤ) ∣ 2) := by decide
  have hmin3 : ¬ ((9 : ℤ) ∣ 1 ∧ (27 : ℤ) ∣ 2) := by decide
  have hpoly : fieldPolyValGcd K = 2 := by
    have h := cubic_fieldPolyValGcd hdeg hf_irrQ hroot hmin2 hmin3
    dsimp only at h
    split_ifs at h with h2 h3
    · exfalso; rcases h3 with ⟨h19, -⟩ | ⟨-, h32⟩
      · exact absurd h19 (by decide)
      · exact absurd h32 (by decide)
    · norm_num at h; exact h
    · exfalso; exact h2 (Or.inr (by decide))
    · exfalso; exact h2 (Or.inr (by decide))
  have hidx : fieldIndex K = 1 := by
    refine (cubic_fieldIndex_eq_one_or_two hdeg).resolve_right fun h2 ↦ ?_
    obtain ⟨-, -, hs2, -⟩ := (cubic_fieldIndex_eq_two_iff hdeg hf_irrQ hroot hmin2).mp h2
    have hval : padicValInt 2 (4 * (1 : ℤ) ^ 3 - 27 * (2 : ℤ) ^ 2) = 3 :=
      val_eq_factor (p := 2) (k := 3) (q := -13) (by decide) (by decide)
    rw [hval] at hs2
    exact absurd hs2 (by decide)
  exact ⟨K, inferInstance, inferInstance, θ, hdeg, hf_irrQ, hroot, hmin2, hmin3, hpoly, hidx⟩

/-- Unconditional non-vacuity witness for the `fieldIndex K = 2` case of
`cubic_fieldIndex_eq_two_iff` via `K = ℚ[X]/(X^3 - X - 8)`. -/
theorem cubic_fieldIndex_eq_two_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Module.finrank ℚ K = 3 ∧
      Irreducible ((X ^ 3 - C 1 * X + C (-8) : ℤ[X]).map (Int.castRingHom ℚ)) ∧
      aeval θ (X ^ 3 - C 1 * X + C (-8) : ℤ[X]) = 0 ∧
      ¬ ((4 : ℤ) ∣ 1 ∧ (8 : ℤ) ∣ (-8)) ∧
      fieldIndex K = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : ℤ[X] := X ^ 3 - C 1 * X + C (-8)
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hf_irr3 : Irreducible (f.map (Int.castRingHom (ZMod 3))) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hf_mon.natDegree_map, hf_deg]; decide) fun x hx ↦ ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hx
    exact (by decide : ∀ y : ZMod 3, y ^ 3 - y + (-8 : ZMod 3) ≠ 0) x
      (by simpa [f, sub_eq_add_neg] using hx)
  have hf_irrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hf_mon.isPrimitive).mp (Polynomial.Monic.irreducible_of_irreducible_map
        (Int.castRingHom (ZMod 3)) f hf_mon hf_irr3)
  obtain ⟨K, _, _, θ, hdeg, hroot⟩ := exists_cubic_adjoinRoot hf_mon hf_deg hf_irrQ
  have hmin2 : ¬ ((4 : ℤ) ∣ 1 ∧ (8 : ℤ) ∣ (-8)) := by decide
  have hidx : fieldIndex K = 2 := by
    have hval : padicValInt 2 (4 * (1 : ℤ) ^ 3 - 27 * (-8 : ℤ) ^ 2) = 2 :=
      val_eq_factor (p := 2) (k := 2) (q := -431) (by decide) (by decide)
    refine (cubic_fieldIndex_eq_two_iff hdeg hf_irrQ hroot hmin2).mpr
      ⟨by decide, by decide, ?_, ?_⟩ <;> rw [hval] <;> decide
  exact ⟨K, inferInstance, inferInstance, θ, hdeg, hf_irrQ, hroot, hmin2, hidx⟩

/-- Unconditional non-vacuity witness for `pure_cubic_fieldPolyValGcd` via
`K = ℚ[X]/(X^3 - 2)`. -/
theorem pure_cubic_hypotheses_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Module.finrank ℚ K = 3 ∧
      Irreducible ((X ^ 3 - C 2 : ℤ[X]).map (Int.castRingHom ℚ)) ∧
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 2) ∧
      θ ^ 3 = (2 : 𝓞 K) ∧
      fieldPolyValGcd K = 1 ∧ fieldIndex K = 1 := by
  let f : ℤ[X] := X ^ 3 - C 2
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hf_irrZ : Irreducible f := by
    refine Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
      ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
        (Nat.prime_iff_prime_int.mp Nat.prime_two))
      (by rw [hf_mon.leadingCoeff, Ideal.mem_span_singleton]; decide)
      (fun n hn ↦ ?_)
      (by rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]; decide)
      (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          simp only [f, coeff_sub, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
            coeff_C_zero, zero_sub]
          decide)
      hf_mon.isPrimitive
    rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg, Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · exact ⟨-1, by simp [f]⟩
    · simp [f]
    · simp [f]
  have hf_irrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hf_mon.isPrimitive).mp hf_irrZ
  obtain ⟨K, _, _, θ, hdeg, hroot_aeval⟩ := exists_cubic_adjoinRoot hf_mon hf_deg hf_irrQ
  have hroot : θ ^ 3 = (2 : 𝓞 K) :=
    sub_eq_zero.mp (by simpa [f, map_ofNat] using hroot_aeval)
  have hcubefree : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 2 := fun p hp hdvd ↦ by
    have h1 : p ^ 3 ≤ 2 := Nat.le_of_dvd (by decide) (by exact_mod_cast hdvd)
    have h2 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    omega
  have hres : fieldPolyValGcd K = 1 ∧ fieldIndex K = 1 := by
    have h := pure_cubic_fieldPolyValGcd (d := 2) hdeg hf_irrQ hcubefree
      (by simpa using hroot)
    simpa [show ¬ Odd (2 : ℤ) by decide] using h
  exact ⟨K, inferInstance, inferInstance, θ, hdeg, hf_irrQ, hcubefree, hroot, hres⟩

/-- Unconditional non-vacuity witness for `simplest_cubic_fieldIndex_and_fieldPolyValGcd`
via `K = ℚ[X]/(X^3 - 39 X^2 - 42 X - 1)`. -/
theorem simplest_cubic_hypotheses_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      Module.finrank ℚ K = 3 ∧
      aeval θ (X ^ 3 - C 39 * X ^ 2 - C (39 + 3) * X - 1 : ℤ[X]) = 0 ∧
      fieldIndex K = 1 ∧ fieldPolyValGcd K = 3 := by
  let f : ℤ[X] := X ^ 3 - C 39 * X ^ 2 - C (39 + 3) * X - 1
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hf_irrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hf_mon.isPrimitive).mp (Polynomial.Monic.irreducible_of_irreducible_map
        (Int.castRingHom (ZMod 2)) f hf_mon (simplest_cubic_irreducible_zmod2 39))
  obtain ⟨K, _, _, θ, hdeg, hroot⟩ := exists_cubic_adjoinRoot hf_mon hf_deg hf_irrQ
  have hres : fieldIndex K = 1 ∧ fieldPolyValGcd K = 3 := by
    simpa using simplest_cubic_fieldIndex_and_fieldPolyValGcd 39 hdeg hroot
  exact ⟨K, inferInstance, inferInstance, θ, hdeg, hroot, hres⟩

end Papers.arxiv_1801_02231
