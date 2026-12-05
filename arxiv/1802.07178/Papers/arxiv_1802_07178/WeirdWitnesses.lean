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

public import PaperLib.NumberTheory.ArithmeticFunction.PrimitiveWeird
public import Papers.arxiv_1802_07178.Structure

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Certified Primality and Primitive Weird Number Witnesses

Pure kernel-checked Lucas/Pratt and `(N + 1)` primality certificates, structural
primitive-abundant and weirdness checkers on prime-power lists, and certified `PrimitiveWeird`
proofs for Tables 3, 5, and 6 (including the 2-square odd PWN `w_two_sq`) of Amato, Hasler, Melfi,
and Parton, *Primitive abundant and weird numbers with many prime factors*, `arXiv:1802.07178v2`.

## Main declarations

- Modular exponentiation & Lucas/Pratt primality: `powMod`, `checkLucasCert`,
  `prime_of_checkLucasCert`.
- Quadratic-extension `(N + 1)` primality: `quadPowMod`, `checkQuad210`, `checkNAddOneCert`,
  `prime_of_n_add_one_cert`, `prime_of_checkNAddOneCert`.
- Structural PAN/PWN verification: `primePowProd`, `sigmaPow`, `sigmaPowList`,
  `sigma_one_primePowProd`, `checkPrimitiveAbundant`, `primitiveAbundant_of_check`,
  `checkWeirdSplit`.
- Certified primes & witnesses: `prime_97919`, `prime_563915507`, `prime_563915519`, `prime_p9`,
  `w_ex6`, `w_t4_7`, `w_t5_1`, `w_t5_2`, `w_t5_3`, `w_t5_4`, `w_t5_5`, `w_two_sq`, and their
  `PrimitiveWeird` proofs (`primitiveWeird_70`, `primitiveWeird_836`, `primitiveWeird_17272`,
  `primitiveWeird_5830`, `primitiveWeird_w_ex6`, `primitiveWeird_w_t4_7`, `primitiveWeird_w_t5_1`
  through `primitiveWeird_w_t5_5`, `primitiveWeird_w_two_sq`).

## Source correspondence

`main.tex` (`arXiv:1802.07178v2`, Section 4):
- Table 3 representatives: `primitiveWeird_70`, `primitiveWeird_836`, `primitiveWeird_17272`,
  `primitiveWeird_5830`, `primitiveWeird_w_ex6`, `primitiveWeird_w_t4_7`.
- Table 5 complete $\Omega = 7$ list (lines 909–913): `primitiveWeird_w_t5_1`,
  `primitiveWeird_w_t5_2`, `primitiveWeird_w_t5_3`, `primitiveWeird_w_t5_4`,
  `primitiveWeird_w_t5_5`.
- Section 4.2 & Table 6 2-square odd PWN (lines 938–944, 953): `w_two_sq`,
  `primitiveWeird_w_two_sq`.
-/

public section

namespace Papers.arxiv_1802_07178

open Finset Nat
open scoped ArithmeticFunction.sigma

section FastLucasAndPratt

/-- One right-to-left binary step modulo `n` updating `(r, a)`. -/
@[expose] def powBitStep (n bit : ℕ) (ra : ℕ × ℕ) : ℕ × ℕ :=
  (if bit = 0 then ra.1 else (ra.1 * ra.2) % n, (ra.2 * ra.2) % n)
/-- Four consecutive binary steps for exponent `e` modulo `n`. -/
@[expose] def powNibble (n e : ℕ) (ra : ℕ × ℕ) : ℕ × ℕ :=
  let ra1 := powBitStep n (e % 2) ra; let e1 := e / 2
  let ra2 := powBitStep n (e1 % 2) ra1; let e2 := e1 / 2
  powBitStep n ((e2 / 2) % 2) (powBitStep n (e2 % 2) ra2)
/-- Base-16 tail-recursive modular exponentiation accumulator in pure `ℕ`. -/
@[expose] def powAcc : ℕ → ℕ → ℕ → ℕ × ℕ → ℕ
  | 0, _, _, ra => ra.1
  | fuel + 1, e, n, ra =>
    if e = 0 then ra.1 else
      let ra' := powNibble n e ra
      if Nat.ble 0 ra'.1 && Nat.ble 0 ra'.2 then powAcc fuel (e / 16) n ra' else ra'.1
/-- Modular exponentiation `a ^ e mod n` for exponents `e < 16 ^ 28`. -/
@[expose] def powMod (a e n : ℕ) : ℕ := powAcc 28 e n (1, a % n) % n
/-- Definitional unfolding of `powMod`. -/
theorem powMod_def (a e n : ℕ) : powMod a e n = powAcc 28 e n (1, a % n) % n := rfl

private theorem zmod_powBitStep {n : ℕ} (x : ℕ) (ra : ℕ × ℕ) :
    (((powBitStep n (x % 2) ra).1 : ℕ) : ZMod n) *
      (((powBitStep n (x % 2) ra).2 : ℕ) : ZMod n) ^ (x / 2) =
      (ra.1 : ZMod n) * (ra.2 : ZMod n) ^ x := by
  dsimp [powBitStep]; by_cases h : x % 2 = 0
  · simp only [h, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
    rw [← pow_two, ← pow_mul, show 2 * (x / 2) = x by omega]
  · simp only [show x % 2 = 1 by omega, ↓reduceIte, one_ne_zero, ZMod.natCast_mod, Nat.cast_mul]
    rw [mul_assoc, ← pow_two, ← pow_mul, ← _root_.pow_succ', show 2 * (x / 2) + 1 = x by omega]

private theorem zmod_powNibble {n : ℕ} (e : ℕ) (ra : ℕ × ℕ) :
    (((powNibble n e ra).1 : ℕ) : ZMod n) * (((powNibble n e ra).2 : ℕ) : ZMod n) ^ (e / 16) =
      (ra.1 : ZMod n) * (ra.2 : ZMod n) ^ e := by
  have h1 := zmod_powBitStep (n := n) e ra
  have h2 := zmod_powBitStep (n := n) (e / 2) (powBitStep n (e % 2) ra)
  have h3 := zmod_powBitStep (n := n) ((e / 2) / 2)
    (powBitStep n ((e / 2) % 2) (powBitStep n (e % 2) ra))
  have h4 := zmod_powBitStep (n := n) (((e / 2) / 2) / 2)
    (powBitStep n (((e / 2) / 2) % 2) (powBitStep n ((e / 2) % 2) (powBitStep n (e % 2) ra)))
  dsimp [powNibble]; rw [show e / 16 = (((e / 2) / 2) / 2) / 2 by omega, h4, h3, h2, h1]

private theorem zmod_powAcc {n : ℕ} : ∀ fuel e : ℕ, e < 16 ^ fuel → ∀ ra : ℕ × ℕ,
    ((powAcc fuel e n ra : ℕ) : ZMod n) = (ra.1 : ZMod n) * (ra.2 : ZMod n) ^ e
  | 0, e, he, _ => by obtain rfl : e = 0 := by omega
                      simp [powAcc]
  | fuel + 1, e, he, ra => by
    by_cases h0 : e = 0
    · subst h0; simp [powAcc]
    · have hble : ∀ k : ℕ, Nat.ble 0 k = true := fun k ↦ by cases k <;> rfl
      simp only [powAcc, h0, ↓reduceIte, hble, Bool.and_self]
      rw [zmod_powAcc fuel (e / 16) (Nat.div_lt_of_lt_mul (_root_.pow_succ' 16 fuel ▸ he)),
        zmod_powNibble e]

private theorem zmod_natCast_powMod (a e n : ℕ) (he : e < 16 ^ 28) :
    ((powMod a e n : ℕ) : ZMod n) = (a : ZMod n) ^ e := by
  rw [powMod_def, ZMod.natCast_mod, zmod_powAcc 28 e he]; simp [ZMod.natCast_mod]

private theorem mem_fst_of_prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {qs : List (ℕ × ℕ)}, (∀ x ∈ qs, x.1.Prime) →
      q ∣ (qs.map (fun x ↦ x.1 ^ x.2)).prod → ∃ x ∈ qs, x.1 = q
  | [], _, h => absurd h (Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt)
  | (r, e) :: rest, hpr, h => by
    rcases hq.dvd_mul.mp (by simpa using h) with hr | hrest
    · exact ⟨(r, e), List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hq
        (hpr _ List.mem_cons_self)).mp (hq.dvd_of_dvd_pow hr)).symm⟩
    · obtain ⟨x, hx, hxq⟩ := mem_fst_of_prime_dvd_list_prod hq
        (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy)) hrest
      exact ⟨x, List.mem_cons_of_mem _ hx, hxq⟩

/-- Boolean Lucas/Pratt primality checker suitable for `rfl`-based verification. -/
@[expose] def checkLucasCert (p a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  1 < p && p - 1 < 16 ^ 28 && (qs.map (fun x ↦ x.1 ^ x.2)).prod == p - 1 &&
  powMod a (p - 1) p == 1 && qs.all (fun x ↦ powMod a ((p - 1) / x.1) p != 1)

/-- Primality from `checkLucasCert` and primality of the listed factors of `p - 1`. -/
theorem prime_of_checkLucasCert {p : ℕ} (a : ℕ) (qs : List (ℕ × ℕ))
    (hcert : checkLucasCert p a qs = true) (hprimes : qs.Forall fun x ↦ x.1.Prime) : p.Prime := by
  simp only [checkLucasCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at hcert
  rcases hcert with ⟨⟨⟨⟨hp1, hbound⟩, hprod⟩, ha⟩, hd⟩
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (a : ZMod p)
    (by rw [← zmod_natCast_powMod a (p - 1) p hbound, ha, Nat.cast_one]) fun q hq hqd heq ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_fst_of_prime_dvd_list_prod hq
    (List.forall_iff_forall_mem.mp hprimes) (hprod ▸ hqd)
  have hcast : ((powMod a ((p - 1) / x.1) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [zmod_natCast_powMod a _ p (lt_of_le_of_lt (Nat.div_le_self _ _) hbound), heq,
      Nat.cast_one]
  have hval := congr_arg ZMod.val hcast
  have hlt : powMod a ((p - 1) / x.1) p < p := Nat.mod_lt _ (by omega)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] at hval
  exact hd x hx hval

end FastLucasAndPratt

section FastNAddOnePrimality

open scoped QuadraticAlgebra

/-- Multiplication in `ℤ[√D] / (N)` represented on `ℕ × ℕ`. -/
@[expose] def quadMulMod (u v : ℕ × ℕ) (D N : ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + D * u.2 * v.2) % N, (u.1 * v.2 + u.2 * v.1) % N)
/-- Right-to-left binary exponentiation accumulator in `ℤ[√D] / (N)`. -/
@[expose] def quadPowLoop : ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ)
  | 0, _, _, _, ra => ra
  | fuel + 1, D, e, N, ra => if e = 0 then ra else
    quadPowLoop fuel D (e / 2) N
      (if e % 2 = 0 then ra.1 else quadMulMod ra.1 ra.2 D N, quadMulMod ra.2 ra.2 D N)
/-- Fast binary exponentiation of `(a, b)` to `e < 2 ^ 210` in `ℤ[√D] / (N)`. -/
@[expose] def quadPowMod (a b D e N : ℕ) : ℕ × ℕ :=
  (quadPowLoop 210 D e N ((1 % N, 0), (a % N, b % N))).1
/-- Three-stage (`70 + 70 + 70` bit) chunked verifier for `quadPowMod a b D e N = res`. -/
@[expose] def checkQuad210 (a b D e N : ℕ) (m1 m2 : (ℕ × ℕ) × (ℕ × ℕ)) (res : ℕ × ℕ) : Bool :=
  quadPowLoop 70 D e N ((1 % N, 0), (a % N, b % N)) == m1 &&
  quadPowLoop 70 D (e / 2 ^ 70) N m1 == m2 && (quadPowLoop 70 D (e / 2 ^ 140) N m2).1 == res

private theorem quadPowLoop_add (k l D e N : ℕ) : ∀ ra : (ℕ × ℕ) × (ℕ × ℕ),
    quadPowLoop (k + l) D e N ra = quadPowLoop l D (e / 2 ^ k) N (quadPowLoop k D e N ra) := by
  induction k generalizing e with
  | zero => intro ra; simp [quadPowLoop]
  | succ k ih =>
    intro ra; rw [Nat.succ_add]; by_cases h0 : e = 0
    · subst h0; have hloop : ∀ m r, quadPowLoop m D 0 N r = r := fun m r ↦ by
        cases m <;> simp [quadPowLoop]
      simp [quadPowLoop, Nat.zero_div, hloop]
    · simp only [quadPowLoop, h0, ↓reduceIte]
      rw [ih (e / 2) _, Nat.div_div_eq_div_mul, ← _root_.pow_succ']

private theorem quadPowMod_eq_of_checkQuad210 {a b D e N : ℕ} {m1 m2 : (ℕ × ℕ) × (ℕ × ℕ)}
    {res : ℕ × ℕ} (h : checkQuad210 a b D e N m1 m2 res = true) : quadPowMod a b D e N = res := by
  simp only [checkQuad210, Bool.and_eq_true, beq_iff_eq] at h
  rw [quadPowMod, show (210 : ℕ) = 70 + (70 + 70) by rfl, quadPowLoop_add 70 (70 + 70), h.1.1,
    quadPowLoop_add 70 70, Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 70 * 2 ^ 70 = 2 ^ 140 by rfl,
    h.1.2, h.2]

/-- Computable pairwise-distinctness test on first coordinates of a `List (ℕ × ℕ)`. -/
@[expose] def distinctFsts : List (ℕ × ℕ) → Bool
  | [] => true | (q, _) :: rest => rest.all (fun x ↦ x.1 != q) && distinctFsts rest

private theorem nodup_fst_of_distinctFsts :
    ∀ {qs : List (ℕ × ℕ)}, distinctFsts qs = true → (qs.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    simp only [distinctFsts, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hm ↦ let ⟨x, hx, hxq⟩ := List.mem_map.mp hm; h.1 x hx hxq,
      nodup_fst_of_distinctFsts h.2⟩

private theorem natCast_mod_eq_of_dvd {x r N : ℕ} (hr : r ∣ N) :
    ((x % N : ℕ) : ZMod r) = (x : ZMod r) := by
  conv_rhs => rw [← Nat.div_add_mod x N]
  push_cast; rw [(ZMod.natCast_eq_zero_iff N r).mpr hr, zero_mul, zero_add]

private abbrev QAlg (r D : ℕ) := QuadraticAlgebra (ZMod r) (D : ZMod r) 0
private abbrev qMk {r D : ℕ} (p : ℕ × ℕ) : QAlg r D := ⟨(p.1 : ZMod r), (p.2 : ZMod r)⟩

private theorem quadPowLoop_spec {r N D : ℕ} (hr : r ∣ N) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → ∀ ra : (ℕ × ℕ) × (ℕ × ℕ),
      qMk (r := r) (D := D) (quadPowLoop fuel D e N ra).1 = qMk ra.1 * qMk ra.2 ^ e
  | 0, e, he, _ => by obtain rfl : e = 0 := by omega
                      simp [quadPowLoop]
  | fuel + 1, e, he, ra => by
    have hmul : ∀ u v : ℕ × ℕ, qMk (r := r) (D := D) (quadMulMod u v D N) = qMk u * qMk v :=
      fun _ _ ↦ by ext <;> simp [quadMulMod, natCast_mod_eq_of_dvd hr]
    by_cases h0 : e = 0
    · subst h0; simp [quadPowLoop]
    · simp only [quadPowLoop, h0, ↓reduceIte]
      rw [quadPowLoop_spec hr fuel (e / 2) (Nat.div_lt_of_lt_mul (_root_.pow_succ' 2 fuel ▸ he))]
      by_cases hpar : e % 2 = 0
      · simp only [hpar, ↓reduceIte, hmul, ← pow_two, ← pow_mul]
        rw [show 2 * (e / 2) = e by omega]
      · simp only [show e % 2 = 1 by omega, ↓reduceIte, one_ne_zero, hmul, mul_assoc, ← pow_two,
          ← pow_mul, ← _root_.pow_succ', show 2 * (e / 2) + 1 = e by omega]

private theorem quadPowMod_spec {r N D : ℕ} (hr : r ∣ N) (a b e : ℕ) (he : e < 2 ^ 210) :
    qMk (r := r) (D := D) (quadPowMod a b D e N) = qMk (a, b) ^ e := by
  rw [quadPowMod, quadPowLoop_spec hr 210 e he]
  have h1 : qMk (r := r) (D := D) (1 % N, 0) = 1 := by ext <;> simp [natCast_mod_eq_of_dvd hr]
  have h2 : qMk (r := r) (D := D) (a % N, b % N) = qMk (a, b) := by
    ext <;> simp [natCast_mod_eq_of_dvd hr]
  rw [h1, h2, one_mul]

private theorem coprime_list_prod_right {a : ℕ} :
    ∀ {l : List ℕ}, (∀ b ∈ l, a.Coprime b) → a.Coprime l.prod
  | [], _ => Nat.coprime_one_right a
  | b :: _, h => (h b List.mem_cons_self).mul_right
      (coprime_list_prod_right fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private theorem prod_pow_dvd_of_nodup_fst {m : ℕ} :
    ∀ {qs : List (ℕ × ℕ)}, (qs.map Prod.fst).Nodup → (∀ x ∈ qs, x.1.Prime) →
      (∀ x ∈ qs, x.1 ^ x.2 ∣ m) → (qs.map (fun x ↦ x.1 ^ x.2)).prod ∣ m
  | [], _, _, _ => one_dvd m
  | (q, e) :: rest, hnd, hpr, hdvd => by
    rw [List.map_cons, List.prod_cons]; rw [List.map_cons, List.nodup_cons] at hnd
    refine (coprime_list_prod_right fun t ht ↦ ?_).mul_dvd_of_dvd_of_dvd
      (hdvd (q, e) List.mem_cons_self)
      (prod_pow_dvd_of_nodup_fst hnd.2 (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
        (fun y hy ↦ hdvd y (List.mem_cons_of_mem _ hy)))
    rcases List.mem_map.mp ht with ⟨y, hy, rfl⟩
    exact ((Nat.coprime_primes (hpr _ List.mem_cons_self)
      (hpr y (List.mem_cons_of_mem _ hy))).mpr
        (fun heq ↦ hnd.1 (List.mem_map.mpr ⟨y, hy, heq.symm⟩))).pow e y.2

/-- Self-contained `(N + 1)` Pell/Lucas primality test in quadratic extensions `ZMod r`. -/
theorem prime_of_n_add_one_cert (N D a b : ℕ) (qs : List (ℕ × ℕ))
    (hN1 : 1 < N) (hNodd : N % 2 = 1) (hbound : N + 1 < 2 ^ 210)
    (hD : ∃ invD : ℕ, (D * invD) % N = 1) (hnorm : (a * a) % N = (D * b * b + 1) % N)
    (hFdvd : (qs.map (fun x ↦ x.1 ^ x.2)).prod ∣ N + 1)
    (hNlt : N < ((qs.map (fun x ↦ x.1 ^ x.2)).prod - 1) ^ 2)
    (hnodup : (qs.map Prod.fst).Nodup) (hprimes : ∀ x ∈ qs, x.1.Prime)
    (hpowN : quadPowMod a b D (N + 1) N = (1, 0))
    (hqs : ∀ x ∈ qs, let xy := quadPowMod a b D ((N + 1) / x.1) N
      ∃ inv : ℕ, (xy.2 * inv) % N = 1 ∨ (((xy.1 + N - 1) % N) * inv) % N = 1) : N.Prime := by
  by_contra hnp
  let r := N.minFac
  have hr_pr : r.Prime := Nat.minFac_prime (by omega)
  have hr : r ∣ N := Nat.minFac_dvd N
  have : Fact r.Prime := ⟨hr_pr⟩
  have hr_odd : r % 2 = 1 :=
    hr_pr.eq_two_or_odd.resolve_left fun h2 ↦ by have := Nat.mod_eq_zero_of_dvd (h2 ▸ hr); omega
  have hr_ge3 : 3 ≤ r := by have := hr_pr.two_le; omega
  have hinv_ne : ∀ {x y : ℕ}, (x * y) % N = 1 → (x : ZMod r) ≠ 0 := fun hxy hx ↦ by
    have hc := congr_arg (fun t : ℕ ↦ (t : ZMod r)) hxy
    rw [natCast_mod_eq_of_dvd hr, Nat.cast_mul, hx, zero_mul, Nat.cast_one] at hc
    exact zero_ne_one hc
  obtain ⟨invD, hinvD⟩ := hD
  let u : QAlg r D := qMk (a, b)
  have hnorm_u : QuadraticAlgebra.norm u = 1 := by
    have hcast := congr_arg (fun t : ℕ ↦ (t : ZMod r)) hnorm
    simp only [natCast_mod_eq_of_dvd hr, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
    rw [QuadraticAlgebra.norm_def]; simp only [u, zero_mul, add_zero]; rw [hcast]; ring
  let u' : (QAlg r D)ˣ := IsUnit.unit (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (hnorm_u ▸ isUnit_one))
  have hu'_val : (u' : QAlg r D) = u := rfl
  have : CharP (QAlg r D) r :=
    ⟨fun n ↦ by simp [QAlg, QuadraticAlgebra.ext_iff, ZMod.natCast_eq_zero_iff]⟩
  have hu_decomp : u = QuadraticAlgebra.C (a : ZMod r) + QuadraticAlgebra.C (b : ZMod r) * ω := by
    ext <;> simp [QAlg, u]
  have hω_sq : (ω : QAlg r D) ^ 2 = QuadraticAlgebra.C (D : ZMod r) := by ext <;> simp [sq]
  have hur : u ^ r = QuadraticAlgebra.C (a : ZMod r) +
      QuadraticAlgebra.C ((b : ZMod r) * (D : ZMod r) ^ ((r - 1) / 2)) * ω := by
    have hω_pow : (ω : QAlg r D) ^ r = QuadraticAlgebra.C ((D : ZMod r) ^ ((r - 1) / 2)) * ω := by
      rw [congrArg ((ω : QAlg r D) ^ ·) (show r = 2 * ((r - 1) / 2) + 1 by omega),
        pow_add, pow_one, pow_mul, hω_sq, ← QuadraticAlgebra.C_pow]
    rw [hu_decomp, add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
      ZMod.pow_card, ZMod.pow_card, hω_pow, ← mul_assoc, ← QuadraticAlgebra.C_mul]
  have hs_sq : ((D : ZMod r) ^ ((r - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show ((r - 1) / 2) * 2 = r - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (hinv_ne hinvD)
  have hord_le : orderOf u' ≤ r + 1 := by
    rcases sq_eq_one_iff.mp hs_sq with hs1 | hs1
    · have hur_eq : u ^ r = u := by rw [hur, hs1, mul_one, ← hu_decomp]
      have hu'_eq : u' ^ r = u' := Units.val_injective (by simpa [hu'_val] using hur_eq)
      have hdvd : orderOf u' ∣ r - 1 := orderOf_dvd_of_pow_eq_one (mul_right_cancel
        (by rw [one_mul, ← pow_succ, show r - 1 + 1 = r by omega, hu'_eq]))
      exact (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
    · have hstar : u ^ r = star u := by rw [hur, hs1, mul_neg_one]; ext <;> simp [QAlg, u]
      have hu_succ : u ^ (r + 1) = 1 := by
        rw [pow_succ, hstar, mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
          hnorm_u, map_one]
      have hdvd : orderOf u' ∣ r + 1 :=
        orderOf_dvd_of_pow_eq_one (Units.val_injective (by simpa [hu'_val] using hu_succ))
      exact Nat.le_of_dvd (by omega) hdvd
  have hord_dvd_N : orderOf u' ∣ N + 1 := orderOf_dvd_of_pow_eq_one (Units.val_injective (by
    have hq := quadPowMod_spec (D := D) hr a b (N + 1) hbound
    rw [hpowN] at hq; simpa [u, qMk, hu'_val] using hq.symm))
  have hq_dvd_ord : ∀ x ∈ qs, x.1 ^ x.2 ∣ orderOf u' := fun x hx ↦ by
    have hxq_pr := hprimes x hx
    have hxq_N : x.1 ^ x.2 ∣ N + 1 := (List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)).trans hFdvd
    rcases hord_dvd_N with ⟨s, hs⟩
    refine (hxq_pr.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦ ?_).pow_left x.2
      |>.dvd_of_dvd_mul_right (hs ▸ hxq_N)
    have hdiv_eq : (N + 1) / x.1 = orderOf u' * t := by
      rw [hs, ht, show orderOf u' * (x.1 * t) = (orderOf u' * t) * x.1 by ring,
        Nat.mul_div_cancel _ hxq_pr.pos]
    have hu_div : u ^ ((N + 1) / x.1) = 1 := by
      simpa [hu'_val] using congr_arg (Units.val : (QAlg r D)ˣ → QAlg r D)
        (show u' ^ ((N + 1) / x.1) = 1 by rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow])
    have hq := quadPowMod_spec (D := D) hr a b ((N + 1) / x.1)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hbound)
    rw [hu_div] at hq
    have hre : ((quadPowMod a b D ((N + 1) / x.1) N).1 : ZMod r) = 1 := by
      simpa [qMk] using congr_arg QuadraticAlgebra.re hq
    have him : ((quadPowMod a b D ((N + 1) / x.1) N).2 : ZMod r) = 0 := by
      simpa [qMk] using congr_arg QuadraticAlgebra.im hq
    obtain ⟨inv, hg2 | hg1⟩ := hqs x hx
    · exact hinv_ne hg2 him
    · exact hinv_ne hg1 (by rw [natCast_mod_eq_of_dvd hr, Nat.cast_sub (by omega), Nat.cast_add,
        Nat.cast_one, hre, (ZMod.natCast_eq_zero_iff N r).mpr hr, add_zero, sub_self])
  have hF_le : (qs.map (fun x ↦ x.1 ^ x.2)).prod ≤ r + 1 :=
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hord_dvd_N (Nat.succ_pos N))
      (prod_pow_dvd_of_nodup_fst hnodup hprimes hq_dvd_ord)).trans hord_le
  have hlt : N < r ^ 2 := lt_of_lt_of_le hNlt (Nat.pow_le_pow_left (by omega) 2)
  have hsq : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  omega

/-- Boolean `(N + 1)` primality checker with 3-stage (`70 + 70 + 70` bit) checkpoints. -/
@[expose] def checkNAddOneCert (N D a b invD : ℕ) (a70 mN1 : ℕ × ℕ) (mN2 : (ℕ × ℕ) × (ℕ × ℕ))
    (qs : List (ℕ × ℕ × ℕ × (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))) : Bool :=
  let F := (qs.map (fun x ↦ x.1 ^ x.2.1)).prod
  1 < N && N % 2 == 1 && N + 1 < 2 ^ 210 && (D * invD) % N == 1 &&
  (a * a) % N == (D * b * b + 1) % N && (N + 1) % F == 0 && N < (F - 1) ^ 2 &&
  distinctFsts (qs.map fun x ↦ (x.1, x.2.1)) &&
  checkQuad210 a b D (N + 1) N (mN1, a70) mN2 (1, 0) &&
  qs.all fun qe ↦
    let xy := qe.2.2.2.2.2; let inv := qe.2.2.1
    checkQuad210 a b D ((N + 1) / qe.1) N (qe.2.2.2.1, a70) qe.2.2.2.2.1 xy &&
      ((xy.2 * inv) % N == 1 || (((xy.1 + N - 1) % N) * inv) % N == 1)

/-- Primality from `checkNAddOneCert` and primality of the listed factors of `F ∣ N + 1`. -/
theorem prime_of_checkNAddOneCert {N D a b invD : ℕ} {a70 mN1 : ℕ × ℕ} {mN2 : (ℕ × ℕ) × (ℕ × ℕ)}
    {qs : List (ℕ × ℕ × ℕ × (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))}
    (hcert : checkNAddOneCert N D a b invD a70 mN1 mN2 qs = true)
    (hprimes : ∀ x ∈ qs.map (fun y ↦ (y.1, y.2.1)), x.1.Prime) : N.Prime := by
  simp only [checkNAddOneCert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hb⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  refine prime_of_n_add_one_cert N D a b (qs.map fun y ↦ (y.1, y.2.1)) h1 h2 hb ⟨invD, h3⟩ h4
    (by simpa [Function.comp_def] using Nat.dvd_of_mod_eq_zero h5)
    (by simpa [Function.comp_def] using h6)
    (nodup_fst_of_distinctFsts h7) hprimes (quadPowMod_eq_of_checkQuad210 h8) fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  exact ⟨y.2.2.1, by simpa [quadPowMod_eq_of_checkQuad210 (h9 y hy).1] using (h9 y hy).2⟩

end FastNAddOnePrimality

section StructuralPWNHelpers

/-- Product of a prime-power factorization list `[(p₁, e₁), ..., (pₖ, eₖ)]`. -/
@[expose] def primePowProd : List (ℕ × ℕ) → ℕ
  | [] => 1 | (p, e) :: rest => p ^ e * primePowProd rest
@[simp] theorem primePowProd_nil : primePowProd [] = 1 := rfl
@[simp] theorem primePowProd_cons (p e : ℕ) (rest : List (ℕ × ℕ)) :
    primePowProd ((p, e) :: rest) = p ^ e * primePowProd rest := rfl

/-- Sum of divisors `σ₁(p ^ e)` computed by Horner's rule. -/
@[expose] def sigmaPow (p : ℕ) : ℕ → ℕ | 0 => 1 | k + 1 => p * sigmaPow p k + 1

private theorem sigmaPow_eq_sigma_one {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, sigmaPow p e = σ 1 (p ^ e)
  | 0 => by simp [sigmaPow]
  | k + 1 => by
    rw [sigmaPow, sigmaPow_eq_sigma_one hp k, ArithmeticFunction.sigma_prime_pow_succ hp k,
      pow_one]

/-- Product of `σ₁(pᵢ ^ eᵢ)` over a prime-power list. -/
@[expose] def sigmaPowList : List (ℕ × ℕ) → ℕ
  | [] => 1 | (p, e) :: rest => sigmaPow p e * sigmaPowList rest

private theorem primePowProd_pos : ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → 0 < primePowProd L
  | [], _ => Nat.one_pos
  | _ :: _, h => Nat.mul_pos (pow_pos (h _ List.mem_cons_self).pos _)
    (primePowProd_pos fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private theorem coprime_primePowProd_of_notMem {p : ℕ} (hp : p.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → p ∉ L.map Prod.fst → p.Coprime (primePowProd L)
  | [], _, _ => Nat.coprime_one_right p
  | (_, e) :: rest, hpr, hnot =>
    (((Nat.coprime_primes hp (hpr _ List.mem_cons_self)).mpr
      (fun heq ↦ hnot (by simp [heq]))).pow_right e).mul_right
      (coprime_primePowProd_of_notMem hp (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
        (fun hm ↦ hnot (by simp [hm])))

/-- Under distinct prime factors, `σ₁(primePowProd L) = sigmaPowList L`. -/
theorem sigma_one_primePowProd :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → (L.map Prod.fst).Nodup →
      σ 1 (primePowProd L) = sigmaPowList L
  | [], _, _ => by simp [sigmaPowList]
  | (p, e) :: _, hpr, hnd => by
    rw [primePowProd_cons, sigmaPowList]; rw [List.map_cons, List.nodup_cons] at hnd
    have hp := hpr _ List.mem_cons_self
    rw [((coprime_primePowProd_of_notMem hp (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
      hnd.1).pow_left e).sigma_one_mul, sigmaPow_eq_sigma_one hp e,
      sigma_one_primePowProd (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy)) hnd.2]

private theorem primePowProd_split_mem :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → (L.map Prod.fst).Nodup →
      ∀ {p e : ℕ}, (p, e) ∈ L → ∃ m : ℕ, primePowProd L = p ^ e * m ∧ p.Coprime m ∧ 0 < m
  | [], _, _, _, _, h => nomatch h
  | (q, f) :: rest, hpr, hnd, p, e, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hrest_pr : ∀ y ∈ rest, y.1.Prime := fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hmem with heq | hmem_rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨primePowProd rest, rfl,
        coprime_primePowProd_of_notMem (hpr _ List.mem_cons_self) hrest_pr hnd.1,
        primePowProd_pos hrest_pr⟩
    · obtain ⟨m, hm_eq, hm_cop, hm_pos⟩ := primePowProd_split_mem hrest_pr hnd.2 hmem_rest
      have hq := hpr _ List.mem_cons_self
      exact ⟨q ^ f * m, by rw [primePowProd_cons, hm_eq]; ring,
        (((Nat.coprime_primes (hpr _ (List.mem_cons_of_mem _ hmem_rest)) hq).mpr
          (fun h ↦ hnd.1 (List.mem_map.mpr ⟨(p, e), hmem_rest, h⟩))).pow_right f).mul_right
            hm_cop, Nat.mul_pos (pow_pos hq.pos f) hm_pos⟩

private theorem prime_dvd_primePowProd {q : ℕ} (hq : q.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → q ∣ primePowProd L → ∃ e : ℕ, (q, e) ∈ L
  | [], _, hdvd => absurd hdvd (Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt)
  | (_, e) :: _, hpr, hdvd => by
    rcases hq.dvd_mul.mp (primePowProd_cons _ _ _ ▸ hdvd) with hp_dvd | hrest_dvd
    · obtain rfl := ((Nat.prime_dvd_prime_iff_eq hq (hpr _ List.mem_cons_self)).mp
        (hq.dvd_of_dvd_pow hp_dvd)).symm
      exact ⟨e, List.mem_cons_self⟩
    · obtain ⟨f, hf⟩ := prime_dvd_primePowProd hq
        (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy)) hrest_dvd
      exact ⟨f, List.mem_cons_of_mem _ hf⟩

/-- Boolean check for `PrimitiveAbundant (primePowProd L)`. -/
@[expose] def checkPrimitiveAbundant (L : List (ℕ × ℕ)) : Bool :=
  let n := primePowProd L; let s := sigmaPowList L
  distinctFsts L && L.all (fun x ↦ 1 ≤ x.2) && 2 * n < s &&
  L.all (fun x ↦ (s / sigmaPow x.1 x.2) * sigmaPow x.1 (x.2 - 1) < 2 * (n / x.1))

/-- `PrimitiveAbundant (primePowProd L)` from `checkPrimitiveAbundant L = true`. -/
theorem primitiveAbundant_of_check {L : List (ℕ × ℕ)} (hpr : ∀ x ∈ L, x.1.Prime)
    (hc : checkPrimitiveAbundant L = true) : PrimitiveAbundant (primePowProd L) := by
  simp only [checkPrimitiveAbundant, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨hnd, hexp⟩, hab⟩, hdef⟩
  have hnd' := nodup_fst_of_distinctFsts hnd; have hσ_eq := sigma_one_primePowProd hpr hnd'
  refine primitiveAbundant_of_forall_prime_dvd_deficient
    (Nat.abundant_iff_two_mul_lt_sigma_one.mpr (hσ_eq ▸ hab)) fun q hq hqdvd ↦ ?_
  obtain ⟨e, he_mem⟩ := prime_dvd_primePowProd hq hpr hqdvd
  have he1 : 1 ≤ e := hexp (q, e) he_mem
  obtain ⟨m, hm_eq, hm_cop, _⟩ := primePowProd_split_mem hpr hnd' he_mem
  have hpos_s : 0 < sigmaPow q e := sigmaPow_eq_sigma_one hq e ▸
    ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)
  have hσ_m : σ 1 m = sigmaPowList L / sigmaPow q e := by
    rw [← hσ_eq, hm_eq, (hm_cop.pow_left e).sigma_one_mul, ← sigmaPow_eq_sigma_one hq e,
      Nat.mul_div_cancel_left _ hpos_s]
  have hdiv_eq : primePowProd L / q = q ^ (e - 1) * m := by
    conv_lhs => rw [hm_eq, show e = e - 1 + 1 by omega, pow_succ, mul_assoc, mul_comm q m,
      ← mul_assoc, Nat.mul_div_cancel _ hq.pos]
  rw [Nat.deficient_iff_sigma_one_lt_two_mul, hdiv_eq, (hm_cop.pow_left (e - 1)).sigma_one_mul,
    hσ_m, ← sigmaPow_eq_sigma_one hq (e - 1), mul_comm, ← hdiv_eq]
  simpa using hdef (q, e) he_mem

/-- Divisors `cur * d ≤ bound` for `d ∣ primePowProd L`, pruned at every prime-power branch. -/
@[expose] def divisorsLeAux (bound : ℕ) : List (ℕ × ℕ) → ℕ → List ℕ
  | [], cur => if cur ≤ bound then [cur] else []
  | (p, e) :: rest, cur => (List.range (e + 1)).flatMap fun i ↦
    let c' := cur * p ^ i; if c' ≤ bound then divisorsLeAux bound rest c' else []

private theorem mem_divisorsLeAux_of_dvd_of_le {bound : ℕ} :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) →
      ∀ {cur d : ℕ}, 0 < cur → d ∣ primePowProd L → cur * d ≤ bound →
        cur * d ∈ divisorsLeAux bound L cur
  | [], _, cur, d, _, hd, hle => by
    obtain rfl := Nat.dvd_one.mp (primePowProd_nil ▸ hd); rw [mul_one] at hle ⊢
    simp [divisorsLeAux, hle]
  | (p, e) :: rest, hpr, cur, d, hcur, hd, hle => by
    rcases Nat.dvd_mul.mp (primePowProd_cons p e rest ▸ hd) with ⟨a, b, ha, hb, rfl⟩
    have hp := hpr _ List.mem_cons_self; obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have hb_pos := Nat.pos_of_dvd_of_pos hb
      (primePowProd_pos fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
    have hc'_le : cur * p ^ i ≤ bound :=
      (Nat.le_mul_of_pos_right (cur * p ^ i) hb_pos).trans (by simpa [mul_assoc] using hle)
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
    simp only [hc'_le, ↓reduceIte]; rw [← mul_assoc]
    exact mem_divisorsLeAux_of_dvd_of_le (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
      (Nat.mul_pos hcur (pow_pos hp.pos i)) hb (by simpa [mul_assoc] using hle)

private theorem sum_toFinset_le_list_sum : ∀ l : List ℕ, ∑ x ∈ l.toFinset, x ≤ l.sum
  | [] => by simp
  | a :: t => by
    rw [List.toFinset_cons, List.sum_cons]; by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      exact (sum_toFinset_le_list_sum t).trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]; exact Nat.add_le_add_left (sum_toFinset_le_list_sum t) a

/-- Check whether any subset of `xs` sums into the closed interval `[lo, hi]`. -/
@[expose] def anySubsumIn (lo hi : ℕ) : List ℕ → ℕ → Bool
  | [], acc => lo ≤ acc && acc ≤ hi
  | x :: xs, acc => acc ≤ hi && (anySubsumIn lo hi xs (acc + x) || anySubsumIn lo hi xs acc)

private theorem anySubsumIn_of_subset {lo hi : ℕ} :
    ∀ {xs : List ℕ} {B : Finset ℕ} {acc : ℕ}, B ⊆ xs.toFinset →
      lo ≤ acc + ∑ y ∈ B, y → acc + ∑ y ∈ B, y ≤ hi → anySubsumIn lo hi xs acc = true
  | [], B, acc, hB, hlo, hhi => by
    obtain rfl : B = ∅ := Finset.subset_empty.mp (by simpa using hB)
    simp only [Finset.sum_empty, add_zero] at hlo hhi; simp [anySubsumIn, hlo, hhi]
  | x :: xs, B, acc, hB, hlo, hhi => by
    simp only [anySubsumIn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩; by_cases hxB : x ∈ B
    · have := Finset.add_sum_erase B (fun y ↦ y) hxB
      exact Or.inl (anySubsumIn_of_subset (B := B.erase x)
        (fun y hy ↦ List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp
          (hB (Finset.mem_erase.mp hy).2))).resolve_left (Finset.mem_erase.mp hy).1))
        (by omega) (by omega))
    · exact Or.inr (anySubsumIn_of_subset (fun y hy ↦ List.mem_toFinset.mpr
        ((List.mem_cons.mp (List.mem_toFinset.mp (hB hy))).resolve_left
          (fun heq ↦ hxB (heq ▸ hy)))) hlo hhi)

/-- Tree-structured divisor sum helper summing `cur * p ^ i` (`i < k`) with `≤ bound`. -/
@[expose] def sumDivsStep (go : ℕ → ℕ) (bound cur p : ℕ) : ℕ → ℕ
  | 0 => 0 | k + 1 => (if cur ≤ bound then go cur else 0) + sumDivsStep go bound (cur * p) p k

/-- Depth-`L.length` tree sum of divisors `cur * d ≤ bound` for `d ∣ primePowProd L`. -/
@[expose] def sumDivsLeAux (bound : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], cur => if cur ≤ bound then cur else 0
  | (p, e) :: rest, cur => sumDivsStep (sumDivsLeAux bound rest) bound cur p (e + 1)

private theorem list_sum_flatMap_range_eq_sumDivsStep (f : ℕ → List ℕ) (bound p : ℕ) :
    ∀ k cur : ℕ, ((List.range k).flatMap fun i ↦
      if cur * p ^ i ≤ bound then f (cur * p ^ i) else []).sum =
        sumDivsStep (fun c ↦ (f c).sum) bound cur p k
  | 0, _ => by simp [sumDivsStep]
  | k + 1, cur => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.sum_append, sumDivsStep, pow_zero,
      mul_one]
    congr 1; · split_ifs <;> simp
    · rw [List.flatMap_map, ← list_sum_flatMap_range_eq_sumDivsStep f bound p k (cur * p)]
      exact congrArg List.sum (List.flatMap_congr fun i _ ↦ by rw [_root_.pow_succ', ← mul_assoc])

private theorem divisorsLeAux_sum_eq (bound : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (cur : ℕ), (divisorsLeAux bound L cur).sum = sumDivsLeAux bound L cur
  | [], cur => by dsimp [divisorsLeAux, sumDivsLeAux]; split_ifs <;> simp
  | (p, e) :: rest, cur => by
    rw [divisorsLeAux, list_sum_flatMap_range_eq_sumDivsStep _ bound p (e + 1) cur, sumDivsLeAux]
    simp_rw [divisorsLeAux_sum_eq bound rest]

/-- Boolean checker verifying `PrimitiveWeird (primePowProd L)` via split at threshold `K`. -/
@[expose] def checkWeirdSplit (K : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let Δ := sigmaPowList L - 2 * primePowProd L
  let sm := sumDivsLeAux K L 1
  checkPrimitiveAbundant L &&
    (sm < Δ && !anySubsumIn (Δ - sm) Δ ((divisorsLeAux Δ L 1).filter (fun d ↦ K < d)) 0)

private theorem primitiveWeird_of_checkSplit {K : ℕ} {L : List (ℕ × ℕ)}
    (hpr0 : L.Forall fun x ↦ x.1.Prime)
    (hc : checkWeirdSplit K L = true) : (primePowProd L).PrimitiveWeird := by
  have hpr := List.forall_iff_forall_mem.mp hpr0
  simp only [checkWeirdSplit, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  rcases hc with ⟨hpa_chk, hsm_lt, hno_big⟩
  have hpa := primitiveAbundant_of_check hpr hpa_chk
  simp only [checkPrimitiveAbundant, Bool.and_eq_true, decide_eq_true_eq] at hpa_chk
  have hσ_eq := sigma_one_primePowProd hpr (nodup_fst_of_distinctFsts hpa_chk.1.1.1)
  have ha : (primePowProd L).Abundant :=
    Nat.abundant_iff_two_mul_lt_sigma_one.mpr (hσ_eq ▸ hpa_chk.1.2)
  refine Nat.primitiveWeird_iff_weird_and_primitiveNonDeficient.mpr
    ⟨?_, hpa.primitiveNonDeficient⟩
  rw [Nat.abundant_weird_iff_not_subsetSum_abundance ha, Nat.subsetSum_iff]
  rintro ⟨S, hS, hSsum⟩; rw [hσ_eq] at hSsum
  set Δ := sigmaPowList L - 2 * primePowProd L
  have hmem : ∀ {b d}, d ∣ primePowProd L → d ≤ b → d ∈ divisorsLeAux b L 1 := fun hd hle ↦ by
    simpa using mem_divisorsLeAux_of_dvd_of_le hpr Nat.one_pos hd (by simpa using hle)
  have hSplit := (Finset.sum_filter_add_sum_filter_not S (fun d ↦ d ≤ K) id).symm
  simp only [id_eq, not_le] at hSplit
  have hSm_sub : S.filter (· ≤ K) ⊆ (divisorsLeAux K L 1).toFinset := fun d hd ↦
    List.mem_toFinset.mpr (hmem (Nat.mem_properDivisors.mp (hS (Finset.mem_filter.mp hd).1)).1
      (Finset.mem_filter.mp hd).2)
  have hSm_le : ∑ d ∈ S.filter (· ≤ K), d ≤ sumDivsLeAux K L 1 :=
    divisorsLeAux_sum_eq K L 1 ▸
      (Finset.sum_le_sum_of_subset hSm_sub).trans (sum_toFinset_le_list_sum _)
  have hBg_sub : S.filter (K < ·) ⊆ ((divisorsLeAux Δ L 1).filter (fun d ↦ K < d)).toFinset :=
    fun d hd ↦ List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨hmem (Nat.mem_properDivisors.mp (hS (Finset.mem_filter.mp hd).1)).1
        (hSsum ▸ Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mp hd).1), decide_eq_true (Finset.mem_filter.mp hd).2⟩)
  have htrue := anySubsumIn_of_subset (lo := Δ - sumDivsLeAux K L 1) (hi := Δ) (acc := 0)
    hBg_sub (by omega) (by omega)
  rw [htrue] at hno_big; cases hno_big

end StructuralPWNHelpers

section CertifiedPrimes

private abbrev lc {p : ℕ} := @prime_of_checkLucasCert p
private theorem np {p : ℕ} (h : p.Prime := by norm_num) : p.Prime := h

/-- Certified primality of `97919`. -/
theorem prime_97919 : Nat.Prime 97919 := np
private theorem pr_503857 : Nat.Prime 503857 := lc 17 [(2, 4), (3, 2), (3499, 1)] rfl ⟨np, np, np⟩
private theorem pr_510793 : Nat.Prime 510793 := lc 7 [(2, 3), (3, 1), (21283, 1)] rfl ⟨np, np, np⟩
private theorem pr_1317419 : Nat.Prime 1317419 :=
  lc 2 [(2, 1), (193, 1), (3413, 1)] rfl ⟨np, np, np⟩
private theorem pr_1864979 : Nat.Prime 1864979 :=
  lc 2 [(2, 1), (23, 1), (40543, 1)] rfl ⟨np, np, np⟩
private theorem pr_2376097 : Nat.Prime 2376097 :=
  lc 5 [(2, 5), (3, 1), (53, 1), (467, 1)] rfl ⟨np, np, np, np⟩
private theorem pr_2634839 : Nat.Prime 2634839 := lc 7 [(2, 1), (1317419, 1)] rfl ⟨np, pr_1317419⟩
private theorem pr_7972687 : Nat.Prime 7972687 :=
  lc 3 [(2, 1), (3, 2), (37, 1), (11971, 1)] rfl ⟨np, np, np, np⟩
private theorem pr_12259033 : Nat.Prime 12259033 :=
  lc 5 [(2, 3), (3, 1), (510793, 1)] rfl ⟨np, np, pr_510793⟩
private theorem pr_13044433 : Nat.Prime 13044433 :=
  lc 5 [(2, 4), (3, 1), (29, 1), (9371, 1)] rfl ⟨np, np, np, np⟩
private theorem pr_223797481 : Nat.Prime 223797481 :=
  lc 19 [(2, 3), (3, 1), (5, 1), (1864979, 1)] rfl ⟨np, np, np, pr_1864979⟩
/-- Certified primality of `563915507`. -/
theorem prime_563915507 : Nat.Prime 563915507 :=
  lc 2 [(2, 1), (7, 1), (11, 1), (193, 1), (18973, 1)] rfl ⟨np, np, np, np, np⟩
/-- Certified primality of `563915519`. -/
theorem prime_563915519 : Nat.Prime 563915519 :=
  lc 13 [(2, 1), (23, 1), (12259033, 1)] rfl ⟨np, np, pr_12259033⟩
private theorem pr_952475653 : Nat.Prime 952475653 :=
  lc 2 [(2, 2), (3, 3), (29, 1), (101, 1), (3011, 1)] rfl ⟨np, np, np, np, np⟩
private theorem pr_79338124181 : Nat.Prime 79338124181 :=
  lc 2 [(2, 2), (5, 1), (7, 1), (23, 1), (379, 1), (65011, 1)] rfl ⟨np, np, np, np, np, np⟩
private theorem pr_273730798381 : Nat.Prime 273730798381 :=
  lc 6 [(2, 2), (3, 1), (5, 1), (13, 1), (23, 1), (47, 1), (324641, 1)] rfl
    ⟨np, np, np, np, np, np, np⟩
private theorem pr_360488990479 : Nat.Prime 360488990479 :=
  lc 3 [(2, 1), (3, 1), (17, 1), (19, 1), (3373, 1), (55147, 1)] rfl ⟨np, np, np, np, np, np⟩
private theorem pr_8211923951431 : Nat.Prime 8211923951431 :=
  lc 3 [(2, 1), (3, 1), (5, 1), (273730798381, 1)] rfl ⟨np, np, np, pr_273730798381⟩
private theorem pr_16148825431939 : Nat.Prime 16148825431939 :=
  lc 7 [(2, 1), (3, 2), (68777, 1), (13044433, 1)] rfl ⟨np, np, np, pr_13044433⟩
private theorem pr_p7 : Nat.Prime 13437522702621389 :=
  lc 2 [(2, 2), (7, 1), (503857, 1), (952475653, 1)] rfl ⟨np, np, pr_503857, pr_952475653⟩
private theorem pr_24750574551134005381 : Nat.Prime 24750574551134005381 :=
  lc 6 [(2, 2), (3, 1), (5, 1), (191, 1), (263, 1), (8211923951431, 1)] rfl
    ⟨np, np, np, np, np, pr_8211923951431⟩
private theorem pr_32947799376967175430949249 : Nat.Prime 32947799376967175430949249 :=
  lc 11 [(2, 7), (3, 2), (79338124181, 1), (360488990479, 1)] rfl
    ⟨np, np, pr_79338124181, pr_360488990479⟩
private theorem pr_p8 : Nat.Prime 3074438401877924358902212859897 :=
  lc 3 [(2, 3), (71, 1), (83, 1), (2634839, 1), (24750574551134005381, 1)] rfl
    ⟨np, np, np, pr_2634839, pr_24750574551134005381⟩

private def p9A140 : ℕ × ℕ :=
  (119765525602453283088698805359220482604274959884499945298671,
   18024046359427599201571147686648604489504846776336758690075)

/-- Primality of the 60-digit prime factor `p₉` of `w_two_sq` certified by `(N + 1)` test. -/
theorem prime_p9 :
    Nat.Prime 144038537693729891876284023491399806504775375343886878276167 :=
  prime_of_checkNAddOneCert
    (N := 144038537693729891876284023491399806504775375343886878276167) (D := 5)
    (a := 13094412517611808352389456681036346045888670485807898025108)
    (b := 39283237552835425057168370043109038137666011457423694075319)
    (invD := 57615415077491956750513609396559922601910150137554751310467)
    (a70 := (70916878050044080403538501702603975990617360431604037177098,
      143539580887379237112567314755657391304475699414154241310902))
    (mN1 := (5464737281541667201013086933487735382791299548322057221851,
      143613283446345469056302296360123855104835561292367626139022))
    (mN2 := ((37340607790926291701540841965198456395492822832764572942825,
      25043270786165936337155516487388705465611063819623090291703), p9A140))
    (qs :=
      [ (16148825431939, 1, 76211451304663691269733654735117322513096020032093753786935,
          (49088286840498619100399683400101187358757905762535273396405,
           12767672609311476303027580969775378517633765030259659708010),
          ((112766458145670848252632654395304477803762062502188255552979,
            140916351231943721741973178279514476109720018947773039764124), p9A140),
          (34354641609604471929242411054082630467808387608204053360491,
           41951012874822843130089208966187985810481665565482444058732)),
        (32947799376967175430949249, 1,
          88300811217595100322012469645176495314664932672175842174717,
          (95900798732246232477863961296666167231522627145965690320845,
           70534027465411336587549168209791351773904712072612090073759),
          ((94997139510956038827896093080051105344304182159004077446201,
            29812912117600234547804781700095282044485243101274000797155),
           (109430619011381584295277083037992561863522283450326177594352,
            30285292589852043125034920109112522880186669670186858161723)),
          (94997139510956038827896093080051105344304182159004077446201,
           29812912117600234547804781700095282044485243101274000797155)) ])
    rfl (List.forall_iff_forall_mem.mp ⟨pr_16148825431939, pr_32947799376967175430949249⟩)

end CertifiedPrimes

section CertifiedWitnesses

/-- Prime-power factorization list for the 6-prime witness `w_ex6`. -/
@[expose] def w_ex6_factors : List (ℕ × ℕ) :=
  [(2, 2), (13, 1), (17, 1), (443, 1), (97919, 1), (563915507, 1)]
/-- Definitional unfolding of `w_ex6_factors`. -/
theorem w_ex6_factors_def :
    w_ex6_factors = [(2, 2), (13, 1), (17, 1), (443, 1), (97919, 1), (563915507, 1)] := rfl
/-- Explicit 6-prime primitive weird number `4 * 13 * 17 * 443 * 97919 * 563915507`. -/
@[expose] def w_ex6 : ℕ := primePowProd w_ex6_factors
/-- Definitional equality `w_ex6 = primePowProd w_ex6_factors`. -/
theorem w_ex6_def : w_ex6 = primePowProd w_ex6_factors := rfl
/-- Explicit factorization of `w_ex6`. -/
theorem w_ex6_eq : w_ex6 = 2 ^ 2 * 13 * 17 * 443 * 97919 * 563915507 := rfl
/-- Square-free `ω = 7` primitive weird witness `2 * 5 * 11 * 89 * 167 * 829 * 7972687`. -/
@[expose] def w_t4_7 : ℕ :=
  primePowProd [(2, 1), (5, 1), (11, 1), (89, 1), (167, 1), (829, 1), (7972687, 1)]
/-- Prime-power factorization list for `w_t5_1` (`Ω = 7`). -/
@[expose] def w_t5_1_factors : List (ℕ × ℕ) := [(2, 2), (13, 2), (19, 1), (383, 1), (23203, 1)]
/-- First `Ω = 7` odd-square primitive weird witness `2^2 * 13^2 * 19 * 383 * 23203`. -/
@[expose] def w_t5_1 : ℕ := primePowProd w_t5_1_factors
/-- Definitional equality `w_t5_1 = primePowProd w_t5_1_factors`. -/
theorem w_t5_1_def : w_t5_1 = primePowProd w_t5_1_factors := rfl
/-- Second `Ω = 7` odd-square primitive weird witness `2^2 * 13 * 17 * 443^2 * 194867`. -/
@[expose] def w_t5_2 : ℕ := primePowProd [(2, 2), (13, 1), (17, 1), (443, 2), (194867, 1)]
/-- Third `Ω = 7` odd-square primitive weird witness `2 * 5^2 * 29 * 37 * 137 * 211`. -/
@[expose] def w_t5_3 : ℕ := primePowProd [(2, 1), (5, 2), (29, 1), (37, 1), (137, 1), (211, 1)]
/-- Fourth `Ω = 7` odd-square primitive weird witness `2 * 5 * 11^2 * 103 * 877 * 2376097`. -/
@[expose] def w_t5_4 : ℕ :=
  primePowProd [(2, 1), (5, 1), (11, 2), (103, 1), (877, 1), (2376097, 1)]
/-- Fifth `Ω = 7` odd-square primitive weird witness `2 * 5 * 11 * 127^2 * 167 * 223`. -/
@[expose] def w_t5_5 : ℕ := primePowProd [(2, 1), (5, 1), (11, 1), (127, 2), (167, 1), (223, 1)]
/-- Prime-power factorization list for the explicit 2-square odd PWN `w_two_sq` (`Ω = 12`). -/
@[expose] def w_two_sq_factors : List (ℕ × ℕ) :=
  [ (2, 2), (13, 1), (17, 1), (449, 1), (24809, 1), (223797481, 1),
    (13437522702621389, 2), (3074438401877924358902212859897, 2),
    (144038537693729891876284023491399806504775375343886878276167, 1) ]
/-- Explicit 2-square odd primitive weird number (`Ω = 12`, `ω = 9`). -/
@[expose] def w_two_sq : ℕ := primePowProd w_two_sq_factors
/-- Definitional equality `w_two_sq = primePowProd w_two_sq_factors`. -/
theorem w_two_sq_def : w_two_sq = primePowProd w_two_sq_factors := rfl

private theorem w_ex6_forall : w_ex6_factors.Forall fun x ↦ x.1.Prime :=
  ⟨np, np, np, np, prime_97919, prime_563915507⟩
/-- All first coordinates of `w_ex6_factors` are prime. -/
theorem w_ex6_factors_primes : ∀ x ∈ w_ex6_factors, x.1.Prime :=
  List.forall_iff_forall_mem.mp w_ex6_forall
private theorem w_t5_1_forall : w_t5_1_factors.Forall fun x ↦ x.1.Prime := ⟨np, np, np, np, np⟩
/-- All first coordinates of `w_t5_1_factors` are prime. -/
theorem w_t5_1_factors_primes : ∀ x ∈ w_t5_1_factors, x.1.Prime :=
  List.forall_iff_forall_mem.mp w_t5_1_forall
private theorem w_two_sq_forall : w_two_sq_factors.Forall fun x ↦ x.1.Prime :=
  ⟨np, np, np, np, np, pr_223797481, pr_p7, pr_p8, prime_p9⟩
/-- All first coordinates of `w_two_sq_factors` are prime. -/
theorem w_two_sq_factors_primes : ∀ x ∈ w_two_sq_factors, x.1.Prime :=
  List.forall_iff_forall_mem.mp w_two_sq_forall

/-- Certified primitive weirdness of `70 = 2 * 5 * 7` (`Δ = 4`). -/
theorem primitiveWeird_70 : (70 : ℕ).PrimitiveWeird := Nat.primitiveWeird_seventy
/-- Certified primitive weirdness of `836 = 4 * 11 * 19` (`Δ = 8`). -/
theorem primitiveWeird_836 : (836 : ℕ).PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 8) (L := [(2, 2), (11, 1), (19, 1)]) ⟨np, np, np⟩ rfl
/-- Certified primitive weirdness of `17272 = 8 * 17 * 127` (`Δ = 16`). -/
theorem primitiveWeird_17272 : (17272 : ℕ).PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 16) (L := [(2, 3), (17, 1), (127, 1)]) ⟨np, np, np⟩ rfl
/-- Certified primitive weirdness of `5830 = 2 * 5 * 11 * 53` (`Δ = 4`). -/
theorem primitiveWeird_5830 : (5830 : ℕ).PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 4) (L := [(2, 1), (5, 1), (11, 1), (53, 1)])
    ⟨np, np, np, np⟩ rfl
/-- Certified primitive weirdness of `w_ex6` (`Δ = 1768`). -/
theorem primitiveWeird_w_ex6 : w_ex6.PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 200) w_ex6_forall rfl
/-- Certified primitive weirdness of `w_t4_7` (`Δ = 20`). -/
theorem primitiveWeird_w_t4_7 : w_t4_7.PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 9) ⟨np, np, np, np, np, np, pr_7972687⟩ rfl
/-- Certified primitive weirdness of `w_t5_1` (`Ω = 7`, `Δ = 8`). -/
theorem primitiveWeird_w_t5_1 : w_t5_1.PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 8) w_t5_1_forall rfl
/-- Certified primitive weirdness of `w_t5_2` (`Ω = 7`, `Δ = 103192`). -/
theorem primitiveWeird_w_t5_2 : w_t5_2.PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 5000) ⟨np, np, np, np, np⟩ rfl
/-- Certified primitive weirdness of `w_t5_3` (`Ω = 7`, `Δ = 20`). -/
theorem primitiveWeird_w_t5_3 : w_t5_3.PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 20) ⟨np, np, np, np, np, np⟩ rfl
/-- Certified primitive weirdness of `w_t5_4` (`Ω = 7`, `Δ = 4`). -/
theorem primitiveWeird_w_t5_4 : w_t5_4.PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 4) ⟨np, np, np, np, np, pr_2376097⟩ rfl
/-- Certified primitive weirdness of `w_t5_5` (`Ω = 7`, `Δ = 4`). -/
theorem primitiveWeird_w_t5_5 : w_t5_5.PrimitiveWeird :=
  primitiveWeird_of_checkSplit (K := 4) ⟨np, np, np, np, np, np⟩ rfl
/-- Certified primitive weirdness of the 2-square odd witness `w_two_sq` (`Ω = 12`, `ω = 9`). -/
theorem primitiveWeird_w_two_sq : w_two_sq.PrimitiveWeird :=
  primitiveWeird_of_checkSplit
    (K := 5700752726620463530422079039157493100311077052164834536) w_two_sq_forall rfl

end CertifiedWitnesses

end Papers.arxiv_1802_07178
