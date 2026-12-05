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
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Papers.arxiv_1801_02231.Defs
public import Papers.arxiv_1801_02231.LocalTheory
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.Minpoly

/-!
# Eisenstein Ramification, Irreducible Counts, and `p`-adic Hensel Criteria

This module establishes the local ramification, finite-field polynomial counting, and $p$-adic
Hensel lifting criteria used across `arXiv:1801.02231v1`:

1. **Eisenstein total ramification**: `ncard_primesOver_eq_one_of_eisenstein`.
2. **Small irreducible counts over finite fields**: $N_2(2) = 1$, $N_2(3) \ge 2$, and
   $N_3(2) \ge 3$.
3. **Inertness from irreducibility modulo $p$**: `ncard_primesOver_eq_one_of_irreducible_zmod`.
4. **Hensel lifting and $p$-adic squares**: `exists_padicInt_root_of_simple_mod` and
   `isSquare_padic_of_odd_prime`.

## Main declarations

- `Papers.arxiv_1801_02231.ncard_primesOver_eq_one_of_eisenstein`
- `Papers.arxiv_1801_02231.ncard_monicIrreduciblesOfDegree_two_two`
- `Papers.arxiv_1801_02231.two_le_ncard_monicIrreduciblesOfDegree_two_three`
- `Papers.arxiv_1801_02231.three_le_ncard_monicIrreduciblesOfDegree_three_two`
- `Papers.arxiv_1801_02231.ncard_primesOver_eq_one_of_irreducible_zmod`
- `Papers.arxiv_1801_02231.exists_padicInt_root_of_simple_mod`
- `Papers.arxiv_1801_02231.isSquare_padic_of_odd_prime`

## Source correspondence

- Local ramification, finite-field counting, and $p$-adic square/Hensel criteria for Theorems
  1.1–1.6 and Corollary 1.1 in `main.tex` (`arXiv:1801.02231v1`, Section 1).

## Formalization notes

None.
-/

public section

noncomputable section

open Ideal Polynomial Module NumberField TauCeti.NumberField UniqueFactorizationMonoid
open scoped NumberField

namespace Papers.arxiv_1801_02231

/-! ### Eisenstein total ramification and small finite-field irreducible counts -/

section EisensteinAndCounts

variable {K : Type*} [Field K] [NumberField K]

/-- If `θ ∈ 𝓞 K` is a root of a monic polynomial `f ∈ ℤ[X]` of degree `[K : ℚ]` that is Eisenstein
at a prime `p`, then `p` is totally ramified in `𝓞 K`, hence has a unique prime ideal above it. -/
theorem ncard_primesOver_eq_one_of_eisenstein {p : ℕ} (hp : p.Prime)
    {f : ℤ[X]} (hf : f.Monic) (hdeg : f.natDegree = Module.finrank ℚ K)
    (hcoeff : ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i) (hconst : ¬ ((p : ℤ) ^ 2) ∣ f.coeff 0)
    {θ : 𝓞 K} (hroot : aeval θ f = 0) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  have hsum := sum_ramification_inertia_nat (K := K) hp
  set n := Module.finrank ℚ K
  have hn_pos : 0 < n := Module.finrank_pos
  have hall : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), n ≤ P.1.ramificationIdx ℤ := by
    intro P
    set e := P.1.ramificationIdx ℤ
    have hpow_eq : θ ^ n = - ∑ i ∈ Finset.range n, (f.coeff i : 𝓞 K) * θ ^ i := by
      have h1 : aeval θ f = ∑ i ∈ Finset.range (n + 1), (f.coeff i : 𝓞 K) * θ ^ i := by
        rw [Polynomial.aeval_eq_sum_range' (n := n + 1) (by omega)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      rw [h1, Finset.sum_range_succ, ← hdeg, ← Polynomial.leadingCoeff, hf.leadingCoeff,
        Int.cast_one, one_mul, hdeg] at hroot
      exact eq_neg_of_add_eq_zero_right hroot
    have hθP : θ ∈ P.1 := by
      apply P.2.1.mem_of_pow_mem n
      rw [hpow_eq]
      refine P.1.neg_mem (P.1.sum_mem fun i hi ↦ ?_)
      obtain ⟨t, ht⟩ := hcoeff i (by rw [hdeg]; exact Finset.mem_range.mp hi)
      have hcP : (f.coeff i : 𝓞 K) ∈ P.1 := by
        rw [ht, Int.cast_mul, Int.cast_natCast]
        exact P.1.mul_mem_right _ (natCast_mem_of_mem_primesOver P.2)
      exact P.1.mul_mem_right _ hcP
    have hf0_ne : f.coeff 0 ≠ 0 := fun h0 ↦ hconst (h0 ▸ dvd_zero _)
    have hf0_not : (f.coeff 0 : 𝓞 K) ∉ P.1 ^ (e + 1) := by
      obtain ⟨c, hc⟩ := hcoeff 0 (by rw [hdeg]; exact hn_pos)
      have hc_ndvd : ¬ (p : ℤ) ∣ c := fun ⟨d, hd⟩ ↦ hconst ⟨d, by rw [hc, hd]; ring⟩
      have hc_ne0 : c ≠ 0 := fun h0 ↦ hc_ndvd (h0 ▸ dvd_zero _)
      have hc_notP : (c : 𝓞 K) ∉ P.1 := fun hmem ↦
        hc_ndvd ((intCast_mem_primesOver_iff P.2 c).mp hmem)
      intro hmem
      have hmul_le := (mem_prime_pow_iff_le_multiplicity hp P.2
        (Int.cast_ne_zero.mpr hf0_ne) (e + 1)).mp hmem
      have hspan_eq : Ideal.span {(f.coeff 0 : 𝓞 K)} =
          Ideal.span {(p : 𝓞 K)} * Ideal.span {(c : 𝓞 K)} := by
        rw [Ideal.span_singleton_mul_span_singleton, hc, Int.cast_mul, Int.cast_natCast]
      have hPprime : Prime P.1 := Ideal.prime_of_isPrime (ne_bot_of_mem_primesOver hp P.2) P.2.1
      have hp0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by simp [hp.ne_zero]
      have hc0 : Ideal.span {(c : 𝓞 K)} ≠ ⊥ := by
        intro hbot
        exact hc_ne0 (Int.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp hbot))
      have hm_mul : multiplicity P.1 (Ideal.span {(f.coeff 0 : 𝓞 K)}) =
          multiplicity P.1 (Ideal.span {(p : 𝓞 K)}) +
          multiplicity P.1 (Ideal.span {(c : 𝓞 K)}) := by
        have h1 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
          (b := Ideal.span {(p : 𝓞 K)} * Ideal.span {(c : 𝓞 K)}) hPprime.irreducible
        have h2 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
          (b := Ideal.span {(p : 𝓞 K)}) hPprime.irreducible
        have h3 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
          (b := Ideal.span {(c : 𝓞 K)}) hPprime.irreducible
        rw [hspan_eq, h1, h2, h3, normalizedFactors_mul hp0 hc0, Multiset.count_add]
      have hmc0 : multiplicity P.1 (Ideal.span {(c : 𝓞 K)}) = 0 := by
        by_contra hpos
        exact hc_notP ((mem_prime_iff_multiplicity_pos hp P.2
          (Int.cast_ne_zero.mpr hc_ne0)).mpr (Nat.pos_of_ne_zero hpos))
      rw [hm_mul, multiplicity_span_nat_eq_ramificationIdx hp P.2, hmc0, add_zero] at hmul_le
      omega
    by_contra hlt
    have hge : e + 1 ≤ n := by omega
    have hθn_mem : θ ^ n ∈ P.1 ^ (e + 1) :=
      Ideal.pow_le_pow_right hge (Ideal.pow_mem_pow hθP n)
    have hmid_mem : ∑ i ∈ (Finset.range n).erase 0, (f.coeff i : 𝓞 K) * θ ^ i ∈ P.1 ^ (e + 1) := by
      refine (P.1 ^ (e + 1)).sum_mem fun i hi ↦ ?_
      have hi0 : 0 < i := Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1
      have hiltn : i < n := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
      obtain ⟨t, ht⟩ := hcoeff i (by rw [hdeg]; exact hiltn)
      have hp_in : (p : 𝓞 K) ∈ P.1 ^ e := by
        have hle : Ideal.span {(p : 𝓞 K)} ≤ P.1 ^ e := by
          rw [span_nat_eq_prod_primesOver hp]
          exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ P))
        exact hle (Ideal.mem_span_singleton_self _)
      have hci : (f.coeff i : 𝓞 K) ∈ P.1 ^ e := by
        rw [ht, Int.cast_mul, Int.cast_natCast]
        exact (P.1 ^ e).mul_mem_right _ hp_in
      have hθi : θ ^ i ∈ P.1 := P.1.pow_mem_of_mem hθP i hi0
      rw [pow_succ]
      exact Ideal.mul_mem_mul hci hθi
    have hcoeff0_eq : (f.coeff 0 : 𝓞 K) =
        -(θ ^ n + ∑ i ∈ (Finset.range n).erase 0, (f.coeff i : 𝓞 K) * θ ^ i) := by
      have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn_pos
      have hsplit := Finset.add_sum_erase (Finset.range n)
        (fun i ↦ (f.coeff i : 𝓞 K) * θ ^ i) h0mem
      simp only [pow_zero, mul_one] at hsplit
      linear_combination hpow_eq + hsplit
    apply hf0_not
    rw [hcoeff0_eq]
    exact (P.1 ^ (e + 1)).neg_mem ((P.1 ^ (e + 1)).add_mem hθn_mem hmid_mem)
  have hnc : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard =
      Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hnc]
  have hmul_le : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) * n ≤ n := by
    have h1 : ∑ _P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), n ≤
        ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
      refine Finset.sum_le_sum fun P _ ↦ ?_
      have hf1 : 1 ≤ P.1.inertiaDeg ℤ := inertiaDeg_pos_of_mem_primesOver hp P.2
      calc n ≤ P.1.ramificationIdx ℤ := hall P
        _ = P.1.ramificationIdx ℤ * 1 := (mul_one _).symm
        _ ≤ P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := Nat.mul_le_mul_left _ hf1
    simpa [hsum] using h1
  have hcard_pos : 0 < Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
    by_contra h0
    have hc0 : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = 0 :=
      Nat.eq_zero_of_not_pos h0
    have := Fintype.card_eq_zero_iff.mp hc0
    simp at hsum
    omega
  have hcard_le1 : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by omega
    have := Nat.mul_le_mul_right n hge2
    omega
  omega

/-- Helper: a polynomial over `ZMod p` of `natDegree ∈ [1, 3]` with no roots is irreducible. -/
private lemma irreducible_zmod_of_natDegree_le_three {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hd1 : 1 ≤ g.natDegree) (hd3 : g.natDegree ≤ 3)
    (hroot : ∀ x : ZMod p, g.eval x ≠ 0) : Irreducible g :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot (Finset.mem_Icc.mpr ⟨hd1, hd3⟩) hroot

/-- Exhaustion of `ZMod 2`. -/
private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Exhaustion of `ZMod 3`. -/
private lemma zmod_three_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Arithmetic identity `1 + 1 = 0` in `ZMod 2`. -/
private lemma zmod_two_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

/-- Arithmetic identities in `ZMod 3` proved in an empty context. -/
private lemma zmod_three_facts :
    (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (1 + 1 : ZMod 3) ≠ 0 ∧
    (2 ^ 2 + 1 : ZMod 3) ≠ 0 ∧ (1 + 1 + 2 : ZMod 3) ≠ 0 ∧
    (2 ^ 2 + 2 + 2 : ZMod 3) ≠ 0 ∧ (1 + 2 * 1 + 2 : ZMod 3) ≠ 0 ∧
    (2 ^ 2 + 2 * 2 + 2 : ZMod 3) ≠ 0 ∧
    (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 := by
  decide

/-- Over `𝔽_2`, there is a unique monic irreducible polynomial of degree `2` (`X^2 + X + 1`). -/
theorem ncard_monicIrreduciblesOfDegree_two_two :
    (monicIrreduciblesOfDegree (ZMod 2) 2).ncard = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let q₀ : (ZMod 2)[X] := X ^ 2 + X + 1
  have hq₀_deg : q₀.natDegree = 2 := by dsimp only [q₀]; compute_degree!
  have hq₀_mon : q₀.Monic := by dsimp only [q₀]; monicity!
  have h111 : (1 + 1 + 1 : ZMod 2) ≠ 0 := by
    rw [zmod_two_one_add_one, zero_add]; exact one_ne_zero
  have hq₀_no_root : ∀ x : ZMod 2, q₀.eval x ≠ 0 := by
    intro x
    rcases zmod_two_eq_zero_or_one x with rfl | rfl
    · simp [q₀]
    · simpa [q₀] using h111
  have hq₀_irr : Irreducible q₀ :=
    irreducible_zmod_of_natDegree_le_three (by omega) (by omega) hq₀_no_root
  have heq : monicIrreduciblesOfDegree (ZMod 2) 2 = {q₀} := by
    ext g
    rw [mem_monicIrreduciblesOfDegree_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hmon, hirr, hdeg⟩
      have hc2 : g.coeff 2 = 1 := by
        have hlc : g.coeff g.natDegree = 1 := hmon.leadingCoeff
        rwa [hdeg] at hlc
      have hform : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
        ext n
        rcases n with _ | _ | _ | n
        · simp
        · simp
        · simp [hc2]
        · have hgt : g.natDegree < n + 3 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          simp [Polynomial.coeff_X_pow]
      have hroot : ∀ x : ZMod 2, g.eval x ≠ 0 := fun x hx ↦ by
        obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hx
        rcases hirr.isUnit_or_isUnit hu with h1 | h2
        · exact (Polynomial.irreducible_X_sub_C x).not_isUnit h1
        · have hu0 : u ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hu, h0, mul_zero])
          have hdq := congrArg Polynomial.natDegree hu
          rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hu0,
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit h2] at hdq
          omega
      have hc0 : g.coeff 0 = 1 := by
        have h0 := hroot 0
        rw [hform] at h0
        rcases zmod_two_eq_zero_or_one (g.coeff 0) with h | h
        · exfalso; apply h0; simp [h]
        · exact h
      have hc1 : g.coeff 1 = 1 := by
        have h1 := hroot 1
        rw [hform, hc0] at h1
        rcases zmod_two_eq_zero_or_one (g.coeff 1) with h | h
        · exfalso; apply h1; simp [h, zmod_two_one_add_one]
        · exact h
      rw [hform, hc0, hc1]
      simp [q₀]
    · rintro rfl
      exact ⟨hq₀_mon, hq₀_irr, hq₀_deg⟩
  rw [heq, Set.ncard_singleton]

/-- Over `𝔽_2`, there are at least `2` monic irreducible polynomials of degree `3`. -/
theorem two_le_ncard_monicIrreduciblesOfDegree_two_three :
    2 ≤ (monicIrreduciblesOfDegree (ZMod 2) 3).ncard := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let p₁ : (ZMod 2)[X] := X ^ 3 + X + 1
  let p₂ : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
  have hp₁_deg : p₁.natDegree = 3 := by dsimp only [p₁]; compute_degree!
  have hp₁_mon : p₁.Monic := by dsimp only [p₁]; monicity!
  have hp₂_deg : p₂.natDegree = 3 := by dsimp only [p₂]; compute_degree!
  have hp₂_mon : p₂.Monic := by dsimp only [p₂]; monicity!
  have h111 : (1 + 1 + 1 : ZMod 2) ≠ 0 := by
    rw [zmod_two_one_add_one, zero_add]; exact one_ne_zero
  have hp₁ : p₁ ∈ monicIrreduciblesOfDegree (ZMod 2) 3 :=
    mem_monicIrreduciblesOfDegree_iff.mpr
      ⟨hp₁_mon, irreducible_zmod_of_natDegree_le_three (by omega) (by omega)
        (fun x ↦ by
          rcases zmod_two_eq_zero_or_one x with rfl | rfl
          · simp [p₁]
          · simpa [p₁] using h111), hp₁_deg⟩
  have hp₂ : p₂ ∈ monicIrreduciblesOfDegree (ZMod 2) 3 :=
    mem_monicIrreduciblesOfDegree_iff.mpr
      ⟨hp₂_mon, irreducible_zmod_of_natDegree_le_three (by omega) (by omega)
        (fun x ↦ by
          rcases zmod_two_eq_zero_or_one x with rfl | rfl
          · simp [p₂]
          · simpa [p₂] using h111), hp₂_deg⟩
  have hne : p₁ ≠ p₂ := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := by
      simpa [p₁, p₂] using congrArg (fun q : (ZMod 2)[X] ↦ q.coeff 1) h
    exact one_ne_zero h1
  have hsub : ({p₁, p₂} : Set (ZMod 2)[X]) ⊆ monicIrreduciblesOfDegree (ZMod 2) 3 := by
    intro q hq; rcases hq with rfl | rfl <;> assumption
  calc 2 = ({p₁, p₂} : Set (ZMod 2)[X]).ncard := (Set.ncard_pair hne).symm
    _ ≤ (monicIrreduciblesOfDegree (ZMod 2) 3).ncard :=
        Set.ncard_le_ncard hsub (finite_monicIrreduciblesOfDegree (ZMod 2) 3)

/-- Over `𝔽_3`, there are at least `3` monic irreducible polynomials of degree `2`. -/
theorem three_le_ncard_monicIrreduciblesOfDegree_three_two :
    3 ≤ (monicIrreduciblesOfDegree (ZMod 3) 2).ncard := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨-, hf2, hf3, hf4, hf5, hf6, hf7, hf8, h01, h02, h12v⟩ := zmod_three_facts
  let p₁ : (ZMod 3)[X] := X ^ 2 + C 1
  let p₂ : (ZMod 3)[X] := X ^ 2 + X + C 2
  let p₃ : (ZMod 3)[X] := X ^ 2 + C 2 * X + C 2
  have hp₁_deg : p₁.natDegree = 2 := by dsimp only [p₁]; compute_degree!
  have hp₁_mon : p₁.Monic := by dsimp only [p₁]; monicity!
  have hp₂_deg : p₂.natDegree = 2 := by dsimp only [p₂]; compute_degree!
  have hp₂_mon : p₂.Monic := by dsimp only [p₂]; monicity!
  have hp₃_deg : p₃.natDegree = 2 := by dsimp only [p₃]; compute_degree!
  have hp₃_mon : p₃.Monic := by dsimp only [p₃]; monicity!
  have hp₁ : p₁ ∈ monicIrreduciblesOfDegree (ZMod 3) 2 :=
    mem_monicIrreduciblesOfDegree_iff.mpr
      ⟨hp₁_mon, irreducible_zmod_of_natDegree_le_three (by omega) (by omega)
        (fun x ↦ by
          rcases zmod_three_cases x with rfl | rfl | rfl
          · simp [p₁]
          · simpa [p₁] using hf3
          · simpa [p₁] using hf4), hp₁_deg⟩
  have hp₂ : p₂ ∈ monicIrreduciblesOfDegree (ZMod 3) 2 :=
    mem_monicIrreduciblesOfDegree_iff.mpr
      ⟨hp₂_mon, irreducible_zmod_of_natDegree_le_three (by omega) (by omega)
        (fun x ↦ by
          rcases zmod_three_cases x with rfl | rfl | rfl
          · simpa [p₂] using hf2
          · simpa [p₂] using hf5
          · simpa [p₂] using hf6), hp₂_deg⟩
  have hp₃ : p₃ ∈ monicIrreduciblesOfDegree (ZMod 3) 2 :=
    mem_monicIrreduciblesOfDegree_iff.mpr
      ⟨hp₃_mon, irreducible_zmod_of_natDegree_le_three (by omega) (by omega)
        (fun x ↦ by
          rcases zmod_three_cases x with rfl | rfl | rfl
          · simpa [p₃] using hf2
          · simpa [p₃] using hf7
          · simpa [p₃] using hf8), hp₃_deg⟩
  have hc1_p₁ : p₁.coeff 1 = 0 := by simp [p₁, Polynomial.coeff_one]
  have hc1_p₂ : p₂.coeff 1 = 1 := by simp [p₂]
  have hc1_p₃ : p₃.coeff 1 = 2 := by simp [p₃, Polynomial.coeff_C]
  have h12 : p₁ ≠ p₂ := fun h ↦ h01 (by rw [← hc1_p₁, ← hc1_p₂, h])
  have h13 : p₁ ≠ p₃ := fun h ↦ h02 (by rw [← hc1_p₁, ← hc1_p₃, h])
  have h23 : p₂ ≠ p₃ := fun h ↦ h12v (by rw [← hc1_p₂, ← hc1_p₃, h])
  have hsub : ({p₁, p₂, p₃} : Set (ZMod 3)[X]) ⊆ monicIrreduciblesOfDegree (ZMod 3) 2 := by
    intro q hq; rcases hq with rfl | rfl | rfl <;> assumption
  have hcard3 : ({p₁, p₂, p₃} : Set (ZMod 3)[X]).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  calc 3 = ({p₁, p₂, p₃} : Set (ZMod 3)[X]).ncard := hcard3.symm
    _ ≤ (monicIrreduciblesOfDegree (ZMod 3) 2).ncard :=
        Set.ncard_le_ncard hsub (finite_monicIrreduciblesOfDegree (ZMod 3) 2)

/-- If `θ ∈ 𝓞 K` annihilates a monic `f ∈ ℤ[X]` of degree `[K : ℚ]` whose image in `ℚ[X]` is
irreducible, then `θ` generates `K` over `ℚ` and `minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ)`. -/
theorem minpoly_rat_and_adjoin_of_root {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hdeg : f.natDegree = Module.finrank ℚ K) {θ : 𝓞 K} (hroot : aeval θ f = 0) :
    minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have hmin_rat : minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (hf.map _)).symm
    have hmap : aeval (θ : K) f = algebraMap (𝓞 K) K (aeval θ f) := by
      simpa using (Polynomial.aeval_algebraMap_apply K θ f)
    have h1 : aeval (θ : K) f = 0 := by rw [hmap, hroot, map_zero]
    have h2 : aeval (θ : K) (f.map (Int.castRingHom ℚ)) = aeval (θ : K) f := by
      simpa using (Polynomial.aeval_map_algebraMap ℚ (θ : K) f)
    exact h2.trans h1
  refine ⟨hmin_rat, ?_⟩
  let E := IntermediateField.adjoin ℚ {(θ : K)}
  have hfin : Module.finrank ℚ E = Module.finrank ℚ K := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ _), hmin_rat,
      hf.natDegree_map, hdeg]
  have hE_sub : E.toSubalgebra.toSubmodule = (⊤ : Submodule ℚ K) :=
    Submodule.eq_top_of_finrank_eq hfin
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsAlgebraic.of_finite ℚ _)]
  exact Subalgebra.toSubmodule_injective hE_sub

/-- If `θ ∈ 𝓞 K` is a root of a monic `f ∈ ℤ[X]` of degree `[K : ℚ]` whose reduction modulo a
prime `p` is irreducible over `𝔽_p`, then `p` is inert in `𝓞 K` (unique prime above `p`, with
ramification index `1` and inertia degree `[K : ℚ]`). -/
theorem ncard_primesOver_eq_one_of_irreducible_zmod {p : ℕ} [Fact p.Prime]
    {f : ℤ[X]} (hf : f.Monic) (hdeg : f.natDegree = Module.finrank ℚ K)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    {θ : 𝓞 K} (hroot : aeval θ f = 0) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 ∧
      ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = Module.finrank ℚ K := by
  have hirr_rat : Irreducible (f.map (Int.castRingHom ℚ)) := by
    have hirr_int : Irreducible f :=
      Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f hf hirr
    exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hf.isPrimitive).mp hirr_int
  obtain ⟨hmin_rat, hprim_θ⟩ := minpoly_rat_and_adjoin_of_root hf hirr_rat hdeg hroot
  let θp : IntegralPrimitiveElement K := ⟨θ, hprim_θ⟩
  have hmin_int : minpoly ℤ θ = f := by
    have h1 : (minpoly ℤ θ).map (Int.castRingHom ℚ) = f.map (Int.castRingHom ℚ) := by
      have h2 := RingOfIntegers.minpoly_rat_coe θ
      rw [hmin_rat] at h2
      simpa using h2.symm
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective h1
  have hndvd_idx : ¬ p ∣ θp.index :=
    θp.not_dvd_index_of_squarefree_map (by rw [hmin_int]; exact hirr.squarefree)
  have hndvd_exp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ := fun hexp ↦
    hndvd_idx ((IntegralPrimitiveElement.dvd_index_iff_dvd_exponent θp).mpr hexp)
  have hnf : normalizedFactors ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) =
      {f.map (Int.castRingHom (ZMod p))} := by
    rw [hmin_int, normalizedFactors_irreducible hirr, (hf.map _).normalize_eq_self]
  have hcard_fac : (NumberField.RingOfIntegers.monicFactorsMod θ p).card = 1 := by
    change (normalizedFactors ((minpoly ℤ θ).map (Int.castRingHom (ZMod p)))).toFinset.card = 1
    rw [hnf]
    simp
  have hnc : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 := by
    rw [RingOfIntegers.ncard_primesOver_eq_card_monicFactorsMod θ hndvd_exp, hcard_fac]
  refine ⟨hnc, fun P hP ↦ ?_⟩
  let hfac := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hndvd_exp ⟨P, hP⟩
  have hfeq : (hfac : (ZMod p)[X]) = f.map (Int.castRingHom (ZMod p)) := by
    have hmem' : (hfac : (ZMod p)[X]) ∈
        (normalizedFactors ((minpoly ℤ θ).map (Int.castRingHom (ZMod p)))).toFinset := hfac.2
    rw [hnf, Multiset.toFinset_singleton, Finset.mem_singleton] at hmem'
    exact hmem'
  have hf_deg : P.inertiaDeg ℤ = Module.finrank ℚ K := by
    have h1 := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply
      hndvd_exp ⟨P, hP⟩
    change P.inertiaDeg ℤ = (hfac : (ZMod p)[X]).natDegree at h1
    rw [h1, hfeq, hf.natDegree_map, hdeg]
  have he_eq : P.ramificationIdx ℤ = 1 := by
    classical
    let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
      (finite_primesOver_nat (K := K) Fact.out).fintype
    have hsum := sum_ramification_inertia_nat (K := K) (Fact.out : p.Prime)
    have hle : P.ramificationIdx ℤ * P.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
        Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨P, hP⟩)
    rw [hf_deg] at hle
    have hpos : 0 < P.ramificationIdx ℤ := ramificationIdx_pos_of_mem_primesOver Fact.out hP
    have hfn : 0 < Module.finrank ℚ K := Module.finrank_pos
    nlinarith
  exact ⟨he_eq, hf_deg⟩

end EisensteinAndCounts

/-! ### Hensel lifting and `p`-adic squares -/

section PadicHenselAndSquares

/-- Helper: for `m : ℤ` and `f : ℤ[X]`, `aeval (m : ℤ_[p]) f = (f.eval m : ℤ_[p])`. -/
private lemma aeval_padicInt_intCast {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (m : ℤ) :
    aeval (m : ℤ_[p]) f = ((f.eval m : ℤ) : ℤ_[p]) := by
  have h := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (R := ℤ) (A := ℤ_[p]) m f
  simpa using h

/-- Hensel's lemma for integer polynomials: a simple root modulo `p` lifts to a root in `ℤ_[p]`. -/
theorem exists_padicInt_root_of_simple_mod {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (a : ℤ)
    (hroot : (p : ℤ) ∣ f.eval a) (hderiv : ¬ (p : ℤ) ∣ f.derivative.eval a) :
    ∃ r : ℤ_[p], aeval r f = 0 := by
  have hp : p.Prime := Fact.out
  have hfa : ‖aeval (a : ℤ_[p]) f‖ < 1 := by
    rw [aeval_padicInt_intCast]
    obtain ⟨c, hc⟩ := hroot
    rw [hc, Int.cast_mul, Int.cast_natCast, norm_mul, PadicInt.norm_p]
    have hle : ‖(c : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    calc (p : ℝ)⁻¹ * ‖(c : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
      _ < 1 := by simpa using hinv
  have hda : ‖aeval (a : ℤ_[p]) f.derivative‖ = 1 := by
    rw [aeval_padicInt_intCast]
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
    have h0 : PadicInt.toZMod ((f.derivative.eval a : ℤ) : ℤ_[p]) = 0 := by
      rw [hz, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact hderiv h0
  have hnorm : ‖aeval (a : ℤ_[p]) f‖ < ‖aeval (a : ℤ_[p]) f.derivative‖ ^ 2 := by
    rw [hda, one_pow]; exact hfa
  obtain ⟨r, hr, -⟩ := hensels_lemma hnorm
  exact ⟨r, hr⟩

/-- Criterion for a nonzero integer `d` to be a square in `ℚ_[p]` for an odd prime `p`:
`v_p(d)` is even and the `p`-free part `d / p^{v_p(d)}` is a quadratic residue modulo `p`. -/
theorem isSquare_padic_of_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {d : ℤ} (hd : d ≠ 0) :
    IsSquare (d : ℚ_[p]) ↔
      Even (padicValInt p d) ∧
      ∃ u : ZMod p, u ^ 2 = ((d / (p : ℤ) ^ padicValInt p d : ℤ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  set k := padicValInt p d
  have hpow_dvd : (p : ℤ) ^ k ∣ d := by
    have hnat : p ^ k ∣ d.natAbs := pow_multiplicity_dvd p d.natAbs
    exact Int.ofNat_dvd_left.mpr hnat
  set m : ℤ := d / (p : ℤ) ^ k
  have hdm : d = (p : ℤ) ^ k * m := (Int.mul_ediv_cancel' hpow_dvd).symm
  have hm_ndvd : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpow1 : (p : ℤ) ^ (k + 1) ∣ d := by
      obtain ⟨t, ht⟩ := hpm
      exact ⟨t, by rw [hdm, ht, pow_succ]; ring⟩
    have hnat1 : p ^ (k + 1) ∣ d.natAbs := Int.ofNat_dvd_left.mp (by simpa using hpow1)
    have hle : k + 1 ≤ multiplicity p d.natAbs :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Int.natAbs_ne_zero.mpr hd)).mp hnat1
    change k + 1 ≤ k at hle
    omega
  have hm0 : m ≠ 0 := fun h0 ↦ hm_ndvd (h0 ▸ dvd_zero _)
  have hm_norm : ‖(m : ℚ_[p])‖ = 1 := by
    have hval : Padic.valuation (m : ℚ_[p]) = 0 := by
      rw [Padic.valuation_intCast m]
      have : padicValInt p m = 0 := padicValInt.eq_zero_of_not_dvd hm_ndvd
      simp [this]
    rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hm0), hval, neg_zero, zpow_zero]
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun h0 ↦ (Int.cast_ne_zero.mpr hd) (by rw [hx, h0, mul_zero])
    have hdval : Padic.valuation (d : ℚ_[p]) = (k : ℤ) := Padic.valuation_intCast d
    have h2val : (k : ℤ) = 2 * Padic.valuation x := by
      rw [← hdval, hx, Padic.valuation_mul hx0 hx0]
      ring
    have hk_even : Even k := ⟨(Padic.valuation x).toNat, by omega⟩
    obtain ⟨t, ht⟩ := hk_even
    have hy_eq : (x / (p : ℚ_[p]) ^ t) ^ 2 = (m : ℚ_[p]) := by
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hdm' : (d : ℚ_[p]) = (p : ℚ_[p]) ^ k * (m : ℚ_[p]) := by exact_mod_cast hdm
      have htk : t * 2 = k := by omega
      calc (x / (p : ℚ_[p]) ^ t) ^ 2
          = (x * x) / ((p : ℚ_[p]) ^ t) ^ 2 := by rw [div_pow, sq x]
        _ = (d : ℚ_[p]) / (p : ℚ_[p]) ^ k := by rw [← hx, ← pow_mul, htk]
        _ = ((p : ℚ_[p]) ^ k * (m : ℚ_[p])) / (p : ℚ_[p]) ^ k := by rw [hdm']
        _ = (m : ℚ_[p]) := mul_div_cancel_left₀ _ (pow_ne_zero k hp0)
    have hy_norm : ‖x / (p : ℚ_[p]) ^ t‖ = 1 := by
      have hsq : ‖x / (p : ℚ_[p]) ^ t‖ ^ 2 = 1 := by
        rw [← norm_pow, hy_eq, hm_norm]
      nlinarith [norm_nonneg (x / (p : ℚ_[p]) ^ t)]
    let y : ℤ_[p] := ⟨x / (p : ℚ_[p]) ^ t, le_of_eq hy_norm⟩
    have hy_sq : y ^ 2 = (m : ℤ_[p]) := by
      apply Subtype.ext
      change (y : ℚ_[p]) ^ 2 = (m : ℚ_[p])
      exact hy_eq
    refine ⟨⟨t, ht⟩, PadicInt.toZMod y, ?_⟩
    have h1 := congrArg PadicInt.toZMod hy_sq
    rw [map_pow, map_intCast] at h1
    exact h1
  · rintro ⟨⟨t, ht⟩, u, hu⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
    have hroot : (p : ℤ) ∣ (X ^ 2 - C m : ℤ[X]).eval a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hu]
    have hderiv : ¬ (p : ℤ) ∣ (X ^ 2 - C m : ℤ[X]).derivative.eval a := by
      have hder : (X ^ 2 - C m : ℤ[X]).derivative = 2 * X := by
        simp [derivative_sub, derivative_pow, derivative_X]
      rw [hder, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      intro hdvd
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h2 | ha
      · have h2p : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
        rcases (Nat.dvd_prime Nat.prime_two).mp h2p with h1 | h2'
        · exact hp.ne_one h1
        · exact hp2 h2'
      · have ha2 : (p : ℤ) ∣ a ^ 2 := dvd_pow ha (by decide)
        have hsub := dvd_sub ha2 hroot
        exact hm_ndvd (by simpa using hsub)
    obtain ⟨y, hy⟩ := exists_padicInt_root_of_simple_mod (X ^ 2 - C m) a hroot hderiv
    have hy_sq : (y : ℚ_[p]) ^ 2 = (m : ℚ_[p]) := by
      have h1 : y ^ 2 - (m : ℤ_[p]) = 0 := by simpa using hy
      have h2 : y ^ 2 = (m : ℤ_[p]) := sub_eq_zero.mp h1
      have h3 := congrArg (Subtype.val : ℤ_[p] → ℚ_[p]) h2
      simpa using h3
    refine ⟨(p : ℚ_[p]) ^ t * (y : ℚ_[p]), ?_⟩
    have hdm' : (d : ℚ_[p]) = (p : ℚ_[p]) ^ k * (m : ℚ_[p]) := by exact_mod_cast hdm
    rw [hdm', ← hy_sq, ht, pow_add]
    ring

end PadicHenselAndSquares

end Papers.arxiv_1801_02231
