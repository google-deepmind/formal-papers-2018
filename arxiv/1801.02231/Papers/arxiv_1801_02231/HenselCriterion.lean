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
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Papers.arxiv_1801_02231.Defs
public import Papers.arxiv_1801_02231.LocalTheory
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.NumberTheory.NumberField.Index.Basic
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Hensel's Criterion for `I(K)` and Zylinski's Bound

This module develops two classical criteria for the field index $I(K)$ (`fieldIndex K`) cited in
`arXiv:1801.02231v1`:

1. **Hensel's criterion**: a prime $p$ divides `fieldIndex K` if and only if for some residue
   degree $d \ge 1$ the number of primes of $\mathcal{O}_K$ above $p$ with inertia degree $d$
   strictly exceeds the number $N_p(d)$ of monic irreducible polynomials of degree $d$ over
   $\mathbb{F}_p$ (`prime_dvd_fieldIndex_iff`).
2. **Zylinski's bound**: via the counting bound $p \le d \cdot N_p(d)$ for all primes $p$ and
   $d \ge 1$ (`le_mul_ncard_monicIrreduciblesOfDegree`), every prime divisor $p$ of $I(K)$
   satisfies $p < [K : \mathbb{Q}]$ (`lt_finrank_of_dvd_fieldIndex`).

## Main declarations

- `Papers.arxiv_1801_02231.dvd_fieldIndex_of_ncard_lt`
- `Papers.arxiv_1801_02231.not_dvd_fieldIndex_of_forall_ncard_le`
- `Papers.arxiv_1801_02231.prime_dvd_fieldIndex_iff`
- `Papers.arxiv_1801_02231.le_mul_ncard_monicIrreduciblesOfDegree`
- `Papers.arxiv_1801_02231.lt_finrank_of_dvd_fieldIndex`

## Source correspondence

- Background theorems cited in `main.tex` (`arXiv:1801.02231v1`, Section 1): Hensel (1908) and
  Zylinski (1913).

## Formalization notes

None.
-/

public section

noncomputable section

open Ideal Polynomial Module NumberField TauCeti.NumberField UniqueFactorizationMonoid
open scoped NumberField

namespace Papers.arxiv_1801_02231

/-! ### Hensel's criterion for common index divisors -/

section HenselCriterion

variable {K : Type*} [Field K] [NumberField K]

/-- First-order Taylor congruence: for any `Φ ∈ ℤ[X]`, `a ∈ R`, and `π ∈ P`,
`Φ(a + π) - Φ(a) - Φ'(a) * π ∈ P ^ 2`. -/
private lemma aeval_add_sub_deriv_mem_sq {R : Type*} [CommRing R] {P : Ideal R}
    (Φ : ℤ[X]) (a : R) {π : R} (hπ : π ∈ P) :
    aeval (a + π) Φ - aeval a Φ - aeval a Φ.derivative * π ∈ P ^ 2 := by
  induction Φ using Polynomial.induction_on' with
  | add f g hf hg =>
      have hsum := (P ^ 2).add_mem hf hg
      have heq : (aeval (a + π) f - aeval a f - aeval a f.derivative * π) +
          (aeval (a + π) g - aeval a g - aeval a g.derivative * π) =
          aeval (a + π) (f + g) - aeval a (f + g) - aeval a (f + g).derivative * π := by
        simp only [map_add]
        ring
      rwa [heq] at hsum
  | monomial n c =>
      have hpow : ∀ m : ℕ, (a + π) ^ m - a ^ m - (m : R) * a ^ (m - 1) * π ∈ P ^ 2 := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
            cases k with
            | zero => simp
            | succ j =>
                have h1 : (a + π) ^ (j + 1 + 1) - a ^ (j + 1 + 1) -
                    ((j + 1 + 1 : ℕ) : R) * a ^ (j + 1) * π =
                    a * ((a + π) ^ (j + 1) - a ^ (j + 1) - ((j + 1 : ℕ) : R) * a ^ j * π) +
                    π * ((a + π) ^ (j + 1) - a ^ (j + 1)) := by
                  push_cast
                  ring
                simp only [Nat.add_sub_cancel] at ih ⊢
                rw [h1]
                refine (P ^ 2).add_mem ((P ^ 2).mul_mem_left a ih) ?_
                have hdiff : (a + π) ^ (j + 1) - a ^ (j + 1) ∈ P := by
                  have hsub : (a + π) - a ∈ P := by simpa using hπ
                  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (a + π) a (j + 1)
                  rw [hq]
                  exact P.mul_mem_right q hsub
                rw [sq]
                exact Ideal.mul_mem_mul hπ hdiff
      have hcmem := (P ^ 2).mul_mem_left (c : R) (hpow n)
      have heq : (c : R) * ((a + π) ^ n - a ^ n - (n : R) * a ^ (n - 1) * π) =
          aeval (a + π) (monomial n c) - aeval a (monomial n c) -
          aeval a (monomial n c).derivative * π := by
        simp only [derivative_monomial, aeval_monomial, eq_intCast, Int.cast_mul, Int.cast_natCast]
        ring
      rwa [heq] at hcmem

/-- If `a ≡ b (mod I)`, then `aeval a Φ - aeval b Φ ∈ I`. -/
private lemma aeval_sub_aeval_mem_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R}
    (Φ : ℤ[X]) {a b : R} (hab : a - b ∈ I) : aeval a Φ - aeval b Φ ∈ I := by
  induction Φ using Polynomial.induction_on' with
  | add f g hf hg =>
      have h := I.add_mem hf hg
      have heq : (aeval a f - aeval b f) + (aeval a g - aeval b g) =
          aeval a (f + g) - aeval b (f + g) := by
        simp only [map_add]; ring
      rwa [heq] at h
  | monomial n c =>
      obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow a b n
      have hpow : a ^ n - b ^ n ∈ I := hq ▸ I.mul_mem_right q hab
      have h := I.mul_mem_left (c : R) hpow
      have heq : (c : R) * (a ^ n - b ^ n) =
          aeval a (monomial n c) - aeval b (monomial n c) := by
        simp only [aeval_monomial, eq_intCast]; ring
      rwa [heq] at h

/-- Lifting a polynomial in `(ZMod p)[X]` to `ℤ[X]`. -/
private lemma exists_lift_zmod_poly {p : ℕ} (φ : (ZMod p)[X]) :
    ∃ Φ : ℤ[X], Φ.map (Int.castRingHom (ZMod p)) = φ :=
  Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective φ

/-- For any nonzero prime ideal `P` above `p`, there exists a uniformizer `π ∈ P \ P ^ 2`. -/
private lemma exists_uniformizer {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    ∃ π : 𝓞 K, π ∈ P ∧ π ∉ P ^ 2 := by
  by_contra h
  push Not at h
  have hle : P ≤ P ^ 2 := fun x hx ↦ h x hx
  have hP0 : P ≠ ⊥ := ne_bot_of_mem_primesOver hp hP
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hP.1
  obtain ⟨J, hJ⟩ : P ^ 2 ∣ P := Ideal.dvd_iff_le.mpr hle
  have hJ0 : J ≠ ⊥ := fun h0 ↦ hP0 (by rw [hJ, h0, Ideal.mul_bot])
  have hc := congrArg (fun I : Ideal (𝓞 K) ↦ (normalizedFactors I).count P) hJ
  rw [normalizedFactors_irreducible hPprime.irreducible, normalize_eq P,
    Multiset.count_singleton_self, normalizedFactors_mul (pow_ne_zero 2 hP0) hJ0,
    Multiset.count_add, normalizedFactors_pow, Multiset.count_nsmul,
    normalizedFactors_irreducible hPprime.irreducible, normalize_eq P,
    Multiset.count_singleton_self, mul_one] at hc
  omega

/-- If `u ∈ P \ P ^ 2`, then `Ideal.span {u ^ k} ⊔ P ^ (k + 1) = P ^ k`. -/
private lemma span_pow_sup_prime_pow_succ {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) {u : 𝓞 K}
    (huP : u ∈ P) (hu2 : u ∉ P ^ 2) (k : ℕ) :
    Ideal.span {u ^ k} ⊔ P ^ (k + 1) = P ^ k := by
  have hu0 : u ≠ 0 := fun h0 ↦ hu2 (h0 ▸ (P ^ 2).zero_mem)
  have hP0 : P ≠ ⊥ := ne_bot_of_mem_primesOver hp hP
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hP.1
  have hPmax : P.IsMaximal := isMaximal_of_mem_primesOver hp hP
  have hmul_u : multiplicity P (Ideal.span {u}) = 1 := by
    have hge : 1 ≤ multiplicity P (Ideal.span {u}) :=
      (mem_prime_pow_iff_le_multiplicity hp hP hu0 1).mp (by simpa using huP)
    have hlt : ¬ 2 ≤ multiplicity P (Ideal.span {u}) := fun h2 ↦
      hu2 ((mem_prime_pow_iff_le_multiplicity hp hP hu0 2).mpr h2)
    omega
  have huk_mem : u ^ k ∈ P ^ k := Ideal.pow_mem_pow huP k
  obtain ⟨J, hJ⟩ : P ^ k ∣ Ideal.span {u ^ k} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr huk_mem)
  have hspan_uk : Ideal.span {u ^ k} = (Ideal.span {u}) ^ k := (Ideal.span_singleton_pow u k).symm
  have hspan_uk0 : Ideal.span {u ^ k} ≠ ⊥ := by simpa using pow_ne_zero k hu0
  have hJ0 : J ≠ ⊥ := fun h0 ↦ hspan_uk0 (by rw [hJ, h0, Ideal.mul_bot])
  have hcount_uk : (normalizedFactors (Ideal.span {u ^ k})).count P = k := by
    rw [hspan_uk, normalizedFactors_pow, Multiset.count_nsmul]
    have h1 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
      (b := Ideal.span {u}) hPprime.irreducible
    rw [normalize_eq P, hmul_u] at h1
    rw [← h1, mul_one]
  have hcount_J : (normalizedFactors J).count P = 0 := by
    have hc := congrArg (fun I : Ideal (𝓞 K) ↦ (normalizedFactors I).count P) hJ
    rw [hcount_uk, normalizedFactors_mul (pow_ne_zero k hP0) hJ0, Multiset.count_add,
      normalizedFactors_pow, Multiset.count_nsmul,
      normalizedFactors_irreducible hPprime.irreducible, normalize_eq P,
      Multiset.count_singleton_self, mul_one] at hc
    omega
  have hnot_le : ¬ J ≤ P := by
    intro hle
    obtain ⟨L, hL⟩ : P ∣ J := Ideal.dvd_iff_le.mpr hle
    have hL0 : L ≠ ⊥ := fun h0 ↦ hJ0 (by rw [hL, h0, Ideal.mul_bot])
    have hc := congrArg (fun I : Ideal (𝓞 K) ↦ (normalizedFactors I).count P) hL
    rw [hcount_J, normalizedFactors_mul hP0 hL0, Multiset.count_add,
      normalizedFactors_irreducible hPprime.irreducible, normalize_eq P,
      Multiset.count_singleton_self] at hc
    omega
  have hsup : J ⊔ P = ⊤ := by
    by_contra hne
    exact hnot_le (le_sup_left.trans (hPmax.eq_of_le hne le_sup_right).symm.le)
  calc Ideal.span {u ^ k} ⊔ P ^ (k + 1)
      = P ^ k * J ⊔ P ^ k * P := by rw [hJ, pow_succ]
    _ = P ^ k * (J ⊔ P) := (Ideal.mul_sup (P ^ k) J P).symm
    _ = P ^ k * ⊤ := by rw [hsup]
    _ = P ^ k := Ideal.mul_top _

/-- **Hensel's criterion (forward direction)**: if `p` has more primes of residue degree `d` in
`𝓞 K` than there are monic irreducibles of degree `d` over `𝔽_p`, then `p ∣ fieldIndex K`. -/
theorem dvd_fieldIndex_of_ncard_lt {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hlt : (monicIrreduciblesOfDegree (ZMod p) d).ncard <
      (primesOverOfInertiaDeg K p d).ncard) :
    p ∣ fieldIndex K :=
  (dvd_fieldIndex_iff_isCommonIndexDivisor (K := K)).mpr
    (isCommonIndexDivisor_of_ncard_lt_ncard p hlt)

/-- **Hensel's criterion (converse direction)**: if for every `d` the number of primes of `𝓞 K`
above `p` of residue degree `d` is at most the number of monic irreducibles of degree `d` over
`𝔽_p`, then `p ∤ fieldIndex K`. -/
theorem not_dvd_fieldIndex_of_forall_ncard_le {p : ℕ} (hp : p.Prime)
    (hle : ∀ d : ℕ, (primesOverOfInertiaDeg K p d).ncard ≤
      (monicIrreduciblesOfDegree (ZMod p) d).ncard) :
    ¬ p ∣ fieldIndex K := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  -- Step 1: Choose pairwise distinct monic irreducibles `φ P` of degree `f_P` over `ZMod p`.
  have hex_φ : ∃ φ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → (ZMod p)[X],
      Function.Injective φ ∧
      ∀ P, φ P ∈ monicIrreduciblesOfDegree (ZMod p) (P.1.inertiaDeg ℤ) := by
    have hfiber : ∀ d : ℕ, ∃ ψ : primesOverOfInertiaDeg K p d →
        monicIrreduciblesOfDegree (ZMod p) d, Function.Injective ψ := by
      intro d
      have hfin1 : (primesOverOfInertiaDeg K p d).Finite := Set.toFinite _
      have hfin2 : (monicIrreduciblesOfDegree (ZMod p) d).Finite :=
        finite_monicIrreduciblesOfDegree (ZMod p) d
      let : Fintype (primesOverOfInertiaDeg K p d) := hfin1.fintype
      let : Fintype (monicIrreduciblesOfDegree (ZMod p) d) := hfin2.fintype
      have hcard : Fintype.card (primesOverOfInertiaDeg K p d) ≤
          Fintype.card (monicIrreduciblesOfDegree (ZMod p) d) := by
        simpa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hle d
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      exact ⟨e, e.injective⟩
    choose ψ hψ using hfiber
    have hψ_inj_het : ∀ {d₁ d₂ : ℕ} (_ : d₁ = d₂)
        (x : primesOverOfInertiaDeg K p d₁) (y : primesOverOfInertiaDeg K p d₂),
        (ψ d₁ x).1 = (ψ d₂ y).1 → x.1 = y.1 := by
      rintro d _ rfl x y h
      exact congrArg Subtype.val (hψ d (Subtype.ext h))
    refine ⟨fun P ↦ (ψ (P.1.inertiaDeg ℤ) ⟨P, (mem_primesOverOfInertiaDeg_iff p).mpr rfl⟩).1, ?_,
      fun P ↦ (ψ (P.1.inertiaDeg ℤ) ⟨P, (mem_primesOverOfInertiaDeg_iff p).mpr rfl⟩).2⟩
    intro P Q heq
    have hdegP : (ψ (P.1.inertiaDeg ℤ)
        ⟨P, (mem_primesOverOfInertiaDeg_iff p).mpr rfl⟩).1.natDegree = P.1.inertiaDeg ℤ :=
      (mem_monicIrreduciblesOfDegree_iff.mp
        (ψ (P.1.inertiaDeg ℤ) ⟨P, (mem_primesOverOfInertiaDeg_iff p).mpr rfl⟩).2).2.2
    have hdegQ : (ψ (Q.1.inertiaDeg ℤ)
        ⟨Q, (mem_primesOverOfInertiaDeg_iff p).mpr rfl⟩).1.natDegree = Q.1.inertiaDeg ℤ :=
      (mem_monicIrreduciblesOfDegree_iff.mp
        (ψ (Q.1.inertiaDeg ℤ) ⟨Q, (mem_primesOverOfInertiaDeg_iff p).mpr rfl⟩).2).2.2
    have hdf : P.1.inertiaDeg ℤ = Q.1.inertiaDeg ℤ := by dsimp only at heq; rw [← hdegP, heq, hdegQ]
    exact hψ_inj_het hdf ⟨P, (mem_primesOverOfInertiaDeg_iff p).mpr rfl⟩
      ⟨Q, (mem_primesOverOfInertiaDeg_iff p).mpr rfl⟩ heq
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := hex_φ
  have hex_Φ : ∀ P, ∃ Φ : ℤ[X], Φ.map (Int.castRingHom (ZMod p)) = φ P :=
    fun P ↦ exists_lift_zmod_poly (φ P)
  choose Φ hΦ using hex_Φ
  -- Step 2: For each `P`, find `α_P ∈ 𝓞 K` generating `𝓞 K ⧸ P` with `Φ_P(α_P) ∈ P \ P^2`.
  have hex_α : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ∃ α : 𝓞 K,
        (∀ y : 𝓞 K, ∃ g : ℤ[X], y - aeval α g ∈ P.1) ∧
        aeval α (Φ P) ∈ P.1 ∧ aeval α (Φ P) ∉ P.1 ^ 2 ∧
        ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Q ≠ P → aeval α (Φ Q) ∉ P.1 := by
    intro P
    have : P.1.IsMaximal := isMaximal_of_mem_primesOver hp P.2
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
    have : Infinite (𝓞 K) := Infinite.of_injective Int.cast Int.cast_injective
    have : Finite (𝓞 K ⧸ P.1) :=
      (Ideal.absNorm_ne_zero_iff P.1).mp ((Ideal.absNorm_eq_zero_iff.not).mpr
        (ne_bot_of_mem_primesOver hp P.2))
    let : Fintype (𝓞 K ⧸ P.1) := Fintype.ofFinite _
    let : Field (𝓞 K ⧸ P.1) := Ideal.Quotient.field _
    have hchar : CharP (𝓞 K ⧸ P.1) p := by
      refine ⟨fun n ↦ ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk P.1), Ideal.Quotient.eq_zero_iff_mem]
      simpa [Int.natCast_dvd_natCast] using intCast_mem_primesOver_iff P.2 (n : ℤ)
    let : Algebra (ZMod p) (𝓞 K ⧸ P.1) := ZMod.algebra (𝓞 K ⧸ P.1) p
    have hcard_Q : Fintype.card (𝓞 K ⧸ P.1) = p ^ P.1.inertiaDeg ℤ := by
      rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard,
        absNorm_prime_eq_pow_inertiaDeg hp P.2]
    have hφP_spec := mem_monicIrreduciblesOfDegree_iff.mp (hφ_mem P)
    have hφ_mon : (φ P).Monic := hφP_spec.1
    have hφ_irr : Irreducible (φ P) := hφP_spec.2.1
    have hφ_deg : (φ P).natDegree = P.1.inertiaDeg ℤ := hφP_spec.2.2
    have : Fact (Irreducible (φ P)) := ⟨hφ_irr⟩
    let pb := AdjoinRoot.powerBasis hφ_irr.ne_zero
    have : Module.Finite (ZMod p) (AdjoinRoot (φ P)) := Module.Finite.of_basis pb.basis
    have : Finite (AdjoinRoot (φ P)) := Module.finite_of_finite (ZMod p)
    let : Fintype (AdjoinRoot (φ P)) := Fintype.ofFinite _
    have hcard_A : Fintype.card (AdjoinRoot (φ P)) = p ^ P.1.inertiaDeg ℤ := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, pb.finrank,
        AdjoinRoot.powerBasis_dim, hφ_deg]
    let e : AdjoinRoot (φ P) ≃ₐ[ZMod p] 𝓞 K ⧸ P.1 :=
      FiniteField.algEquivOfCardEq p (hcard_A.trans hcard_Q.symm)
    let r : 𝓞 K ⧸ P.1 := e (AdjoinRoot.root (φ P))
    have he_aeval : ∀ q : (ZMod p)[X], aeval r q = e (AdjoinRoot.mk (φ P) q) := by
      intro q
      rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply]
    obtain ⟨α₀, hα₀⟩ := Ideal.Quotient.mk_surjective r
    have hmk_aeval : ∀ (α : 𝓞 K) (g : ℤ[X]), Ideal.Quotient.mk P.1 α = r →
        Ideal.Quotient.mk P.1 (aeval α g) = aeval r (g.map (Int.castRingHom (ZMod p))) := by
      intro α g hα_eq
      induction g using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
      | monomial n c =>
          simp only [aeval_monomial, Polynomial.map_monomial, map_mul, map_pow, hα_eq,
            eq_intCast, map_intCast]
    have hsurj_α : ∀ α : 𝓞 K, Ideal.Quotient.mk P.1 α = r →
        ∀ y : 𝓞 K, ∃ g : ℤ[X], y - aeval α g ∈ P.1 := by
      intro α hα_eq y
      obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (e.symm (Ideal.Quotient.mk P.1 y))
      obtain ⟨g, hg⟩ := exists_lift_zmod_poly q
      refine ⟨g, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_aeval α g hα_eq, hg, he_aeval, hq,
        AlgEquiv.apply_symm_apply, sub_self]
    have hother_α : ∀ α : 𝓞 K, Ideal.Quotient.mk P.1 α = r →
        ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Q ≠ P → aeval α (Φ Q) ∉ P.1 := by
      intro α hα_eq Q hQne hmem
      have h0 : e (AdjoinRoot.mk (φ P) (φ Q)) = 0 := by
        rw [← he_aeval, ← hΦ Q, ← hmk_aeval α (Φ Q) hα_eq, Ideal.Quotient.eq_zero_iff_mem]
        exact hmem
      have hdvd : φ P ∣ φ Q := (AdjoinRoot.mk_eq_zero).mp (e.injective (h0.trans (map_zero e).symm))
      have hφQ_spec := mem_monicIrreduciblesOfDegree_iff.mp (hφ_mem Q)
      have hassoc := hφ_irr.associated_of_dvd hφQ_spec.2.1 hdvd
      have heq := Polynomial.eq_of_monic_of_associated hφ_mon hφQ_spec.1 hassoc
      exact hQne (hφ_inj heq.symm)
    have hΦP_mem : aeval α₀ (Φ P) ∈ P.1 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_aeval α₀ (Φ P) hα₀, hΦ P, he_aeval,
        AdjoinRoot.mk_self, map_zero]
    by_cases h2 : aeval α₀ (Φ P) ∈ P.1 ^ 2
    · obtain ⟨π, hπP, hπ2⟩ := exists_uniformizer hp P.2
      have hα_eq : Ideal.Quotient.mk P.1 (α₀ + π) = r := by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hπP, add_zero, hα₀]
      refine ⟨α₀ + π, hsurj_α (α₀ + π) hα_eq, ?_, ?_, hother_α (α₀ + π) hα_eq⟩
      · rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_aeval (α₀ + π) (Φ P) hα_eq, hΦ P, he_aeval,
          AdjoinRoot.mk_self, map_zero]
      · intro hmem2
        have htaylor := aeval_add_sub_deriv_mem_sq (P := P.1) (Φ P) α₀ hπP
        have hprod2 : aeval α₀ (Φ P).derivative * π ∈ P.1 ^ 2 := by
          have hsub := (P.1 ^ 2).sub_mem ((P.1 ^ 2).sub_mem hmem2 h2) htaylor
          have heq : (aeval (α₀ + π) (Φ P) - aeval α₀ (Φ P)) -
              (aeval (α₀ + π) (Φ P) - aeval α₀ (Φ P) - aeval α₀ (Φ P).derivative * π) =
              aeval α₀ (Φ P).derivative * π := by ring
          rwa [heq] at hsub
        have hderiv_notP : aeval α₀ (Φ P).derivative ∉ P.1 := by
          intro hderivP
          have h0 : e (AdjoinRoot.mk (φ P) (φ P).derivative) = 0 := by
            rw [← he_aeval, ← hΦ P, Polynomial.derivative_map,
              ← hmk_aeval α₀ (Φ P).derivative hα₀, Ideal.Quotient.eq_zero_iff_mem]
            exact hderivP
          have hdvd : φ P ∣ (φ P).derivative :=
            (AdjoinRoot.mk_eq_zero).mp (e.injective (h0.trans (map_zero e).symm))
          have hsep : (φ P).Separable := PerfectField.separable_iff_squarefree.mpr hφ_irr.squarefree
          obtain ⟨a, b, hab⟩ := hsep
          obtain ⟨q, hq⟩ := hdvd
          have hunit : φ P * (a + b * q) = 1 := by linear_combination hab - b * hq
          exact hφ_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨a + b * q, hunit⟩)
        have hd0 : aeval α₀ (Φ P).derivative ≠ 0 := fun h0 ↦ hderiv_notP (h0 ▸ P.1.zero_mem)
        have hπ0 : π ≠ 0 := fun h0 ↦ hπ2 (h0 ▸ (P.1 ^ 2).zero_mem)
        have hPprime : Prime P.1 := Ideal.prime_of_isPrime (ne_bot_of_mem_primesOver hp P.2) P.2.1
        have hspan_d0 : Ideal.span {aeval α₀ (Φ P).derivative} ≠ ⊥ := by simpa using hd0
        have hspan_π0 : Ideal.span {π} ≠ ⊥ := by simpa using hπ0
        have hm2 := (mem_prime_pow_iff_le_multiplicity hp P.2 (mul_ne_zero hd0 hπ0) 2).mp hprod2
        have hmul_eq : multiplicity P.1 (Ideal.span {aeval α₀ (Φ P).derivative * π}) =
            multiplicity P.1 (Ideal.span {aeval α₀ (Φ P).derivative}) +
            multiplicity P.1 (Ideal.span {π}) := by
          have h1 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
            (b := Ideal.span {aeval α₀ (Φ P).derivative} * Ideal.span {π}) hPprime.irreducible
          have h2' := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
            (b := Ideal.span {aeval α₀ (Φ P).derivative}) hPprime.irreducible
          have h3 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
            (b := Ideal.span {π}) hPprime.irreducible
          rw [← Ideal.span_singleton_mul_span_singleton, h1, h2', h3,
            normalizedFactors_mul hspan_d0 hspan_π0, Multiset.count_add]
        have hmd0 : multiplicity P.1 (Ideal.span {aeval α₀ (Φ P).derivative}) = 0 := by
          by_contra hpos
          exact hderiv_notP ((mem_prime_iff_multiplicity_pos hp P.2 hd0).mpr
            (Nat.pos_of_ne_zero hpos))
        have hmπ1 : ¬ 2 ≤ multiplicity P.1 (Ideal.span {π}) := fun hge2 ↦
          hπ2 ((mem_prime_pow_iff_le_multiplicity hp P.2 hπ0 2).mpr hge2)
        omega
    · exact ⟨α₀, hsurj_α α₀ hα₀, hΦP_mem, h2, hother_α α₀ hα₀⟩
  choose α hα_surj hα_mem hα_not2 hα_other using hex_α
  -- Step 3: CRT on `P^2` + primitive perturbation mod `p^2`.
  have hcop2 : Pairwise fun P Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
      IsCoprime (P.1 ^ 2) (Q.1 ^ 2) := by
    intro P Q hne
    have hPQ : IsCoprime P.1 Q.1 := Ideal.isCoprime_iff_sup_eq.mpr
      ((isMaximal_of_mem_primesOver hp P.2).coprime_of_ne
        (isMaximal_of_mem_primesOver hp Q.2) (fun h ↦ hne (Subtype.ext h)))
    exact hPQ.pow_left.pow_right
  obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hcop2
    (fun P ↦ Ideal.Quotient.mk (P.1 ^ 2) (α P))
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨θ, hθ_dvd⟩ := exists_primitive_congruent β (pow_pos hp.pos 2)
  have hθ_cong : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), θ.1 - α P ∈ P.1 ^ 2 := by
    intro P
    have h1 : β - α P ∈ P.1 ^ 2 := by
      have hPeq := congrFun hy P
      rw [Ideal.quotientInfToPiQuotient_mk', Ideal.Quotient.eq] at hPeq
      exact hPeq
    have h2 : θ.1 - β ∈ P.1 ^ 2 := by
      obtain ⟨c, hc⟩ := hθ_dvd
      have hp2 : (p : 𝓞 K) ^ 2 ∈ P.1 ^ 2 := Ideal.pow_mem_pow (natCast_mem_of_mem_primesOver P.2) 2
      have hcast : ((p ^ 2 : ℕ) : 𝓞 K) = (p : 𝓞 K) ^ 2 := by push_cast; rfl
      rw [hc, hcast]
      exact (P.1 ^ 2).mul_mem_right c hp2
    have hsum := (P.1 ^ 2).add_mem h2 h1
    simpa [sub_add_sub_cancel] using hsum
  have hθ_cong1 : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), θ.1 - α P ∈ P.1 :=
    fun P ↦ Ideal.pow_le_self (by decide) (hθ_cong P)
  have hθ_surj1 : ∀ (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) (x : 𝓞 K),
      ∃ g ∈ θ.adjoin, x - g ∈ P.1 := by
    intro P x
    obtain ⟨f, hf⟩ := hα_surj P x
    refine ⟨aeval θ.1 f, θ.aeval_mem_adjoin f, ?_⟩
    have hdiff := aeval_sub_aeval_mem_of_sub_mem (I := P.1) f (hθ_cong1 P)
    have hsub := P.1.sub_mem hf hdiff
    have heq : (x - aeval (α P) f) - (aeval θ.1 f - aeval (α P) f) = x - aeval θ.1 f := by ring
    rwa [heq] at hsub
  have hθ_Φmem : ∀ P, aeval θ.1 (Φ P) ∈ P.1 := by
    intro P
    have hdiff := aeval_sub_aeval_mem_of_sub_mem (I := P.1) (Φ P) (hθ_cong1 P)
    have hadd := P.1.add_mem hdiff (hα_mem P)
    simpa using hadd
  have hθ_Φnot2 : ∀ P, aeval θ.1 (Φ P) ∉ P.1 ^ 2 := by
    intro P hmem2
    have hdiff := aeval_sub_aeval_mem_of_sub_mem (I := P.1 ^ 2) (Φ P) (hθ_cong P)
    have hsub := (P.1 ^ 2).sub_mem hmem2 hdiff
    exact hα_not2 P (by simpa using hsub)
  have hθ_other : ∀ P Q, Q ≠ P → aeval θ.1 (Φ Q) ∉ P.1 := by
    intro P Q hne hmem
    have hdiff := aeval_sub_aeval_mem_of_sub_mem (I := P.1) (Φ Q) (hθ_cong1 P)
    have hsub := P.1.sub_mem hmem hdiff
    exact hα_other P Q hne (by simpa using hsub)
  -- Step 4: Lift surjectivity from `P` to `P ^ k` for all `k ≥ 1`.
  have hθ_surj_pow : ∀ (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) (k : ℕ) (x : 𝓞 K),
      ∃ g ∈ θ.adjoin, x - g ∈ P.1 ^ k := by
    intro P k
    induction k with
    | zero => intro x; exact ⟨0, θ.adjoin.zero_mem, by simp [Ideal.one_eq_top]⟩
    | succ k ih =>
        intro x
        obtain ⟨g, hgA, hgx⟩ := ih x
        have hsup := span_pow_sup_prime_pow_succ hp P.2 (hθ_Φmem P) (hθ_Φnot2 P) k
        have hmem_sup : x - g ∈ Ideal.span {(aeval θ.1 (Φ P)) ^ k} ⊔ P.1 ^ (k + 1) := by
          rwa [hsup]
        obtain ⟨s, hs, r, hr, hsr⟩ := Submodule.mem_sup.mp hmem_sup
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hs
        obtain ⟨h, hhA, hbh⟩ := hθ_surj1 P b
        refine ⟨g + (aeval θ.1 (Φ P)) ^ k * h,
          θ.adjoin.add_mem hgA (θ.adjoin.mul_mem (θ.adjoin.pow_mem (θ.aeval_mem_adjoin _) _) hhA),
          ?_⟩
        have heq : x - (g + (aeval θ.1 (Φ P)) ^ k * h) =
            (aeval θ.1 (Φ P)) ^ k * (b - h) + r := by
          linear_combination -hsr
        rw [heq]
        refine (P.1 ^ (k + 1)).add_mem ?_ hr
        rw [pow_succ]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hθ_Φmem P) k) hbh
  -- Step 5: Construct CRT idempotents `e_P ∈ θ.adjoin` modulo `P ^ e_P`.
  have hex_idem : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ∃ e ∈ θ.adjoin, e - 1 ∈ P.1 ^ P.1.ramificationIdx ℤ ∧
        ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Q ≠ P → e ∈ Q.1 ^ Q.1.ramificationIdx ℤ := by
    intro P
    let gP : 𝓞 K := ∏ Q ∈ Finset.univ.erase P, aeval θ.1 (Φ Q) ^ Q.1.ramificationIdx ℤ
    have hgPA : gP ∈ θ.adjoin :=
      Subalgebra.prod_mem _ fun Q _ ↦ θ.adjoin.pow_mem (θ.aeval_mem_adjoin _) _
    have hgP_notP : gP ∉ P.1 := by
      have : P.1.IsPrime := P.2.1
      intro hmem
      obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.prod_mem_iff (p := P.1)).mp hmem
      have hQne : Q ≠ P := (Finset.mem_erase.mp hQ).1
      exact hθ_other P Q hQne (P.2.1.mem_of_pow_mem _ hQP)
    have hcop_gP : IsCoprime (Ideal.span {gP}) (P.1 ^ P.1.ramificationIdx ℤ) := by
      have h1 : IsCoprime (Ideal.span {gP}) P.1 := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have heq := (isMaximal_of_mem_primesOver hp P.2).eq_of_le hne le_sup_right
        exact hgP_notP ((Ideal.span_singleton_le_iff_mem P.1).mp (le_sup_left.trans heq.symm.le))
      exact h1.pow_right
    rw [Ideal.isCoprime_iff_exists] at hcop_gP
    obtain ⟨u, hu, v, hv, huv⟩ := hcop_gP
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨h, hhA, hbh⟩ := hθ_surj_pow P (P.1.ramificationIdx ℤ) b
    refine ⟨h * gP, θ.adjoin.mul_mem hhA hgPA, ?_, ?_⟩
    · have heq : h * gP - 1 = -(gP * (b - h) + v) := by linear_combination huv
      rw [heq]
      exact (P.1 ^ P.1.ramificationIdx ℤ).neg_mem
        ((P.1 ^ P.1.ramificationIdx ℤ).add_mem
          ((P.1 ^ P.1.ramificationIdx ℤ).mul_mem_left gP hbh) hv)
    · intro Q hQne
      have hgQ : gP ∈ Q.1 ^ Q.1.ramificationIdx ℤ := by
        have hmem_e : Q ∈ Finset.univ.erase P := Finset.mem_erase.mpr ⟨hQne, Finset.mem_univ Q⟩
        have hsplit := Finset.mul_prod_erase (Finset.univ.erase P)
          (fun R : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
            aeval θ.1 (Φ R) ^ R.1.ramificationIdx ℤ) hmem_e
        change (∏ R ∈ Finset.univ.erase P, aeval θ.1 (Φ R) ^ R.1.ramificationIdx ℤ) ∈ _
        rw [← hsplit]
        exact (Q.1 ^ Q.1.ramificationIdx ℤ).mul_mem_right _ (Ideal.pow_mem_pow (hθ_Φmem Q) _)
      exact (Q.1 ^ Q.1.ramificationIdx ℤ).mul_mem_left h hgQ
  choose e heA he_one he_zero using hex_idem
  -- Step 6: Deduce `𝓞 K = ℤ[θ] + p 𝓞 K`, hence `p ∤ θ.index`.
  have hsurj_mod_p : ∀ x : 𝓞 K, ∃ a ∈ θ.adjoin, ∃ z : 𝓞 K, x = a + (p : 𝓞 K) * z := by
    intro x
    have hex_a : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        ∃ a ∈ θ.adjoin, x - a ∈ P.1 ^ P.1.ramificationIdx ℤ :=
      fun P ↦ hθ_surj_pow P (P.1.ramificationIdx ℤ) x
    choose a haA hax using hex_a
    let A : 𝓞 K := ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), a P * e P
    have hAA : A ∈ θ.adjoin := θ.adjoin.sum_mem fun P _ ↦ θ.adjoin.mul_mem (haA P) (heA P)
    have hdiff_mem : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        x - A ∈ P.1 ^ P.1.ramificationIdx ℤ := by
      intro P
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦ a Q * e Q) (Finset.mem_univ P)
      have hrest : ∑ Q ∈ Finset.univ.erase P, a Q * e Q ∈ P.1 ^ P.1.ramificationIdx ℤ :=
        (P.1 ^ P.1.ramificationIdx ℤ).sum_mem fun Q hQ ↦
          (P.1 ^ P.1.ramificationIdx ℤ).mul_mem_left (a Q)
            (he_zero Q P (Finset.mem_erase.mp hQ).1.symm)
      have h1 : x - a P * e P ∈ P.1 ^ P.1.ramificationIdx ℤ := by
        have heq : x - a P * e P = (x - a P) - a P * (e P - 1) := by ring
        rw [heq]
        exact (P.1 ^ P.1.ramificationIdx ℤ).sub_mem (hax P)
          ((P.1 ^ P.1.ramificationIdx ℤ).mul_mem_left (a P) (he_one P))
      have heq : x - A = (x - a P * e P) - ∑ Q ∈ Finset.univ.erase P, a Q * e Q := by
        change x - (∑ Q, a Q * e Q) = _
        rw [← hsplit]; ring
      rw [heq]
      exact (P.1 ^ P.1.ramificationIdx ℤ).sub_mem h1 hrest
    have hcop_e : Pairwise fun P Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
        IsCoprime (P.1 ^ P.1.ramificationIdx ℤ) (Q.1 ^ Q.1.ramificationIdx ℤ) := by
      intro P Q hne
      have hPQ : IsCoprime P.1 Q.1 := Ideal.isCoprime_iff_sup_eq.mpr
        ((isMaximal_of_mem_primesOver hp P.2).coprime_of_ne
          (isMaximal_of_mem_primesOver hp Q.2) (fun h ↦ hne (Subtype.ext h)))
      exact hPQ.pow_left.pow_right
    have hmem_p : x - A ∈ Ideal.span {(p : 𝓞 K)} := by
      rw [span_nat_eq_prod_primesOver hp,
        Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun P _ Q _ hne ↦ hcop_e hne),
        Ideal.mem_iInf]
      intro P
      rw [Ideal.mem_iInf]
      intro _
      exact hdiff_mem P
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem_p
    exact ⟨A, hAA, z, by linear_combination hz⟩
  have hndvd_θ : ¬ p ∣ θ.index := by
    intro hdvd
    let G := 𝓞 K ⧸ θ.adjoin.toSubmodule
    have hcard_G : Nat.card G = θ.index := θ.index_def.symm
    have hfin_G : Finite G := (Nat.card_pos_iff.mp (hcard_G.symm ▸ θ.index_pos)).2
    let : Fintype G := Fintype.ofFinite G
    have hmul_surj : Function.Surjective (fun g : G ↦ p • g) := by
      intro g
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
      obtain ⟨a, haA, z, hxz⟩ := hsurj_mod_p x
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      change p • (Submodule.Quotient.mk z : G) = Submodule.Quotient.mk x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      have hsub : p • z - x = -a := by
        rw [nsmul_eq_mul, hxz]; ring
      rw [hsub]
      exact (Subalgebra.mem_toSubmodule _).mpr (θ.adjoin.neg_mem haA)
    have hmul_inj : Function.Injective (fun g : G ↦ p • g) :=
      Finite.injective_iff_surjective.mpr hmul_surj
    have hdvd_card : p ∣ Fintype.card G := by
      rwa [← Nat.card_eq_fintype_card, hcard_G]
    obtain ⟨g, hg_ord⟩ := exists_prime_addOrderOf_dvd_card p hdvd_card
    have hg0 : p • g = 0 := by rw [← hg_ord, addOrderOf_nsmul_eq_zero]
    have hge0 : g = 0 := hmul_inj (by simpa using hg0)
    rw [hge0, addOrderOf_zero] at hg_ord
    exact hp.ne_one hg_ord.symm
  intro hdvd
  exact hndvd_θ (hdvd.trans (fieldIndex_dvd_index θ))

/-- **Hensel's criterion**: a prime `p` divides `fieldIndex K` if and only if there exists a
residue degree `d` such that `p` has strictly more primes of inertia degree `d` in `𝓞 K` than
there are monic irreducible polynomials of degree `d` over `𝔽_p`. -/
theorem prime_dvd_fieldIndex_iff {p : ℕ} [Fact p.Prime] :
    p ∣ fieldIndex K ↔
      ∃ d : ℕ, (monicIrreduciblesOfDegree (ZMod p) d).ncard <
        (primesOverOfInertiaDeg K p d).ncard := by
  constructor
  · intro hdvd
    by_contra hall
    push Not at hall
    exact not_dvd_fieldIndex_of_forall_ncard_le Fact.out hall hdvd
  · rintro ⟨d, hlt⟩
    exact dvd_fieldIndex_of_ncard_lt hlt

end HenselCriterion

/-! ### Zylinski's bound -/

section Zylinski

/-- Elementary geometric-sum inequality: for `p ≥ 2` and any `m : ℕ`,
`p + ∑ k ∈ Icc 1 m, p ^ k ≤ p ^ (m + 1)`. -/
private lemma add_sum_Icc_pow_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    p + ∑ k ∈ Finset.Icc 1 m, p ^ k ≤ p ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have h2 : 2 * p ^ (m + 1) ≤ p * p ^ (m + 1) := Nat.mul_le_mul_right _ hp
      have hpow : p ^ (m + 1 + 1) = p * p ^ (m + 1) := pow_succ' p (m + 1)
      omega

/-- **Counting lower bound for irreducibles over `𝔽_p`**: for every prime `p` and `d ≥ 1`,
`p ≤ d * N_p(d)`. -/
theorem le_mul_ncard_monicIrreduciblesOfDegree {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    p ≤ d * (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : d ≠ 0 := by omega
  let F := GaloisField p d
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd0]
  have hfinF : Module.finrank (ZMod p) F = d := GaloisField.finrank p hd0
  let prim : Finset F := Finset.univ.filter fun x : F ↦ (minpoly (ZMod p) x).natDegree = d
  let sub : Finset F := Finset.univ.filter fun x : F ↦ (minpoly (ZMod p) x).natDegree < d
  have hle_deg : ∀ x : F, (minpoly (ZMod p) x).natDegree ≤ d := by
    intro x
    have hint : IsIntegral (ZMod p) x := IsIntegral.of_finite (ZMod p) x
    have h1 := IntermediateField.adjoin.finrank hint
    have h2 : Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {x}) ≤
        Module.finrank (ZMod p) F :=
      Submodule.finrank_le (IntermediateField.adjoin (ZMod p) {x}).toSubmodule
    exact h1.symm.le.trans (h2.trans_eq hfinF)
  have huniv : prim ∪ sub = Finset.univ := by
    ext x
    simp only [prim, sub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Nat.le_iff_lt_or_eq.mp (hle_deg x)).symm
  have hdisj : Disjoint prim sub := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  have hcard_sum : prim.card + sub.card = p ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, hcardF]
  have hsub_subset : sub ⊆ (Finset.Icc 1 (d / 2)).biUnion fun k ↦
      ((X ^ (p ^ k) - X : F[X]).roots).toFinset := by
    intro x hx
    have hlt : (minpoly (ZMod p) x).natDegree < d := (Finset.mem_filter.mp hx).2
    have hint : IsIntegral (ZMod p) x := IsIntegral.of_finite (ZMod p) x
    set k := (minpoly (ZMod p) x).natDegree
    have hk_pos : 1 ≤ k := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (minpoly.degree_pos hint)
    let E := IntermediateField.adjoin (ZMod p) {x}
    have hE_fin : Module.finrank (ZMod p) E = k := IntermediateField.adjoin.finrank hint
    have hk_dvd : k ∣ d := by
      have h1 : Module.finrank (ZMod p) E ∣ Module.finrank (ZMod p) F :=
        ⟨Module.finrank E F, (Module.finrank_mul_finrank (ZMod p) E F).symm⟩
      rwa [hE_fin, hfinF] at h1
    have hk_le : k ≤ d / 2 := by
      obtain ⟨m, hm⟩ := hk_dvd
      have hm2 : 2 ≤ m := by nlinarith
      have hmul : 2 * k ≤ k * m := by nlinarith
      omega
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, ?_⟩
    have hpkn : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    have hne : (X ^ (p ^ k) - X : F[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hpkn
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    let : Fintype E := Fintype.ofFinite E
    have hcardE : Fintype.card E = p ^ k := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hE_fin]
    have hxE : x ∈ E := IntermediateField.mem_adjoin_simple_self (ZMod p) x
    have hpow := FiniteField.pow_card (⟨x, hxE⟩ : E)
    rw [hcardE] at hpow
    exact congrArg Subtype.val hpow
  have hsub_le : sub.card ≤ ∑ k ∈ Finset.Icc 1 (d / 2), p ^ k := by
    calc sub.card
        ≤ ((Finset.Icc 1 (d / 2)).biUnion fun k ↦
            ((X ^ (p ^ k) - X : F[X]).roots).toFinset).card := Finset.card_le_card hsub_subset
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), ((X ^ (p ^ k) - X : F[X]).roots).toFinset.card :=
            Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), p ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hpkn : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
            calc ((X ^ (p ^ k) - X : F[X]).roots).toFinset.card
                ≤ (X ^ (p ^ k) - X : F[X]).roots.card := Multiset.toFinset_card_le _
              _ ≤ (X ^ (p ^ k) - X : F[X]).natDegree := Polynomial.card_roots' _
              _ = p ^ k := Polynomial.natDegree_X_pow_sub_X hpkn
  have hprim_ge : p ≤ prim.card := by
    have h1 := add_sum_Icc_pow_le hp.two_le (d / 2)
    have h2 : p ^ (d / 2 + 1) ≤ p ^ d := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  let irrFin : Finset (ZMod p)[X] := (finite_monicIrreduciblesOfDegree (ZMod p) d).toFinset
  have hprim_sub : prim ⊆ irrFin.biUnion fun q ↦
      ((q.map (algebraMap (ZMod p) F)).roots).toFinset := by
    intro x hx
    have hxdeg : (minpoly (ZMod p) x).natDegree = d := (Finset.mem_filter.mp hx).2
    have hint : IsIntegral (ZMod p) x := IsIntegral.of_finite (ZMod p) x
    have hq_mem : minpoly (ZMod p) x ∈ irrFin :=
      (Set.Finite.mem_toFinset _).mpr
        (mem_monicIrreduciblesOfDegree_iff.mpr
          ⟨minpoly.monic hint, minpoly.irreducible hint, hxdeg⟩)
    refine Finset.mem_biUnion.mpr ⟨minpoly (ZMod p) x, hq_mem, ?_⟩
    have hne : (minpoly (ZMod p) x).map (algebraMap (ZMod p) F) ≠ 0 :=
      ((minpoly.monic hint).map _).ne_zero
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have hprim_le : prim.card ≤ d * irrFin.card := by
    calc prim.card
        ≤ (irrFin.biUnion fun q ↦ ((q.map (algebraMap (ZMod p) F)).roots).toFinset).card :=
            Finset.card_le_card hprim_sub
      _ ≤ ∑ q ∈ irrFin, ((q.map (algebraMap (ZMod p) F)).roots).toFinset.card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ irrFin, d := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqspec := mem_monicIrreduciblesOfDegree_iff.mp ((Set.Finite.mem_toFinset _).mp hq)
            calc ((q.map (algebraMap (ZMod p) F)).roots).toFinset.card
                ≤ (q.map (algebraMap (ZMod p) F)).roots.card := Multiset.toFinset_card_le _
              _ ≤ (q.map (algebraMap (ZMod p) F)).natDegree := Polynomial.card_roots' _
              _ = d := by rw [hqspec.1.natDegree_map, hqspec.2.2]
      _ = d * irrFin.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hirr_eq : irrFin.card = (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [← hirr_eq]
  omega

/-- **Zylinski's theorem (1913)**: every prime divisor `p` of `fieldIndex K` satisfies
`p < Module.finrank ℚ K`. -/
theorem lt_finrank_of_dvd_fieldIndex {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ fieldIndex K) : p < Module.finrank ℚ K := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  obtain ⟨d, hlt⟩ := (prime_dvd_fieldIndex_iff (K := K) (p := p)).mp hdvd
  have hpos_card : 0 < (primesOverOfInertiaDeg K p d).ncard := (Nat.zero_le _).trans_lt hlt
  obtain ⟨P₀, hP₀⟩ := Set.nonempty_of_ncard_ne_zero hpos_card.ne'
  have hd_pos : 1 ≤ d := by
    have : P₀.1.inertiaDeg ℤ = d := (mem_primesOverOfInertiaDeg_iff p).mp hP₀
    rw [← this]
    exact inertiaDeg_pos_of_mem_primesOver hp P₀.2
  have hNp : p ≤ d * (monicIrreduciblesOfDegree (ZMod p) d).ncard :=
    le_mul_ncard_monicIrreduciblesOfDegree hp hd_pos
  have hsum := sum_ramification_inertia_nat (K := K) hp
  let S : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    Finset.univ.filter fun P ↦ P.1.inertiaDeg ℤ = d
  have hS_card : S.card = (primesOverOfInertiaDeg K p d).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext P
    simp [S, mem_primesOverOfInertiaDeg_iff]
  have hd_mul_le : d * S.card ≤ Module.finrank ℚ K := by
    rw [← hsum]
    calc d * S.card
        = ∑ _P ∈ S, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ S, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            have hfd : P.1.inertiaDeg ℤ = d := (Finset.mem_filter.mp hP).2
            have he1 : 1 ≤ P.1.ramificationIdx ℤ := ramificationIdx_pos_of_mem_primesOver hp P.2
            rw [hfd]
            exact Nat.le_mul_of_pos_left d he1
      _ ≤ ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
            P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hstep : d * ((monicIrreduciblesOfDegree (ZMod p) d).ncard + 1) ≤ Module.finrank ℚ K := by
    calc d * ((monicIrreduciblesOfDegree (ZMod p) d).ncard + 1)
        ≤ d * S.card := Nat.mul_le_mul_left d (by omega)
      _ ≤ Module.finrank ℚ K := hd_mul_le
  rw [mul_add, mul_one] at hstep
  omega

end Zylinski

end Papers.arxiv_1801_02231
