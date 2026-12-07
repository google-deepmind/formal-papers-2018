module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Common Divisors of Values
   Polynomials and common factors of indices in a Number Field", arXiv:1801.02231v2,
   https://arxiv.org/abs/1801.02231. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Papers.arxiv_1801_02231.Defs

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Local Splitting Theory for `i(K)` and Prime Factorization

This module connects the Gunji–McQuillan invariant `fieldPolyValGcd K` ($i(K)$) to the prime-ideal
factorization $p \mathcal{O}_K = \prod_{\mathfrak{P} \mid p} \mathfrak{P}^{e_{\mathfrak{P}}}$:

1. **Norm-valuation formula**: for nonzero $\alpha \in \mathcal{O}_K$ and prime $p$,
   $v_p(|N_{K/\mathbb{Q}}(\alpha)|) = \sum_{\mathfrak{P} \mid p} f_{\mathfrak{P}}
   v_{\mathfrak{P}}(\alpha)$.
2. **MacCluer's criterion**: $p \mid i(K)$ if and only if $p$ has at least $p$ distinct prime
   ideals in $\mathcal{O}_K$.
3. **CRT lower bound and singleton upper bound**: general bounds for $v_p(i(K))$ and the exact
   formula $v_p(i(K)) = k$ when $r_p = p$ with uniform $e_{\mathfrak{P}} f_{\mathfrak{P}} = k$.

## Main declarations

- `Papers.arxiv_1801_02231.isMaximal_of_mem_primesOver`
- `Papers.arxiv_1801_02231.finite_primesOver_nat`
- `Papers.arxiv_1801_02231.mem_prime_iff_multiplicity_pos`
- `Papers.arxiv_1801_02231.factorization_natAbs_norm_eq_sum`
- `Papers.arxiv_1801_02231.ramificationIdx_mul_inertiaDeg_mul_ncard_primesOver_of_isGalois`
- `Papers.arxiv_1801_02231.prime_dvd_fieldPolyValGcd_iff_le_ncard_primesOver`
- `Papers.arxiv_1801_02231.pow_dvd_fieldPolyValGcd_of_assign`
- `Papers.arxiv_1801_02231.not_pow_dvd_elemPolyValGcd_of_singleton`
- `Papers.arxiv_1801_02231.factorization_fieldPolyValGcd_eq_of_card_eq_uniform`
- `Papers.arxiv_1801_02231.not_prime_dvd_fieldPolyValGcd_of_finrank_lt`

## Source correspondence

- Background criteria cited in `main.tex` (`arXiv:1801.02231v2`, Section 1): MacCluer (1971) and
  local valuation analysis for `i(K)`.

## Formalization notes

None.
-/

public section

noncomputable section

open Ideal Polynomial Module NumberField TauCeti.NumberField UniqueFactorizationMonoid
open scoped NumberField

namespace Papers.arxiv_1801_02231

section IdealNormAndValuation

variable {K : Type*} [Field K] [NumberField K]

/-- Every prime ideal `P` of `𝓞 K` lying over `(p : ℤ)` (with `p` prime) is nonzero. -/
theorem ne_bot_of_mem_primesOver {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : P ≠ ⊥ := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  intro hbot
  have hp_mem : (p : 𝓞 K) ∈ P := by
    have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
    have h2 := Ideal.mem_comap.mp ((Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := P)) ▸ h1)
    simpa using h2
  rw [hbot, Ideal.mem_bot] at hp_mem
  exact hp.ne_zero (Nat.cast_eq_zero.mp hp_mem)

/-- Every prime ideal `P` of `𝓞 K` lying over `(p : ℤ)` (with `p` prime) is maximal. -/
theorem isMaximal_of_mem_primesOver {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : P.IsMaximal :=
  Ring.DimensionLEOne.maximalOfPrime (ne_bot_of_mem_primesOver hp hP) hP.1

omit [NumberField K] in
/-- The rational prime `p` belongs to every prime ideal `P` of `𝓞 K` lying over `(p : ℤ)`. -/
theorem natCast_mem_of_mem_primesOver {p : ℕ} {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : (p : 𝓞 K) ∈ P := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
  have h2 := Ideal.mem_comap.mp ((Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := P)) ▸ h1)
  simpa using h2

omit [NumberField K] in
/-- A rational integer `m` lies in a prime ideal `P` above `p` if and only if `p ∣ m`. -/
theorem intCast_mem_primesOver_iff {p : ℕ} {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) (m : ℤ) :
    (m : 𝓞 K) ∈ P ↔ (p : ℤ) ∣ m := by
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hover := Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := P)
  rw [← Ideal.mem_span_singleton, hover, Ideal.under_def, Ideal.mem_comap]
  rfl

/-- For a prime `p` and a prime ideal `P` of `𝓞 K` above `(p : ℤ)`,
`Ideal.absNorm P = p ^ P.inertiaDeg ℤ`. -/
theorem absNorm_prime_eq_pow_inertiaDeg {p : ℕ} (_hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    Ideal.absNorm P = p ^ P.inertiaDeg ℤ := by
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  exact (Ideal.pow_inertiaDeg p P).symm

/-- The set of primes of `𝓞 K` above a rational prime `p` is finite. -/
theorem finite_primesOver_nat {p : ℕ} (_hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).Finite :=
  Algebra.QuasiFinite.finite_primesOver (Ideal.span {(p : ℤ)})

/-- The fundamental ramification-inertia identity `∑ P ∈ primesOver p, e(P/p) f(P/p) = [K : ℚ]`. -/
theorem sum_ramification_inertia_nat {p : ℕ} (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] :
    ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = Module.finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Int.ideal_span_isMaximal_of_prime p).isPrime
  rw [Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K),
    NumberField.RingOfIntegers.rank]

/-- The prime ideal factorization `p 𝓞 K = ∏ P ∈ primesOver p, P ^ e(P/p)`. -/
theorem span_nat_eq_prod_primesOver {p : ℕ} (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] :
    Ideal.span {(p : 𝓞 K)} =
      ∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.1 ^ P.1.ramificationIdx ℤ := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have h := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 K) hp0
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  rw [h]
  exact (Finset.prod_bij (fun (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) _ ↦ P.1)
    (fun P _ ↦ by simp) (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun P hP ↦ ⟨⟨P, by simpa using hP⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- For a prime ideal `P` above `p`, `P.ramificationIdx ℤ ≥ 1`. -/
theorem ramificationIdx_pos_of_mem_primesOver {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : 0 < P.ramificationIdx ℤ := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  have hfac := span_nat_eq_prod_primesOver (K := K) hp
  by_contra h0
  have he0 : P.ramificationIdx ℤ = 0 := Nat.eq_zero_of_not_pos h0
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr (natCast_mem_of_mem_primesOver hP)
  rw [hfac] at hle
  obtain ⟨Q, -, hQle⟩ := (Ideal.IsPrime.prod_le hP.1).mp hle
  have hQne : Q.1 ≠ P := by
    intro heq
    rw [heq, he0, pow_zero] at hQle
    exact hP.1.ne_top (top_le_iff.mp (by simpa [Ideal.one_eq_top] using hQle))
  have hQle' : Q.1 ≤ P := hP.1.le_of_pow_le hQle
  exact hQne ((isMaximal_of_mem_primesOver hp Q.2).eq_of_le hP.1.ne_top hQle')

/-- For a prime ideal `P` above `p`, `P.inertiaDeg ℤ ≥ 1`. -/
theorem inertiaDeg_pos_of_mem_primesOver {p : ℕ} (_hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : 0 < P.inertiaDeg ℤ := by
  have : P.IsPrime := hP.1
  exact Ideal.inertiaDeg_pos P ℤ

/-- In a Galois number field `K / ℚ`, any prime ideal `P` above a rational prime `p`
satisfies `e(P/p) * f(P/p) * r_p = [K : ℚ]`. -/
theorem ramificationIdx_mul_inertiaDeg_mul_ncard_primesOver_of_isGalois [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    P.ramificationIdx ℤ * P.inertiaDeg ℤ * ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard =
      Module.finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Int.ideal_span_isMaximal_of_prime p).isPrime
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P Gal(K/ℚ),
    ← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P Gal(K/ℚ), mul_comm,
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (Ideal.span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ),
    IsGalois.card_aut_eq_finrank ℚ K]

/-- Count of a nonzero prime ideal `P` in `normalizedFactors I` equals `multiplicity P I`. -/
private lemma count_normalizedFactors_ideal_eq_multiplicity {P I : Ideal (𝓞 K)}
    (hP : Prime P) (_hI : I ≠ ⊥) :
    (normalizedFactors I).count P = multiplicity P I := by
  have h := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
    (b := I) hP.irreducible
  simpa [normalize_eq] using h.symm

/-- `normalizedFactors` of a `Finset` product of nonzero ideals equals the sum of their
`normalizedFactors`. -/
private lemma normalizedFactors_finset_prod_ideal {ι : Type*} (s : Finset ι)
    (f : ι → Ideal (𝓞 K)) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    normalizedFactors (∏ i ∈ s, f i) = ∑ i ∈ s, normalizedFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, normalizedFactors_one]
  | @insert a t ha ih =>
      have ha0 : f a ≠ ⊥ := hf a (Finset.mem_insert_self a t)
      have ht0 : ∀ i ∈ t, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hprod0 : (∏ i ∈ t, f i) ≠ ⊥ := Finset.prod_ne_zero_iff.mpr ht0
      rw [Finset.prod_insert ha, normalizedFactors_mul ha0 hprod0, Finset.sum_insert ha, ih ht0]

/-- The multiplicity of `P` in `Ideal.span {(p : 𝓞 K)}` equals `P.ramificationIdx ℤ`. -/
theorem multiplicity_span_nat_eq_ramificationIdx {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    multiplicity P (Ideal.span {(p : 𝓞 K)}) = P.ramificationIdx ℤ := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  have hp0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by simp [hp.ne_zero]
  have hPprime : Prime P := Ideal.prime_of_isPrime (ne_bot_of_mem_primesOver hp hP) hP.1
  rw [← count_normalizedFactors_ideal_eq_multiplicity hPprime hp0, span_nat_eq_prod_primesOver hp]
  have hprod0 : ∀ Q ∈ (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))),
      Q.1 ^ Q.1.ramificationIdx ℤ ≠ ⊥ := fun Q _ ↦
    pow_ne_zero _ (ne_bot_of_mem_primesOver hp Q.2)
  rw [normalizedFactors_finset_prod_ideal Finset.univ _ hprod0, Multiset.count_sum']
  rw [Finset.sum_eq_single ⟨P, hP⟩]
  · rw [normalizedFactors_pow, Multiset.count_nsmul,
      normalizedFactors_irreducible hPprime.irreducible, normalize_eq P,
      Multiset.count_singleton_self, mul_one]
  · intro Q _ hQne
    have hQprime : Prime Q.1 := Ideal.prime_of_isPrime (ne_bot_of_mem_primesOver hp Q.2) Q.2.1
    rw [normalizedFactors_pow, Multiset.count_nsmul,
      normalizedFactors_irreducible hQprime.irreducible, normalize_eq Q.1,
      Multiset.count_singleton]
    have hne : P ≠ Q.1 := fun h ↦ hQne (Subtype.ext h.symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every nonzero prime ideal of `𝓞 K` lies over `(q : ℤ)` for a unique rational prime `q`. -/
private lemma exists_prime_mem_primesOver_of_isPrime {Q : Ideal (𝓞 K)} (hQ0 : Q ≠ ⊥)
    [Q.IsPrime] : ∃ q : ℕ, q.Prime ∧ Q ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K) := by
  have hcomap_prime : (Q.comap (algebraMap ℤ (𝓞 K))).IsPrime := Ideal.IsPrime.comap _
  have hcomap_ne : Q.comap (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    intro hbot
    have hne0 : Ideal.absNorm Q ≠ 0 := (Ideal.absNorm_eq_zero_iff.not).mpr hQ0
    have hmem : (Ideal.absNorm Q : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 K)) := by
      rw [Ideal.mem_comap]
      simpa using Ideal.absNorm_mem Q
    rw [hbot, Ideal.mem_bot] at hmem
    exact hne0 (Int.natCast_eq_zero.mp hmem)
  set J := Q.comap (algebraMap ℤ (𝓞 K))
  set q : ℕ := Ideal.absNorm J
  have hJspan : Ideal.span {(q : ℤ)} = J := Int.ideal_span_absNorm_eq_self J
  have hqprime : q.Prime := by
    have hpint : Prime (q : ℤ) := by
      rw [← Ideal.span_singleton_prime]
      · rwa [hJspan]
      · intro h0
        rw [h0, Ideal.span_singleton_zero] at hJspan
        exact hcomap_ne hJspan.symm
    exact Nat.prime_iff_prime_int.mpr hpint
  refine ⟨q, hqprime, inferInstance, ⟨?_⟩⟩
  exact hJspan

/-- For a multiset `s` of nonzero prime ideals of `𝓞 K`, the `p`-adic valuation of the product of
their norms equals `∑_{P ∣ p} f(P/p) * s.count P`. -/
private lemma factorization_prod_absNorm_multiset {p : ℕ} (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))]
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ Q ∈ s, Q ≠ ⊥ ∧ Q.IsPrime) :
    (s.map Ideal.absNorm).prod.factorization p =
      ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.1.inertiaDeg ℤ * s.count P.1 := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons Q t ih =>
      have hQ := hs Q (Multiset.mem_cons_self Q t)
      have : Q.IsPrime := hQ.2
      have ht : ∀ R ∈ t, R ≠ ⊥ ∧ R.IsPrime := fun R hR ↦ hs R (Multiset.mem_cons_of_mem hR)
      have hQnorm0 : Ideal.absNorm Q ≠ 0 := (Ideal.absNorm_eq_zero_iff.not).mpr hQ.1
      have htnorm0 : (t.map Ideal.absNorm).prod ≠ 0 := by
        intro h0
        have hzero_mem : (0 : ℕ) ∈ t.map Ideal.absNorm := Multiset.prod_eq_zero_iff.mp h0
        obtain ⟨R, hR, hR0⟩ := Multiset.mem_map.mp hzero_mem
        exact (Ideal.absNorm_eq_zero_iff.not).mpr (ht R hR).1 hR0
      rw [Multiset.map_cons, Multiset.prod_cons, Nat.factorization_mul hQnorm0 htnorm0,
        Finsupp.add_apply, ih ht]
      obtain ⟨q, hq, hQq⟩ := exists_prime_mem_primesOver_of_isPrime hQ.1
      rw [absNorm_prime_eq_pow_inertiaDeg hq hQq, Nat.factorization_pow, Finsupp.smul_apply,
        hq.factorization, Finsupp.single_apply, smul_eq_mul]
      by_cases hqp : q = p
      · subst hqp
        simp only [ite_true, mul_one]
        let Qsub : (Ideal.span {(q : ℤ)}).primesOver (𝓞 K) := ⟨Q, hQq⟩
        have hsum : ∑ P : (Ideal.span {(q : ℤ)}).primesOver (𝓞 K),
            P.1.inertiaDeg ℤ * (Q ::ₘ t).count P.1 =
            Q.inertiaDeg ℤ + ∑ P : (Ideal.span {(q : ℤ)}).primesOver (𝓞 K),
              P.1.inertiaDeg ℤ * t.count P.1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Qsub),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Qsub)]
          have hrest : ∑ P ∈ Finset.univ.erase Qsub,
              P.1.inertiaDeg ℤ * (Q ::ₘ t).count P.1 =
              ∑ P ∈ Finset.univ.erase Qsub, P.1.inertiaDeg ℤ * t.count P.1 := by
            refine Finset.sum_congr rfl fun P hP ↦ ?_
            have hne : P.1 ≠ Q := fun h ↦ (Finset.mem_erase.mp hP).1 (Subtype.ext h)
            rw [Multiset.count_cons_of_ne hne]
          rw [hrest]
          change Q.inertiaDeg ℤ * (Q ::ₘ t).count Q + _ =
            Q.inertiaDeg ℤ + (Q.inertiaDeg ℤ * t.count Q + _)
          rw [Multiset.count_cons_self]
          ring
        exact hsum.symm
      · simp only [hqp, ite_false, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        have hne : P.1 ≠ Q := by
          intro heq
          have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
          have : Q.LiesOver (Ideal.span {(q : ℤ)}) := hQq.2
          have h1 : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := by
            rw [Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := P.1), heq,
              ← Ideal.LiesOver.over (p := Ideal.span {(q : ℤ)}) (P := Q)]
          have h2 := congrArg Ideal.absNorm h1
          simp only [Ideal.absNorm_span_singleton, Algebra.norm_self] at h2
          exact hqp h2.symm
        rw [Multiset.count_cons_of_ne hne]

/-- **Norm-valuation formula**: for any nonzero `α ∈ 𝓞 K` and prime `p`, the `p`-adic valuation
of `|N_{K/ℚ}(α)|` equals `∑_{P ∣ p} f(P/p) * v_P(α)`. -/
theorem factorization_natAbs_norm_eq_sum {p : ℕ} (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] {α : 𝓞 K} (hα : α ≠ 0) :
    (Algebra.norm ℤ α).natAbs.factorization p =
      ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        P.1.inertiaDeg ℤ * multiplicity P.1 (Ideal.span {α}) := by
  have hspan0 : Ideal.span {α} ≠ ⊥ := by simpa using hα
  rw [← Ideal.absNorm_span_singleton]
  set s := normalizedFactors (Ideal.span {α})
  have heq : s.prod = Ideal.span {α} := associated_iff_eq.mp (prod_normalizedFactors hspan0)
  have hs : ∀ Q ∈ s, Q ≠ ⊥ ∧ Q.IsPrime := by
    intro Q hQ
    have hQp := prime_of_normalized_factor Q hQ
    exact ⟨hQp.ne_zero, Ideal.isPrime_of_prime hQp⟩
  conv_lhs => rw [← heq]
  rw [map_multiset_prod, factorization_prod_absNorm_multiset hp s hs]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hPprime : Prime P.1 := Ideal.prime_of_isPrime (ne_bot_of_mem_primesOver hp P.2) P.2.1
  rw [count_normalizedFactors_ideal_eq_multiplicity hPprime hspan0]

/-- Valuation formula for `F_θ(x)` when `(x : 𝓞 K) ≠ θ`. -/
theorem factorization_natAbs_charpolyInt_eval {p : ℕ} (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] (θ : 𝓞 K) {x : ℤ}
    (hx : (x : 𝓞 K) ≠ θ) :
    ((charpolyInt θ).eval x).natAbs.factorization p =
      ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        P.1.inertiaDeg ℤ * multiplicity P.1 (Ideal.span {(x : 𝓞 K) - θ}) := by
  rw [charpolyInt_eval]
  exact factorization_natAbs_norm_eq_sum hp (sub_ne_zero.mpr hx)

/-- `α ∈ P ^ k` if and only if `k ≤ multiplicity P (Ideal.span {α})` (for `α ≠ 0`). -/
theorem mem_prime_pow_iff_le_multiplicity {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) {α : 𝓞 K} (hα : α ≠ 0) (k : ℕ) :
    α ∈ P ^ k ↔ k ≤ multiplicity P (Ideal.span {α}) := by
  have hspan0 : Ideal.span {α} ≠ ⊥ := by simpa using hα
  have hPprime : Prime P := Ideal.prime_of_isPrime (ne_bot_of_mem_primesOver hp hP) hP.1
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    ← count_normalizedFactors_ideal_eq_multiplicity hPprime hspan0]
  constructor
  · rintro ⟨J, hJ⟩
    have hpow0 : P ^ k ≠ ⊥ := pow_ne_zero k hPprime.ne_zero
    have hJ0 : J ≠ ⊥ := fun h0 ↦ hspan0 (by rw [hJ, h0, Ideal.mul_bot])
    rw [hJ, normalizedFactors_mul hpow0 hJ0, Multiset.count_add, normalizedFactors_pow,
      Multiset.count_nsmul, normalizedFactors_irreducible hPprime.irreducible, normalize_eq P,
      Multiset.count_singleton_self, mul_one]
    exact Nat.le_add_right k _
  · intro hle
    have hsub : Multiset.replicate k P ≤ normalizedFactors (Ideal.span {α}) :=
      Multiset.le_iff_count.mpr fun Q ↦ by
        by_cases hQ : Q = P
        · subst hQ; simpa using hle
        · simp [Multiset.count_replicate, Ne.symm hQ]
    have hprod_dvd : (Multiset.replicate k P).prod ∣ (normalizedFactors (Ideal.span {α})).prod :=
      Multiset.prod_dvd_prod_of_le hsub
    rw [Multiset.prod_replicate] at hprod_dvd
    exact hprod_dvd.trans (prod_normalizedFactors hspan0).dvd

/-- `α ∈ P` if and only if `0 < multiplicity P (Ideal.span {α})` (for `α ≠ 0`). -/
theorem mem_prime_iff_multiplicity_pos {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) {α : 𝓞 K} (hα : α ≠ 0) :
    α ∈ P ↔ 0 < multiplicity P (Ideal.span {α}) := by
  simpa [pow_one, Nat.succ_le_iff] using mem_prime_pow_iff_le_multiplicity hp hP hα 1

end IdealNormAndValuation

/-! ### MacCluer's criterion, CRT lower bound, and singleton upper bound -/

section PolyValGcdLocal

variable {K : Type*} [Field K] [NumberField K]

/-- If no prime ideal above `p` contains `(c : 𝓞 K) - θ`, then `p ∤ elemPolyValGcd θ`. -/
theorem not_prime_dvd_elemPolyValGcd_of_empty_fiber {p : ℕ} (hp : p.Prime)
    (θ : 𝓞 K) (c : Fin p)
    (hempty : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), ((c : ℕ) : 𝓞 K) - θ ∉ P) :
    ¬ p ∣ elemPolyValGcd θ := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  intro hθ
  have hne : (((c : ℕ) : ℤ) : 𝓞 K) ≠ θ := by
    intro heq
    have hsum := sum_ramification_inertia_nat (K := K) hp
    have hne_set : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
      by_contra hno
      rw [not_nonempty_iff] at hno
      simp at hsum
      exact Module.finrank_pos.ne' hsum.symm
    obtain ⟨P⟩ := hne_set
    apply hempty P.1 P.2
    have : ((c : ℕ) : 𝓞 K) = θ := by simpa using heq
    rw [this, sub_self]
    exact P.1.zero_mem
  have hv0 : ((charpolyInt θ).eval (c : ℤ)).natAbs.factorization p = 0 := by
    rw [factorization_natAbs_charpolyInt_eval hp θ hne]
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    have hm0 : multiplicity P.1 (Ideal.span {(((c : ℕ) : ℤ) : 𝓞 K) - θ}) = 0 := by
      by_contra hpos
      have hmem := (mem_prime_iff_multiplicity_pos hp P.2 (sub_ne_zero.mpr hne)).mpr
        (Nat.pos_of_ne_zero hpos)
      exact hempty P.1 P.2 (by simpa using hmem)
    rw [hm0, mul_zero]
  have hdvd_eval : p ∣ ((charpolyInt θ).eval (c : ℤ)).natAbs :=
    Int.natCast_dvd.mp ((dvd_elemPolyValGcd_iff θ).mp hθ (c : ℤ))
  have heval_ne0 : ((charpolyInt θ).eval (c : ℤ)).natAbs ≠ 0 := by
    rw [charpolyInt_eval]
    exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hpos := (hp.dvd_iff_one_le_factorization heval_ne0).mp hdvd_eval
  omega

/-- **MacCluer's necessity**: if `p` has strictly fewer than `p` distinct prime ideals in `𝓞 K`,
then `p` does not divide `fieldPolyValGcd K`. -/
theorem not_prime_dvd_fieldPolyValGcd_of_ncard_lt {p : ℕ} (hp : p.Prime)
    (hlt : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard < p) :
    ¬ p ∣ fieldPolyValGcd K := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  rw [prime_dvd_fieldPolyValGcd_iff hp]
  rintro ⟨θ, hθ⟩
  have hne_set : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
    have hsum := sum_ramification_inertia_nat (K := K) hp
    by_contra hno
    rw [not_nonempty_iff] at hno
    simp at hsum
    exact Module.finrank_pos.ne' hsum.symm
  let bad : Finset (Fin p) :=
    Finset.univ.filter fun c : Fin p ↦
      ∃ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), ((c : ℕ) : 𝓞 K) - θ.1 ∈ P.1
  have hbad_le : bad.card ≤ Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
    have hex : ∀ c ∈ bad, ∃ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        ((c : ℕ) : 𝓞 K) - θ.1 ∈ P.1 := fun c hc ↦ (Finset.mem_filter.mp hc).2
    choose f hf using hex
    refine Finset.card_le_card_of_injOn
      (fun c ↦ if h : c ∈ bad then f c h else Classical.choice hne_set)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ bad := hc₁
    have hc₂' : c₂ ∈ bad := hc₂
    have hf12 : f c₁ hc₁' = f c₂ hc₂' := by simpa [hc₁', hc₂'] using heq
    have h1 : ((c₁ : ℕ) : 𝓞 K) - θ.1 ∈ (f c₁ hc₁').1 := hf c₁ hc₁'
    have h2 : ((c₂ : ℕ) : 𝓞 K) - θ.1 ∈ (f c₁ hc₁').1 := by rw [hf12]; exact hf c₂ hc₂'
    have hsub : ((((c₁ : ℕ) : ℤ) - ((c₂ : ℕ) : ℤ) : ℤ) : 𝓞 K) ∈ (f c₁ hc₁').1 := by
      have := (f c₁ hc₁').1.sub_mem h1 h2
      simpa [sub_sub_sub_cancel_right] using this
    have hdvd : (p : ℤ) ∣ ((c₁ : ℕ) : ℤ) - ((c₂ : ℕ) : ℤ) :=
      (intCast_mem_primesOver_iff (f c₁ hc₁').2 _).mp hsub
    have hmod : (c₁ : ℕ) % p = (c₂ : ℕ) % p := by
      have h1' := Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd)
      exact_mod_cast h1'
    rw [Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₂.isLt] at hmod
    exact Fin.ext hmod
  have hcard_lt : bad.card < Fintype.card (Fin p) := by
    rw [Fintype.card_fin]
    have hnc : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard =
        Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  exact not_prime_dvd_elemPolyValGcd_of_empty_fiber hp θ.1 c (fun P hP hmem ↦
    hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨P, hP⟩, hmem⟩)) hθ

/-- **CRT lower bound**: given any assignment `φ : primesOver p → Fin p` and `k : ℕ` such that
for every residue class `c : Fin p`, `k ≤ ∑_{P : φ P = c} e(P/p) f(P/p)`, we have
`p ^ k ∣ fieldPolyValGcd K`. -/
theorem pow_dvd_fieldPolyValGcd_of_assign {p : ℕ} (hp : p.Prime)
    [Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))]
    (φ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → Fin p) {k : ℕ}
    (hk : ∀ c : Fin p, k ≤ ∑ P ∈ Finset.univ.filter (fun P ↦ φ P = c),
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) :
    p ^ k ∣ fieldPolyValGcd K := by
  classical
  let I : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → Ideal (𝓞 K) :=
    fun P ↦ P.1 ^ P.1.ramificationIdx ℤ
  have hcop : Pairwise fun P Q ↦ IsCoprime (I P) (I Q) := by
    intro P Q hne
    have hPmax : P.1.IsMaximal := isMaximal_of_mem_primesOver hp P.2
    have hQmax : Q.1.IsMaximal := isMaximal_of_mem_primesOver hp Q.2
    have hPQ : IsCoprime P.1 Q.1 :=
      Ideal.isCoprime_iff_sup_eq.mpr (hPmax.coprime_of_ne hQmax (fun h ↦ hne (Subtype.ext h)))
    exact (hPQ.pow_left).pow_right
  obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hcop
    (fun P ↦ Ideal.Quotient.mk (I P) ((φ P : ℕ) : 𝓞 K))
  obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hcong : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (((φ P : ℕ) : 𝓞 K) - α) ∈ P.1 ^ P.1.ramificationIdx ℤ := by
    intro P
    have hPeq := congrFun hy P
    rw [Ideal.quotientInfToPiQuotient_mk', Ideal.Quotient.eq] at hPeq
    exact (I P).neg_mem_iff.mp (by simpa [I] using hPeq)
  refine prime_pow_dvd_fieldPolyValGcd_of_nonprimitive (α := α) hp ?_
  rw [dvd_elemPolyValGcd_iff]
  intro x
  by_cases hx : (x : 𝓞 K) = α
  · rw [charpolyInt_eval, hx, sub_self, Algebra.norm_zero]
    exact dvd_zero _
  · have heval_ne : ((charpolyInt α).eval x).natAbs ≠ 0 := by
      rw [charpolyInt_eval]
      exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    rw [Int.natCast_dvd]
    rw [hp.pow_dvd_iff_le_factorization heval_ne, factorization_natAbs_charpolyInt_eval hp α hx]
    let c : Fin p := ⟨(x % (p : ℤ)).toNat, by
      have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hlt : x % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos x (Nat.cast_pos.mpr hp.pos)
      omega⟩
    have hxc : (p : ℤ) ∣ (x - (c : ℕ)) := by
      have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hceq : ((c : ℕ) : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg h0
      rw [hceq]
      exact ⟨x / (p : ℤ), by linarith [Int.emod_add_mul_ediv x (p : ℤ)]⟩
    refine (hk c).trans ?_
    refine le_trans ?_
      (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun P ↦ φ P = c) Finset.univ))
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hφP : φ P = c := (Finset.mem_filter.mp hP).2
    have hmem_pe : ((x : 𝓞 K) - α) ∈ P.1 ^ P.1.ramificationIdx ℤ := by
      have h1 : (((c : ℕ) : 𝓞 K) - α) ∈ P.1 ^ P.1.ramificationIdx ℤ := hφP ▸ hcong P
      obtain ⟨t, ht⟩ := hxc
      have h2 : ((x : 𝓞 K) - ((c : ℕ) : 𝓞 K)) ∈ P.1 ^ P.1.ramificationIdx ℤ := by
        have hpx : (x : 𝓞 K) - ((c : ℕ) : 𝓞 K) = (p : 𝓞 K) * (t : 𝓞 K) := by
          have := congrArg (Int.cast (R := 𝓞 K)) ht
          simpa using this
        rw [hpx]
        have hp_in : (p : 𝓞 K) ∈ P.1 ^ P.1.ramificationIdx ℤ := by
          have hle : Ideal.span {(p : 𝓞 K)} ≤ P.1 ^ P.1.ramificationIdx ℤ := by
            rw [span_nat_eq_prod_primesOver hp]
            exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ P))
          exact hle (Ideal.mem_span_singleton_self _)
        exact (P.1 ^ P.1.ramificationIdx ℤ).mul_mem_right (t : 𝓞 K) hp_in
      have hsum := (P.1 ^ P.1.ramificationIdx ℤ).add_mem h2 h1
      simpa [sub_add_sub_cancel] using hsum
    have hmul_le := (mem_prime_pow_iff_le_multiplicity hp P.2 (sub_ne_zero.mpr hx)
      (P.1.ramificationIdx ℤ)).mp hmem_pe
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hmul_le

/-- **MacCluer's criterion**: a prime `p` divides `fieldPolyValGcd K` if and only if `p` has at
least `p` distinct prime ideals in `𝓞 K`. -/
theorem prime_dvd_fieldPolyValGcd_iff_le_ncard_primesOver {p : ℕ} (hp : p.Prime) :
    p ∣ fieldPolyValGcd K ↔ p ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  constructor
  · intro hdvd
    by_contra hlt
    exact not_prime_dvd_fieldPolyValGcd_of_ncard_lt hp (Nat.lt_of_not_ge hlt) hdvd
  · intro hle
    have hcard : p ≤ Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
      rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hle
    let e := Fintype.equivFin ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    let φ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → Fin p :=
      fun P ↦ ⟨(e P).1 % p, Nat.mod_lt _ hp.pos⟩
    have h1 := pow_dvd_fieldPolyValGcd_of_assign hp φ (k := 1) fun c ↦ ?_
    · simpa using h1
    · let P₀ := e.symm ⟨c.1, lt_of_lt_of_le c.isLt hcard⟩
      have hP₀_mem : P₀ ∈ Finset.univ.filter (fun P ↦ φ P = c) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
        simp [φ, P₀, Nat.mod_eq_of_lt c.isLt]
      have hpos : 1 ≤ P₀.1.ramificationIdx ℤ * P₀.1.inertiaDeg ℤ :=
        Nat.mul_pos (ramificationIdx_pos_of_mem_primesOver hp P₀.2)
          (inertiaDeg_pos_of_mem_primesOver hp P₀.2)
      exact hpos.trans (Finset.single_le_sum
        (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
          P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ)
        (fun _ _ ↦ Nat.zero_le _) hP₀_mem)

/-- **Singleton upper bound**: if for a residue class `c : Fin p` and a single prime `P₀ ∣ p`,
every prime `Q ∣ p` containing `c - θ` equals `P₀`, then
`¬ p ^ (e(P₀/p) * f(P₀/p) + 1) ∣ elemPolyValGcd θ`. -/
theorem not_pow_dvd_elemPolyValGcd_of_singleton {p : ℕ} (hp : p.Prime)
    (θ : 𝓞 K) (c : Fin p) (P₀ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (huniq : ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ((c : ℕ) : 𝓞 K) - θ ∈ Q.1 → Q = P₀) :
    ¬ p ^ (P₀.1.ramificationIdx ℤ * P₀.1.inertiaDeg ℤ + 1) ∣ elemPolyValGcd θ := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  intro hdvd
  set e₀ := P₀.1.ramificationIdx ℤ
  set f₀ := P₀.1.inertiaDeg ℤ
  have hp_dvd : p ∣ elemPolyValGcd θ := (dvd_pow_self p (Nat.succ_ne_zero _)).trans hdvd
  have hne_int : ∀ z : ℤ, (z : 𝓞 K) ≠ θ := by
    intro z hz
    have h1 := (dvd_elemPolyValGcd_iff θ).mp hp_dvd (z + 1)
    rw [charpolyInt_eval, Int.cast_add, Int.cast_one, hz, add_sub_cancel_left, map_one] at h1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  let x₁ : ℤ := (c : ℕ)
  let x₂ : ℤ := (c : ℕ) + (p : ℕ)
  have hx₁ : (x₁ : 𝓞 K) ≠ θ := hne_int x₁
  have hx₂ : (x₂ : 𝓞 K) ≠ θ := hne_int x₂
  have hnot_both : ¬ (((x₁ : 𝓞 K) - θ) ∈ P₀.1 ^ (e₀ + 1) ∧
      ((x₂ : 𝓞 K) - θ) ∈ P₀.1 ^ (e₀ + 1)) := by
    rintro ⟨h1, h2⟩
    have hdiff : (p : 𝓞 K) ∈ P₀.1 ^ (e₀ + 1) := by
      have hs := (P₀.1 ^ (e₀ + 1)).sub_mem h2 h1
      have : ((x₂ : 𝓞 K) - θ) - ((x₁ : 𝓞 K) - θ) = (p : 𝓞 K) := by
        simp only [x₁, x₂, Int.cast_add, Int.cast_natCast]
        ring
      rwa [this] at hs
    have hle := (mem_prime_pow_iff_le_multiplicity hp P₀.2 (Nat.cast_ne_zero.mpr hp.ne_zero)
      (e₀ + 1)).mp hdiff
    rw [multiplicity_span_nat_eq_ramificationIdx hp P₀.2] at hle
    omega
  have hex : ∃ x : ℤ, (x : 𝓞 K) ≠ θ ∧ (p : ℤ) ∣ (x - (c : ℕ)) ∧
      ((x : 𝓞 K) - θ) ∉ P₀.1 ^ (e₀ + 1) := by
    by_cases h1 : ((x₁ : 𝓞 K) - θ) ∈ P₀.1 ^ (e₀ + 1)
    · refine ⟨x₂, hx₂, ⟨1, by simp [x₂]⟩, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩
    · exact ⟨x₁, hx₁, ⟨0, by simp [x₁]⟩, h1⟩
  obtain ⟨x, hxne, hxc, hxnot⟩ := hex
  have hm_le : multiplicity P₀.1 (Ideal.span {(x : 𝓞 K) - θ}) ≤ e₀ := by
    by_contra hgt
    have hge : e₀ + 1 ≤ multiplicity P₀.1 (Ideal.span {(x : 𝓞 K) - θ}) := by omega
    exact hxnot ((mem_prime_pow_iff_le_multiplicity hp P₀.2
      (sub_ne_zero.mpr hxne) (e₀ + 1)).mpr hge)
  have hval_le : ((charpolyInt θ).eval x).natAbs.factorization p ≤ e₀ * f₀ := by
    rw [factorization_natAbs_charpolyInt_eval hp θ hxne]
    rw [Finset.sum_eq_single P₀]
    · rw [mul_comm e₀ f₀]
      exact Nat.mul_le_mul_left f₀ hm_le
    · intro Q _ hQne
      have hm0 : multiplicity Q.1 (Ideal.span {(x : 𝓞 K) - θ}) = 0 := by
        by_contra hpos
        have hmem := (mem_prime_iff_multiplicity_pos hp Q.2 (sub_ne_zero.mpr hxne)).mpr
          (Nat.pos_of_ne_zero hpos)
        obtain ⟨t, ht⟩ := hxc
        have hmem_c : ((c : ℕ) : 𝓞 K) - θ ∈ Q.1 := by
          have hpQ : (p : 𝓞 K) * (t : 𝓞 K) ∈ Q.1 :=
            Q.1.mul_mem_right _ (natCast_mem_of_mem_primesOver Q.2)
          have hsub := Q.1.sub_mem hmem hpQ
          have heq : (x : 𝓞 K) - θ - (p : 𝓞 K) * (t : 𝓞 K) = ((c : ℕ) : 𝓞 K) - θ := by
            have hxt : (x : 𝓞 K) - ((c : ℕ) : 𝓞 K) = (p : 𝓞 K) * (t : 𝓞 K) := by
              have := congrArg (Int.cast (R := 𝓞 K)) ht
              simpa using this
            linear_combination hxt
          rwa [heq] at hsub
        exact hQne (huniq Q hmem_c)
      rw [hm0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ P₀) h
  have hdvd_x : p ^ (e₀ * f₀ + 1) ∣ ((charpolyInt θ).eval x).natAbs :=
    Int.natCast_dvd.mp ((dvd_elemPolyValGcd_iff θ).mp hdvd x)
  have heval_ne : ((charpolyInt θ).eval x).natAbs ≠ 0 := by
    rw [charpolyInt_eval]
    exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxne))
  have hge := (hp.pow_dvd_iff_le_factorization heval_ne).mp hdvd_x
  omega

/-- **Exact valuation when `r_p = p` and all `e_P f_P` equal `k`**: in any number field where
a prime `p` splits into exactly `p` prime ideals each with `e(P/p) * f(P/p) = k`, we have
`v_p(i(K)) = k`. -/
theorem factorization_fieldPolyValGcd_eq_of_card_eq_uniform {p k : ℕ} (hp : p.Prime)
    (hcard : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = p)
    (hunif : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.ramificationIdx ℤ * P.inertiaDeg ℤ = k) :
    (fieldPolyValGcd K).factorization p = k := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) hp).fintype
  have hfc : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  have hlow : p ^ k ∣ fieldPolyValGcd K := by
    let e : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ≃ Fin p :=
      (Fintype.equivFin _).trans (finCongr hfc)
    refine pow_dvd_fieldPolyValGcd_of_assign hp e fun c ↦ ?_
    have hmem : e.symm c ∈ Finset.univ.filter (fun P ↦ e P = c) := by simp
    have h1 : k = (e.symm c).1.ramificationIdx ℤ * (e.symm c).1.inertiaDeg ℤ :=
      (hunif _ (e.symm c).2).symm
    rw [h1]
    exact Finset.single_le_sum
      (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ)
      (fun _ _ ↦ Nat.zero_le _) hmem
  have hhigh : ¬ p ^ (k + 1) ∣ fieldPolyValGcd K := by
    rw [prime_pow_dvd_fieldPolyValGcd_iff hp]
    rintro ⟨θ, hθ⟩
    let S : Fin p → Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
      fun c ↦ Finset.univ.filter fun P ↦ ((c : ℕ) : 𝓞 K) - θ.1 ∈ P.1
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p)) S := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro P h1 h2
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      have hsub : ((((c₁ : ℕ) : ℤ) - ((c₂ : ℕ) : ℤ) : ℤ) : 𝓞 K) ∈ P.1 := by
        simpa [sub_sub_sub_cancel_right] using P.1.sub_mem hm1 hm2
      have hdvd := (intCast_mem_primesOver_iff P.2 _).mp hsub
      have hmod : (c₁ : ℕ) % p = (c₂ : ℕ) % p := by
        exact_mod_cast (Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd))
      rw [Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₂.isLt] at hmod
      exact hne (Fin.ext hmod)
    have hsum_le : ∑ c : Fin p, (S c).card ≤ p := by
      calc ∑ c : Fin p, (S c).card = (Finset.univ.biUnion S).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := Finset.card_le_univ _
        _ = p := hfc
    have hex_le1 : ∃ c : Fin p, (S c).card ≤ 1 := by
      by_contra hall
      push Not at hall
      have hge : ∑ _c : Fin p, 2 ≤ ∑ c : Fin p, (S c).card :=
        Finset.sum_le_sum fun c _ ↦ hall c
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
      have := hp.two_le
      omega
    obtain ⟨c, hc1⟩ := hex_le1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
    · have hne_univ : (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ, hfc]; exact hp.pos)
      obtain ⟨P₀, -⟩ := hne_univ
      have hnot := not_pow_dvd_elemPolyValGcd_of_singleton hp θ.1 c P₀ (fun Q hQ ↦ by
        have hmem : Q ∈ S c := Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact absurd hmem (Finset.notMem_empty Q))
      rw [hunif P₀.1 P₀.2] at hnot
      exact hnot hθ
    · obtain ⟨P₀, hP₀⟩ := Finset.card_eq_one.mp h1
      have hnot := not_pow_dvd_elemPolyValGcd_of_singleton hp θ.1 c P₀ (fun Q hQ ↦ by
        have hmem : Q ∈ S c := Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ⟩
        rw [hP₀, Finset.mem_singleton] at hmem
        exact hmem)
      rw [hunif P₀.1 P₀.2] at hnot
      exact hnot hθ
  have hpos := (fieldPolyValGcd_pos K).ne'
  have hge := (hp.pow_dvd_iff_le_factorization hpos).mp hlow
  have hlt : (fieldPolyValGcd K).factorization p < k + 1 := by
    by_contra hge'
    exact hhigh ((hp.pow_dvd_iff_le_factorization hpos).mpr (Nat.le_of_not_lt hge'))
  omega

/-- Any prime `p > [K : ℚ]` does not divide `fieldPolyValGcd K`. -/
theorem not_prime_dvd_fieldPolyValGcd_of_finrank_lt {p : ℕ} (hp : p.Prime)
    (hlt : Module.finrank ℚ K < p) : ¬ p ∣ fieldPolyValGcd K := by
  intro hdvd
  have hfac := hdvd.trans (fieldPolyValGcd_dvd_factorial K)
  have hle := (Nat.Prime.dvd_factorial hp).mp hfac
  omega

end PolyValGcdLocal

end Papers.arxiv_1801_02231
