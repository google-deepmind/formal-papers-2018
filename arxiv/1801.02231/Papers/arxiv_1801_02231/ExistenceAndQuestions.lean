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

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Papers.arxiv_1801_02231.Defs

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Papers.arxiv_1801_02231.HenselCriterion
import Papers.arxiv_1801_02231.LocalCriteria
import Papers.arxiv_1801_02231.LocalTheory
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Existence Theorem, Tower Inequality, and Answers to Questions 1 and 2

This module formalizes the existence theorem and the answers to Questions 1 and 2 of Ayad–Kihel
from Section 1 of `arXiv:1801.02231v2`:

1. **Theorem 1.1** (`exists_numberField_prime_dvd_fieldPolyValGcd`): for every prime $p$ and degree
   $n$ with $p \le n$, there exists a number field $K$ of degree $n$ over $\mathbb{Q}$ with
   $p \mid i(K)$. The witness is constructed explicitly via an Eisenstein polynomial at a prime
   $q > p$ whose values on $\mathbb{Z}$ are identically $0 \pmod p$.
2. **Ayad–Kihel tower inequality** (`mul_factorization_fieldPolyValGcd_le` and
   `pow_finrank_fieldPolyValGcd_dvd`): for any extension of number fields $K_1 \subseteq K$ of
   relative degree $m = [K : K_1]$ and any prime $p$, $m \cdot v_p(i(K_1)) \le v_p(i(K))$.
3. **Question 2 non-equivalence** (`question_two_not_equivalent` and
   `question_two_not_equivalent_primitive`): the equality $m v_p(i(K_1)) = v_p(i(K))$ is not
   equivalent to the condition that every (or every primitive) $\beta \in \mathcal{O}_K$ with
   $v_p(i(\beta)) = v_p(i(K))$ is congruent modulo $p$ to some $\alpha \in \mathcal{O}_{K_1}$;
   witnessed by $K_1 = \mathbb{Q}$, $K = \mathbb{Q}[X]/(X^2 - X - 1) \cong \mathbb{Q}(\sqrt{5})$,
   and $p = 2$.
4. **Question 1 remark refutation** (`degree_six_two_primes_over_three_valuations_zero`,
   `degree_six_two_primes_over_three_valuations_eq`, `question_one_degree_six_refutation`, and
   `exists_degree_six_split_two_primes_over_three`): in every degree-$6$ number field $K$ in which
   the prime $3$ has exactly $2$ prime ideals above it (in particular whenever
   $3 \mathcal{O}_K = P_1 P_2$), both $v_3(I(K)) = 0$ and $v_3(i(K)) = 0$.

## Main declarations

- `Papers.arxiv_1801_02231.exists_numberField_prime_dvd_fieldPolyValGcd`
- `Papers.arxiv_1801_02231.exists_numberField_prime_dvd_fieldPolyValGcd_iff`
- `Papers.arxiv_1801_02231.charpolyInt_eval_algebraMap`
- `Papers.arxiv_1801_02231.mul_factorization_fieldPolyValGcd_le`
- `Papers.arxiv_1801_02231.pow_finrank_fieldPolyValGcd_dvd`
- `Papers.arxiv_1801_02231.question_two_not_equivalent_primitive`
- `Papers.arxiv_1801_02231.question_two_not_equivalent`
- `Papers.arxiv_1801_02231.degree_six_two_primes_over_three_valuations_zero`
- `Papers.arxiv_1801_02231.degree_six_two_primes_over_three_valuations_eq`
- `Papers.arxiv_1801_02231.question_one_degree_six_refutation`
- `Papers.arxiv_1801_02231.exists_degree_six_split_two_primes_over_three`

## Source correspondence

- `main.tex` (`arXiv:1801.02231v2`, Section 1):
  - Theorem 1.1 (L149–154): `exists_numberField_prime_dvd_fieldPolyValGcd`
  - Ayad–Kihel tower inequality (L137): `mul_factorization_fieldPolyValGcd_le`
  - Question 2 non-equivalence (L137–141): `question_two_not_equivalent`,
    `question_two_not_equivalent_primitive`
  - Question 1 remark (L133): `degree_six_two_primes_over_three_valuations_zero`,
    `degree_six_two_primes_over_three_valuations_eq`, `question_one_degree_six_refutation`,
    `exists_degree_six_split_two_primes_over_three`

## Formalization notes

- `main.tex` L133 (`arXiv:1801.02231v2`) claims examples of degree-$6$ number fields
  $\mathbb{K}_1, \mathbb{K}_2$ in which $3$ has splitting type $P_1 P_2$ yet
  $v_3(I(\mathbb{K}_1)) \neq v_3(I(\mathbb{K}_2))$. As proved in
  `degree_six_two_primes_over_three_valuations_zero` and `question_one_degree_six_refutation`,
  whenever $[K : \mathbb{Q}] = 6$ and $3$ has only $2$ prime ideals in $\mathcal{O}_K$ (in
  particular whenever $3\mathcal{O}_K = P_1 P_2$), both $v_3(I(K)) = 0$ and $v_3(i(K)) = 0$ hold
  unconditionally.
-/

public section

noncomputable section

open Ideal Polynomial Module NumberField TauCeti.NumberField
open scoped NumberField

namespace Papers.arxiv_1801_02231

/-! ### Existence of a degree-`n` number field with `p ∣ i(K)` for `p ≤ n` -/

section Theorem1

/-- Auxiliary monic polynomial `(∏_{i < p} (X - i)) * X ^ (n - p)` in `ℤ[X]`. -/
private def thm1BasePoly (n p : ℕ) : ℤ[X] :=
  (∏ i ∈ Finset.range p, (X - C (i : ℤ))) * X ^ (n - p)

/-- Explicit Eisenstein witness polynomial
`X ^ n + q ^ (p - 1) * (thm1BasePoly n p - X ^ n) + p * q`. -/
private def thm1Poly (n p q : ℕ) : ℤ[X] :=
  X ^ n + C ((q : ℤ) ^ (p - 1)) * (thm1BasePoly n p - X ^ n) + C ((p * q : ℕ) : ℤ)

private lemma thm1BasePoly_monic_and_natDegree {n p : ℕ} (hpn : p ≤ n) :
    (thm1BasePoly n p).Monic ∧ (thm1BasePoly n p).natDegree = n := by
  have hprod_mon : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (i : ℤ)
  have hprod_deg : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.range p) (f := fun i ↦ X - C (i : ℤ))
      fun i _ ↦ Polynomial.monic_X_sub_C (i : ℤ)]
    have h1 : ∀ i ∈ Finset.range p, (X - C (i : ℤ)).natDegree = 1 :=
      fun i _ ↦ Polynomial.natDegree_X_sub_C (i : ℤ)
    rw [Finset.sum_congr rfl h1]
    simp
  have hpow_mon : (X ^ (n - p) : ℤ[X]).Monic := Polynomial.monic_X_pow (n - p)
  refine ⟨hprod_mon.mul hpow_mon, ?_⟩
  rw [thm1BasePoly, hprod_mon.natDegree_mul hpow_mon, hprod_deg, Polynomial.natDegree_X_pow]
  omega

private lemma thm1BasePoly_eval_zero {n p : ℕ} (hp : 0 < p) :
    (thm1BasePoly n p).eval 0 = 0 := by
  rw [thm1BasePoly, Polynomial.eval_mul, Polynomial.eval_prod]
  have hprod0 : (∏ i ∈ Finset.range p, (X - C (i : ℤ)).eval 0) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hp) ?_
    simp
  rw [hprod0, zero_mul]

private lemma prime_dvd_thm1BasePoly_eval {n p : ℕ} (hp : p.Prime) (x : ℤ) :
    (p : ℤ) ∣ (thm1BasePoly n p).eval x := by
  rw [thm1BasePoly, Polynomial.eval_mul, Polynomial.eval_prod]
  refine dvd_mul_of_dvd_left ?_ _
  let r : ℕ := (x % (p : ℤ)).toNat
  have hr_nonneg : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hr_lt : r < p := by
    have hlt : x % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos x (Nat.cast_pos.mpr hp.pos)
    omega
  have hr_dvd : (p : ℤ) ∣ (X - C (r : ℤ)).eval x := by
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hreq : (r : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg hr_nonneg
    rw [hreq]
    exact ⟨x / (p : ℤ), by linarith [Int.emod_add_mul_ediv x (p : ℤ)]⟩
  exact hr_dvd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hr_lt))

private lemma thm1Poly_monic_and_natDegree {n p q : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (thm1Poly n p q).Monic ∧ (thm1Poly n p q).natDegree = n := by
  obtain ⟨hg_mon, hg_deg⟩ := thm1BasePoly_monic_and_natDegree hpn
  have hn_pos : 0 < n := lt_of_lt_of_le hp.pos hpn
  have hsub_lt : (thm1BasePoly n p - X ^ n).natDegree < n := by
    by_cases h0 : thm1BasePoly n p - X ^ n = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hn_pos
    · have hle : (thm1BasePoly n p - X ^ n).natDegree ≤ n :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hg_deg.le (Polynomial.natDegree_X_pow n).le)
      refine lt_of_le_of_ne hle fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr h0 ?_
      have hgc : (thm1BasePoly n p).coeff n = 1 :=
        (congrArg (thm1BasePoly n p).coeff hg_deg.symm).trans hg_mon.coeff_natDegree
      rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hgc,
        Polynomial.coeff_X_pow_self, sub_self]
  let rem : ℤ[X] :=
    C ((q : ℤ) ^ (p - 1)) * (thm1BasePoly n p - X ^ n) + C ((p * q : ℕ) : ℤ)
  have hrem_lt : rem.natDegree < n := by
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hsub_lt
    · rw [Polynomial.natDegree_C]; exact hn_pos
  have hdeg_lt : rem.degree < (X ^ n : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    by_cases h0 : rem = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hrem_lt
  have hsplit : thm1Poly n p q = X ^ n + rem := by simp only [thm1Poly, rem]; ring
  rw [hsplit]
  refine ⟨(Polynomial.monic_X_pow n).add_of_left hdeg_lt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_X_pow]),
    Polynomial.natDegree_X_pow]

private lemma thm1Poly_irreducible_rat {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hpn : p ≤ n) :
    Irreducible ((thm1Poly n p q).map (Int.castRingHom ℚ)) := by
  obtain ⟨hf_mon, hf_deg⟩ := thm1Poly_monic_and_natDegree (q := q) hp hpn
  have hq_prime_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  let P : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hq.ne_zero)).mpr hq_prime_int
  have hP_ne_top : P ≠ ⊤ := hP_prime.ne_top
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hn_pos : 0 < n := lt_of_lt_of_le hp.pos hpn
  have heis : (thm1Poly n p q).IsEisensteinAt P := by
    refine hf_mon.isEisensteinAt_of_mem_of_notMem hP_ne_top ?_ ?_
    · intro i hi
      rw [hf_deg] at hi
      have hX0 : (X ^ n : ℤ[X]).coeff i = 0 := by
        rw [Polynomial.coeff_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ (hi.ne h).elim
      rw [Ideal.mem_span_singleton, thm1Poly, Polynomial.coeff_add, Polynomial.coeff_add,
        hX0, zero_add, Polynomial.coeff_C_mul]
      refine dvd_add ?_ ?_
      · exact dvd_mul_of_dvd_left (dvd_pow_self (q : ℤ) hp_sub_pos.ne') _
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact ⟨(p : ℤ), by push_cast; ring⟩
        · exact dvd_zero _
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have hcoeff0 : (thm1Poly n p q).coeff 0 = (p * q : ℕ) := by
        rw [Polynomial.coeff_zero_eq_eval_zero, thm1Poly, Polynomial.eval_add, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_C, zero_pow hn_pos.ne',
          thm1BasePoly_eval_zero hp.pos, sub_zero, mul_zero, zero_add, zero_add]
      rw [hcoeff0]
      intro hdvd
      have hnat : q ^ 2 ∣ p * q := by exact_mod_cast hdvd
      rw [sq] at hnat
      have hqp : q ∣ p := (mul_dvd_mul_iff_right hq.ne_zero).mp hnat
      exact hpq.not_ge (Nat.le_of_dvd hp.pos hqp)
  have hf_irr : Irreducible (thm1Poly n p q) :=
    heis.irreducible hP_prime hf_mon.isPrimitive (by rw [hf_deg]; exact hn_pos)
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    hf_mon.isPrimitive).mp hf_irr

private lemma prime_dvd_thm1Poly_eval {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (x : ℤ) : (p : ℤ) ∣ (thm1Poly n p q).eval x := by
  have : Fact p.Prime := ⟨hp⟩
  have hq_ne : (q : ZMod p) ≠ 0 := by
    intro h0
    have hpdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    rcases (Nat.dvd_prime hq).mp hpdvd with h1 | heq
    · exact hp.ne_one h1
    · exact hpq.ne heq
  have hflt : ((q : ℤ) ^ (p - 1) - 1 : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hq_ne, sub_self]
  have h1_dvd : (p : ℤ) ∣ (1 - (q : ℤ) ^ (p - 1)) := by
    have h := Int.modEq_zero_iff_dvd.mp hflt
    simpa [neg_sub] using dvd_neg.mpr h
  have hrewrite : (thm1Poly n p q).eval x =
      (1 - (q : ℤ) ^ (p - 1)) * x ^ n +
        (q : ℤ) ^ (p - 1) * (thm1BasePoly n p).eval x + ((p * q : ℕ) : ℤ) := by
    simp only [thm1Poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hrewrite]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left h1_dvd _)
    (dvd_mul_of_dvd_right (prime_dvd_thm1BasePoly_eval hp x) _)) ?_
  exact ⟨(q : ℤ), by push_cast; ring⟩

/-- For every prime `p` and degree `n` with `p ≤ n`, there exists a number field `K` of degree `n`
over `ℚ` such that `p ∣ fieldPolyValGcd K`. -/
theorem exists_numberField_prime_dvd_fieldPolyValGcd {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = n ∧ p ∣ fieldPolyValGcd K := by
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hpq : p < q := by omega
  let f : ℤ[X] := thm1Poly n p q
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  obtain ⟨hf_mon, hf_deg⟩ := thm1Poly_monic_and_natDegree (q := q) hp hpn
  have hf_irr : Irreducible fQ := thm1Poly_irreducible_rat hp hq hpq hpn
  have : Fact (Irreducible fQ) := ⟨hf_irr⟩
  let K : Type := AdjoinRoot fQ
  have hfin : Module.finrank ℚ K = n := by
    let pb := AdjoinRoot.powerBasis hf_irr.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_mon.natDegree_map, hf_deg]
  let α : K := AdjoinRoot.root fQ
  have hα_eval : f.eval₂ (algebraMap ℤ K) α = 0 := by
    have hcomp : algebraMap ℤ K = (AdjoinRoot.of fQ).comp (Int.castRingHom ℚ) := by
      ext1 m
      simp
    rw [hcomp, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root fQ
  have hα_int : IsIntegral ℤ α := ⟨f, hf_mon, hα_eval⟩
  let θ : 𝓞 K := ⟨α, hα_int⟩
  have hroot : aeval θ f = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    have hmap : algebraMap (𝓞 K) K (aeval θ f) = aeval (θ : K) f := by
      simpa using (Polynomial.aeval_algebraMap_apply K θ f).symm
    rw [hmap, map_zero, Polynomial.aeval_def]
    exact hα_eval
  obtain ⟨hmin_rat, hprim⟩ :=
    minpoly_rat_and_adjoin_of_root hf_mon hf_irr (hf_deg.trans hfin.symm) hroot
  let θp : IntegralPrimitiveElement K := ⟨θ, hprim⟩
  have hchar : charpolyInt θ = f := by
    rw [charpolyInt_eq_minpoly θp]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hcoe := NumberField.RingOfIntegers.minpoly_rat_coe θ
    rw [hmin_rat] at hcoe
    simpa [fQ] using hcoe.symm
  have hdvd_θ : p ∣ elemPolyValGcd θ := by
    rw [dvd_elemPolyValGcd_iff, hchar]
    exact prime_dvd_thm1Poly_eval hp hq hpq
  refine ⟨K, inferInstance, inferInstance, hfin,
    hdvd_θ.trans (elemPolyValGcd_dvd_fieldPolyValGcd θp)⟩

/-- Necessary and sufficient condition on `(n, p)` for the existence of a degree-`n` number field
`K` with `p ∣ fieldPolyValGcd K`: `p ≤ n`. -/
theorem exists_numberField_prime_dvd_fieldPolyValGcd_iff {n p : ℕ} (hp : p.Prime) :
    (∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = n ∧ p ∣ fieldPolyValGcd K) ↔ p ≤ n := by
  constructor
  · rintro ⟨K, _, _, hdeg, hdvd⟩
    by_contra hlt
    exact not_prime_dvd_fieldPolyValGcd_of_finrank_lt hp (by omega) hdvd
  · exact exists_numberField_prime_dvd_fieldPolyValGcd hp

end Theorem1

/-! ### Ayad–Kihel tower inequality -/

section TowerInequality

/-- For a tower of number fields `K₁ ⊆ K` and an algebraic integer `α ∈ 𝓞 K₁`, evaluating
`charpolyInt (algebraMap (𝓞 K₁) (𝓞 K) α)` at `x : ℤ` yields
`((charpolyInt α).eval x) ^ Module.finrank K₁ K`. -/
theorem charpolyInt_eval_algebraMap {K₁ K : Type*} [Field K₁] [NumberField K₁]
    [Field K] [NumberField K] [Algebra K₁ K] (α : 𝓞 K₁) (x : ℤ) :
    (charpolyInt (algebraMap (𝓞 K₁) (𝓞 K) α)).eval x =
      ((charpolyInt α).eval x) ^ Module.finrank K₁ K := by
  have : IsScalarTower ℚ K₁ K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [eq_ratCast, eq_ratCast, map_ratCast]
  have : Module.Finite K₁ K := Module.Finite.of_restrictScalars_finite ℚ K₁ K
  apply Int.cast_injective (α := ℚ)
  rw [charpolyInt_eval, charpolyInt_eval, Int.cast_pow,
    Algebra.coe_norm_int, Algebra.coe_norm_int, ← map_pow]
  have hcoe : (((x : 𝓞 K) - algebraMap (𝓞 K₁) (𝓞 K) α : 𝓞 K) : K) =
      algebraMap K₁ K (((x : 𝓞 K₁) - α : 𝓞 K₁) : K₁) := by
    simp only [map_sub, map_intCast]
    rfl
  rw [hcoe, ← Algebra.norm_norm (S := K₁), Algebra.norm_algebraMap]

/-- **Ayad–Kihel tower inequality** (`main.tex`, Section 1): for any extension of number fields
`K₁ ⊆ K` and any prime `p`, `[K : K₁] * v_p(i(K₁)) ≤ v_p(i(K))`. -/
theorem mul_factorization_fieldPolyValGcd_le
    {K₁ K : Type*} [Field K₁] [NumberField K₁] [Field K] [NumberField K] [Algebra K₁ K]
    {p : ℕ} (hp : p.Prime) :
    Module.finrank K₁ K * (fieldPolyValGcd K₁).factorization p ≤
      (fieldPolyValGcd K).factorization p := by
  set a := (fieldPolyValGcd K₁).factorization p
  set m := Module.finrank K₁ K
  have hpa : p ^ a ∣ fieldPolyValGcd K₁ :=
    (hp.pow_dvd_iff_le_factorization (fieldPolyValGcd_pos K₁).ne').mpr le_rfl
  obtain ⟨θ₁, hθ₁⟩ := (prime_pow_dvd_fieldPolyValGcd_iff hp a).mp hpa
  let β : 𝓞 K := algebraMap (𝓞 K₁) (𝓞 K) θ₁.1
  have hβ : p ^ (m * a) ∣ elemPolyValGcd β := by
    rw [dvd_elemPolyValGcd_iff]
    intro x
    rw [charpolyInt_eval_algebraMap]
    have hx : ((p ^ a : ℕ) : ℤ) ∣ (charpolyInt θ₁.1).eval x :=
      (dvd_elemPolyValGcd_iff θ₁.1).mp hθ₁ x
    have hpow : (((p ^ a : ℕ) : ℤ) ^ m) ∣ ((charpolyInt θ₁.1).eval x) ^ m :=
      pow_dvd_pow_of_dvd hx m
    have hcast : ((p ^ (m * a) : ℕ) : ℤ) = ((p ^ a : ℕ) : ℤ) ^ m := by
      rw [mul_comm, pow_mul]
      push_cast
      rfl
    rwa [hcast]
  have hK : p ^ (m * a) ∣ fieldPolyValGcd K :=
    prime_pow_dvd_fieldPolyValGcd_of_nonprimitive hp hβ
  exact (hp.pow_dvd_iff_le_factorization (fieldPolyValGcd_pos K).ne').mp hK

/-- Global divisibility form of the Ayad–Kihel tower inequality:
`fieldPolyValGcd K₁ ^ [K : K₁] ∣ fieldPolyValGcd K`. -/
theorem pow_finrank_fieldPolyValGcd_dvd
    {K₁ K : Type*} [Field K₁] [NumberField K₁] [Field K] [NumberField K] [Algebra K₁ K] :
    fieldPolyValGcd K₁ ^ Module.finrank K₁ K ∣ fieldPolyValGcd K := by
  rw [← Nat.factorization_le_iff_dvd
    (pow_ne_zero _ (fieldPolyValGcd_pos K₁).ne') (fieldPolyValGcd_pos K).ne']
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · exact mul_factorization_fieldPolyValGcd_le hp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, mul_zero]
    exact Nat.zero_le _

end TowerInequality

/-! ### Question 2: Non-equivalence of the tower equality and congruence condition -/

section Question2

/-- Defining polynomial `X ^ 2 - X - 1` of `ℚ(√5)` used to witness Question 2 non-equivalence. -/
private def q2Poly : ℤ[X] :=
  X ^ 2 - X - 1

/-- Exhaustion of `ZMod 2`. -/
private lemma zmod_two_eq_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma q2Poly_monic_deg_irr_mod2 :
    q2Poly.Monic ∧ q2Poly.natDegree = 2 ∧
      Irreducible (q2Poly.map (Int.castRingHom (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmon : q2Poly.Monic := by dsimp only [q2Poly]; monicity!
  have hdeg : q2Poly.natDegree = 2 := by dsimp only [q2Poly]; compute_degree!
  have hmap_deg : (q2Poly.map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
    rw [hmon.natDegree_map, hdeg]
  have hmap_eq : q2Poly.map (Int.castRingHom (ZMod 2)) = X ^ 2 - X - 1 := by
    simp [q2Poly]
  have hno_root : ∀ x : ZMod 2, (q2Poly.map (Int.castRingHom (ZMod 2))).eval x ≠ 0 := by
    intro x
    rw [hmap_eq]
    rcases zmod_two_eq_cases x with rfl | rfl
    · simp
    · simp
  refine ⟨hmon, hdeg, Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ hno_root⟩
  rw [hmap_deg]
  decide

private lemma q2Poly_irreducible_rat :
    Irreducible (q2Poly.map (Int.castRingHom ℚ)) := by
  obtain ⟨hmon, -, hirr2⟩ := q2Poly_monic_deg_irr_mod2
  have hirr_int : Irreducible q2Poly :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) q2Poly hmon hirr2
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    hmon.isPrimitive).mp hirr_int

/-- Stronger form of the negative answer to Question 2 of Ayad–Kihel (`main.tex`, Section 1):
there exist number fields `K₁ ⊆ K` (`K₁ = ℚ`, `K = ℚ[X]/(X^2 - X - 1) ≅ ℚ(√5)`) and a prime
`p = 2` for which `[K : K₁] * v_p(i(K₁)) = v_p(i(K))` holds while the congruence condition fails
even when restricted to primitive algebraic integers `β : IntegralPrimitiveElement K`. -/
theorem question_two_not_equivalent_primitive :
    ∃ (K₁ K : Type) (_ : Field K₁) (_ : NumberField K₁)
      (_ : Field K) (_ : NumberField K) (_ : Algebra K₁ K) (p : ℕ),
      p.Prime ∧
      Module.finrank K₁ K * (fieldPolyValGcd K₁).factorization p =
        (fieldPolyValGcd K).factorization p ∧
      ¬ (∀ β : IntegralPrimitiveElement K,
        (elemPolyValGcd β.1).factorization p = (fieldPolyValGcd K).factorization p →
        ∃ α : 𝓞 K₁, (p : 𝓞 K) ∣ β.1 - algebraMap (𝓞 K₁) (𝓞 K) α) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hmon, hdeg, hirr2⟩ := q2Poly_monic_deg_irr_mod2
  have hirrQ : Irreducible (q2Poly.map (Int.castRingHom ℚ)) := q2Poly_irreducible_rat
  have : Fact (Irreducible (q2Poly.map (Int.castRingHom ℚ))) := ⟨hirrQ⟩
  let fQ : ℚ[X] := q2Poly.map (Int.castRingHom ℚ)
  let K : Type := AdjoinRoot fQ
  have hfin : Module.finrank ℚ K = 2 := by
    let pb := AdjoinRoot.powerBasis hirrQ.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hmon.natDegree_map, hdeg]
  let α : K := AdjoinRoot.root fQ
  have hα_eval : q2Poly.eval₂ (algebraMap ℤ K) α = 0 := by
    have hcomp : algebraMap ℤ K = (AdjoinRoot.of fQ).comp (Int.castRingHom ℚ) := by
      ext1 m
      simp
    rw [hcomp, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root fQ
  let ω : 𝓞 K := ⟨α, ⟨q2Poly, hmon, hα_eval⟩⟩
  have hroot : aeval ω q2Poly = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    have hmap : algebraMap (𝓞 K) K (aeval ω q2Poly) = aeval (ω : K) q2Poly := by
      simpa using (Polynomial.aeval_algebraMap_apply K ω q2Poly).symm
    rw [hmap, map_zero, Polynomial.aeval_def]
    exact hα_eval
  obtain ⟨hmin_rat, hprim⟩ :=
    minpoly_rat_and_adjoin_of_root hmon hirrQ (hdeg.trans hfin.symm) hroot
  let ωp : IntegralPrimitiveElement K := ⟨ω, hprim⟩
  have hchar : charpolyInt ω = q2Poly := by
    rw [charpolyInt_eq_minpoly ωp]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hcoe := NumberField.RingOfIntegers.minpoly_rat_coe ω
    rw [hmin_rat] at hcoe
    simpa [fQ] using hcoe.symm
  have hcard2 : ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 1 :=
    (ncard_primesOver_eq_one_of_irreducible_zmod (p := 2) hmon
      (hdeg.trans hfin.symm) hirr2 hroot).1
  have hndvdK : ¬ 2 ∣ fieldPolyValGcd K := by
    refine not_prime_dvd_fieldPolyValGcd_of_ncard_lt Nat.prime_two ?_
    simp [hcard2]
  have hndvdQ : ¬ 2 ∣ fieldPolyValGcd ℚ :=
    not_prime_dvd_fieldPolyValGcd_of_finrank_lt Nat.prime_two (by simp)
  have hvK : (fieldPolyValGcd K).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvdK
  have hvQ : (fieldPolyValGcd ℚ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvdQ
  have hvω : (elemPolyValGcd ω).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2
    exact hndvdK (h2.trans (elemPolyValGcd_dvd_fieldPolyValGcd ωp))
  refine ⟨ℚ, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2,
    Nat.prime_two, by rw [hvQ, hvK, mul_zero], ?_⟩
  intro hstmt2
  obtain ⟨a₀, ha₀⟩ := hstmt2 ωp (hvω.trans hvK.symm)
  let a : ℤ := Rat.ringOfIntegersEquiv a₀
  have ha_eq : algebraMap (𝓞 ℚ) (𝓞 K) a₀ = (a : 𝓞 K) := by
    apply NumberField.RingOfIntegers.coe_injective
    have ha0_coe : (a₀ : ℚ) = (a : ℚ) := (Rat.ringOfIntegersEquiv_apply_coe a₀).symm
    change algebraMap ℚ K (a₀ : ℚ) = ((a : 𝓞 K) : K)
    rw [ha0_coe]
    simp
  rw [ha_eq] at ha₀
  obtain ⟨c, hc⟩ := ha₀
  have hsub : (a : 𝓞 K) - ω = (2 : 𝓞 K) * (-c) := by
    linear_combination -hc
  have hnorm := congrArg (Algebra.norm ℤ) hsub
  rw [← charpolyInt_eval ω a, hchar, map_mul] at hnorm
  have hnorm2 : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
    have h2 : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := by simp
    rw [h2, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hfin]
    norm_num
  rw [hnorm2] at hnorm
  have heval : q2Poly.eval a = a ^ 2 - a - 1 := by
    simp [q2Poly]
  rw [heval] at hnorm
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hpar : a ^ 2 - a - 1 = 2 * (2 * k ^ 2 - k) - 1 := by rw [hk]; ring
    omega
  · have hpar : a ^ 2 - a - 1 = 2 * (2 * k ^ 2 + k) - 1 := by rw [hk]; ring
    omega

/-- **Negative answer to Question 2 of Ayad–Kihel** (`main.tex`, Section 1, L137–141):
Statement (1) `[K : K₁] * v_p(i(K₁)) = v_p(i(K))` and Statement (2)
`∀ β : 𝓞 K, v_p(i(β)) = v_p(i(K)) → ∃ α : 𝓞 K₁, p ∣ β - α` are not equivalent. -/
theorem question_two_not_equivalent :
    ∃ (K₁ K : Type) (_ : Field K₁) (_ : NumberField K₁)
      (_ : Field K) (_ : NumberField K) (_ : Algebra K₁ K) (p : ℕ),
      p.Prime ∧
      Module.finrank K₁ K * (fieldPolyValGcd K₁).factorization p =
        (fieldPolyValGcd K).factorization p ∧
      ¬ (∀ β : 𝓞 K,
        (elemPolyValGcd β).factorization p = (fieldPolyValGcd K).factorization p →
        ∃ α : 𝓞 K₁, (p : 𝓞 K) ∣ β - algebraMap (𝓞 K₁) (𝓞 K) α) := by
  obtain ⟨K₁, K, hF1, hNF1, hF, hNF, hAlg, p, hp, h1, hnot2⟩ :=
    question_two_not_equivalent_primitive
  exact ⟨K₁, K, hF1, hNF1, hF, hNF, hAlg, p, hp, h1, fun h2 ↦
    hnot2 fun β hβ ↦ h2 β.1 hβ⟩

end Question2

/-! ### Question 1 source discrepancy refutation: degree `6` with `2` primes over `3` -/

section Question1Refutation

/-- Arithmetic identities in `ZMod 3` for cubic irreducibility, checked in an empty context. -/
private lemma zmod_three_cubic_facts :
    (2 : ZMod 3) ≠ 0 ∧
    (1 ^ 3 + 2 * 1 + 1 : ZMod 3) ≠ 0 ∧ (2 ^ 3 + 2 * 2 + 1 : ZMod 3) ≠ 0 ∧
    (1 ^ 3 + 2 * 1 + 2 : ZMod 3) ≠ 0 ∧ (2 ^ 3 + 2 * 2 + 2 : ZMod 3) ≠ 0 ∧
    (1 : ZMod 3) ≠ 2 := by
  decide

/-- Exhaustion of `ZMod 3`. -/
private lemma zmod_three_eq_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Over `𝔽_3`, there are at least `2` monic irreducible polynomials of degree `3`
(`X^3 + 2X + 1` and `X^3 + 2X + 2`). -/
private lemma two_le_ncard_monicIrreduciblesOfDegree_three_three :
    2 ≤ (monicIrreduciblesOfDegree (ZMod 3) 3).ncard := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hf2, hf3, hf4, hf5, hf6, h12⟩ := zmod_three_cubic_facts
  let p₁ : (ZMod 3)[X] := X ^ 3 + C 2 * X + C 1
  let p₂ : (ZMod 3)[X] := X ^ 3 + C 2 * X + C 2
  have hp₁_deg : p₁.natDegree = 3 := by dsimp only [p₁]; compute_degree!
  have hp₁_mon : p₁.Monic := by dsimp only [p₁]; monicity!
  have hp₂_deg : p₂.natDegree = 3 := by dsimp only [p₂]; compute_degree!
  have hp₂_mon : p₂.Monic := by dsimp only [p₂]; monicity!
  have hp₁_irr : Irreducible p₁ := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [hp₁_deg]; decide
    · rcases zmod_three_eq_cases x with rfl | rfl | rfl
      · simp [p₁]
      · simpa [p₁] using hf3
      · simpa [p₁] using hf4
  have hp₂_irr : Irreducible p₂ := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [hp₂_deg]; decide
    · rcases zmod_three_eq_cases x with rfl | rfl | rfl
      · simpa [p₂] using hf2
      · simpa [p₂] using hf5
      · simpa [p₂] using hf6
  have hp₁ : p₁ ∈ monicIrreduciblesOfDegree (ZMod 3) 3 :=
    mem_monicIrreduciblesOfDegree_iff.mpr ⟨hp₁_mon, hp₁_irr, hp₁_deg⟩
  have hp₂ : p₂ ∈ monicIrreduciblesOfDegree (ZMod 3) 3 :=
    mem_monicIrreduciblesOfDegree_iff.mpr ⟨hp₂_mon, hp₂_irr, hp₂_deg⟩
  have hne : p₁ ≠ p₂ := by
    intro h
    have hc := congrArg (fun q : (ZMod 3)[X] ↦ q.eval 0) h
    simp only [p₁, p₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at hc
    exact h12 hc
  have hsub : ({p₁, p₂} : Set (ZMod 3)[X]) ⊆ monicIrreduciblesOfDegree (ZMod 3) 3 := by
    intro q hq
    rcases hq with rfl | rfl <;> assumption
  calc 2 = ({p₁, p₂} : Set (ZMod 3)[X]).ncard := (Set.ncard_pair hne).symm
    _ ≤ (monicIrreduciblesOfDegree (ZMod 3) 3).ncard :=
        Set.ncard_le_ncard hsub (finite_monicIrreduciblesOfDegree (ZMod 3) 3)

/-- **Question 1 source discrepancy refutation** (`main.tex`, L133): in any degree-`6` number field
`K` in which the prime `3` has exactly `2` prime ideals above it (in particular whenever
`3 𝓞_K = P₁ P₂`), both `v_3(I(K)) = 0` and `v_3(i(K)) = 0`. -/
theorem degree_six_two_primes_over_three_valuations_zero
    {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 6)
    (hcard : ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 2) :
    (fieldIndex K).factorization 3 = 0 ∧ (fieldPolyValGcd K).factorization 3 = 0 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fintype ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)) :=
    (finite_primesOver_nat (K := K) Nat.prime_three).fintype
  have hfc : Fintype.card ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  have hv_poly : (fieldPolyValGcd K).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    refine not_prime_dvd_fieldPolyValGcd_of_ncard_lt Nat.prime_three ?_
    simp [hcard]
  have hndvd_idx : ¬ 3 ∣ fieldIndex K := by
    refine not_dvd_fieldIndex_of_forall_ncard_le Nat.prime_three fun d ↦ ?_
    have hle2 : (primesOverOfInertiaDeg K 3 d).ncard ≤ 2 := by
      calc (primesOverOfInertiaDeg K 3 d).ncard
          ≤ (Set.univ : Set ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K))).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        _ = 2 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hfc]
    match d with
    | 0 =>
        have hempty : primesOverOfInertiaDeg K 3 0 = ∅ := by
          ext P
          simp only [mem_primesOverOfInertiaDeg_iff, Set.mem_empty_iff_false, iff_false]
          exact (inertiaDeg_pos_of_mem_primesOver Nat.prime_three P.2).ne'
        rw [hempty, Set.ncard_empty]
        exact Nat.zero_le _
    | 1 =>
        have h1 := le_mul_ncard_monicIrreduciblesOfDegree Nat.prime_three (d := 1) le_rfl
        omega
    | 2 =>
        have h2 := three_le_ncard_monicIrreduciblesOfDegree_three_two
        omega
    | 3 =>
        have h3 := two_le_ncard_monicIrreduciblesOfDegree_three_three
        omega
    | d + 4 =>
        have hNpos : 1 ≤ (monicIrreduciblesOfDegree (ZMod 3) (d + 4)).ncard := by
          have h := le_mul_ncard_monicIrreduciblesOfDegree Nat.prime_three (d := d + 4) (by omega)
          by_contra h0
          have heq : (monicIrreduciblesOfDegree (ZMod 3) (d + 4)).ncard = 0 := by omega
          rw [heq, mul_zero] at h
          omega
        let S : Finset ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)) :=
          Finset.univ.filter fun P ↦ P.1.inertiaDeg ℤ = d + 4
        have hS_card : S.card = (primesOverOfInertiaDeg K 3 (d + 4)).ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext P
          simp [S, mem_primesOverOfInertiaDeg_iff 3]
        have hmul_le : (d + 4) * S.card ≤ 6 := by
          rw [← hdeg, ← sum_ramification_inertia_nat (K := K) Nat.prime_three]
          calc (d + 4) * S.card
              = ∑ _P ∈ S, (d + 4) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ P ∈ S, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
                  refine Finset.sum_le_sum fun P hP ↦ ?_
                  have hfd : P.1.inertiaDeg ℤ = d + 4 := (Finset.mem_filter.mp hP).2
                  have he1 : 1 ≤ P.1.ramificationIdx ℤ :=
                    ramificationIdx_pos_of_mem_primesOver Nat.prime_three P.2
                  rw [hfd]
                  exact Nat.le_mul_of_pos_left (d + 4) he1
            _ ≤ ∑ P : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K),
                  P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have hle1 : S.card ≤ 1 := by nlinarith
        omega
  exact ⟨Nat.factorization_eq_zero_of_not_dvd hndvd_idx, hv_poly⟩

/-- Direct refutation of the claim in `main.tex` L133: any two degree-`6` number fields `K₁`, `K₂`
in which `3` has exactly `2` prime ideals above it have equal `3`-adic valuations of both `I(K)`
and `i(K)`. -/
theorem degree_six_two_primes_over_three_valuations_eq
    {K₁ K₂ : Type*} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    (hdeg₁ : Module.finrank ℚ K₁ = 6) (hdeg₂ : Module.finrank ℚ K₂ = 6)
    (hcard₁ : ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K₁)).ncard = 2)
    (hcard₂ : ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K₂)).ncard = 2) :
    (fieldIndex K₁).factorization 3 = (fieldIndex K₂).factorization 3 ∧
      (fieldPolyValGcd K₁).factorization 3 = (fieldPolyValGcd K₂).factorization 3 := by
  obtain ⟨hI1, hi1⟩ := degree_six_two_primes_over_three_valuations_zero hdeg₁ hcard₁
  obtain ⟨hI2, hi2⟩ := degree_six_two_primes_over_three_valuations_zero hdeg₂ hcard₂
  exact ⟨hI1.trans hI2.symm, hi1.trans hi2.symm⟩

/-- If `3 𝓞_K = P * Q` for two distinct prime ideals `P, Q` of `𝓞 K`, then `3` has exactly `2`
prime ideals above it in `𝓞 K`. -/
private lemma ncard_primesOver_three_eq_two_of_span_eq_mul
    {K : Type*} [Field K] [NumberField K] {P Q : Ideal (𝓞 K)}
    (hP : P.IsPrime) (hQ : Q.IsPrime) (hne : P ≠ Q)
    (hspan : Ideal.span {(3 : 𝓞 K)} = P * Q) :
    ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 2 := by
  have h3_ne : Ideal.span {(3 : 𝓞 K)} ≠ ⊥ := by simp
  have hP_ne_bot : P ≠ ⊥ := fun h0 ↦ h3_ne (by rw [hspan, h0, Ideal.bot_mul])
  have hQ_ne_bot : Q ≠ ⊥ := fun h0 ↦ h3_ne (by rw [hspan, h0, Ideal.mul_bot])
  have hP_max : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP_ne_bot hP
  have hQ_max : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ_ne_bot hQ
  have h3_mem_PQ : (3 : 𝓞 K) ∈ P * Q := hspan ▸ Ideal.mem_span_singleton_self (3 : 𝓞 K)
  have h3_mem_P : (3 : 𝓞 K) ∈ P := Ideal.mul_le_left h3_mem_PQ
  have h3_mem_Q : (3 : 𝓞 K) ∈ Q := Ideal.mul_le_right h3_mem_PQ
  have h3_max : (Ideal.span {(3 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 3
  have hmem_of_three : ∀ {R : Ideal (𝓞 K)}, R.IsPrime → (3 : 𝓞 K) ∈ R →
      R ∈ (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K) := by
    intro R hR h3R
    have hcomap_prime : (R.comap (algebraMap ℤ (𝓞 K))).IsPrime := Ideal.IsPrime.comap _
    have hle_comap : Ideal.span {(3 : ℤ)} ≤ R.comap (algebraMap ℤ (𝓞 K)) := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      simpa using h3R
    exact ⟨hR, ⟨h3_max.eq_of_le hcomap_prime.ne_top hle_comap⟩⟩
  have heq : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K) = {P, Q} := by
    ext R
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hR
      have h3R : (3 : 𝓞 K) ∈ R := natCast_mem_of_mem_primesOver hR
      have hle : P * Q ≤ R := by
        rw [← hspan]
        exact (Ideal.span_singleton_le_iff_mem R).mpr h3R
      rcases hR.1.mul_le.mp hle with hPR | hQR
      · exact Or.inl (hP_max.eq_of_le hR.1.ne_top hPR).symm
      · exact Or.inr (hQ_max.eq_of_le hR.1.ne_top hQR).symm
    · rintro (rfl | rfl)
      · exact hmem_of_three hP h3_mem_P
      · exact hmem_of_three hQ h3_mem_Q
  rw [heq, Set.ncard_pair hne]

/-- **Question 1 degree-`6` refutation** (`main.tex`, L133): there do not exist degree-`6` number
fields `K₁`, `K₂` in which `(3) = P₁ Q₁` and `(3) = P₂ Q₂` for distinct prime ideals `P₁ ≠ Q₁`
and `P₂ ≠ Q₂` while `v_3(I(K₁)) ≠ v_3(I(K₂))`. -/
theorem question_one_degree_six_refutation :
    ¬ ∃ (K₁ K₂ : Type) (_ : Field K₁) (_ : NumberField K₁)
      (_ : Field K₂) (_ : NumberField K₂)
      (P₁ Q₁ : Ideal (𝓞 K₁)) (P₂ Q₂ : Ideal (𝓞 K₂)),
      Module.finrank ℚ K₁ = 6 ∧ Module.finrank ℚ K₂ = 6 ∧
      P₁.IsPrime ∧ Q₁.IsPrime ∧ P₁ ≠ Q₁ ∧
      Ideal.span {(3 : 𝓞 K₁)} = P₁ * Q₁ ∧
      P₂.IsPrime ∧ Q₂.IsPrime ∧ P₂ ≠ Q₂ ∧
      Ideal.span {(3 : 𝓞 K₂)} = P₂ * Q₂ ∧
      (fieldIndex K₁).factorization 3 ≠ (fieldIndex K₂).factorization 3 := by
  rintro ⟨K₁, K₂, _, _, _, _, P₁, Q₁, P₂, Q₂,
    hdeg₁, hdeg₂, hP₁, hQ₁, hne₁, hspan₁, hP₂, hQ₂, hne₂, hspan₂, hne_val⟩
  have hcard₁ := ncard_primesOver_three_eq_two_of_span_eq_mul hP₁ hQ₁ hne₁ hspan₁
  have hcard₂ := ncard_primesOver_three_eq_two_of_span_eq_mul hP₂ hQ₂ hne₂ hspan₂
  exact hne_val (degree_six_two_primes_over_three_valuations_eq hdeg₁ hdeg₂ hcard₁ hcard₂).1

/-- Explicit monic degree-`6` witness polynomial `X^6 + 4X^4 + 4X^2 + 3X + 5 ∈ ℤ[X]`:
irreducible modulo `2` (`X^6 + X + 1`) and splitting modulo `3` into two distinct monic
irreducible cubics `(X^3 + 2X + 1)(X^3 + 2X + 2)`. -/
private def q1WitnessPoly : ℤ[X] :=
  X ^ 6 + C 4 * X ^ 4 + C 4 * X ^ 2 + C 3 * X + C 5

private lemma q1WitnessPoly_monic_and_natDegree :
    q1WitnessPoly.Monic ∧ q1WitnessPoly.natDegree = 6 := by
  refine ⟨?_, ?_⟩
  · dsimp only [q1WitnessPoly]; monicity!
  · dsimp only [q1WitnessPoly]; compute_degree!

private lemma q1WitnessPoly_map_zmod2 :
    q1WitnessPoly.map (Int.castRingHom (ZMod 2)) = X ^ 6 + X + 1 := by
  simp only [q1WitnessPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [eq_intCast, Int.cast_ofNat]
  rw [show (4 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide,
    show (5 : ZMod 2) = 1 by decide]
  simp [add_assoc]

private lemma monic_natDegree_two_eq {R : Type*} [CommRing R] {q : R[X]}
    (hq : q.Monic) (hdeg : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  have hsum := q.as_sum_range' (n := 3) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hc2 : q.coeff 2 = 1 := by simpa [hdeg] using hq.coeff_natDegree
  conv_lhs => rw [hsum]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, hc2, C_1]
  ring

private lemma monic_natDegree_three_eq {R : Type*} [CommRing R] {q : R[X]}
    (hq : q.Monic) (hdeg : q.natDegree = 3) :
    q = X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  have hsum := q.as_sum_range' (n := 4) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum
  have hc3 : q.coeff 3 = 1 := by simpa [hdeg] using hq.coeff_natDegree
  conv_lhs => rw [hsum]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, hc3, C_1]
  ring

private lemma monic_natDegree_four_eq {R : Type*} [CommRing R] {q : R[X]}
    (hq : q.Monic) (hdeg : q.natDegree = 4) :
    q = X ^ 4 + C (q.coeff 3) * X ^ 3 + C (q.coeff 2) * X ^ 2 +
      C (q.coeff 1) * X + C (q.coeff 0) := by
  have hsum := q.as_sum_range' (n := 5) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hc4 : q.coeff 4 = 1 := by simpa [hdeg] using hq.coeff_natDegree
  conv_lhs => rw [hsum]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, hc4, C_1]
  ring

private lemma zmod2_six_no_root (x : ZMod 2) :
    (X ^ 6 + X + 1 : (ZMod 2)[X]).eval x ≠ 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  revert x
  decide

private lemma zmod2_quad_mul_quartic_ne (a₁ a₀ b₃ b₂ b₁ b₀ : ZMod 2) :
    (X ^ 2 + C a₁ * X + C a₀) *
      (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) ≠ X ^ 6 + X + 1 := by
  intro h
  have hexp : (X ^ 2 + C a₁ * X + C a₀) *
      (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) =
      X ^ 6 + C (b₃ + a₁) * X ^ 5 + C (b₂ + a₁ * b₃ + a₀) * X ^ 4 +
        C (b₁ + a₁ * b₂ + a₀ * b₃) * X ^ 3 + C (b₀ + a₁ * b₁ + a₀ * b₂) * X ^ 2 +
        C (a₁ * b₀ + a₀ * b₁) * X + C (a₀ * b₀) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp] at h
  have hc5 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 5) h
  have hc4 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 4) h
  have hc3 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 3) h
  have hc2 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) h
  have hc1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h
  have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C,
    OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    at hc5 hc4 hc3 hc2 hc1 hc0
  clear h hexp
  revert a₁ a₀ b₃ b₂ b₁ b₀ hc5 hc4 hc3 hc2 hc1 hc0
  decide

private lemma zmod2_cubic_mul_cubic_ne (a₂ a₁ a₀ b₂ b₁ b₀ : ZMod 2) :
    (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) *
      (X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) ≠ X ^ 6 + X + 1 := by
  intro h
  have hexp : (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) *
      (X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) =
      X ^ 6 + C (b₂ + a₂) * X ^ 5 + C (b₁ + a₂ * b₂ + a₁) * X ^ 4 +
        C (b₀ + a₂ * b₁ + a₁ * b₂ + a₀) * X ^ 3 +
        C (a₂ * b₀ + a₁ * b₁ + a₀ * b₂) * X ^ 2 +
        C (a₁ * b₀ + a₀ * b₁) * X + C (a₀ * b₀) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp] at h
  have hc5 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 5) h
  have hc4 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 4) h
  have hc3 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 3) h
  have hc2 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) h
  have hc1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h
  have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C,
    OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    at hc5 hc4 hc3 hc2 hc1 hc0
  clear h hexp
  revert a₂ a₁ a₀ b₂ b₁ b₀ hc5 hc4 hc3 hc2 hc1 hc0
  decide

private lemma q1WitnessPoly_irreducible_mod2 :
    Irreducible (q1WitnessPoly.map (Int.castRingHom (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [q1WitnessPoly_map_zmod2]
  set p : (ZMod 2)[X] := X ^ 6 + X + 1
  have hp_mon : p.Monic := by dsimp only [p]; monicity!
  have hp_deg : p.natDegree = 6 := by dsimp only [p]; compute_degree!
  have hp1 : p ≠ 1 := fun h ↦ by
    have := congrArg Polynomial.natDegree h
    rw [hp_deg, Polynomial.natDegree_one] at this
    omega
  rw [hp_mon.irreducible_iff_lt_natDegree_lt hp1]
  intro q hq hqdeg hdvd
  rw [hp_deg, Finset.mem_Ioc] at hqdeg
  obtain hq1 | hq2 | hq3 : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 := by omega
  · rw [hq.eq_X_add_C hq1, ← sub_neg_eq_add, ← C_neg, Polynomial.dvd_iff_isRoot] at hdvd
    exact zmod2_six_no_root (-q.coeff 0) hdvd
  · obtain ⟨r, hr⟩ := hdvd
    have hr_mon : r.Monic := hq.of_mul_monic_left (hr ▸ hp_mon)
    have hr_deg : r.natDegree = 4 := by
      have hdeg_mul := congrArg Polynomial.natDegree hr
      rw [hp_deg, Polynomial.natDegree_mul hq.ne_zero hr_mon.ne_zero, hq2] at hdeg_mul
      omega
    rw [monic_natDegree_two_eq hq hq2, monic_natDegree_four_eq hr_mon hr_deg] at hr
    exact zmod2_quad_mul_quartic_ne (q.coeff 1) (q.coeff 0)
      (r.coeff 3) (r.coeff 2) (r.coeff 1) (r.coeff 0) hr.symm
  · obtain ⟨r, hr⟩ := hdvd
    have hr_mon : r.Monic := hq.of_mul_monic_left (hr ▸ hp_mon)
    have hr_deg : r.natDegree = 3 := by
      have hdeg_mul := congrArg Polynomial.natDegree hr
      rw [hp_deg, Polynomial.natDegree_mul hq.ne_zero hr_mon.ne_zero, hq3] at hdeg_mul
      omega
    rw [monic_natDegree_three_eq hq hq3, monic_natDegree_three_eq hr_mon hr_deg] at hr
    exact zmod2_cubic_mul_cubic_ne (q.coeff 2) (q.coeff 1) (q.coeff 0)
      (r.coeff 2) (r.coeff 1) (r.coeff 0) hr.symm

private lemma q1WitnessPoly_map_zmod3 :
    q1WitnessPoly.map (Int.castRingHom (ZMod 3)) =
      (X ^ 3 + C 2 * X + C 1) * (X ^ 3 + C 2 * X + C 2) := by
  simp only [q1WitnessPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [eq_intCast, Int.cast_ofNat]
  rw [show (4 : ZMod 3) = 1 by decide, show (3 : ZMod 3) = 0 by decide,
    show (5 : ZMod 3) = 2 by decide]
  have hhex : (X ^ 3 + C (2 : ZMod 3) * X + C 1) * (X ^ 3 + C 2 * X + C 2) =
      X ^ 6 + C (2 + 2 : ZMod 3) * X ^ 4 + C (2 + 1 : ZMod 3) * X ^ 3 +
        C (2 * 2 : ZMod 3) * X ^ 2 + C (2 * 2 + 1 * 2 : ZMod 3) * X + C (1 * 2 : ZMod 3) := by
    simp only [map_add, map_mul]
    ring
  rw [hhex, show (2 + 2 : ZMod 3) = 1 by decide, show (2 + 1 : ZMod 3) = 0 by decide,
    show (2 * 2 : ZMod 3) = 1 by decide, show (1 + 1 * 2 : ZMod 3) = 0 by decide,
    show (1 * 2 : ZMod 3) = 2 by decide]
  simp

private lemma q1_zmod3_factors_spec :
    let p₁ : (ZMod 3)[X] := X ^ 3 + C 2 * X + C 1
    let p₂ : (ZMod 3)[X] := X ^ 3 + C 2 * X + C 2
    p₁.Monic ∧ Irreducible p₁ ∧ p₂.Monic ∧ Irreducible p₂ ∧ p₁ ≠ p₂ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hf2, hf3, hf4, hf5, hf6, h12⟩ := zmod_three_cubic_facts
  intro p₁ p₂
  have hp₁_deg : p₁.natDegree = 3 := by dsimp only [p₁]; compute_degree!
  have hp₁_mon : p₁.Monic := by dsimp only [p₁]; monicity!
  have hp₂_deg : p₂.natDegree = 3 := by dsimp only [p₂]; compute_degree!
  have hp₂_mon : p₂.Monic := by dsimp only [p₂]; monicity!
  have hp₁_irr : Irreducible p₁ := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [hp₁_deg]; decide
    · rcases zmod_three_eq_cases x with rfl | rfl | rfl
      · simp [p₁]
      · simpa [p₁] using hf3
      · simpa [p₁] using hf4
  have hp₂_irr : Irreducible p₂ := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [hp₂_deg]; decide
    · rcases zmod_three_eq_cases x with rfl | rfl | rfl
      · simpa [p₂] using hf2
      · simpa [p₂] using hf5
      · simpa [p₂] using hf6
  have hne : p₁ ≠ p₂ := by
    intro h
    have hc := congrArg (fun q : (ZMod 3)[X] ↦ q.eval 0) h
    simp only [p₁, p₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at hc
    exact h12 hc
  exact ⟨hp₁_mon, hp₁_irr, hp₂_mon, hp₂_irr, hne⟩

/-- Explicit splitting witness for Question 1 (`main.tex`, L133): the degree-`6` number field
defined by `X^6 + 4X^4 + 4X^2 + 3X + 5` (irreducible mod `2`, splitting into two distinct monic
irreducible cubics `(X^3 + 2X + 1)(X^3 + 2X + 2)` mod `3`) has `[K : ℚ] = 6` and satisfies
`3 𝓞_K = P₁ * P₂` for two distinct prime ideals `P₁ ≠ P₂` of `𝓞 K`. -/
theorem exists_degree_six_split_two_primes_over_three :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (P₁ P₂ : Ideal (𝓞 K)),
      Module.finrank ℚ K = 6 ∧ P₁.IsPrime ∧ P₂.IsPrime ∧ P₁ ≠ P₂ ∧
      Ideal.span {(3 : 𝓞 K)} = P₁ * P₂ ∧
      ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hf_mon, hf_deg⟩ := q1WitnessPoly_monic_and_natDegree
  have hirr_int : Irreducible q1WitnessPoly :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
      q1WitnessPoly hf_mon q1WitnessPoly_irreducible_mod2
  have hirrQ : Irreducible (q1WitnessPoly.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hf_mon.isPrimitive).mp hirr_int
  have : Fact (Irreducible (q1WitnessPoly.map (Int.castRingHom ℚ))) := ⟨hirrQ⟩
  let fQ : ℚ[X] := q1WitnessPoly.map (Int.castRingHom ℚ)
  let K : Type := AdjoinRoot fQ
  have hfin : Module.finrank ℚ K = 6 := by
    let pb := AdjoinRoot.powerBasis hirrQ.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_mon.natDegree_map, hf_deg]
  let α : K := AdjoinRoot.root fQ
  have hα_eval : q1WitnessPoly.eval₂ (algebraMap ℤ K) α = 0 := by
    have hcomp : algebraMap ℤ K = (AdjoinRoot.of fQ).comp (Int.castRingHom ℚ) := by
      ext1 m
      simp
    rw [hcomp, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root fQ
  let θ : 𝓞 K := ⟨α, ⟨q1WitnessPoly, hf_mon, hα_eval⟩⟩
  have hroot : aeval θ q1WitnessPoly = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    have hmap : algebraMap (𝓞 K) K (aeval θ q1WitnessPoly) = aeval (θ : K) q1WitnessPoly := by
      simpa using (Polynomial.aeval_algebraMap_apply K θ q1WitnessPoly).symm
    rw [hmap, map_zero, Polynomial.aeval_def]
    exact hα_eval
  obtain ⟨hmin_rat, hprim_θ⟩ :=
    minpoly_rat_and_adjoin_of_root hf_mon hirrQ (hf_deg.trans hfin.symm) hroot
  let θp : IntegralPrimitiveElement K := ⟨θ, hprim_θ⟩
  have hmin_int : minpoly ℤ θ = q1WitnessPoly := by
    have h1 : (minpoly ℤ θ).map (Int.castRingHom ℚ) = q1WitnessPoly.map (Int.castRingHom ℚ) := by
      have h2 := RingOfIntegers.minpoly_rat_coe θ
      rw [hmin_rat] at h2
      simpa using h2.symm
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective h1
  let p₁ : (ZMod 3)[X] := X ^ 3 + C 2 * X + C 1
  let p₂ : (ZMod 3)[X] := X ^ 3 + C 2 * X + C 2
  obtain ⟨hp₁_mon, hp₁_irr, hp₂_mon, hp₂_irr, hne⟩ := q1_zmod3_factors_spec
  have hcop : IsCoprime p₁ p₂ :=
    hp₁_irr.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne (Polynomial.eq_of_monic_of_associated hp₁_mon hp₂_mon
        (hp₁_irr.associated_of_dvd hp₂_irr hdvd))
  have hsq : Squarefree ((minpoly ℤ θ).map (Int.castRingHom (ZMod 3))) := by
    rw [hmin_int, q1WitnessPoly_map_zmod3]
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hp₁_irr.squarefree, hp₂_irr.squarefree⟩
  have hndvd_idx : ¬ 3 ∣ θp.index :=
    θp.not_dvd_index_of_squarefree_map hsq
  have hndvd_exp : ¬ 3 ∣ NumberField.RingOfIntegers.exponent θ := fun hexp ↦
    hndvd_idx ((IntegralPrimitiveElement.dvd_index_iff_dvd_exponent θp).mpr hexp)
  have hnf : UniqueFactorizationMonoid.normalizedFactors
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod 3))) = {p₁, p₂} := by
    rw [hmin_int, q1WitnessPoly_map_zmod3,
      UniqueFactorizationMonoid.normalizedFactors_mul hp₁_mon.ne_zero hp₂_mon.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hp₁_irr,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hp₂_irr,
      hp₁_mon.normalize_eq_self, hp₂_mon.normalize_eq_self]
    rfl
  have hcard_fac : (NumberField.RingOfIntegers.monicFactorsMod θ 3).card = 2 := by
    change (UniqueFactorizationMonoid.normalizedFactors
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod 3)))).toFinset.card = 2
    rw [hnf]
    simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton]
    exact Finset.card_pair hne
  have hcard : ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 2 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      RingOfIntegers.ncard_primesOver_eq_card_monicFactorsMod θ hndvd_exp, hcard_fac]
  have hp₁_deg : p₁.natDegree = 3 := by dsimp only [p₁]; compute_degree!
  have hp₂_deg : p₂.natDegree = 3 := by dsimp only [p₂]; compute_degree!
  have hf_deg_all : ∀ P : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K),
      P.1.inertiaDeg ℤ = 3 := by
    intro P
    let hfac := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hndvd_exp P
    have hmem : (hfac : (ZMod 3)[X]) ∈
        (UniqueFactorizationMonoid.normalizedFactors
          ((minpoly ℤ θ).map (Int.castRingHom (ZMod 3)))).toFinset := hfac.2
    rw [hnf] at hmem
    simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hmem
    have h1 := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hndvd_exp P
    change P.1.inertiaDeg ℤ = (hfac : (ZMod 3)[X]).natDegree at h1
    rw [h1]
    rcases hmem with hq1 | hq2
    · rw [hq1, hp₁_deg]
    · rw [hq2, hp₂_deg]
  let U := (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)
  let : Fintype U := (finite_primesOver_nat (K := K) Nat.prime_three).fintype
  have hfc : (Finset.univ : Finset U).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard
  obtain ⟨P₁, P₂, hneP, huniv⟩ := Finset.card_eq_two.mp hfc
  have hsum := sum_ramification_inertia_nat (K := K) Nat.prime_three
  change ∑ P : U, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = Module.finrank ℚ K at hsum
  rw [huniv, Finset.sum_pair hneP, hf_deg_all P₁, hf_deg_all P₂, hfin] at hsum
  have he1_pos : 0 < P₁.1.ramificationIdx ℤ :=
    ramificationIdx_pos_of_mem_primesOver Nat.prime_three P₁.2
  have he2_pos : 0 < P₂.1.ramificationIdx ℤ :=
    ramificationIdx_pos_of_mem_primesOver Nat.prime_three P₂.2
  have he1 : P₁.1.ramificationIdx ℤ = 1 := by omega
  have he2 : P₂.1.ramificationIdx ℤ = 1 := by omega
  have hspan := span_nat_eq_prod_primesOver (K := K) Nat.prime_three
  change Ideal.span {(3 : 𝓞 K)} = ∏ P : U, P.1 ^ P.1.ramificationIdx ℤ at hspan
  rw [huniv, Finset.prod_pair hneP, he1, he2, pow_one, pow_one] at hspan
  exact ⟨K, inferInstance, inferInstance, P₁.1, P₂.1, hfin,
    P₁.2.1, P₂.2.1, fun h ↦ hneP (Subtype.ext h), hspan, hcard⟩

/-- Unconditional non-vacuity witness for `degree_six_two_primes_over_three_valuations_zero` and
`degree_six_two_primes_over_three_valuations_eq`: the degree-`6` number field defined by
`X^6 + 4X^4 + 4X^2 + 3X + 5` (irreducible mod `2`, splitting into two distinct monic irreducible
cubics `(X^3 + 2X + 1)(X^3 + 2X + 2)` mod `3`) has `[K : ℚ] = 6` and `2` prime ideals above `3`. -/
theorem exists_degree_six_two_primes_over_three :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 6 ∧
      ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K)).ncard = 2 := by
  obtain ⟨K, _, _, _, _, hfin, _, _, _, _, hcard⟩ :=
    exists_degree_six_split_two_primes_over_three
  exact ⟨K, inferInstance, inferInstance, hfin, hcard⟩

end Question1Refutation

end Papers.arxiv_1801_02231
