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

public import Papers.arxiv_1802_07178.Structure
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.ExplicitPrimeBounds.Nagura
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumerating Primitive Abundant Numbers

This module formalizes the finiteness, deficient sequence completion, and multi-step extension
theorems of Section 3 of Amato, Hasler, Melfi, and Parton, *Primitive abundant and weird numbers
with many prime factors*, `arXiv:1802.07178v2`. The non-squarefree obstructions (Remark 3.4),
stopping-condition completeness, and enumeration algorithms (Algorithms 1–2) live in
`Papers.arxiv_1802_07178.EnumerateCompleteness`, `Papers.arxiv_1802_07178.EnumerateSfpan`, and
`Papers.arxiv_1802_07178.EnumerateAlgorithms`.

## Main declarations

- Finiteness & squarefree perfect uniqueness: `finite_coprime_cardFactors_primitiveAbundant`,
  `not_primitiveAbundant_of_cardFactors_le_one`, `finite_cardFactors_primitiveAbundant`,
  `squarefree_perfect_iff_eq_six`, `existsUnique_squarefree_perfect`.
- Deficient sequence completion & multi-step extension: `center_mul_prime_eq`,
  `center_prime_pow_lt`, `exists_primes_deficient_mul_abundant`,
  `abundance_mul_sub_abundance_mul`, `exists_strictMono_primes_extend_abundant`.

## Source correspondence (`arXiv:1802.07178v2`, Section 3)

- Lemma 3.1: `finite_coprime_cardFactors_primitiveAbundant`.
- Theorem 3.2: `finite_cardFactors_primitiveAbundant`,
  `not_primitiveAbundant_of_cardFactors_le_one`.
- Squarefree perfect uniqueness (Section 3.1): `squarefree_perfect_iff_eq_six`,
  `existsUnique_squarefree_perfect`.
- Theorem 3.3: `exists_primes_deficient_mul_abundant`.
- Remark 3.4 (algebraic identity): `abundance_mul_sub_abundance_mul`.
- Corollary 3.5: `exists_strictMono_primes_extend_abundant`.
-/

public section

namespace Papers.arxiv_1802_07178

open Filter Finset Nat
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega ArithmeticFunction.sigma Topology

section CardFactorsHelpers

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private theorem coprime_of_gpf_lt {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hlt : m.greatestPrimeFactor < p) : m.Coprime p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hdvd
  exact (Nat.le_greatestPrimeFactor_of_mem_primeFactors
    (mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)).not_gt hlt

/-- For nonzero factors, $\Omega$ distributes as a sum over `Finset.prod`. -/
theorem cardFactors_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) : Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul (hf a (mem_insert_self a s))
      (Finset.prod_ne_zero_iff.mpr hs0), Finset.sum_insert ha, ih hs0]

/-- A finite product of primes has $\Omega$ equal to the number of factors. -/
theorem cardFactors_finset_prod_primes {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).Prime) : Ω (∏ i ∈ s, f i) = s.card := by
  rw [cardFactors_finset_prod s f fun i hi ↦ (hf i hi).ne_zero]
  exact (Finset.sum_congr rfl fun i hi ↦
    ArithmeticFunction.cardFactors_apply_prime (hf i hi)).trans (by simp)

/-- If $p$ is a prime strictly greater than `m.greatestPrimeFactor`, then
`(m * p).greatestPrimeFactor = p` for $m > 0$. -/
theorem greatestPrimeFactor_mul_prime_of_lt {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hlt : m.greatestPrimeFactor < p) : (m * p).greatestPrimeFactor = p := by
  rw [Nat.greatestPrimeFactor_eq_iff (by nlinarith [hp.two_le])]
  refine ⟨mem_primeFactors.mpr ⟨hp, dvd_mul_left p m, mul_ne_zero hm.ne' hp.ne_zero⟩,
    fun q hq ↦ ?_⟩
  rw [Nat.primeFactors_mul hm.ne' hp.ne_zero, mem_union, hp.primeFactors, mem_singleton] at hq
  rcases hq with hqm | rfl
  · exact (Nat.le_greatestPrimeFactor_of_mem_primeFactors hqm).trans hlt.le
  · exact le_rfl

private theorem abundancyIndex_prime_pow_le_one_add_inv {p e : ℕ} (hp : p.Prime) :
    ((p ^ e).abundancyIndex : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ e := by
  rw [hp.cast_abundancyIndex_pow_eq_geom_sum_real e]
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero, div_one, pow_succ]
    have hsum : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (p : ℝ) ^ (i + 1) =
        (1 / (p : ℝ)) * ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (p : ℝ) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; field_simp
    have h1 : (1 : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ k :=
      one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
    calc ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (p : ℝ) ^ (i + 1) + 1
        = (1 / (p : ℝ)) * ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / (p : ℝ) ^ i + 1 := by rw [hsum]
      _ ≤ (1 / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ k + (1 + 1 / (p : ℝ)) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) h1
      _ = (1 + 1 / (p : ℝ)) ^ k * (1 + 1 / (p : ℝ)) := by ring

/-- For $n > 1$, its abundancy index is bounded by $(1 + 1 / p_1)^{\Omega(n)}$ where
$p_1 = n.\mathrm{minFac}$ is its smallest prime factor. -/
theorem abundancyIndex_le_one_add_inv_minFac_pow {n : ℕ} (hn : 1 < n) :
    (n.abundancyIndex : ℝ) ≤ (1 + 1 / (n.minFac : ℝ)) ^ (Ω n) := by
  have hm_pr : n.minFac.Prime := Nat.minFac_prime hn.ne'
  have hm0 : (0 : ℝ) < (n.minFac : ℝ) := Nat.cast_pos.mpr hm_pr.pos
  rw [Nat.abundancyIndex_eq_prod_primeFactors (by omega), Rat.cast_prod]
  have hle : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p).abundancyIndex : ℝ) ≤
      ∏ p ∈ n.primeFactors, (1 + 1 / (n.minFac : ℝ)) ^ (n.factorization p) := by
    refine Finset.prod_le_prod₀
      (fun p _ ↦ Rat.cast_nonneg.mpr (Nat.abundancyIndex_nonneg _)) fun p hp ↦ ?_
    have hp_pr : p.Prime := prime_of_mem_primeFactors hp
    have h1 : (1 : ℝ) + 1 / (p : ℝ) ≤ 1 + 1 / (n.minFac : ℝ) := by
      have := Nat.minFac_le_of_dvd hp_pr.two_le (dvd_of_mem_primeFactors hp); gcongr
    exact (abundancyIndex_prime_pow_le_one_add_inv hp_pr).trans
      (pow_le_pow_left₀ (by positivity) h1 _)
  refine hle.trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum_of_support_subset _ (Nat.support_factorization n).subset _ (fun _ _ ↦ rfl)]

end CardFactorsHelpers

section FinitenessDickson

/-- For every $m, k \in \mathbb{N}$, there are only finitely many $n$ coprime to $m$ with
$\Omega(n) = k$ such that $m n$ is primitive abundant. -/
theorem finite_coprime_cardFactors_primitiveAbundant (m k : ℕ) :
    {n : ℕ | m.Coprime n ∧ Ω n = k ∧ PrimitiveAbundant (m * n)}.Finite := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · refine Set.Finite.subset (Set.finite_singleton 1) fun n ⟨_, hΩ, hpa⟩ ↦ ?_
      have hpos : 0 < n := Nat.pos_of_mul_pos_left hpa.abundant.pos
      rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hΩ with rfl | rfl
      · exact absurd hpos (by omega)
      · rfl
    · by_cases hm : m.Deficient
      · have hIm_pos : (0 : ℝ) < (m.abundancyIndex : ℝ) :=
          Rat.cast_pos.mpr (Nat.abundancyIndex_pos hm.pos)
        have hIm_lt2 : (m.abundancyIndex : ℝ) < 2 :=
          Rat.cast_lt.mpr ((Nat.deficient_iff_abundancyIndex_lt_two hm.pos).mp hm)
        set a : ℝ := 2 / (m.abundancyIndex : ℝ)
        have ha : 1 < a := by rw [lt_div_iff₀ hIm_pos]; linarith
        have ht : Tendsto (fun p : ℕ ↦ (1 + 1 / (p : ℝ)) ^ k) atTop (𝓝 1) := by
          have hinv : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
            simpa [Function.comp_def, one_div] using
              (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow k
        obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds ha))
        have hfin : (⋃ p ∈ (Finset.range P : Set ℕ), ⋃ e ∈ (Finset.Icc 1 k : Set ℕ),
            (fun n' ↦ p ^ e * n') '' {n' : ℕ | (m * p ^ e).Coprime n' ∧ Ω n' = k - e ∧
              PrimitiveAbundant (m * p ^ e * n')}).Finite :=
          (Finset.finite_toSet _).biUnion fun p _ ↦
            (Finset.finite_toSet _).biUnion fun e he ↦
              have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
              (ih (k - e) (by omega) (m * p ^ e)).image _
        refine hfin.subset ?_
        rintro n ⟨hcop, hΩ, hpa⟩
        have hn1 : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
        set p := n.minFac; set e := n.factorization p
        have hp_pr : p.Prime := Nat.minFac_prime hn1.ne'
        have hp_mem : p ∈ n.primeFactors :=
          mem_primeFactors.mpr ⟨hp_pr, Nat.minFac_dvd n, by omega⟩
        have he1 : 1 ≤ e :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
        have hek : e ≤ k := by
          rw [← hΩ, ArithmeticFunction.cardFactors_eq_sum_factorization,
            Finsupp.sum_of_support_subset _ (Nat.support_factorization n).subset _
              (fun _ _ ↦ rfl)]
          exact Finset.single_le_sum (f := fun q ↦ n.factorization q) (fun _ _ ↦ Nat.zero_le _)
            hp_mem
        have ha_lt : a < (1 + 1 / (p : ℝ)) ^ k := by
          have hab : (2 : ℚ) < (m * n).abundancyIndex :=
            abundant_iff_two_lt_abundancyIndex.mp hpa.abundant
          rw [hcop.abundancyIndex_mul] at hab
          have hab_r : (2 : ℝ) < (m.abundancyIndex : ℝ) * (n.abundancyIndex : ℝ) := by
            exact_mod_cast hab
          have h1 : a < (n.abundancyIndex : ℝ) := by
            dsimp only [a]; rw [div_lt_iff₀ hIm_pos]; linarith
          exact h1.trans_le (by simpa [hΩ] using abundancyIndex_le_one_add_inv_minFac_pow hn1)
        have hpP : p < P := by by_contra! hle; exact absurd ha_lt (not_lt.mpr (hP p hle).le)
        have hexact : TauCeti.Nat.IsExactDivisor (p ^ e) n := TauCeti.Nat.isExactDivisor_primePow
        set n' := n / p ^ e; have hn_eq : p ^ e * n' = n := Nat.mul_div_cancel' hexact.dvd
        have hcop_n' : (m * p ^ e).Coprime n' :=
          (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hexact.dvd)).mul_left hexact.coprime
        have hΩ_n' : Ω n' = k - e := by
          have hn'0 : n' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hn_eq; omega
          have hsum := ArithmeticFunction.cardFactors_mul (pow_ne_zero e hp_pr.ne_zero) hn'0
          rw [hn_eq, hΩ, ArithmeticFunction.cardFactors_apply_prime_pow hp_pr] at hsum; omega
        exact Set.mem_biUnion (Finset.mem_range.mpr hpP) (Set.mem_biUnion
          (Finset.mem_Icc.mpr ⟨he1, hek⟩)
          ⟨n', ⟨hcop_n', hΩ_n', by rwa [mul_assoc, hn_eq]⟩, hn_eq⟩)
      · suffices h_empty : {n : ℕ | m.Coprime n ∧ Ω n = k ∧ PrimitiveAbundant (m * n)} = ∅ by
          rw [h_empty]; exact Set.finite_empty
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hΩ, hpa⟩
        rcases eq_or_ne m 0 with rfl | hm0
        · have := hpa.abundant.pos; simp at this
        · have hnd : NonDeficient m := nonDeficient_iff.mpr ⟨Nat.pos_of_ne_zero hm0, hm⟩
          have hn1 : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
          exact hnd.not_deficient (hpa.deficient_of_mem_properDivisors
            (mem_properDivisors.mpr ⟨dvd_mul_right m n, lt_mul_of_one_lt_right hnd.pos hn1⟩))

/-- No number with $\Omega(n) \le 1$ is primitive abundant. -/
theorem not_primitiveAbundant_of_cardFactors_le_one {n k : ℕ} (hk : k ≤ 1) (hΩ : Ω n = k) :
    ¬ PrimitiveAbundant n := by
  intro hpa
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hΩ with rfl | rfl
    · exact absurd hpa.abundant.pos (by omega)
    · have : (1 : ℕ).Abundant := hpa.abundant
      rw [abundant_iff_two_mul_lt_sigma_one] at this; norm_num at this
  · have hp : n.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ
    have hab := hpa.abundant
    rw [abundant_iff_two_mul_lt_sigma_one, sigma_one_prime hp] at hab; have := hp.two_le; omega

/-- For any $k \in \mathbb{N}$, there are only finitely many primitive abundant numbers $n$ with
$\Omega(n) = k$ (Theorem 3.2). -/
theorem finite_cardFactors_primitiveAbundant (k : ℕ) :
    {n : ℕ | Ω n = k ∧ PrimitiveAbundant n}.Finite := by
  simpa using finite_coprime_cardFactors_primitiveAbundant 1 k

/-- The number $6$ is the unique squarefree perfect number. -/
theorem squarefree_perfect_iff_eq_six {n : ℕ} : Squarefree n ∧ n.Perfect ↔ n = 6 := by
  constructor
  · rintro ⟨hsf, hperf⟩
    have hn_pos : 0 < n := hperf.2
    have hn2 : 2 ≤ n := by
      by_contra! hlt; have hn1 : n = 1 := by omega
      subst hn1; have : (1 : ℕ).Perfect := hperf
      rw [perfect_iff_sum_divisors_eq_two_mul (by omega)] at this; norm_num at this
    set p := n.greatestPrimeFactor
    have hp_pr : p.Prime := Nat.greatestPrimeFactor_prime hn2
    have hfac1 : ∀ q ∈ n.primeFactors, n.factorization q = 1 := fun q hq ↦ by
      have hpos : 1 ≤ n.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq))
      have hlt2 : n.factorization q < 2 := by
        by_contra! hge
        exact (prime_of_mem_primeFactors hq).prime.not_isUnit (hsf q (by
          rw [← sq]; exact (pow_dvd_pow q hge).trans (Nat.ordProj_dvd n q)))
      omega
    have hσ_eq : σ 1 n = ∏ q ∈ n.primeFactors, (q + 1) := by
      rw [sigma_eq_prod_primeFactors hn_pos.ne']
      exact Finset.prod_congr rfl fun q hq ↦ by
        rw [hfac1 q hq, pow_one, sigma_one_prime (prime_of_mem_primeFactors hq)]
    have hp_dvd_σ : p ∣ ∏ q ∈ n.primeFactors, (q + 1) := by
      rw [← hσ_eq, ArithmeticFunction.sigma_one_apply,
        (perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf]
      exact (Nat.greatestPrimeFactor_dvd hn2).mul_left 2
    have hprod_dvd : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, (q + 1) → ∃ q ∈ s, p ∣ q + 1 := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp at hs; have := hp_pr.two_le; omega
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hs
        rcases hp_pr.dvd_mul.mp hs with h | h
        · exact ⟨a, mem_insert_self a s, h⟩
        · obtain ⟨q, hqm, hq⟩ := ih h; exact ⟨q, mem_insert_of_mem hqm, hq⟩
    obtain ⟨q, hqm, hpdvd⟩ := hprod_dvd n.primeFactors hp_dvd_σ
    have hq_pr : q.Prime := prime_of_mem_primeFactors hqm
    have hq_le : q ≤ p := Nat.le_greatestPrimeFactor_of_mem_primeFactors hqm
    have hqp : q + 1 = p := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd (by omega) hpdvd) with _ | heq
      · exfalso; rw [show q = p by omega] at hpdvd
        exact absurd (Nat.le_of_dvd (by omega) ((Nat.dvd_add_right dvd_rfl).mp hpdvd))
          (by have := hp_pr.two_le; omega)
      · exact heq.symm
    have hq2 : q = 2 := by
      by_contra hne
      have : p = 2 := hp_pr.even_iff.mp (hqp ▸ (hq_pr.odd_of_ne_two hne).add_one)
      have := hq_pr.two_le; omega
    have hp3 : p = 3 := by omega
    have hn_dvd6 : n ∣ 6 := by
      have hprod : n = ∏ r ∈ n.primeFactors, r := by
        calc n = ∏ r ∈ n.primeFactors, r ^ n.factorization r := by
              simpa [Finsupp.prod, Nat.support_factorization] using
                (Nat.prod_factorization_pow_eq_self hn_pos.ne').symm
          _ = ∏ r ∈ n.primeFactors, r :=
              Finset.prod_congr rfl fun r hr ↦ by rw [hfac1 r hr, pow_one]
      rw [hprod, show (6 : ℕ) = ∏ r ∈ ({2, 3} : Finset ℕ), r by norm_num]
      exact Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ by
        have hr_le : r ≤ p := Nat.le_greatestPrimeFactor_of_mem_primeFactors hr
        have := (prime_of_mem_primeFactors hr).two_le
        simp only [mem_insert, mem_singleton]; omega
    have hn_le6 : n ≤ 6 := Nat.le_of_dvd (by omega) hn_dvd6
    interval_cases n <;> first | rfl | exact absurd hperf (by decide)
  · rintro rfl
    refine ⟨?_, by decide⟩
    rw [show (6 : ℕ) = 2 * 3 by rfl]
    exact (squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨prime_two.prime.squarefree, (by norm_num : Nat.Prime 3).prime.squarefree⟩

/-- There exists a unique squarefree perfect natural number (namely $6$). -/
theorem existsUnique_squarefree_perfect : ∃! n : ℕ, Squarefree n ∧ n.Perfect :=
  ⟨6, squarefree_perfect_iff_eq_six.mpr rfl, fun _ h ↦ squarefree_perfect_iff_eq_six.mp h⟩

end FinitenessDickson

section DeficientExpansion

/-- Center of $m p$ when $m$ is deficient, $p$ is prime coprime to $m$, and $m p$ is deficient:
$c(m p) = (p + 1) / (p / c(m) - 1)$. -/
theorem center_mul_prime_eq {m p : ℕ} (hm : m.Deficient) (hp : p.Prime) (hcop : m.Coprime p)
    (hmp : (m * p).Deficient) :
    center (m * p) = ((p : ℚ) + 1) / ((p : ℚ) / center m - 1) := by
  have hcm_pos : 0 < center m := center_pos_of_deficient hm
  have hcm_lt : center m < (p : ℚ) := (deficient_mul_prime_iff hm hp hcop).mp hmp
  have hσ_mp : (σ 1 (m * p) : ℚ) = (σ 1 m : ℚ) * ((p : ℚ) + 1) := by
    rw [hcop.sigma_one_mul, sigma_one_prime hp]; push_cast; ring
  have hd_mp : (deficiency (m * p) : ℚ) = (deficiency m : ℚ) * (p : ℚ) - (σ 1 m : ℚ) := by
    have h := deficiency_mul_prime_pow (e := 1) le_rfl hp hcop
    simp only [pow_one, Nat.sub_self, pow_zero, ArithmeticFunction.sigma_one, Nat.cast_one,
      mul_one] at h
    exact_mod_cast h
  have hdm_ne : (deficiency m : ℚ) ≠ 0 :=
    (Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)).ne'
  have hσm_ne : (σ 1 m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.sigma_pos 1 m hm.pos.ne').ne'
  have hdmp_ne : (deficiency (m * p) : ℚ) ≠ 0 :=
    (Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hmp)).ne'
  have hden_ne : (p : ℚ) / center m - 1 ≠ 0 := by
    have : 1 < (p : ℚ) / center m := (one_lt_div hcm_pos).mpr hcm_lt; linarith
  rw [center_eq_div_deficiency, hσ_mp, hd_mp, center_eq_div_deficiency]
  rw [hd_mp] at hdmp_ne; field_simp [hdm_ne, hσm_ne, hdmp_ne, hden_ne]

/-- For every odd prime $p$ ($2 < p$) and every $e \in \mathbb{N}$, $c(p^e) < p / (p - 2)$. -/
theorem center_prime_pow_lt {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    center (p ^ e) < (p : ℚ) / ((p : ℚ) - 2) := by
  have hp_q : (2 : ℚ) < (p : ℚ) := Nat.ofNat_lt_cast.mpr hp2
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hI_lt : (p ^ e).abundancyIndex < (p : ℚ) / ((p : ℚ) - 1) := by
    rw [hp.abundancyIndex_pow_eq_sub_div e,
      div_lt_div_iff₀ (mul_pos (by positivity) (by linarith)) (by linarith), pow_succ]
    have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
    nlinarith
  have hI_pos : 0 < (p ^ e).abundancyIndex := Nat.abundancyIndex_pos (pow_pos hp.pos e)
  have hden1 : 0 < 2 / ((p : ℚ) / ((p : ℚ) - 1)) - 1 := by
    rw [show 2 / ((p : ℚ) / ((p : ℚ) - 1)) - 1 = ((p : ℚ) - 2) / (p : ℚ) by
      field_simp [hp1_ne]; ring]
    positivity
  have hden2 : 2 / ((p : ℚ) / ((p : ℚ) - 1)) - 1 < 2 / (p ^ e).abundancyIndex - 1 := by
    have := div_lt_div_of_pos_left (by norm_num : (0 : ℚ) < 2) hI_pos hI_lt; linarith
  have hval : 1 / (2 / ((p : ℚ) / ((p : ℚ) - 1)) - 1) = (p : ℚ) / ((p : ℚ) - 2) :=
    calc 1 / (2 / ((p : ℚ) / ((p : ℚ) - 1)) - 1)
        = 1 / (((p : ℚ) - 2) / (p : ℚ)) := by congr 1; field_simp; ring
      _ = (p : ℚ) / ((p : ℚ) - 2) := one_div_div _ _
  rw [center_eq_inv_two_div_abundancyIndex_sub_one hp.deficient_pow, ← hval]
  simpa [one_div] using one_div_lt_one_div_of_lt hden1 hden2

private theorem center_le_of_dvd {m d : ℕ} (hm : m.Deficient) (hd1 : 1 < d) (hd : d ∣ m) :
    center d ≤ center m := by
  rcases eq_or_lt_of_le (Nat.le_of_dvd hm.pos hd) with rfl | _
  · exact le_rfl
  · have hquot : 1 < m / d := by
      rcases hd with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left _ (by omega)]; nlinarith
    have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hd).symm
    have hc : center d < center m := by rw [hm_eq]; exact center_lt_center_mul hquot (hm_eq ▸ hm)
    exact hc.le

private theorem not_six_dvd_of_deficient {m : ℕ} (hm : m.Deficient) : ¬ 6 ∣ m := by
  intro h6
  rcases eq_or_lt_of_le (Nat.le_of_dvd hm.pos h6) with rfl | _
  · exact ((perfect_iff_not_abundant_and_not_deficient (by omega)).mp
      (by decide : (6 : ℕ).Perfect)).2 hm
  · have hquot : 1 < m / 6 := by
      rcases h6 with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left _ (by omega)]; nlinarith
    have hm_eq : m = 6 * (m / 6) := (Nat.mul_div_cancel' h6).symm
    have hab : m.Abundant := by
      rw [hm_eq]; exact (perfect_nonDeficient (by decide : (6 : ℕ).Perfect)).abundant_mul hquot
    exact ((abundant_iff_not_perfect_and_not_deficient hm.pos.ne).mp hab).2 hm

private theorem eq_prime_pow_of_primeFactors_subset {m p : ℕ} (hm0 : m ≠ 0)
    (hsub : m.primeFactors ⊆ {p}) : m = p ^ m.factorization p := by
  calc m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hm0).symm
    _ = ∏ q ∈ {p}, q ^ m.factorization q := Finset.prod_subset hsub fun q _ hqm ↦ by
        simp [Finsupp.notMem_support_iff.mp (Nat.support_factorization m ▸ hqm)]
    _ = p ^ m.factorization p := Finset.prod_singleton _ _

private theorem exists_primes_deficient_mul_abundant_aux {m : ℕ} (hm1 : 1 < m) (hm : m.Deficient)
    (hc : (m.greatestPrimeFactor : ℚ) ≤ center m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m.greatestPrimeFactor < p ∧ p < q ∧
      (m * p).Deficient ∧ (m * p * q).Abundant := by
  by_cases hc8 : 8 ≤ center m
  · obtain ⟨p, hp, hcp, hp3⟩ := Nat.exists_prime_lt_and_lt_three_halves_mul_rat hc8
    have hgt : m.greatestPrimeFactor < p := by exact_mod_cast hc.trans_lt hcp
    have hcop_p : m.Coprime p := coprime_of_gpf_lt hm.pos.ne' hp hgt
    have hmp_def : (m * p).Deficient := (deficient_mul_prime_iff hm hp hcop_p).mpr hcp
    have hcmp_gt : 2 * (p : ℚ) + 2 < center (m * p) := by
      rw [center_mul_prime_eq hm hp hcop_p hmp_def]
      have hcm_pos : 0 < center m := center_pos_of_deficient hm
      have hden_pos : 0 < (p : ℚ) / center m - 1 := by
        rw [sub_pos, lt_div_iff₀ hcm_pos]; linarith
      have hden_lt : (p : ℚ) / center m - 1 < 1 / 2 := by
        have : (p : ℚ) / center m < 3 / 2 := by rw [div_lt_iff₀ hcm_pos]; linarith
        linarith
      have h1 : 2 * ((p : ℚ) + 1) < ((p : ℚ) + 1) / ((p : ℚ) / center m - 1) := by
        rw [lt_div_iff₀ hden_pos]
        calc 2 * ((p : ℚ) + 1) * ((p : ℚ) / center m - 1)
            = ((p : ℚ) + 1) * (2 * ((p : ℚ) / center m - 1)) := by ring
          _ < ((p : ℚ) + 1) * 1 := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = (p : ℚ) + 1 := mul_one _
      linarith
    obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hcop_q : (m * p).Coprime q := (coprime_of_gpf_lt hm.pos.ne' hq (hgt.trans hpq)).mul_left
      ((Nat.coprime_primes hp hq).mpr hpq.ne)
    have hqc : (q : ℚ) < center (m * p) := by
      have hq2q : (q : ℚ) ≤ 2 * (p : ℚ) := by exact_mod_cast hq2
      linarith
    exact ⟨p, q, hp, hq, hgt, hpq, hmp_def, (abundant_mul_prime_iff hmp_def hq hcop_q).mpr hqc⟩
  · push Not at hc8
    set r := m.greatestPrimeFactor
    have hr_pr : r.Prime := Nat.greatestPrimeFactor_prime hm1
    have hr_dvd : r ∣ m := Nat.greatestPrimeFactor_dvd hm1
    have hr_lt8 : r < 8 := by exact_mod_cast hc.trans_lt hc8
    have hr_cases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
      have := hr_pr.two_le; revert hr_pr; interval_cases r <;> decide
    rcases hr_cases with hr_eq | hr_eq | hr_eq | hr_eq
    · have hm_pow := eq_prime_pow_of_primeFactors_subset (p := 2) hm.pos.ne' fun q hq ↦ by
        have hq_le := Nat.le_greatestPrimeFactor_of_mem_primeFactors hq
        rw [show m.greatestPrimeFactor = 2 from hr_eq] at hq_le
        have := (prime_of_mem_primeFactors hq).two_le; rw [mem_singleton]; omega
      set e := m.factorization 2
      have he1 : 1 ≤ e := by
        by_contra! h0; rw [hm_pow, show e = 0 by omega, pow_zero] at hm1; omega
      rcases lt_or_ge e 3 with he_lt | _
      · interval_cases e
        · rw [show m = 2 by simpa using hm_pow, hr_eq]
          exact ⟨5, 7, by norm_num, by norm_num, by omega, by omega, by decide, by decide⟩
        · rw [show m = 4 by simpa using hm_pow, hr_eq]
          exact ⟨11, 13, by norm_num, by norm_num, by omega, by omega, by decide, by decide⟩
      · exfalso
        have hcm_ge : (8 : ℚ) ≤ center m := by
          rw [hm_pow, center_two_pow]
          have h4 := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 4 ≤ e + 1)
          norm_num at h4; linarith
        linarith
    · exfalso
      by_cases h2dvd : 2 ∣ m
      · exact not_six_dvd_of_deficient hm
          ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2dvd (hr_eq ▸ hr_dvd))
      · have hm_pow := eq_prime_pow_of_primeFactors_subset (p := 3) hm.pos.ne' fun q hq ↦ by
          have hq_le := Nat.le_greatestPrimeFactor_of_mem_primeFactors hq
          rw [show m.greatestPrimeFactor = 3 from hr_eq] at hq_le
          have := (prime_of_mem_primeFactors hq).two_le
          have hne2 : q ≠ 2 := fun h ↦ h2dvd (h ▸ dvd_of_mem_primeFactors hq)
          rw [mem_singleton]; omega
        have hlt3 := center_prime_pow_lt (p := 3) (e := m.factorization 3)
          (by norm_num) (by omega)
        rw [← hm_pow] at hlt3; norm_num at hlt3
        have : (3 : ℚ) ≤ center m := by simpa [hr_eq] using hc
        linarith
    · by_cases h2dvd : 2 ∣ m
      · exfalso
        by_cases h3dvd : 3 ∣ m
        · exact not_six_dvd_of_deficient hm
            ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2dvd h3dvd)
        · have hc10 : center 10 = 9 := by rw [center_def, show σ 1 10 = 18 by decide]; norm_num
          have := center_le_of_dvd hm (by omega)
            ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2dvd (hr_eq ▸ hr_dvd))
          linarith
      · by_cases h3dvd : 3 ∣ m
        · have hpf : m.primeFactors = {3, 5} := by
            ext q; rw [mem_primeFactors, mem_insert, mem_singleton]
            refine ⟨fun ⟨hq, hqdvd, _⟩ ↦ ?_, ?_⟩
            · have hq_le := Nat.le_greatestPrimeFactor_of_mem_primeFactors
                (mem_primeFactors.mpr ⟨hq, hqdvd, hm.pos.ne'⟩)
              rw [show m.greatestPrimeFactor = 5 from hr_eq] at hq_le
              have := hq.two_le; have hne2 : q ≠ 2 := fun h ↦ h2dvd (h ▸ hqdvd)
              have hne4 : q ≠ 4 := fun h ↦ by subst h; norm_num at hq
              omega
            · rintro (rfl | rfl)
              · exact ⟨by norm_num, h3dvd, hm.pos.ne'⟩
              · exact ⟨by norm_num, hr_eq ▸ hr_dvd, hm.pos.ne'⟩
          set a := m.factorization 3; set b := m.factorization 5
          have hm_eq : m = 3 ^ a * 5 ^ b := by
            calc m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
                  simpa [Finsupp.prod, Nat.support_factorization] using
                    (Nat.prod_factorization_pow_eq_self hm.pos.ne').symm
              _ = 3 ^ a * 5 ^ b := by rw [hpf, Finset.prod_pair (by norm_num)]
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (Nat.support_factorization m ▸ mem_primeFactors.mpr ⟨by norm_num, h3dvd, hm.pos.ne'⟩))
          have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (Nat.support_factorization m ▸ mem_primeFactors.mpr
              ⟨by norm_num, hr_eq ▸ hr_dvd, hm.pos.ne'⟩))
          rcases eq_or_lt_of_le ha1 with ha_eq1 | _
          · exfalso
            have hσm : σ 1 m = 5 ^ (b + 1) - 1 := by
              rw [hm_eq, ← ha_eq1, pow_one,
                ((by decide : Nat.Coprime 3 5).pow_right b).sigma_one_mul,
                sigma_one_prime (by norm_num),
                Nat.sigma_one_prime_pow_eq_div (by norm_num) b]
              have h4 : 4 ∣ 5 ^ (b + 1) - 1 := by
                rw [← Nat.mul_pred_sigma_one_prime_pow (by norm_num) b]; exact dvd_mul_right 4 _
              exact Nat.mul_div_cancel' h4
            have hlt_5 : 3 * σ 1 m < 5 * m := by
              have h5pos : 1 ≤ 5 ^ (b + 1) := one_le_pow₀ (by decide)
              rw [hσm, hm_eq, ← ha_eq1, pow_one]; omega
            have hdef_q : (0 : ℚ) < (deficiency m : ℚ) :=
              Int.cast_pos.mpr (deficiency_pos_iff_deficient.mpr hm)
            have h5_lt : center m < 5 := by
              rw [center_eq_div_deficiency, div_lt_iff₀ hdef_q, deficiency_def]
              have : (3 * (σ 1 m : ℚ)) < 5 * (m : ℚ) := by exact_mod_cast hlt_5
              push_cast; linarith
            have : (5 : ℚ) ≤ center m := by simpa [hr_eq] using hc
            linarith
          · rcases eq_or_lt_of_le hb1 with hb_eq1 | _
            · rcases eq_or_lt_of_le (by omega : 2 ≤ a) with ha_eq2 | _
              · have hm45 : m = 45 := by rw [hm_eq, ← ha_eq2, ← hb_eq1]; norm_num
                have hσ45 : σ 1 45 = 78 := by decide
                have hdef315 : (45 * 7).Deficient := by
                  rw [deficient_iff_sigma_one_lt_two_mul,
                    (by decide : Nat.Coprime 45 7).sigma_one_mul, hσ45,
                    sigma_one_prime (by norm_num)]
                  norm_num
                have hab3465 : (45 * 7 * 11).Abundant := by
                  rw [abundant_iff_two_mul_lt_sigma_one,
                    (by decide : Nat.Coprime (45 * 7) 11).sigma_one_mul,
                    (by decide : Nat.Coprime 45 7).sigma_one_mul, hσ45,
                    sigma_one_prime (by norm_num), sigma_one_prime (by norm_num)]
                  norm_num
                rw [hm45, hr_eq]
                exact ⟨7, 11, by norm_num, by norm_num, by omega, by omega, hdef315, hab3465⟩
              · exfalso
                have hc135 : center 135 = 8 := by
                  rw [center_def, show σ 1 135 = 240 by decide]; norm_num
                have h135 : 135 ∣ m := by
                  rw [hm_eq, ← hb_eq1, pow_one, show (135 : ℕ) = 3 ^ 3 * 5 by norm_num]
                  exact Nat.mul_dvd_mul_right (pow_dvd_pow 3 (by omega)) 5
                linarith [center_le_of_dvd hm (by omega) h135]
            · exfalso
              have hc225 : 8 < center 225 := by
                rw [center_def, show σ 1 225 = 403 by decide]; norm_num
              have h225 : 225 ∣ m := by
                rw [hm_eq, show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num]
                exact Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega)) (pow_dvd_pow 5 (by omega))
              linarith [center_le_of_dvd hm (by omega) h225]
        · exfalso
          have hm_pow := eq_prime_pow_of_primeFactors_subset (p := 5) hm.pos.ne' fun q hq ↦ by
            have hq_le := Nat.le_greatestPrimeFactor_of_mem_primeFactors hq
            rw [show m.greatestPrimeFactor = 5 from hr_eq] at hq_le
            have := (prime_of_mem_primeFactors hq).two_le
            have hne2 : q ≠ 2 := fun h ↦ h2dvd (h ▸ dvd_of_mem_primeFactors hq)
            have hne3 : q ≠ 3 := fun h ↦ h3dvd (h ▸ dvd_of_mem_primeFactors hq)
            have hne4 : q ≠ 4 := fun h ↦ by subst h; norm_num at hq
            rw [mem_singleton]; omega
          have hlt5 := center_prime_pow_lt (p := 5) (e := m.factorization 5)
            (by norm_num) (by omega)
          rw [← hm_pow] at hlt5; norm_num at hlt5
          have : (5 : ℚ) ≤ center m := by simpa [hr_eq] using hc
          linarith
    · have hp11 : Nat.Prime 11 := by norm_num
      have hq13 : Nat.Prime 13 := by norm_num
      have hcop11 : m.Coprime 11 := coprime_of_gpf_lt hm.pos.ne' hp11 (by omega)
      have h7le : (7 : ℚ) ≤ center m := by simpa [hr_eq] using hc
      have hmp_def : (m * 11).Deficient :=
        (deficient_mul_prime_iff hm hp11 hcop11).mpr (by norm_num; linarith)
      have hc_ge : (21 : ℚ) ≤ center (m * 11) := by
        rw [center_mul_prime_eq hm hp11 hcop11 hmp_def]
        have hcm_pos : 0 < center m := center_pos_of_deficient hm
        have hden_pos : 0 < ((11 : ℕ) : ℚ) / center m - 1 := by
          rw [sub_pos, lt_div_iff₀ hcm_pos]; norm_num; linarith
        have hden_le : ((11 : ℕ) : ℚ) / center m - 1 ≤ 4 / 7 := by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 11) (by norm_num) h7le
          norm_num at *; linarith
        rw [le_div_iff₀ hden_pos]; norm_num; nlinarith
      have hcop13 : (m * 11).Coprime 13 :=
        (coprime_of_gpf_lt hm.pos.ne' hq13 (by omega)).mul_left (by decide)
      exact ⟨11, 13, hp11, hq13, by omega, by omega, hmp_def,
        (abundant_mul_prime_iff hmp_def hq13 hcop13).mpr (by norm_num; linarith)⟩

/-- Deficient sequence completion (Theorem 3.3): if $m > 1$ is
deficient and $c(m) \ge \bar p_r$ where $\bar p_r = m.\mathrm{greatestPrimeFactor}$, then there
exist primes $p, q$ with $\bar p_r < p < q$ such that $m p$ is deficient, $m p q$ is abundant, and
$m p q$ is primitive abundant whenever $m$ is squarefree. -/
theorem exists_primes_deficient_mul_abundant {m : ℕ} (hm1 : 1 < m) (hm : m.Deficient)
    (hc : (m.greatestPrimeFactor : ℚ) ≤ center m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m.greatestPrimeFactor < p ∧ p < q ∧
      (m * p).Deficient ∧ (m * p * q).Abundant ∧
      (Squarefree m → PrimitiveAbundant (m * p * q)) := by
  obtain ⟨p, q, hp, hq, hgt, hpq, hmp_def, hab⟩ :=
    exists_primes_deficient_mul_abundant_aux hm1 hm hc
  refine ⟨p, q, hp, hq, hgt, hpq, hmp_def, hab, fun hsf ↦ ?_⟩
  have hsf_mp : Squarefree (m * p) :=
    (squarefree_mul (coprime_of_gpf_lt hm.pos.ne' hp hgt)).mpr ⟨hsf, hp.prime.squarefree⟩
  have hgt_mp : ∀ s ∈ (m * p).primeFactors, s < q := fun s hs ↦ by
    rw [Nat.primeFactors_mul hm.pos.ne' hp.ne_zero, mem_union, hp.primeFactors,
      mem_singleton] at hs
    rcases hs with hsm | rfl
    · exact (Nat.le_greatestPrimeFactor_of_mem_primeFactors hsm).trans_lt (hgt.trans hpq)
    · exact hpq
  exact primitiveAbundant_mul_prime_of_squarefree hmp_def hsf_mp hq hgt_mp hab

/-- Abundance difference formula in Remark 3.4: for primes $q, q'$ coprime to
$m$, $\Delta(m q) - \Delta(m q') = \Delta(m) (q - q')$. -/
theorem abundance_mul_sub_abundance_mul {m q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime)
    (hcop : m.Coprime q) (hcop' : m.Coprime q') :
    abundance (m * q) - abundance (m * q') = abundance m * ((q : ℤ) - (q' : ℤ)) := by
  rw [abundance_def, abundance_def, abundance_def, hcop.sigma_one_mul, hcop'.sigma_one_mul,
    sigma_one_prime hq, sigma_one_prime hq']
  push_cast; ring

/-- Multi-step extension (Corollary 3.5): if $m > 1$ is deficient and
some prime $p_0 > m.\mathrm{greatestPrimeFactor}$ makes $m p_0$ abundant, then for any $s > 0$
there exist primes $p_1 < \dots < p_s$ above $m.\mathrm{greatestPrimeFactor}$ with all strict
prefixes $m p_1 \dotsm p_i$ ($i < s$) deficient and $m p_1 \dotsm p_s$ abundant (and primitive
abundant when $m$ is squarefree). -/
theorem exists_strictMono_primes_extend_abundant {m p₀ s : ℕ} (hm1 : 1 < m) (hm : m.Deficient)
    (hp₀ : p₀.Prime) (hgt : m.greatestPrimeFactor < p₀) (hab : (m * p₀).Abundant) (hs : 0 < s) :
    ∃ p : Fin s → ℕ, (∀ i, (p i).Prime) ∧ StrictMono p ∧ m.greatestPrimeFactor < p ⟨0, hs⟩ ∧
      (∀ i : Fin s, i.1 + 1 < s →
        (m * ∏ j ∈ Finset.univ.filter (· ≤ i), p j).Deficient) ∧
      (m * ∏ j, p j).Abundant ∧ (Squarefree m → PrimitiveAbundant (m * ∏ j, p j)) := by
  induction s using Nat.strong_induction_on generalizing m p₀ with
  | ind s ih =>
    rcases s with _ | _ | s'
    · omega
    · refine ⟨fun _ ↦ p₀, fun _ ↦ hp₀, fun _ _ h ↦ absurd h (by omega), hgt,
        fun _ hi ↦ absurd hi (by omega), by simpa using hab, fun hsf ↦ ?_⟩
      simpa using primitiveAbundant_mul_prime_of_squarefree hm hsf hp₀
        (fun q hq ↦ (Nat.le_greatestPrimeFactor_of_mem_primeFactors hq).trans_lt hgt) hab
    · have hs' : 0 < s' + 1 := Nat.succ_pos s'
      have hcop₀ : m.Coprime p₀ := coprime_of_gpf_lt hm.pos.ne' hp₀ hgt
      have hc : (m.greatestPrimeFactor : ℚ) ≤ center m := by
        have hlt := (abundant_mul_prime_iff hm hp₀ hcop₀).mp hab
        exact_mod_cast (Nat.cast_lt.mpr hgt).le.trans hlt.le
      obtain ⟨p₁, q₁, hp₁, hq₁, hgt₁, hpq₁, hmp₁_def, hab₁, _⟩ :=
        exists_primes_deficient_mul_abundant hm1 hm hc
      have hgpf₁ : (m * p₁).greatestPrimeFactor = p₁ :=
        greatestPrimeFactor_mul_prime_of_lt hm.pos hp₁ hgt₁
      have hgpf_lt : (m * p₁).greatestPrimeFactor < q₁ := by rw [hgpf₁]; exact hpq₁
      obtain ⟨u, hu_pr, hu_mono, hu_gt, hu_def, hu_ab, hu_pa⟩ :=
        ih (s' + 1) (by omega) (by nlinarith [hp₁.two_le]) hmp₁_def hq₁ hgpf_lt hab₁ hs'
      have hu_gt' : p₁ < u ⟨0, hs'⟩ := by rwa [hgpf₁] at hu_gt
      let p : Fin (s' + 2) → ℕ := Fin.cons p₁ u
      have hp_pr : ∀ i, (p i).Prime := Fin.cases hp₁ hu_pr
      have hp_mono : StrictMono p := by
        intro a b hab_lt
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · exact absurd hab_lt (lt_irrefl _)
          · simp only [p, Fin.cons_zero, Fin.cons_succ]
            rcases eq_or_lt_of_le (show (⟨0, hs'⟩ : Fin (s' + 1)) ≤ j from
              Fin.le_def.mpr (Nat.zero_le _)) with h0j | h0j
            · rwa [← h0j]
            · exact hu_gt'.trans (hu_mono h0j)
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · exact absurd hab_lt (Fin.not_lt_zero _)
          · simp only [p, Fin.cons_succ]
            exact hu_mono (Fin.succ_lt_succ_iff.mp hab_lt)
      have hprod_eq : ∏ j : Fin (s' + 2), p j = p₁ * ∏ j : Fin (s' + 1), u j := by
        rw [Fin.prod_univ_succ]; rfl
      have hpre_eq : ∀ i : Fin (s' + 1), ∏ j ∈ Finset.univ.filter (· ≤ i.succ), p j =
          p₁ * ∏ j ∈ Finset.univ.filter (· ≤ i), u j := fun i ↦ by
        have hsplit : Finset.univ.filter (· ≤ i.succ) =
            insert 0 ((Finset.univ.filter (· ≤ i)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩ <;>
            simp [Fin.succ_le_succ_iff]
        rw [hsplit, Finset.prod_insert (by simp), Finset.prod_map]
        simp [p]
      have hpre_def : ∀ i : Fin (s' + 2), i.1 + 1 < s' + 2 →
          (m * ∏ j ∈ Finset.univ.filter (· ≤ i), p j).Deficient := by
        intro i hi
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · have heq : Finset.univ.filter (· ≤ (0 : Fin (s' + 2))) = {0} := by ext x; simp
          rw [heq, Finset.prod_singleton]; exact hmp₁_def
        · rw [hpre_eq j, ← mul_assoc]; exact hu_def j (by simpa using hi)
      refine ⟨p, hp_pr, hp_mono, by simpa [p] using hgt₁, hpre_def,
        by rw [hprod_eq, ← mul_assoc]; exact hu_ab, fun hsf ↦ ?_⟩
      have hsf_mp₁ : Squarefree (m * p₁) :=
        (squarefree_mul (coprime_of_gpf_lt hm.pos.ne' hp₁ hgt₁)).mpr ⟨hsf, hp₁.prime.squarefree⟩
      rw [hprod_eq, ← mul_assoc]
      exact hu_pa hsf_mp₁

end DeficientExpansion

end Papers.arxiv_1802_07178
