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

public import Papers.arxiv_1802_07178.EnumerateCompleteness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Squarefree Primitive Abundant Enumeration Algorithm

This module formalizes the prime-factor upper bound (`enumPrimeBound`), Algorithm 1 (`sfpanList`)
for enumerating squarefree primitive abundant numbers (SFPANs) with a prescribed number of distinct
prime factors $\omega(n)$, its early-stopping soundness (`sfpanList_early_stop_sound`), its full
soundness and completeness (`mem_sfpanList_iff`), and exact Table 1 verifications for
$\omega \in \{1, 2, 3\}$ from Section 3 of Amato, Hasler, Melfi, and Parton, *Primitive abundant
and weird numbers with many prime factors*, `arXiv:1802.07178v2`. Algorithm 2 (`pndnList`) and
Table 2 verifications live in `Papers.arxiv_1802_07178.EnumerateAlgorithms`.

## Main declarations

- Prime upper bound: `enumPrimeBound`, `enumPrimeBound_def`, `le_enumPrimeBound_of_nonDeficient`.
- Shared product-splitting helpers: `fin_prod_split_at`, `fin_prod_lt_eq`,
  `abundancyIndex_prime_le_of_ge`, `mul_three_abundancyIndex_le`.
- Algorithm 1: `sfpanLoop`, `sfpanList`, `sfpanList_early_stop_sound`,
  `mem_sfpanList_iff`, `sfpanList_table_checks`.

## Source correspondence (`arXiv:1802.07178v2`, Section 3)

- Algorithm 1 & Table 1: `enumPrimeBound`, `le_enumPrimeBound_of_nonDeficient`, `sfpanLoop`,
  `sfpanList`, `sfpanList_early_stop_sound`, `mem_sfpanList_iff`, `sfpanList_table_checks`.
-/

public section

namespace Papers.arxiv_1802_07178

open Finset Nat
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega ArithmeticFunction.sigma

section SfpanAlgorithm

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private theorem coprime_of_gpf_lt {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hlt : m.greatestPrimeFactor < p) : m.Coprime p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hdvd
  exact (Nat.le_greatestPrimeFactor_of_mem_primeFactors
    (mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)).not_gt hlt

private theorem center_gt_of_nat_mul_lt {n B : ℕ} (hn : n.Deficient)
    (h : B * (2 * n - σ 1 n) < σ 1 n) : (B : ℚ) < center n := by
  have hlt : σ 1 n < 2 * n := deficient_iff_sigma_one_lt_two_mul.mp hn
  have hltq : (σ 1 n : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hlt
  rw [center_def, lt_div_iff₀ (by linarith)]
  have hq : (B : ℚ) * ((2 * n - σ 1 n : ℕ) : ℚ) < (σ 1 n : ℚ) := by exact_mod_cast h
  rwa [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat] at hq

private theorem center_lt_of_nat_lt_mul {n B' : ℕ} (hn : n.Deficient)
    (h : σ 1 n < B' * (2 * n - σ 1 n)) : center n < (B' : ℚ) := by
  have hlt : σ 1 n < 2 * n := deficient_iff_sigma_one_lt_two_mul.mp hn
  have hltq : (σ 1 n : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hlt
  rw [center_def, div_lt_iff₀ (by linarith)]
  have hq : (σ 1 n : ℚ) < (B' : ℚ) * ((2 * n - σ 1 n : ℕ) : ℚ) := by exact_mod_cast h
  rwa [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat] at hq

private theorem nat_mul_lt_of_lt_center {n B : ℕ} (hn : n.Deficient) (h : (B : ℚ) < center n) :
    B * (2 * n - σ 1 n) < σ 1 n := by
  have hlt : σ 1 n < 2 * n := deficient_iff_sigma_one_lt_two_mul.mp hn
  have hltq : (σ 1 n : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hlt
  rw [center_def, lt_div_iff₀ (by linarith)] at h
  have hq : (B : ℚ) * ((2 * n - σ 1 n : ℕ) : ℚ) < (σ 1 n : ℚ) := by
    rw [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat]; exact h
  exact_mod_cast hq

private theorem nat_lt_mul_of_center_lt {n B : ℕ} (hn : n.Deficient) (h : center n < (B : ℚ)) :
    σ 1 n < B * (2 * n - σ 1 n) := by
  have hlt : σ 1 n < 2 * n := deficient_iff_sigma_one_lt_two_mul.mp hn
  have hltq : (σ 1 n : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hlt
  rw [center_def, div_lt_iff₀ (by linarith)] at h
  have hq : (σ 1 n : ℚ) < (B : ℚ) * ((2 * n - σ 1 n : ℕ) : ℚ) := by
    rw [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat]; linarith
  exact_mod_cast hq

/-- Computable Bernoulli upper bound on the next prime factor $p_1$ in any non-deficient extension
$m \cdot p_1 \dotsm p_k$ ($p_1 \le \dots \le p_k$): since $(1 - 1/p_1)^{-k} \le (1 - k/p_1)^{-1}$,
the bound $2 / I(m) \le p_1 / (p_1 - k)$ gives
$p_1 \le \lfloor 2 m k / (2 m - \sigma_1(m)) \rfloor + 1$. -/
def enumPrimeBound (k m : ℕ) : ℕ :=
  let s := σ 1 m
  if s < 2 * m then 2 * m * k / (2 * m - s) + 1 else 0

/-- Definitional unfolding of `enumPrimeBound`. -/
theorem enumPrimeBound_def (k m : ℕ) :
    enumPrimeBound k m = if σ 1 m < 2 * m then 2 * m * k / (2 * m - σ 1 m) + 1 else 0 := by
  dsimp [enumPrimeBound]

private theorem one_sub_mul_le_pow_rat {x : ℚ} (hx : x ≤ 1) (k : ℕ) :
    1 - (k : ℚ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    have hsq : 0 ≤ (m : ℚ) * x ^ 2 := by positivity
    nlinarith

private theorem abundancyIndex_le_div_sub_of_ge {k p : ℕ} {f : Fin k → ℕ}
    (hf : ∀ i, (f i).Prime) (hle : ∀ i, p ≤ f i) (hk : k < p) :
    (∏ i, f i).abundancyIndex ≤ (p : ℚ) / ((p : ℚ) - (k : ℚ)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hp0]
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (by omega)
  have hpk_pos : (0 : ℚ) < (p : ℚ) - (k : ℚ) := by
    have : (k : ℚ) < (p : ℚ) := Nat.cast_lt.mpr hk; linarith
  have hp2 : 2 ≤ p := by omega
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp2; linarith
  have hprod_le : (∏ i, f i).abundancyIndex ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ k := by
    have hsub : ∀ s : Finset (Fin k),
        (∏ i ∈ s, f i).abundancyIndex ≤ ∏ i ∈ s, (f i).abundancyIndex := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (abundancyIndex_mul_le (hf a).ne_zero
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hf i).ne_zero)).trans
          (mul_le_mul_of_nonneg_left ih (Nat.abundancyIndex_nonneg _))
    refine (hsub Finset.univ).trans ?_
    have hstep : ∀ i : Fin k, (f i).abundancyIndex ≤ (p : ℚ) / ((p : ℚ) - 1) := fun i ↦ by
      rw [Nat.abundancyIndex_eq_sigma_one_div, sigma_one_prime (hf i)]
      have hfi_pos : (0 : ℚ) < (f i : ℚ) := Nat.cast_pos.mpr (hf i).pos
      have hpf : (p : ℚ) ≤ (f i : ℚ) := Nat.cast_le.mpr (hle i)
      rw [div_le_div_iff₀ hfi_pos hp1_pos]; push_cast; nlinarith
    calc ∏ i : Fin k, (f i).abundancyIndex
        ≤ ∏ _ : Fin k, ((p : ℚ) / ((p : ℚ) - 1)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ Nat.abundancyIndex_nonneg _) fun i _ ↦ hstep i
      _ = ((p : ℚ) / ((p : ℚ) - 1)) ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1p : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
  have hbern := one_sub_mul_le_pow_rat h1p k
  have hrew1 : 1 - (k : ℚ) * (1 / (p : ℚ)) = ((p : ℚ) - (k : ℚ)) / (p : ℚ) := by
    field_simp [hp_pos.ne']
  have hrew2 : 1 - (1 : ℚ) / (p : ℚ) = ((p : ℚ) - 1) / (p : ℚ) := by field_simp [hp_pos.ne']
  rw [hrew1, hrew2] at hbern
  have hinv_le : ((p : ℚ) / ((p : ℚ) - 1)) ^ k ≤ (p : ℚ) / ((p : ℚ) - (k : ℚ)) := by
    have h1 : (((p : ℚ) - 1) / (p : ℚ)) ^ k = (((p : ℚ) / ((p : ℚ) - 1)) ^ k)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [h1] at hbern
    have h2 := one_div_le_one_div_of_le (div_pos hpk_pos hp_pos) hbern
    simpa [one_div_div] using h2
  exact hprod_le.trans hinv_le

/-- If $m$ is deficient and $f : \mathrm{Fin}\ k \to \mathbb{N}$ consists of primes $\ge p$ with
$m \cdot \prod f$ non-deficient, then $p \le \mathrm{enumPrimeBound}\ k\ m$. -/
theorem le_enumPrimeBound_of_nonDeficient {k m p : ℕ} (hm : m.Deficient) {f : Fin k → ℕ}
    (hf : ∀ i, (f i).Prime) (hle : ∀ i, p ≤ f i) (hnd : NonDeficient (m * ∏ i, f i)) :
    p ≤ enumPrimeBound k m := by
  have hlt_2m : σ 1 m < 2 * m := deficient_iff_sigma_one_lt_two_mul.mp hm
  rw [enumPrimeBound_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt_2m h]
  by_cases hpk : p ≤ k
  · have hmul : 2 * m - σ 1 m ≤ 2 * m := Nat.sub_le _ _
    have hdiv : k ≤ 2 * m * k / (2 * m - σ 1 m) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * m - σ 1 m)]
      calc k * (2 * m - σ 1 m) ≤ k * (2 * m) := Nat.mul_le_mul_left k hmul
        _ = 2 * m * k := mul_comm _ _
    omega
  · have hk_lt : k < p := by omega
    have hprod_ne : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hf i).ne_zero
    have h2_le : (2 : ℚ) ≤ (m * ∏ i, f i).abundancyIndex :=
      nonDeficient_iff_two_le_abundancyIndex.mp hnd
    have hle1 : (m * ∏ i, f i).abundancyIndex ≤ m.abundancyIndex * (∏ i, f i).abundancyIndex :=
      abundancyIndex_mul_le hm.pos.ne' hprod_ne
    have hle2 : (∏ i, f i).abundancyIndex ≤ (p : ℚ) / ((p : ℚ) - (k : ℚ)) :=
      abundancyIndex_le_div_sub_of_ge hf hle hk_lt
    have h2_bound : (2 : ℚ) ≤ m.abundancyIndex * ((p : ℚ) / ((p : ℚ) - (k : ℚ))) :=
      h2_le.trans (hle1.trans (mul_le_mul_of_nonneg_left hle2 (Nat.abundancyIndex_nonneg m)))
    rw [Nat.abundancyIndex_eq_sigma_one_div, _root_.div_mul_div_comm] at h2_bound
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm.pos
    have hpk_pos : (0 : ℚ) < (p : ℚ) - (k : ℚ) := by
      have : (k : ℚ) < (p : ℚ) := Nat.cast_lt.mpr hk_lt; linarith
    have hmul_q : 2 * ((m : ℚ) * ((p : ℚ) - (k : ℚ))) ≤ (σ 1 m : ℚ) * (p : ℚ) :=
      (le_div_iff₀ (mul_pos hm_pos hpk_pos)).mp h2_bound
    have hnat : p * (2 * m - σ 1 m) ≤ 2 * m * k := by
      have hq : (p : ℚ) * ((2 * m - σ 1 m : ℕ) : ℚ) ≤ ((2 * m * k : ℕ) : ℚ) := by
        rw [Nat.cast_sub hlt_2m.le]; push_cast; linarith
      exact_mod_cast hq
    exact ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * m - σ 1 m)).mpr hnat).trans (Nat.le_succ _)

/-- Splitting a product over `Fin (r + (k + 2))` at index `r`. -/
theorem fin_prod_split_at {r k : ℕ} (g : Fin (r + (k + 2)) → ℕ) :
    ∏ i, g i = (∏ i ∈ Finset.univ.filter (· < (⟨r, by omega⟩ : Fin (r + (k + 2)))), g i) *
      g ⟨r, by omega⟩ * ∏ i : Fin (k + 1), g ⟨r + 1 + i.1, by omega⟩ := by
  let j : Fin (r + (k + 2)) := ⟨r, by omega⟩
  have hsplit : (Finset.univ : Finset (Fin (r + (k + 2)))) =
      Finset.univ.filter (· < j) ∪ ({j} ∪ Finset.univ.filter (j < ·)) := by
    ext x; simp only [mem_univ, mem_union, mem_filter, mem_singleton, true_and, true_iff,
      Fin.lt_def, Fin.ext_iff, j]; omega
  have hd1 : Disjoint (Finset.univ.filter (· < j)) ({j} ∪ Finset.univ.filter (j < ·)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨by simp, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2⟩
  have hd2 : Disjoint ({j} : Finset (Fin (r + (k + 2)))) (Finset.univ.filter (j < ·)) := by simp
  have htail : ∏ i ∈ Finset.univ.filter (j < ·), g i =
      ∏ i : Fin (k + 1), g ⟨r + 1 + i.1, by omega⟩ :=
    Finset.prod_bij
      (fun i hi ↦ ⟨i.1 - (r + 1), by
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def, j] at hi; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Fin.ext (by
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def, j] at ha hb
        have := congrArg Fin.val h; dsimp at this; omega))
      (fun i _ ↦ ⟨⟨r + 1 + i.1, by omega⟩, by
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def, j]; omega, by ext; simp⟩)
      (fun i hi ↦ by
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def, j] at hi
        congr 1; ext; dsimp; omega)
  conv_lhs => rw [hsplit]
  rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton, ← mul_assoc, htail]

/-- Identifying the prefix product over `{i | i < r}` in `Fin (r + (k + 2))` with a product over
`Fin r`. -/
theorem fin_prod_lt_eq {r k : ℕ} (g : Fin (r + (k + 2)) → ℕ) (e : Fin r → ℕ)
    (h : ∀ i : Fin r, g ⟨i.1, by omega⟩ = e i) :
    ∏ i ∈ Finset.univ.filter (· < (⟨r, by omega⟩ : Fin (r + (k + 2)))), g i = ∏ i : Fin r, e i :=
  Finset.prod_bij
    (fun i hi ↦ (⟨i.1, by
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hi; exact hi⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    (fun i _ ↦ ⟨⟨i.1, by omega⟩, by
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; exact i.2, by ext; rfl⟩)
    (fun i hi ↦ by
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hi
      exact h ⟨i.1, hi⟩)

/-- Helper scanning primes $p$ in increasing order up to `hi`, stopping early as soon as a
recursive call returns `[]` (Algorithm 1, lines 8–12). -/
def sfpanLoop (f : ℕ → List ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, _ => []
  | _ + 1, p :: ps =>
    let res := f p
    if res.isEmpty then [] else res ++ sfpanLoop f ps.length ps

/-- Computable formalization of Algorithm 1: given `k` and squarefree deficient
`m`, enumerates all squarefree primitive abundant numbers $m \cdot p_1 \dotsm p_k$ with
$m.\mathrm{greatestPrimeFactor} < p_1 < \dots < p_k$, stopping the prime loop at the first prime
producing no extensions. -/
def sfpanList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, m =>
    let r := m.greatestPrimeFactor
    let s := σ 1 m
    if s < 2 * m then
      let hi := s / (2 * m - s)
      ((List.range (hi + 1)).filter fun p ↦
        p.Prime ∧ r < p ∧ p * (2 * m - s) < s).map (m * ·)
    else []
  | k + 2, m =>
    let r := m.greatestPrimeFactor
    let s := σ 1 m
    if s < 2 * m then
      let hi := enumPrimeBound (k + 2) m
      let cand := (List.range (hi + 1)).filter fun p ↦
        p.Prime ∧ r < p ∧ s < p * (2 * m - s)
      sfpanLoop (fun p ↦ sfpanList (k + 1) (m * p)) cand.length cand
    else []

private theorem sfpanLoop_mem_of_monotone {f : ℕ → List ℕ} {L : List ℕ}
    (hmono : ∀ p q, p ∈ L → q ∈ L → p < q → (f p).isEmpty = true → (f q).isEmpty = true)
    (hsorted : L.Pairwise (· < ·)) {x : ℕ} :
    x ∈ sfpanLoop f L.length L ↔ ∃ p ∈ L, x ∈ f p := by
  induction L with
  | nil => simp [sfpanLoop]
  | cons p ps ih =>
    simp only [List.length_cons, sfpanLoop]
    rw [List.pairwise_cons] at hsorted
    cases hfp : (f p).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
      rw [ih (fun a b ha hb ↦ hmono a b (List.mem_cons_of_mem p ha) (List.mem_cons_of_mem p hb))
        hsorted.2]
      simp [List.mem_cons]
    · simp only [↓reduceIte, List.not_mem_nil, false_iff, not_exists, not_and]
      intro q hq hxq
      rcases List.mem_cons.mp hq with rfl | hqps
      · rw [List.isEmpty_iff] at hfp; simp [hfp] at hxq
      · have hfq := hmono p q (List.mem_cons_self ..) (List.mem_cons_of_mem p hqps)
          (hsorted.1 q hqps) hfp
        rw [List.isEmpty_iff] at hfq; simp [hfq] at hxq

/-- Early-stopping soundness for Algorithm 1: for squarefree deficient $m$ and
primes $m.\mathrm{greatestPrimeFactor} < p_1 < p_2$ with $m p_1$ deficient, if there is a
squarefree primitive abundant extension of length $k + 1$ starting with $m p_2$, then there is one
starting with $m p_1$. -/
theorem sfpanList_early_stop_sound {k m p₁ p₂ : ℕ} (hm : m.Deficient) (hsf : Squarefree m)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hgt : m.greatestPrimeFactor < p₁) (hlt : p₁ < p₂)
    (hdef₁ : (m * p₁).Deficient)
    (hex : ∃ u : Fin (k + 1) → ℕ, (∀ i, (u i).Prime) ∧ StrictMono u ∧ p₂ < u ⟨0, by omega⟩ ∧
      PrimitiveAbundant (m * p₂ * ∏ i, u i)) :
    ∃ v : Fin (k + 1) → ℕ, (∀ i, (v i).Prime) ∧ StrictMono v ∧ p₁ < v ⟨0, by omega⟩ ∧
      PrimitiveAbundant (m * p₁ * ∏ i, v i) := by
  classical
  obtain ⟨u, hu_pr, hu_strict, hu_gt, hpa⟩ := hex
  set r := m.primeFactors.card
  let e : Fin r ↪o ℕ := m.primeFactors.orderEmbOfFin rfl
  have hm_prod : ∏ i : Fin r, e i = m := by
    have hfac1 : ∀ q ∈ m.primeFactors, m.factorization q = 1 := fun q hq ↦ by
      have hpos : 1 ≤ m.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hq))
      have hlt2 : m.factorization q < 2 := by
        by_contra! hge
        exact (prime_of_mem_primeFactors hq).prime.not_isUnit (hsf q (by
          rw [← sq]; exact (pow_dvd_pow q hge).trans (Nat.ordProj_dvd m q)))
      omega
    calc ∏ i : Fin r, e i = ∏ q ∈ m.primeFactors, q := by
          rw [← Finset.map_orderEmbOfFin_univ m.primeFactors rfl, Finset.prod_map]; rfl
      _ = ∏ q ∈ m.primeFactors, q ^ m.factorization q :=
          Finset.prod_congr rfl fun q hq ↦ by rw [hfac1 q hq, pow_one]
      _ = m := by simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hm.pos.ne'
  let seq : Fin (r + (k + 2)) → ℕ := fun i ↦
    if h1 : i.1 < r then e ⟨i.1, h1⟩ else if i.1 = r then p₂ else u ⟨i.1 - (r + 1), by omega⟩
  have hseq_pr : ∀ i, (seq i).Prime := fun i ↦ by
    dsimp [seq]; split_ifs with h1 h2
    · exact prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ _ _)
    · exact hp₂
    · exact hu_pr _
  have he_lt : ∀ i : Fin r, e i < p₁ := fun i ↦
    (Nat.le_greatestPrimeFactor_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ _ i)).trans_lt hgt
  have hseq_strict : StrictMono seq := fun a b hab ↦ by
    dsimp [seq]; split_ifs with ha1 hb1 hb2 ha2 hb1 hb2
    · exact e.strictMono (Fin.lt_def.mpr hab)
    · exact (he_lt _).trans hlt
    · exact ((he_lt _).trans hlt).trans
        (hu_gt.trans_le (hu_strict.monotone (Fin.le_def.mpr (Nat.zero_le _))))
    · exfalso; have : a.1 < b.1 := hab; omega
    · exfalso; have : a.1 < b.1 := hab; omega
    · exact hu_gt.trans_le (hu_strict.monotone (Fin.le_def.mpr (Nat.zero_le _)))
    · exfalso; have : a.1 < b.1 := hab; omega
    · exfalso; have : a.1 < b.1 := hab; omega
    · exact hu_strict (Fin.lt_def.mpr (show a.1 - (r + 1) < b.1 - (r + 1) by
        have : a.1 < b.1 := hab; omega))
  let j : Fin (r + (k + 2)) := ⟨r, by omega⟩
  have hpref_j : ∏ i ∈ Finset.univ.filter (· < j), seq i = m :=
    (fin_prod_lt_eq seq e fun i ↦ by
      dsimp [seq]; exact dite_eq_left_iff.mpr fun h ↦ absurd i.2 h).trans hm_prod
  have hprod_seq : ∏ i, seq i = m * p₂ * ∏ i, u i := by
    rw [fin_prod_split_at seq, hpref_j]
    have hj_val : seq j = p₂ := by dsimp [seq, j]; split_ifs <;> [omega; rfl; omega]
    rw [show seq ⟨r, by omega⟩ = p₂ from hj_val]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [seq]; split_ifs with h1 h2
    · omega
    · omega
    · congr 1; ext; dsimp; omega
  obtain ⟨p', hp'_pr, hp'_strict, hlt_eq, hj_eq, _, hpa'⟩ :=
    complete_squarefree_extend hseq_pr hseq_strict (hprod_seq ▸ hpa.abundant) j (by simp [j])
      hp₁ (fun h ↦ by
        dsimp [seq]; split_ifs with h1 h2
        · exact he_lt _
        · exfalso; simp [j] at h h1; omega
        · exfalso; simp [j] at h h1; omega)
      (by dsimp [seq, j]; split_ifs <;> [omega; exact hlt; omega]) (by rwa [hpref_j])
  let v : Fin (k + 1) → ℕ := fun i ↦ p' ⟨r + 1 + i.1, by omega⟩
  have hprod_p' : ∏ i, p' i = m * p₁ * ∏ i, v i := by
    rw [fin_prod_split_at p',
      Finset.prod_congr rfl fun i hi ↦ hlt_eq i (by simpa [j] using hi), hpref_j,
      show p' ⟨r, by omega⟩ = p₁ from hj_eq]
  refine ⟨v, fun i ↦ hp'_pr _, fun a b hab ↦ hp'_strict (Fin.lt_def.mpr (by dsimp; omega)), ?_,
    hprod_p' ▸ hpa'⟩
  rw [← hj_eq]; exact hp'_strict (Fin.lt_def.mpr (by simp [j]))

/-- Soundness and completeness of Algorithm 1 (`sfpanList`): for any squarefree
deficient $m$ and $k \ge 1$, `n ∈ sfpanList k m` iff $n = m \cdot \prod_{i=0}^{k-1} p_i$ for
strictly increasing primes $p_0 < \dots < p_{k-1}$ above $m.\mathrm{greatestPrimeFactor}$ such
that $n$ is primitive abundant. -/
theorem mem_sfpanList_iff {k m n : ℕ} (hk : 0 < k) (hm : m.Deficient) (hsf : Squarefree m) :
    n ∈ sfpanList k m ↔
      ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ StrictMono p ∧
        m.greatestPrimeFactor < p ⟨0, hk⟩ ∧ n = m * ∏ i, p i ∧ PrimitiveAbundant n := by
  induction k generalizing m n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · have hlt : σ 1 m < 2 * m := deficient_iff_sigma_one_lt_two_mul.mp hm
      simp only [sfpanList, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, List.mem_map,
        List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨p, ⟨_, hp, hgt, hmul⟩, rfl⟩
        have hcop : m.Coprime p := coprime_of_gpf_lt hm.pos.ne' hp hgt
        have hab : (m * p).Abundant :=
          (abundant_mul_prime_iff hm hp hcop).mpr (center_gt_of_nat_mul_lt hm hmul)
        have hpa : PrimitiveAbundant (m * p) :=
          primitiveAbundant_mul_prime_of_squarefree hm hsf hp
            (fun q hq ↦ (Nat.le_greatestPrimeFactor_of_mem_primeFactors hq).trans_lt hgt) hab
        exact ⟨fun _ ↦ p, fun _ ↦ hp, fun _ _ h ↦ absurd h (by omega), hgt, by simp, hpa⟩
      · rintro ⟨p, hp, _, hgt, rfl, hpa⟩
        have h1 : ∏ i : Fin 1, p i = p 0 := by simp
        rw [h1] at hpa ⊢
        have hcop : m.Coprime (p 0) := coprime_of_gpf_lt hm.pos.ne' (hp 0) hgt
        have hmul : p 0 * (2 * m - σ 1 m) < σ 1 m :=
          nat_mul_lt_of_lt_center hm ((abundant_mul_prime_iff hm (hp 0) hcop).mp hpa.abundant)
        have hle : p 0 ≤ σ 1 m / (2 * m - σ 1 m) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < 2 * m - σ 1 m)).mpr hmul.le
        exact ⟨p 0, ⟨by omega, hp 0, hgt, hmul⟩, rfl⟩
    · have hlt : σ 1 m < 2 * m := deficient_iff_sigma_one_lt_two_mul.mp hm
      simp only [sfpanList, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      let cand := (List.range (enumPrimeBound (k' + 2) m + 1)).filter fun p ↦
        p.Prime ∧ m.greatestPrimeFactor < p ∧ σ 1 m < p * (2 * m - σ 1 m)
      have hcand_spec : ∀ p, p ∈ cand ↔ p ≤ enumPrimeBound (k' + 2) m ∧ p.Prime ∧
          m.greatestPrimeFactor < p ∧ (m * p).Deficient := fun p ↦ by
        simp only [cand, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]
        refine and_congr_right fun _ ↦ and_congr_right fun hp ↦ and_congr_right fun hgt ↦ ?_
        rw [deficient_mul_prime_iff hm hp (coprime_of_gpf_lt hm.pos.ne' hp hgt)]
        exact ⟨center_lt_of_nat_lt_mul hm, nat_lt_mul_of_center_lt hm⟩
      have hcand_mono : ∀ p₁ p₂, p₁ ∈ cand → p₂ ∈ cand → p₁ < p₂ →
          (sfpanList (k' + 1) (m * p₁)).isEmpty = true →
          (sfpanList (k' + 1) (m * p₂)).isEmpty = true := by
        intro p₁ p₂ hp₁c hp₂c hp12 hemp1
        obtain ⟨_, hp₁, hgt₁, hdef₁⟩ := (hcand_spec p₁).mp hp₁c
        obtain ⟨_, hp₂, hgt₂, hdef₂⟩ := (hcand_spec p₂).mp hp₂c
        have hsf₁ : Squarefree (m * p₁) :=
          (squarefree_mul (coprime_of_gpf_lt hm.pos.ne' hp₁ hgt₁)).mpr ⟨hsf, hp₁.prime.squarefree⟩
        have hsf₂ : Squarefree (m * p₂) :=
          (squarefree_mul (coprime_of_gpf_lt hm.pos.ne' hp₂ hgt₂)).mpr ⟨hsf, hp₂.prime.squarefree⟩
        rw [List.isEmpty_iff]; by_contra hne
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨u, hu_pr, hu_strict, hu_gt, rfl, hpa⟩ := (ih (by omega) hdef₂ hsf₂).mp hx
        have hu_gt' : p₂ < u ⟨0, by omega⟩ :=
          greatestPrimeFactor_mul_prime_of_lt hm.pos hp₂ hgt₂ ▸ hu_gt
        obtain ⟨v, hv_pr, hv_strict, hv_gt, hpa₁⟩ := sfpanList_early_stop_sound hm hsf hp₁ hp₂
          hgt₁ hp12 hdef₁ ⟨u, hu_pr, hu_strict, hu_gt', hpa⟩
        have hv_gt' : (m * p₁).greatestPrimeFactor < v ⟨0, by omega⟩ := by
          rw [greatestPrimeFactor_mul_prime_of_lt hm.pos hp₁ hgt₁]; exact hv_gt
        have hmem := (ih (by omega) hdef₁ hsf₁).mpr ⟨v, hv_pr, hv_strict, hv_gt', rfl, hpa₁⟩
        rw [List.isEmpty_iff] at hemp1; simp [hemp1] at hmem
      rw [sfpanLoop_mem_of_monotone hcand_mono (List.pairwise_lt_range.filter _)]
      constructor
      · rintro ⟨p₀, hp₀c, hmem⟩
        obtain ⟨_, hp₀, hgt₀, hdef₀⟩ := (hcand_spec p₀).mp hp₀c
        have hsf₀ : Squarefree (m * p₀) :=
          (squarefree_mul (coprime_of_gpf_lt hm.pos.ne' hp₀ hgt₀)).mpr ⟨hsf, hp₀.prime.squarefree⟩
        obtain ⟨u, hu_pr, hu_strict, hu_gt, rfl, hpa⟩ := (ih (by omega) hdef₀ hsf₀).mp hmem
        have hu_gt' : p₀ < u ⟨0, by omega⟩ :=
          greatestPrimeFactor_mul_prime_of_lt hm.pos hp₀ hgt₀ ▸ hu_gt
        let p : Fin (k' + 2) → ℕ := Fin.cons p₀ u
        refine ⟨p, Fin.cases hp₀ hu_pr, ?_, by simpa [p] using hgt₀, ?_, hpa⟩
        · intro a b hab
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
          · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
            · exact absurd hab (lt_irrefl _)
            · simp only [p, Fin.cons_zero, Fin.cons_succ]
              exact hu_gt'.trans_le (hu_strict.monotone (Fin.le_def.mpr (Nat.zero_le _)))
          · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
            · exact absurd hab (Fin.not_lt_zero _)
            · simp only [p, Fin.cons_succ]; exact hu_strict (Fin.succ_lt_succ_iff.mp hab)
        · rw [Fin.prod_univ_succ (f := p)]; simp only [p, Fin.cons_zero, Fin.cons_succ, mul_assoc]
      · rintro ⟨p, hp, hstrict, hgt, rfl, hpa⟩
        let p₀ := p 0; let u : Fin (k' + 1) → ℕ := fun i ↦ p i.succ
        have hprod : m * ∏ i, p i = m * p₀ * ∏ i, u i := by rw [Fin.prod_univ_succ, mul_assoc]
        have hdef₀ : (m * p₀).Deficient := by
          have h1 : 1 < ∏ i, u i := (hp _).one_lt.trans_le
            (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (hp _).pos)
              (Finset.dvd_prod_of_mem u (Finset.mem_univ 0)))
          exact hpa.deficient_of_mem_properDivisors (mem_properDivisors.mpr
            ⟨by rw [hprod]; exact dvd_mul_right _ _,
              by rw [hprod]; exact lt_mul_of_one_lt_right (mul_pos hm.pos (hp 0).pos) h1⟩)
        have hle_b : p₀ ≤ enumPrimeBound (k' + 2) m :=
          le_enumPrimeBound_of_nonDeficient hm hp
            (fun i ↦ hstrict.monotone (Fin.le_def.mpr (Nat.zero_le _)))
            (abundant_nonDeficient hpa.abundant)
        have hsf₀ : Squarefree (m * p₀) :=
          (squarefree_mul (coprime_of_gpf_lt hm.pos.ne' (hp 0) hgt)).mpr
            ⟨hsf, (hp 0).prime.squarefree⟩
        refine ⟨p₀, (hcand_spec p₀).mpr ⟨hle_b, hp 0, hgt, hdef₀⟩,
          (ih (by omega) hdef₀ hsf₀).mpr ?_⟩
        refine ⟨u, fun i ↦ hp _, fun a b hab ↦ hstrict (Fin.succ_lt_succ_iff.mpr hab), ?_, hprod,
          hpa⟩
        rw [greatestPrimeFactor_mul_prime_of_lt hm.pos (hp 0) hgt]
        exact hstrict (Fin.succ_pos _)

/-- Monotonicity bound on the abundancy index of a prime $p \ge b > 0$. -/
theorem abundancyIndex_prime_le_of_ge {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (h : b ≤ p) :
    p.abundancyIndex ≤ ((b : ℚ) + 1) / (b : ℚ) := by
  rw [Nat.abundancyIndex_eq_sigma_one_div, sigma_one_prime hp,
    div_le_div_iff₀ (Nat.cast_pos.mpr hp.pos) (Nat.cast_pos.mpr hb)]
  have : (b : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr h
  push_cast; linarith

/-- Submultiplicativity of `Nat.abundancyIndex` on a triple product. -/
theorem mul_three_abundancyIndex_le (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b * c).abundancyIndex ≤ a.abundancyIndex * b.abundancyIndex * c.abundancyIndex :=
  (abundancyIndex_mul_le (mul_ne_zero ha hb) hc).trans
    (mul_le_mul_of_nonneg_right (abundancyIndex_mul_le ha hb) (Nat.abundancyIndex_nonneg c))

/-- Table 1 exact verification at $\omega \in \{1, 2, 3\}$: there are
$0$ SFPANs with $\omega = 1$ or $\omega = 2$, and the unique SFPAN with $\omega = 3$ is
$70 = 2 \cdot 5 \cdot 7$ (since $42 = 2 \cdot 3 \cdot 7$ has proper perfect divisor $6$). -/
theorem sfpanList_table_checks :
    (∀ n, n ∉ sfpanList 1 1) ∧ (∀ n, n ∉ sfpanList 2 1) ∧
      (∀ n, n ∈ sfpanList 3 1 ↔ n = 70) := by
  have h1 : ∀ n, n ∉ sfpanList 1 1 := fun n hn ↦ by
    obtain ⟨p, hp, _, _, rfl, hpa⟩ :=
      (mem_sfpanList_iff (by omega) (by decide) squarefree_one).mp hn
    have : 1 * ∏ i : Fin 1, p i = p 0 := by simp
    rw [this] at hpa
    have hdef : (p 0).Deficient := by
      rw [deficient_iff_sigma_one_lt_two_mul, sigma_one_prime (hp 0)]
      have := (hp 0).two_le; omega
    exact (abundant_nonDeficient hpa.abundant).not_deficient hdef
  have h2 : ∀ n, n ∉ sfpanList 2 1 := fun n hn ↦ by
    obtain ⟨p, hp, hstrict, _, rfl, hpa⟩ :=
      (mem_sfpanList_iff (by omega) (by decide) squarefree_one).mp hn
    have hprod : 1 * ∏ i : Fin 2, p i = p 0 * p 1 := by rw [one_mul, Fin.prod_univ_two]
    rw [hprod] at hpa
    have h01 : p 0 < p 1 := hstrict (by decide)
    have h0 := abundancyIndex_prime_le_of_ge (hp 0) (by norm_num) (hp 0).two_le
    have h1' := abundancyIndex_prime_le_of_ge (hp 1) (by norm_num)
      (show 3 ≤ p 1 by have := (hp 0).two_le; omega)
    have hI := (abundancyIndex_mul_le (hp 0).ne_zero (hp 1).ne_zero).trans
      (mul_le_mul h0 h1' (Nat.abundancyIndex_nonneg _) (by norm_num))
    have h2lt := abundant_iff_two_lt_abundancyIndex.mp hpa.abundant
    norm_num at hI; linarith
  refine ⟨h1, h2, fun n ↦ ?_⟩
  rw [mem_sfpanList_iff (by omega) (by decide) squarefree_one]
  constructor
  · rintro ⟨p, hp, hstrict, _, rfl, hpa⟩
    have hprod : 1 * ∏ i : Fin 3, p i = p 0 * p 1 * p 2 := by
      rw [one_mul, Fin.prod_univ_three, mul_assoc]
    rw [hprod] at hpa ⊢
    have h01 : p 0 < p 1 := hstrict (by decide)
    have h12 : p 1 < p 2 := hstrict (by decide)
    have h2lt : (2 : ℚ) < (p 0 * p 1 * p 2).abundancyIndex :=
      abundant_iff_two_lt_abundancyIndex.mp hpa.abundant
    have hp0_eq2 : p 0 = 2 := by
      by_contra hne2
      have h0_ge3 : 3 ≤ p 0 := by have := (hp 0).two_le; omega
      have h1_ge5 : 5 ≤ p 1 := by
        have hpr := hp 1; by_contra! hlt; interval_cases (p 1) <;> norm_num at hpr <;> omega
      have h2_ge7 : 7 ≤ p 2 := by
        have hpr := hp 2; by_contra! hlt; interval_cases (p 2) <;> norm_num at hpr <;> omega
      have h0 := abundancyIndex_prime_le_of_ge (hp 0) (by norm_num) h0_ge3
      have h1' := abundancyIndex_prime_le_of_ge (hp 1) (by norm_num) h1_ge5
      have h2' := abundancyIndex_prime_le_of_ge (hp 2) (by norm_num) h2_ge7
      have hm := (mul_three_abundancyIndex_le (p 0) (p 1) (p 2)
        (hp 0).ne_zero (hp 1).ne_zero (hp 2).ne_zero).trans
        (mul_le_mul (mul_le_mul h0 h1' (Nat.abundancyIndex_nonneg _) (by norm_num)) h2'
          (Nat.abundancyIndex_nonneg _) (by norm_num))
      norm_num at hm; linarith
    rw [hp0_eq2] at h01 hpa h2lt ⊢
    have hp1_ne3 : p 1 ≠ 3 := fun h3 ↦ by
      have hd := hpa.deficient_of_mem_properDivisors (mem_properDivisors.mpr
        ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) (hp 2).one_lt⟩)
      rw [h3] at hd; exact absurd hd (by decide)
    have hp1_eq5 : p 1 = 5 := by
      by_contra hne5
      have h1_ge7 : 7 ≤ p 1 := by
        have hpr := hp 1; by_contra! hlt; interval_cases (p 1) <;> norm_num at hpr <;> omega
      have h2_ge11 : 11 ≤ p 2 := by
        have hpr := hp 2; by_contra! hlt; interval_cases (p 2) <;> norm_num at hpr <;> omega
      have h0 : (2 : ℕ).abundancyIndex = 3 / 2 := by
        rw [Nat.abundancyIndex_eq_sigma_one_div, sigma_one_prime (by norm_num)]; norm_num
      have h1' := abundancyIndex_prime_le_of_ge (hp 1) (by norm_num) h1_ge7
      have h2' := abundancyIndex_prime_le_of_ge (hp 2) (by norm_num) h2_ge11
      have hm := mul_three_abundancyIndex_le 2 (p 1) (p 2)
        (by norm_num) (hp 1).ne_zero (hp 2).ne_zero
      rw [h0] at hm
      have hm' := hm.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1' (by norm_num)) h2'
        (Nat.abundancyIndex_nonneg _) (by norm_num))
      norm_num at hm'; linarith
    rw [hp1_eq5] at h12 h2lt ⊢
    have hp2_eq7 : p 2 = 7 := by
      by_contra hne7
      have h2_ge11 : 11 ≤ p 2 := by
        have hpr := hp 2; by_contra! hlt; (interval_cases (p 2) <;> norm_num at hpr); omega
      have h0 : (2 : ℕ).abundancyIndex = 3 / 2 := by
        rw [Nat.abundancyIndex_eq_sigma_one_div, sigma_one_prime (by norm_num)]; norm_num
      have h1' : (5 : ℕ).abundancyIndex = 6 / 5 := by
        rw [Nat.abundancyIndex_eq_sigma_one_div, sigma_one_prime (by norm_num)]; norm_num
      have h2' := abundancyIndex_prime_le_of_ge (hp 2) (by norm_num) h2_ge11
      have hm := mul_three_abundancyIndex_le 2 5 (p 2) (by norm_num) (by norm_num) (hp 2).ne_zero
      rw [h0, h1'] at hm
      have hm' := hm.trans (mul_le_mul_of_nonneg_left h2' (by norm_num))
      norm_num at hm'; linarith
    rw [hp2_eq7]
  · rintro rfl
    refine ⟨![2, 5, 7], fun i ↦ by fin_cases i <;> norm_num,
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all, by simp,
      by rw [Fin.prod_univ_three]; norm_num, by rw [primitiveAbundant_iff]; decide⟩

end SfpanAlgorithm

end Papers.arxiv_1802_07178
