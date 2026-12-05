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

public import Papers.arxiv_1802_07178.EnumerateSfpan

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# General Primitive Non-Deficient Enumeration Algorithm and Table 2 Checks

This module formalizes Algorithm 2 (`pndnList`) for enumerating (possibly non-squarefree)
primitive non-deficient numbers with a prescribed prime-factor count with multiplicity $\Omega(n)$,
its early-stopping soundness (`pndnList_early_stop_sound`), its combined soundness and completeness
(`pndnList_spec`, `mem_pndnList_fst_iff`, `pndnList_snd_eq_true_iff`), and exact Table 2
verifications for $\Omega \in \{1, 2, 3\}$ from Section 3 of Amato, Hasler, Melfi, and Parton,
*Primitive abundant and weird numbers with many prime factors*, `arXiv:1802.07178v2`.

## Main declarations

- Algorithm 2: `allQuotientsDeficient`, `pndnLoop`, `pndnList`,
  `pndnList_early_stop_sound`, `pndnList_spec`, `mem_pndnList_fst_iff`,
  `pndnList_snd_eq_true_iff`, `pndnList_table_checks`.

## Source correspondence (`arXiv:1802.07178v2`, Section 3)

- Algorithm 2 & Table 2: `allQuotientsDeficient`, `pndnLoop`, `pndnList`,
  `pndnList_early_stop_sound`, `pndnList_spec`, `mem_pndnList_fst_iff`,
  `pndnList_snd_eq_true_iff`, `pndnList_table_checks`.

## Formalization notes

In Algorithm 2 line 3, $j = 1$ is a typographical slip for $k = 1$, line 15 writes $e^r$ for
$e_r$, and lines 10 and 19 require $m > 1$ ($\bar p_r$ prime) before testing repeated factor
$m \bar p_r$.
-/

public section

namespace Papers.arxiv_1802_07178

open Finset Nat
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega ArithmeticFunction.sigma

section PndnAlgorithm

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private theorem coprime_of_gpf_lt {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hlt : m.greatestPrimeFactor < p) : m.Coprime p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; intro hdvd
  exact (Nat.le_greatestPrimeFactor_of_mem_primeFactors
    (mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)).not_gt hlt

private theorem center_lt_of_nat_lt_mul {n B' : ℕ} (hn : n.Deficient)
    (h : σ 1 n < B' * (2 * n - σ 1 n)) : center n < (B' : ℚ) := by
  have hlt : σ 1 n < 2 * n := deficient_iff_sigma_one_lt_two_mul.mp hn
  have hltq : (σ 1 n : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hlt
  rw [center_def, div_lt_iff₀ (by linarith)]
  have hq : (σ 1 n : ℚ) < (B' : ℚ) * ((2 * n - σ 1 n : ℕ) : ℚ) := by exact_mod_cast h
  rwa [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat] at hq

private theorem nat_lt_mul_of_center_lt {n B : ℕ} (hn : n.Deficient) (h : center n < (B : ℚ)) :
    σ 1 n < B * (2 * n - σ 1 n) := by
  have hlt : σ 1 n < 2 * n := deficient_iff_sigma_one_lt_two_mul.mp hn
  have hltq : (σ 1 n : ℚ) < 2 * (n : ℚ) := by exact_mod_cast hlt
  rw [center_def, div_lt_iff₀ (by linarith)] at h
  have hq : (σ 1 n : ℚ) < (B : ℚ) * ((2 * n - σ 1 n : ℕ) : ℚ) := by
    rw [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat]; linarith
  exact_mod_cast hq

/-- Prime-quotient lower bound test from Theorems 2.8 and 2.14 for Algorithm 2: tests whether
every prime $q \mid m$ (with $q \ne \mathrm{skip}$) satisfies $(m \cdot p / q).\mathrm{Deficient}$.
-/
def allQuotientsDeficient (m p skip : ℕ) : Bool :=
  (m.primeFactorsList.filter (· ≠ skip)).all fun q ↦ σ 1 (m * p / q) < 2 * (m * p / q)

/-- Helper scanning primes $p$ in increasing order, accumulating `(list, found)` and stopping
early as soon as `innerFound = false` (Algorithm 2, lines 22–28). -/
def pndnLoop (f : ℕ → List ℕ × Bool) : ℕ → List ℕ → List ℕ × Bool
  | _, [] => ([], false)
  | 0, _ => ([], false)
  | _ + 1, p :: ps =>
    let (xs, found) := f p
    if !found then ([], false)
    else
      let (ys, foundRest) := pndnLoop f ps.length ps
      (xs ++ ys, found || foundRest)

/-- Computable formalization of Algorithm 2 (with $j = 1$ corrected to
$k = 1$ and $1 < m$ guarding repeated prime factors $\bar p_r$): returns `(list, found)` where
`list` enumerates all primitive non-deficient numbers $m \cdot p_1 \dotsm p_k$ with
$m.\mathrm{greatestPrimeFactor} \le p_1 \le \dots \le p_k$, and `found` records whether any
(possibly non-primitive) non-deficient number of that form exists. -/
def pndnList : ℕ → ℕ → List ℕ × Bool
  | 0, _ => ([], false)
  | 1, m =>
    let r := m.greatestPrimeFactor
    let s := σ 1 m
    if s < 2 * m then
      let hi := s / (2 * m - s)
      let copCand := (List.range (hi + 1)).filter fun p ↦
        p.Prime ∧ r < p ∧ p * (2 * m - s) ≤ s
      let copOut := (copCand.filter fun p ↦ allQuotientsDeficient m p 0).map (m * ·)
      let repNd := 1 < m && (2 * (m * r) ≤ σ 1 (m * r))
      let repOut :=
        if repNd && allQuotientsDeficient m r r then [m * r] else []
      (repOut ++ copOut, !copCand.isEmpty || repNd)
    else ([], false)
  | k + 2, m =>
    let r := m.greatestPrimeFactor
    let s := σ 1 m
    if s < 2 * m then
      let (repXs, repFound) :=
        if 1 < m && σ 1 (m * r) < 2 * (m * r) then pndnList (k + 1) (m * r) else ([], false)
      let hi := enumPrimeBound (k + 2) m
      let cand := (List.range (hi + 1)).filter fun p ↦
        p.Prime ∧ r < p ∧ s < p * (2 * m - s)
      let (copXs, copFound) := pndnLoop (fun p ↦ pndnList (k + 1) (m * p)) cand.length cand
      (repXs ++ copXs, repFound || copFound)
    else ([], false)

private theorem pndnLoop_spec_of_monotone {f : ℕ → List ℕ × Bool} {L : List ℕ}
    (hsound : ∀ p ∈ L, (f p).2 = false → (f p).1 = [])
    (hmono : ∀ p q, p ∈ L → q ∈ L → p < q → (f p).2 = false → (f q).2 = false)
    (hsorted : L.Pairwise (· < ·)) :
    (∀ x, x ∈ (pndnLoop f L.length L).1 ↔ ∃ p ∈ L, x ∈ (f p).1) ∧
    ((pndnLoop f L.length L).2 = true ↔ ∃ p ∈ L, (f p).2 = true) := by
  induction L with
  | nil => simp [pndnLoop]
  | cons p ps ih =>
    simp only [List.length_cons, pndnLoop]
    rw [List.pairwise_cons] at hsorted
    cases hfp : (f p).2
    · simp only [Bool.not_false, ↓reduceIte, List.not_mem_nil, false_iff, not_exists, not_and,
        Bool.false_eq_true]
      refine ⟨fun x q hq hxq ↦ ?_, fun q hq hfq ↦ ?_⟩
      · rcases List.mem_cons.mp hq with hqp | hqps
        · subst hqp; rw [hsound q (List.mem_cons_self ..) hfp] at hxq; simp at hxq
        · have hf0 := hmono p q (List.mem_cons_self ..) (List.mem_cons_of_mem p hqps)
            (hsorted.1 q hqps) hfp
          rw [hsound q (List.mem_cons_of_mem p hqps) hf0] at hxq; simp at hxq
      · rcases List.mem_cons.mp hq with hqp | hqps
        · subst hqp; rw [hfp] at hfq; exact Bool.false_ne_true hfq
        · have hf0 := hmono p q (List.mem_cons_self ..) (List.mem_cons_of_mem p hqps)
            (hsorted.1 q hqps) hfp
          rw [hf0] at hfq; exact Bool.false_ne_true hfq
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, Bool.true_or]
      obtain ⟨ih1, _⟩ := ih (fun q hq ↦ hsound q (List.mem_cons_of_mem p hq))
        (fun a b ha hb ↦ hmono a b (List.mem_cons_of_mem p ha) (List.mem_cons_of_mem p hb))
        hsorted.2
      refine ⟨fun x ↦ ?_, ⟨fun _ ↦ ⟨p, List.mem_cons_self .., hfp⟩, fun _ ↦ trivial⟩⟩
      rw [ih1]; simp [List.mem_cons]

/-- Early-stopping soundness for Algorithm 2: for deficient $m$ and
primes $m.\mathrm{greatestPrimeFactor} < p_1 < p_2$ with $m p_1$ deficient, if there is a
non-deficient extension of length $k + 1$ starting with $m p_2$, then there is an abundant (hence
non-deficient) extension of length $k + 1$ starting with $m p_1$. -/
theorem pndnList_early_stop_sound {k m p₁ p₂ : ℕ} (hm : m.Deficient) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hgt : m.greatestPrimeFactor < p₁) (hlt : p₁ < p₂)
    (hdef₁ : (m * p₁).Deficient)
    (hex : ∃ u : Fin (k + 1) → ℕ, (∀ i, (u i).Prime) ∧ Monotone u ∧ p₂ ≤ u ⟨0, by omega⟩ ∧
      NonDeficient (m * p₂ * ∏ i, u i)) :
    ∃ v : Fin (k + 1) → ℕ, (∀ i, (v i).Prime) ∧ Monotone v ∧ p₁ ≤ v ⟨0, by omega⟩ ∧
      (m * p₁ * ∏ i, v i).Abundant := by
  classical
  obtain ⟨u, hu_pr, hu_mono, hu_ge, hnd⟩ := hex
  set L := m.primeFactorsList
  set r := L.length
  have hm_prod : ∏ i : Fin r, L[i.1] = m := by
    rw [Fin.prod_univ_getElem]; exact Nat.prod_primeFactorsList hm.pos.ne'
  have hL_sorted : ∀ a b : Fin r, a ≤ b → L[a.1] ≤ L[b.1] := fun a b hab ↦
    (Nat.primeFactorsList_sorted m).getElem_le_getElem_of_le hab
  have hL_lt : ∀ i : Fin r, L[i.1] < p₁ := fun i ↦ by
    have hmem : L[i.1] ∈ m.primeFactors :=
      Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.getElem_mem _)
    exact (Nat.le_greatestPrimeFactor_of_mem_primeFactors hmem).trans_lt hgt
  let seq : Fin (r + (k + 2)) → ℕ := fun i ↦
    if h1 : i.1 < r then L[i.1] else if i.1 = r then p₂ else u ⟨i.1 - (r + 1), by omega⟩
  have hseq_pr : ∀ i, (seq i).Prime := fun i ↦ by
    dsimp [seq]; split_ifs with h1 h2
    · exact Nat.prime_of_mem_primeFactorsList (List.getElem_mem _)
    · exact hp₂
    · exact hu_pr _
  have hseq_mono : Monotone seq := fun a b hab ↦ by
    dsimp [seq]; split_ifs with ha1 hb1 hb2 ha2 hb1 hb2
    · exact hL_sorted ⟨a.1, ha1⟩ ⟨b.1, hb1⟩ hab
    · exact ((hL_lt ⟨a.1, ha1⟩).trans hlt).le
    · exact ((hL_lt ⟨a.1, ha1⟩).trans hlt).le.trans
        (hu_ge.trans (hu_mono (Fin.le_def.mpr (Nat.zero_le _))))
    · exfalso; have : a.1 ≤ b.1 := hab; omega
    · exact le_rfl
    · exact hu_ge.trans (hu_mono (Fin.le_def.mpr (Nat.zero_le _)))
    · exfalso; have : a.1 ≤ b.1 := hab; omega
    · exfalso; have : a.1 ≤ b.1 := hab; omega
    · exact hu_mono (Fin.le_def.mpr (show a.1 - (r + 1) ≤ b.1 - (r + 1) by
        have : a.1 ≤ b.1 := hab; omega))
  let j : Fin (r + (k + 2)) := ⟨r, by omega⟩
  have hpref_j : ∏ i ∈ Finset.univ.filter (· < j), seq i = m :=
    (fin_prod_lt_eq seq (fun i ↦ L[i.1]) fun i ↦ by
      dsimp [seq]; split_ifs with h1 <;> [rfl; exact absurd i.2 h1; exact absurd i.2 h1]).trans
      hm_prod
  have hprod_seq : ∏ i, seq i = m * p₂ * ∏ i, u i := by
    rw [fin_prod_split_at seq, hpref_j]
    have hj_val : seq j = p₂ := by dsimp [seq, j]; split_ifs <;> [omega; rfl; omega]
    rw [show seq ⟨r, by omega⟩ = p₂ from hj_val]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [seq]; split_ifs with h1 h2
    · omega
    · omega
    · congr 1; ext; dsimp; omega
  obtain ⟨p', hp'_pr, hp'_mono, hlt_eq, hj_eq, _, hab', _⟩ :=
    complete_nonSquarefree_extend_of_nonDeficient hseq_pr hseq_mono (hprod_seq ▸ hnd) j
      (by simp [j]) hp₁ (fun h ↦ by
        dsimp [seq]; split_ifs with h1 h2
        · exact hL_lt ⟨j.1 - 1, h1⟩
        · exfalso; simp [j] at h h1; omega
        · exfalso; simp [j] at h h1; omega)
      (by dsimp [seq, j]; split_ifs <;> [omega; exact hlt; omega]) (by rwa [hpref_j])
  let v : Fin (k + 1) → ℕ := fun i ↦ p' ⟨r + 1 + i.1, by omega⟩
  have hprod_p' : ∏ i, p' i = m * p₁ * ∏ i, v i := by
    rw [fin_prod_split_at p',
      Finset.prod_congr rfl fun i hi ↦ hlt_eq i (by simpa [j] using hi), hpref_j,
      show p' ⟨r, by omega⟩ = p₁ from hj_eq]
  refine ⟨v, fun i ↦ hp'_pr _, fun a b hab ↦ hp'_mono (Fin.le_def.mpr (by dsimp; omega)), ?_,
    hprod_p' ▸ hab'⟩
  rw [← hj_eq]; exact hp'_mono (Fin.le_def.mpr (by simp [j]))

private theorem allQuotientsDeficient_eq_true_iff {m p skip : ℕ} :
    allQuotientsDeficient m p skip = true ↔
      ∀ q ∈ m.primeFactors, q ≠ skip → (m * p / q).Deficient := by
  simp only [allQuotientsDeficient, List.all_eq_true, List.mem_filter, decide_eq_true_eq,
    deficient_iff_sigma_one_lt_two_mul]
  exact ⟨fun h q hq hne ↦ h q ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq, hne⟩,
    fun h q ⟨hq, hne⟩ ↦ h q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq) hne⟩

/-- Combined soundness and completeness of Algorithm 2 (`pndnList`): for
any deficient $m$ and $k \ge 1$, `(pndnList k m).1` enumerates exactly the primitive non-deficient
extensions $m \cdot p_1 \dotsm p_k$ ($m.\mathrm{greatestPrimeFactor} \le p_1 \le \dots \le p_k$)
and `(pndnList k m).2 = true` iff some (possibly non-primitive) non-deficient extension exists. -/
theorem pndnList_spec {k m : ℕ} (hk : 0 < k) (hm : m.Deficient) :
    (∀ n, n ∈ (pndnList k m).1 ↔
      ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ Monotone p ∧
        m.greatestPrimeFactor ≤ p ⟨0, hk⟩ ∧ n = m * ∏ i, p i ∧ n.PrimitiveNonDeficient) ∧
    ((pndnList k m).2 = true ↔
      ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ Monotone p ∧
        m.greatestPrimeFactor ≤ p ⟨0, hk⟩ ∧ NonDeficient (m * ∏ i, p i)) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · have hlt : σ 1 m < 2 * m := deficient_iff_sigma_one_lt_two_mul.mp hm
      simp only [pndnList, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have hcop_iff : ∀ p : ℕ, p.Prime → m.greatestPrimeFactor < p →
          (p * (2 * m - σ 1 m) ≤ σ 1 m ↔ NonDeficient (m * p)) := fun p hp hgt ↦ by
        have hcop : m.Coprime p := coprime_of_gpf_lt hm.pos.ne' hp hgt
        have hltq : (σ 1 m : ℚ) < 2 * (m : ℚ) := by exact_mod_cast hlt
        rw [nonDeficient_iff_perfect_or_abundant, perfect_mul_prime_iff hm hp hcop,
          abundant_mul_prime_iff hm hp hcop, ← le_iff_eq_or_lt, center_def,
          le_div_iff₀ (by linarith)]
        constructor
        · intro h
          have hq : (p : ℚ) * ((2 * m - σ 1 m : ℕ) : ℚ) ≤ (σ 1 m : ℚ) := by exact_mod_cast h
          rwa [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat] at hq
        · intro h
          have hq : (p : ℚ) * ((2 * m - σ 1 m : ℕ) : ℚ) ≤ (σ 1 m : ℚ) := by
            rw [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat]; exact h
          exact_mod_cast hq
      have hpnd_of : ∀ p : ℕ, p.Prime → m.greatestPrimeFactor ≤ p →
          ((m * p).PrimitiveNonDeficient ↔ NonDeficient (m * p) ∧
            ∀ q ∈ m.primeFactors, (m.greatestPrimeFactor = p → q ≠ p) →
              (m * p / q).Deficient) := fun p hp _ ↦ by
        rw [Nat.primitiveNonDeficient_iff_div_primeFactors,
          ← nonDeficient_iff_two_le_abundancyIndex]
        refine and_congr_right fun _ ↦ ⟨fun h q hq _ ↦ h q (Nat.primeFactors_mul hm.pos.ne'
          hp.ne_zero ▸ Finset.mem_union_left _ hq), fun h q hq ↦ ?_⟩
        rw [Nat.primeFactors_mul hm.pos.ne' hp.ne_zero, mem_union, hp.primeFactors,
          mem_singleton] at hq
        rcases hq with hqm | rfl
        · by_cases hqp : q = p
          · subst hqp; rwa [Nat.mul_div_cancel _ hp.pos]
          · exact h q hqm fun _ ↦ hqp
        · rwa [Nat.mul_div_cancel _ hp.pos]
      have hrep_iff : (decide (1 < m) && decide (2 * (m * m.greatestPrimeFactor) ≤
          σ 1 (m * m.greatestPrimeFactor))) = true ↔
          1 < m ∧ NonDeficient (m * m.greatestPrimeFactor) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine and_congr_right fun hm1 ↦ ?_
        have hr_pr := Nat.greatestPrimeFactor_prime hm1
        rw [nonDeficient_iff, deficient_iff_sigma_one_lt_two_mul, not_lt]
        exact ⟨fun h ↦ ⟨mul_pos hm.pos hr_pr.pos, h⟩, fun h ↦ h.2⟩
      constructor
      · intro n
        simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        constructor
        · rintro (hrep | ⟨p, ⟨⟨_, hp, hgt, hmul⟩, hall⟩, rfl⟩)
          · split_ifs at hrep with hcond
            · simp only [List.mem_singleton] at hrep; subst hrep
              rw [Bool.and_eq_true] at hcond
              obtain ⟨hm1, hnd⟩ := hrep_iff.mp hcond.1
              have hr_pr := Nat.greatestPrimeFactor_prime hm1
              have hall := allQuotientsDeficient_eq_true_iff.mp hcond.2
              have hpnd := (hpnd_of _ hr_pr le_rfl).mpr ⟨hnd, fun q hq hne ↦ hall q hq (hne rfl)⟩
              exact ⟨fun _ ↦ m.greatestPrimeFactor, fun _ ↦ hr_pr, fun _ _ _ ↦ le_rfl, le_rfl,
                by simp, hpnd⟩
            · simp at hrep
          · have hnd := (hcop_iff p hp hgt).mp hmul
            have hall := allQuotientsDeficient_eq_true_iff.mp hall
            have hpnd := (hpnd_of p hp hgt.le).mpr ⟨hnd, fun q hq _ ↦
              hall q hq (prime_of_mem_primeFactors hq).ne_zero⟩
            exact ⟨fun _ ↦ p, fun _ ↦ hp, fun _ _ _ ↦ le_rfl, hgt.le, by simp, hpnd⟩
        · rintro ⟨p, hp, _, hle, rfl, hpnd⟩
          have h1 : ∏ i : Fin 1, p i = p 0 := by simp
          rw [h1] at hpnd ⊢
          have hnd : NonDeficient (m * p 0) :=
            nonDeficient_iff_two_le_abundancyIndex.mpr hpnd.two_le_abundancyIndex
          have hall := ((hpnd_of (p 0) (hp 0) hle).mp hpnd).2
          rcases eq_or_lt_of_le hle with heq | hgt
          · left
            have heq0 : m.greatestPrimeFactor = p 0 := heq
            have hm1 : 1 < m := by
              by_contra! hmle
              have hm_eq1 : m = 1 := by have := hm.pos; omega
              rw [hm_eq1, Nat.greatestPrimeFactor_one] at heq0; exact (hp 0).ne_zero heq0.symm
            have hcond : ((decide (1 < m) && decide (2 * (m * m.greatestPrimeFactor) ≤
                σ 1 (m * m.greatestPrimeFactor))) &&
                allQuotientsDeficient m m.greatestPrimeFactor m.greatestPrimeFactor) = true := by
              rw [Bool.and_eq_true]
              refine ⟨hrep_iff.mpr ⟨hm1, heq0 ▸ hnd⟩,
                allQuotientsDeficient_eq_true_iff.mpr fun q hq hne ↦
                  heq0 ▸ hall q hq fun _ ↦ heq0 ▸ hne⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, List.mem_singleton, heq0]
          · right
            have hmul := (hcop_iff (p 0) (hp 0) hgt).mpr hnd
            have hle_hi : p 0 ≤ σ 1 m / (2 * m - σ 1 m) :=
              (Nat.le_div_iff_mul_le (by omega : 0 < 2 * m - σ 1 m)).mpr hmul
            refine ⟨p 0, ⟨⟨by omega, hp 0, hgt, hmul⟩,
              allQuotientsDeficient_eq_true_iff.mpr fun q hq _ ↦
                hall q hq (fun h ↦ absurd h hgt.ne)⟩, rfl⟩
      · simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
          hrep_iff]
        constructor
        · rintro (hne | ⟨hm1, hnd⟩)
          · obtain ⟨p, hp_mem⟩ := List.exists_mem_of_ne_nil _ hne
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp_mem
            exact ⟨fun _ ↦ p, fun _ ↦ hp_mem.2.1, fun _ _ _ ↦ le_rfl, hp_mem.2.2.1.le,
              by simpa using (hcop_iff p hp_mem.2.1 hp_mem.2.2.1).mp hp_mem.2.2.2⟩
          · exact ⟨fun _ ↦ m.greatestPrimeFactor, fun _ ↦ Nat.greatestPrimeFactor_prime hm1,
              fun _ _ _ ↦ le_rfl, le_rfl, by simpa using hnd⟩
        · rintro ⟨p, hp, _, hle, hnd⟩
          have h1 : ∏ i : Fin 1, p i = p 0 := by simp
          rw [h1] at hnd
          rcases eq_or_lt_of_le hle with heq | hgt
          · right
            have heq0 : m.greatestPrimeFactor = p 0 := heq
            have hm1 : 1 < m := by
              by_contra! hmle
              have hm_eq1 : m = 1 := by have := hm.pos; omega
              rw [hm_eq1, Nat.greatestPrimeFactor_one] at heq0; exact (hp 0).ne_zero heq0.symm
            exact ⟨hm1, heq0 ▸ hnd⟩
          · left
            have hmul := (hcop_iff (p 0) (hp 0) hgt).mpr hnd
            have hle_hi : p 0 ≤ σ 1 m / (2 * m - σ 1 m) :=
              (Nat.le_div_iff_mul_le (by omega : 0 < 2 * m - σ 1 m)).mpr hmul
            refine List.ne_nil_of_mem (a := p 0) (List.mem_filter.mpr
              ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hp 0, hgt, hmul⟩⟩)
    · have hlt : σ 1 m < 2 * m := deficient_iff_sigma_one_lt_two_mul.mp hm
      let cand := (List.range (enumPrimeBound (k' + 2) m + 1)).filter fun p ↦
        p.Prime ∧ m.greatestPrimeFactor < p ∧ σ 1 m < p * (2 * m - σ 1 m)
      have hcand_spec : ∀ p, p ∈ cand ↔ p ≤ enumPrimeBound (k' + 2) m ∧ p.Prime ∧
          m.greatestPrimeFactor < p ∧ (m * p).Deficient := fun p ↦ by
        simp only [cand, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]
        refine and_congr_right fun _ ↦ and_congr_right fun hp ↦ and_congr_right fun hgt ↦ ?_
        rw [deficient_mul_prime_iff hm hp (coprime_of_gpf_lt hm.pos.ne' hp hgt)]
        exact ⟨center_lt_of_nat_lt_mul hm, nat_lt_mul_of_center_lt hm⟩
      have hcand_sound : ∀ p ∈ cand, (pndnList (k' + 1) (m * p)).2 = false →
          (pndnList (k' + 1) (m * p)).1 = [] := fun p hp hf ↦ by
        obtain ⟨_, _, _, hdef⟩ := (hcand_spec p).mp hp
        obtain ⟨ih1, ih2⟩ := ih (by omega) hdef
        by_contra hne
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨u, hu_pr, hu_mono, hu_ge, rfl, hpnd⟩ := (ih1 x).mp hx
        have ht : (pndnList (k' + 1) (m * p)).2 = true := ih2.mpr ⟨u, hu_pr, hu_mono, hu_ge,
          nonDeficient_iff_two_le_abundancyIndex.mpr hpnd.two_le_abundancyIndex⟩
        rw [hf] at ht; exact Bool.false_ne_true ht
      have hcand_mono : ∀ p₁ p₂, p₁ ∈ cand → p₂ ∈ cand → p₁ < p₂ →
          (pndnList (k' + 1) (m * p₁)).2 = false →
          (pndnList (k' + 1) (m * p₂)).2 = false := fun p₁ p₂ hp₁c hp₂c hp12 hf1 ↦ by
        obtain ⟨_, hp₁, hgt₁, hdef₁⟩ := (hcand_spec p₁).mp hp₁c
        obtain ⟨_, hp₂, hgt₂, hdef₂⟩ := (hcand_spec p₂).mp hp₂c
        cases h2 : (pndnList (k' + 1) (m * p₂)).2
        · rfl
        · exfalso
          obtain ⟨u, hu_pr, hu_mono, hu_ge, hnd⟩ := (ih (by omega) hdef₂).2.mp h2
          have hu_ge' : p₂ ≤ u ⟨0, by omega⟩ :=
            greatestPrimeFactor_mul_prime_of_lt hm.pos hp₂ hgt₂ ▸ hu_ge
          obtain ⟨v, hv_pr, hv_mono, hv_ge, hab₁⟩ :=
            pndnList_early_stop_sound hm hp₁ hp₂ hgt₁ hp12 hdef₁ ⟨u, hu_pr, hu_mono, hu_ge', hnd⟩
          have hv_ge' : (m * p₁).greatestPrimeFactor ≤ v ⟨0, by omega⟩ := by
            rw [greatestPrimeFactor_mul_prime_of_lt hm.pos hp₁ hgt₁]; exact hv_ge
          have ht1 : (pndnList (k' + 1) (m * p₁)).2 = true :=
            (ih (by omega) hdef₁).2.mpr ⟨v, hv_pr, hv_mono, hv_ge', abundant_nonDeficient hab₁⟩
          rw [hf1] at ht1; exact Bool.false_ne_true ht1
      obtain ⟨hloop1, hloop2⟩ := pndnLoop_spec_of_monotone
        (f := fun p ↦ pndnList (k' + 1) (m * p)) hcand_sound hcand_mono
        (List.pairwise_lt_range.filter _)
      let repPair :=
        if 1 < m && σ 1 (m * m.greatestPrimeFactor) < 2 * (m * m.greatestPrimeFactor) then
          pndnList (k' + 1) (m * m.greatestPrimeFactor)
        else ([], false)
      have hpndn_eq : pndnList (k' + 2) m =
          (repPair.1 ++ (pndnLoop (fun p ↦ pndnList (k' + 1) (m * p)) cand.length cand).1,
           repPair.2 || (pndnLoop (fun p ↦ pndnList (k' + 1) (m * p)) cand.length cand).2) := by
        simp only [pndnList, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; rfl
      rw [hpndn_eq]
      have hgpf_rep : 1 < m → (m * m.greatestPrimeFactor).greatestPrimeFactor =
          m.greatestPrimeFactor := fun hm1 ↦ by
        have hr_pr := Nat.greatestPrimeFactor_prime hm1
        rw [Nat.greatestPrimeFactor_eq_iff (by nlinarith [hr_pr.two_le])]
        refine ⟨mem_primeFactors.mpr
          ⟨hr_pr, dvd_mul_left _ _, mul_ne_zero hm.pos.ne' hr_pr.ne_zero⟩, fun q hq ↦ ?_⟩
        rw [Nat.primeFactors_mul hm.pos.ne' hr_pr.ne_zero, mem_union, hr_pr.primeFactors,
          mem_singleton] at hq
        exact hq.elim Nat.le_greatestPrimeFactor_of_mem_primeFactors fun h ↦ h.le
      have hrep_cond : (decide (1 < m) && decide (σ 1 (m * m.greatestPrimeFactor) <
          2 * (m * m.greatestPrimeFactor))) = true ↔
          1 < m ∧ (m * m.greatestPrimeFactor).Deficient := by
        simp [deficient_iff_sigma_one_lt_two_mul]
      have hcons_mono : ∀ {a : ℕ} {u : Fin (k' + 1) → ℕ}, Monotone u → a ≤ u 0 →
          Monotone (Fin.cons a u : Fin (k' + 2) → ℕ) := fun {a u} hu ha x y hxy ↦ by
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
          · exact le_rfl
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact ha.trans (hu (Fin.le_def.mpr (Nat.zero_le _)))
        · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
          · exact absurd hxy (Fin.not_lt_zero _)
          · simp only [Fin.cons_succ]; exact hu (Fin.succ_le_succ_iff.mp hxy)
      refine ⟨fun n ↦ ?_, ?_⟩
      · simp only [List.mem_append, hloop1]
        constructor
        · rintro (hrep | ⟨p₀, hp₀c, hmem⟩)
          · dsimp [repPair] at hrep; split_ifs at hrep with hc
            · obtain ⟨hm1, hdef⟩ := hrep_cond.mp hc
              obtain ⟨u, hu_pr, hu_mono, hu_ge, rfl, hpnd⟩ := ((ih (by omega) hdef).1 n).mp hrep
              have hu_ge' : m.greatestPrimeFactor ≤ u 0 := hgpf_rep hm1 ▸ hu_ge
              let p : Fin (k' + 2) → ℕ := Fin.cons m.greatestPrimeFactor u
              refine ⟨p, Fin.cases (Nat.greatestPrimeFactor_prime hm1) hu_pr,
                hcons_mono hu_mono hu_ge', le_rfl, ?_, hpnd⟩
              rw [Fin.prod_univ_succ (f := p)]
              simp only [p, Fin.cons_zero, Fin.cons_succ, mul_assoc]
            · simp at hrep
          · obtain ⟨_, hp₀, hgt₀, hdef₀⟩ := (hcand_spec p₀).mp hp₀c
            obtain ⟨u, hu_pr, hu_mono, hu_ge, rfl, hpnd⟩ := ((ih (by omega) hdef₀).1 n).mp hmem
            have hu_ge' : p₀ ≤ u 0 := greatestPrimeFactor_mul_prime_of_lt hm.pos hp₀ hgt₀ ▸ hu_ge
            let p : Fin (k' + 2) → ℕ := Fin.cons p₀ u
            refine ⟨p, Fin.cases hp₀ hu_pr, hcons_mono hu_mono hu_ge', hgt₀.le, ?_, hpnd⟩
            rw [Fin.prod_univ_succ (f := p)]
            simp only [p, Fin.cons_zero, Fin.cons_succ, mul_assoc]
        · rintro ⟨p, hp, hmono, hge, rfl, hpnd⟩
          let p₀ := p 0; let u : Fin (k' + 1) → ℕ := fun i ↦ p i.succ
          have hprod : m * ∏ i, p i = m * p₀ * ∏ i, u i := by rw [Fin.prod_univ_succ, mul_assoc]
          have hdef₀ : (m * p₀).Deficient := by
            have h1 : 1 < ∏ i, u i := (hp _).one_lt.trans_le
              (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (hp _).pos)
                (Finset.dvd_prod_of_mem u (Finset.mem_univ 0)))
            exact hpnd.deficient_of_mem_properDivisors (mem_properDivisors.mpr
              ⟨by rw [hprod]; exact dvd_mul_right _ _,
                by rw [hprod]; exact lt_mul_of_one_lt_right (mul_pos hm.pos (hp 0).pos) h1⟩)
          rcases eq_or_lt_of_le hge with heq | hgt
          · left
            have heq0 : m.greatestPrimeFactor = p₀ := heq
            have hm1 : 1 < m := by
              by_contra! hmle
              have hm_eq1 : m = 1 := by have := hm.pos; omega
              rw [hm_eq1, Nat.greatestPrimeFactor_one] at heq0; exact (hp 0).ne_zero heq0.symm
            dsimp [repPair]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (hrep_cond.mpr ⟨hm1, heq0 ▸ hdef₀⟩) h]
            refine ((ih (by omega) (heq0 ▸ hdef₀)).1 _).mpr ⟨u, fun i ↦ hp _,
              fun a b hab ↦ hmono (Fin.succ_le_succ_iff.mpr hab), ?_, by rwa [heq0], hpnd⟩
            rw [hgpf_rep hm1, heq0]; exact hmono (Fin.zero_le _)
          · right
            have hle_b : p₀ ≤ enumPrimeBound (k' + 2) m :=
              le_enumPrimeBound_of_nonDeficient hm hp
                (fun i ↦ hmono (Fin.le_def.mpr (Nat.zero_le _)))
                (nonDeficient_iff_two_le_abundancyIndex.mpr hpnd.two_le_abundancyIndex)
            refine ⟨p₀, (hcand_spec p₀).mpr ⟨hle_b, hp 0, hgt, hdef₀⟩,
              ((ih (by omega) hdef₀).1 _).mpr ⟨u, fun i ↦ hp _,
                fun a b hab ↦ hmono (Fin.succ_le_succ_iff.mpr hab), ?_, hprod, hpnd⟩⟩
            rw [greatestPrimeFactor_mul_prime_of_lt hm.pos (hp 0) hgt]
            exact hmono (Fin.zero_le _)
      · simp only [Bool.or_eq_true, hloop2]
        constructor
        · rintro (hrep | ⟨p₀, hp₀c, ht⟩)
          · dsimp [repPair] at hrep; split_ifs at hrep with hc
            · obtain ⟨hm1, hdef⟩ := hrep_cond.mp hc
              obtain ⟨u, hu_pr, hu_mono, hu_ge, hnd⟩ := (ih (by omega) hdef).2.mp hrep
              have hu_ge' : m.greatestPrimeFactor ≤ u 0 := hgpf_rep hm1 ▸ hu_ge
              let p : Fin (k' + 2) → ℕ := Fin.cons m.greatestPrimeFactor u
              refine ⟨p, Fin.cases (Nat.greatestPrimeFactor_prime hm1) hu_pr,
                hcons_mono hu_mono hu_ge', le_rfl, ?_⟩
              rw [Fin.prod_univ_succ (f := p)]
              simpa only [p, Fin.cons_zero, Fin.cons_succ, ← mul_assoc] using hnd
          · obtain ⟨_, hp₀, hgt₀, hdef₀⟩ := (hcand_spec p₀).mp hp₀c
            obtain ⟨u, hu_pr, hu_mono, hu_ge, hnd⟩ := (ih (by omega) hdef₀).2.mp ht
            have hu_ge' : p₀ ≤ u 0 := greatestPrimeFactor_mul_prime_of_lt hm.pos hp₀ hgt₀ ▸ hu_ge
            let p : Fin (k' + 2) → ℕ := Fin.cons p₀ u
            refine ⟨p, Fin.cases hp₀ hu_pr, hcons_mono hu_mono hu_ge', hgt₀.le, ?_⟩
            rw [Fin.prod_univ_succ (f := p)]
            simpa only [p, Fin.cons_zero, Fin.cons_succ, ← mul_assoc] using hnd
        · rintro ⟨p, hp, hmono, hge, hnd⟩
          let p₀ := p 0; let u : Fin (k' + 1) → ℕ := fun i ↦ p i.succ
          have hprod : m * ∏ i, p i = m * p₀ * ∏ i, u i := by rw [Fin.prod_univ_succ, mul_assoc]
          by_cases hdef₀ : (m * p₀).Deficient
          · rcases eq_or_lt_of_le hge with heq | hgt
            · left
              have heq0 : m.greatestPrimeFactor = p₀ := heq
              have hm1 : 1 < m := by
                by_contra! hmle
                have hm_eq1 : m = 1 := by have := hm.pos; omega
                rw [hm_eq1, Nat.greatestPrimeFactor_one] at heq0; exact (hp 0).ne_zero heq0.symm
              dsimp [repPair]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd (hrep_cond.mpr ⟨hm1, heq0 ▸ hdef₀⟩) h]
              refine (ih (by omega) (heq0 ▸ hdef₀)).2.mpr ⟨u, fun i ↦ hp _,
                fun a b hab ↦ hmono (Fin.succ_le_succ_iff.mpr hab), ?_, ?_⟩
              · rw [hgpf_rep hm1, heq0]; exact hmono (Fin.zero_le _)
              · rw [heq0]; exact hprod ▸ hnd
            · right
              have hle_b : p₀ ≤ enumPrimeBound (k' + 2) m :=
                le_enumPrimeBound_of_nonDeficient hm hp
                  (fun i ↦ hmono (Fin.le_def.mpr (Nat.zero_le _))) hnd
              refine ⟨p₀, (hcand_spec p₀).mpr ⟨hle_b, hp 0, hgt, hdef₀⟩,
                (ih (by omega) hdef₀).2.mpr ⟨u, fun i ↦ hp _,
                  fun a b hab ↦ hmono (Fin.succ_le_succ_iff.mpr hab), ?_, hprod ▸ hnd⟩⟩
              rw [greatestPrimeFactor_mul_prime_of_lt hm.pos (hp 0) hgt]
              exact hmono (Fin.zero_le _)
          · have hnd₀ : NonDeficient (m * p₀) :=
              nonDeficient_iff.mpr ⟨mul_pos hm.pos (hp 0).pos, hdef₀⟩
            have hc_ge : (m.greatestPrimeFactor : ℚ) ≤ center m := by
              rcases eq_or_lt_of_le hge with heq | hgt
              · have heq0 : m.greatestPrimeFactor = p₀ := heq
                have hm1 : 1 < m := by
                  by_contra! hmle
                  have hm_eq1 : m = 1 := by have := hm.pos; omega
                  rw [hm_eq1, Nat.greatestPrimeFactor_one] at heq0; exact (hp 0).ne_zero heq0.symm
                have hdvd : p₀ ∣ m := heq0 ▸ Nat.greatestPrimeFactor_dvd hm1
                have hle_cm : (p₀ : ℚ) * (σ 1 (p₀ ^ m.factorization p₀) : ℚ) ≤ center m := by
                  rcases nonDeficient_iff_perfect_or_abundant.mp hnd₀ with hpf | hab
                  · exact ((perfect_mul_prime_of_dvd_iff hm (hp 0) hdvd).mp hpf).le
                  · exact ((abundant_mul_prime_of_dvd_iff hm (hp 0) hdvd).mp hab).le
                have hσ_ge1 : (1 : ℚ) ≤ (σ 1 (p₀ ^ m.factorization p₀) : ℚ) := by
                  exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ (hp 0).ne_zero)
                rw [heq0]
                exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hσ_ge1).trans hle_cm
              · have hcop := coprime_of_gpf_lt hm.pos.ne' (hp 0) hgt
                have hpc : (p₀ : ℚ) ≤ center m := by
                  rcases nonDeficient_iff_perfect_or_abundant.mp hnd₀ with hpf | hab
                  · exact ((perfect_mul_prime_iff hm (hp 0) hcop).mp hpf).le
                  · exact ((abundant_mul_prime_iff hm (hp 0) hcop).mp hab).le
                exact (Nat.cast_lt.mpr hgt).le.trans hpc
            have hm1 : 1 < m := by
              by_contra! hmle
              have hm_eq1 : m = 1 := by have := hm.pos; omega
              rw [hm_eq1, one_mul] at hnd₀
              have hdefp : p₀.Deficient := by
                rw [deficient_iff_sigma_one_lt_two_mul, sigma_one_prime (hp 0)]
                have := (hp 0).two_le; omega
              exact hnd₀.not_deficient hdefp
            obtain ⟨w, hw_pr, hw_strict, hw_gt, hw_def, hw_ab, _⟩ :=
              extend_of_center_ge_gpf hm1 hm hc_ge (by omega : 2 ≤ k' + 2)
            let w₀ := w 0; let v : Fin (k' + 1) → ℕ := fun i ↦ w i.succ
            have hdef_w0 : (m * w₀).Deficient := by
              have h0 := hw_def 0 (by simp)
              have heq0 : Finset.univ.filter (· ≤ (0 : Fin (k' + 2))) = {0} := by ext x; simp
              rwa [heq0, Finset.prod_singleton] at h0
            have hle_b : w₀ ≤ enumPrimeBound (k' + 2) m :=
              le_enumPrimeBound_of_nonDeficient hm hw_pr
                (fun i ↦ hw_strict.monotone (Fin.le_def.mpr (Nat.zero_le _)))
                (abundant_nonDeficient hw_ab)
            right
            refine ⟨w₀, (hcand_spec w₀).mpr ⟨hle_b, hw_pr 0, hw_gt, hdef_w0⟩,
              (ih (by omega) hdef_w0).2.mpr ⟨v, fun i ↦ hw_pr _,
                fun a b hab ↦ hw_strict.monotone (Fin.succ_le_succ_iff.mpr hab), ?_,
                by rw [mul_assoc, ← Fin.prod_univ_succ]; exact abundant_nonDeficient hw_ab⟩⟩
            rw [greatestPrimeFactor_mul_prime_of_lt hm.pos (hw_pr 0) hw_gt]
            exact hw_strict.monotone (Fin.zero_le _)

/-- Membership characterization for `(pndnList k m).1` (Algorithm 2). -/
theorem mem_pndnList_fst_iff {k m n : ℕ} (hk : 0 < k) (hm : m.Deficient) :
    n ∈ (pndnList k m).1 ↔
      ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ Monotone p ∧
        m.greatestPrimeFactor ≤ p ⟨0, hk⟩ ∧ n = m * ∏ i, p i ∧ n.PrimitiveNonDeficient :=
  (pndnList_spec hk hm).1 n

/-- Flag characterization for `(pndnList k m).2` (Algorithm 2). -/
theorem pndnList_snd_eq_true_iff {k m : ℕ} (hk : 0 < k) (hm : m.Deficient) :
    (pndnList k m).2 = true ↔
      ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ Monotone p ∧
        m.greatestPrimeFactor ≤ p ⟨0, hk⟩ ∧ NonDeficient (m * ∏ i, p i) :=
  (pndnList_spec hk hm).2

/-- Table 2 exact verification at $\Omega \in \{1, 2, 3\}$: the
primitive non-deficient numbers enumerated by `pndnList` are $\emptyset$ for $\Omega = 1$,
$\{6\}$ for $\Omega = 2$, and $\{20, 28, 70\}$ for $\Omega = 3$ (whose abundant members are the
two PANs $20 = 2^2 \cdot 5$ and $70 = 2 \cdot 5 \cdot 7$, matching Table 2's counts $0, 0, 2$). -/
theorem pndnList_table_checks :
    (∀ n, n ∉ (pndnList 1 1).1) ∧
    (∀ n, n ∈ (pndnList 2 1).1 ↔ n = 6) ∧
    (∀ n, n ∈ (pndnList 3 1).1 ↔ n = 20 ∨ n = 28 ∨ n = 70) ∧
    (∀ n, n ∈ (pndnList 3 1).1 ∧ n.Abundant ↔ n = 20 ∨ n = 70) := by
  have hI2 : (2 : ℕ).abundancyIndex = 3 / 2 := by
    rw [Nat.abundancyIndex_eq_sigma_one_div, sigma_one_prime (by norm_num)]; norm_num
  have h1 : ∀ n, n ∉ (pndnList 1 1).1 := fun n hn ↦ by
    obtain ⟨p, hp, _, _, rfl, hpnd⟩ := (mem_pndnList_fst_iff (by omega) (by decide)).mp hn
    have : 1 * ∏ i : Fin 1, p i = p 0 := by simp
    rw [this] at hpnd
    exact hpnd.not_deficient (by
      rw [deficient_iff_sigma_one_lt_two_mul, sigma_one_prime (hp 0)]
      have := (hp 0).two_le; omega)
  have h2 : ∀ n, n ∈ (pndnList 2 1).1 ↔ n = 6 := fun n ↦ by
    rw [mem_pndnList_fst_iff (by omega) (by decide)]
    constructor
    · rintro ⟨p, hp, hmono, _, rfl, hpnd⟩
      have hprod : 1 * ∏ i : Fin 2, p i = p 0 * p 1 := by rw [one_mul, Fin.prod_univ_two]
      rw [hprod] at hpnd ⊢
      have h01 : p 0 ≤ p 1 := hmono (by decide)
      have h2le : (2 : ℚ) ≤ (p 0 * p 1).abundancyIndex := hpnd.two_le_abundancyIndex
      have hp0_eq2 : p 0 = 2 := by
        by_contra hne2
        have h0_ge3 : 3 ≤ p 0 := by have := (hp 0).two_le; omega
        have h0 := abundancyIndex_prime_le_of_ge (hp 0) (by norm_num) h0_ge3
        have h1' := abundancyIndex_prime_le_of_ge (hp 1) (by norm_num) (h0_ge3.trans h01)
        have hm := (abundancyIndex_mul_le (hp 0).ne_zero (hp 1).ne_zero).trans
          (mul_le_mul h0 h1' (Nat.abundancyIndex_nonneg _) (by norm_num))
        norm_num at hm; linarith
      rw [hp0_eq2] at h01 h2le hpnd ⊢
      have hp1_ne2 : p 1 ≠ 2 := fun h2' ↦ by
        rw [h2'] at hpnd; exact hpnd.not_deficient (by decide)
      have hp1_eq3 : p 1 = 3 := by
        by_contra hne3
        have h1_ge5 : 5 ≤ p 1 := by
          have hpr := hp 1; by_contra! hlt; (interval_cases (p 1) <;> norm_num at hpr) <;> omega
        have h1' := abundancyIndex_prime_le_of_ge (hp 1) (by norm_num) h1_ge5
        have hm := abundancyIndex_mul_le (by norm_num : (2 : ℕ) ≠ 0) (hp 1).ne_zero
        rw [hI2] at hm
        have hm' := hm.trans (mul_le_mul_of_nonneg_left h1' (by norm_num))
        norm_num at hm'; linarith
      rw [hp1_eq3]
    · rintro rfl
      refine ⟨![2, 3], fun i ↦ by fin_cases i <;> norm_num,
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all, by simp,
        by rw [Fin.prod_univ_two]; norm_num, Nat.primitiveNonDeficient_six⟩
  have h3 : ∀ n, n ∈ (pndnList 3 1).1 ↔ n = 20 ∨ n = 28 ∨ n = 70 := fun n ↦ by
    rw [mem_pndnList_fst_iff (by omega) (by decide)]
    constructor
    · rintro ⟨p, hp, hmono, _, rfl, hpnd⟩
      have hprod : 1 * ∏ i : Fin 3, p i = p 0 * p 1 * p 2 := by
        rw [one_mul, Fin.prod_univ_three, mul_assoc]
      rw [hprod] at hpnd ⊢
      have h01 : p 0 ≤ p 1 := hmono (by decide)
      have h12 : p 1 ≤ p 2 := hmono (by decide)
      have h2le : (2 : ℚ) ≤ (p 0 * p 1 * p 2).abundancyIndex := hpnd.two_le_abundancyIndex
      have hp0_eq2 : p 0 = 2 := by
        by_contra hne2
        have h0_ge3 : 3 ≤ p 0 := by have := (hp 0).two_le; omega
        have h0 := abundancyIndex_prime_le_of_ge (hp 0) (by norm_num) h0_ge3
        by_cases h2_ge5 : 5 ≤ p 2
        · have h2'' := abundancyIndex_prime_le_of_ge (hp 2) (by norm_num) h2_ge5
          by_cases h1_eq3 : p 1 = 3
          · have h0_eq3 : p 0 = 3 := by omega
            have h9 : (9 : ℕ).abundancyIndex = 13 / 9 := by
              rw [Nat.abundancyIndex_eq_sigma_one_div, show σ 1 9 = 13 by decide]; norm_num
            rw [h0_eq3, h1_eq3] at h2le
            have hm := abundancyIndex_mul_le (by norm_num : (3 * 3 : ℕ) ≠ 0) (hp 2).ne_zero
            rw [show 3 * 3 = 9 by norm_num, h9] at hm
            have hm' := hm.trans (mul_le_mul_of_nonneg_left h2'' (by norm_num))
            norm_num at hm'; linarith
          · have h1_ge5 : 5 ≤ p 1 := by
              have hpr := hp 1; by_contra! hlt
              (interval_cases (p 1) <;> norm_num at hpr) <;> omega
            have h1'' := abundancyIndex_prime_le_of_ge (hp 1) (by norm_num) h1_ge5
            have hm := (mul_three_abundancyIndex_le (p 0) (p 1) (p 2)
              (hp 0).ne_zero (hp 1).ne_zero (hp 2).ne_zero).trans
              (mul_le_mul (mul_le_mul h0 h1'' (Nat.abundancyIndex_nonneg _) (by norm_num)) h2''
                (Nat.abundancyIndex_nonneg _) (by norm_num))
            norm_num at hm; linarith
        · have h2_eq3 : p 2 = 3 := by
            have hpr := hp 2; by_contra! hlt; (interval_cases (p 2) <;> norm_num at hpr) <;> omega
          have h0_eq3 : p 0 = 3 := by omega
          have h1_eq3 : p 1 = 3 := by omega
          rw [h0_eq3, h1_eq3, h2_eq3] at hpnd; exact hpnd.not_deficient (by decide)
      rw [hp0_eq2] at h01 h2le hpnd ⊢
      have hp1_ne3 : p 1 ≠ 3 := fun h3' ↦ by
        have hd := hpnd.deficient_of_mem_properDivisors (mem_properDivisors.mpr
          ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) (hp 2).one_lt⟩)
        rw [h3'] at hd; exact absurd hd (by decide)
      rcases eq_or_lt_of_le h01 with h1_eq2 | h1_gt2
      · rw [← h1_eq2] at hpnd h2le h12 ⊢
        have hp2_ne2 : p 2 ≠ 2 := fun h2' ↦ by
          rw [h2'] at hpnd; exact hpnd.not_deficient (by decide)
        have hp2_ne3 : p 2 ≠ 3 := fun h3' ↦ by
          rw [h3'] at hpnd; exact Nat.not_primitiveNonDeficient_twelve hpnd
        have h2_ge5 : 5 ≤ p 2 := by
          have hpr := hp 2; by_contra! hlt; (interval_cases (p 2) <;> norm_num at hpr) <;> omega
        have h2_le7 : p 2 ≤ 7 := by
          by_contra! hgt7
          have h2_ge11 : 11 ≤ p 2 := by
            have hpr := hp 2; by_contra! hlt; interval_cases (p 2) <;> norm_num at hpr
          have h4 : (4 : ℕ).abundancyIndex = 7 / 4 := by
            rw [Nat.abundancyIndex_eq_sigma_one_div, show σ 1 4 = 7 by decide]; norm_num
          have h2' := abundancyIndex_prime_le_of_ge (hp 2) (by norm_num) h2_ge11
          have hm := abundancyIndex_mul_le (by norm_num : (2 * 2 : ℕ) ≠ 0) (hp 2).ne_zero
          rw [show 2 * 2 = 4 by norm_num, h4] at hm
          have hm' := hm.trans (mul_le_mul_of_nonneg_left h2' (by norm_num))
          norm_num at hm'; linarith
        have h2_cases : p 2 = 5 ∨ p 2 = 7 := by
          have hpr := hp 2; revert hpr; interval_cases (p 2) <;> decide
        rcases h2_cases with h5 | h7 <;> [exact Or.inl (by rw [h5]);
          exact Or.inr (Or.inl (by rw [h7]))]
      · have hp1_eq5 : p 1 = 5 := by
          by_contra hne5
          have h1_ge7 : 7 ≤ p 1 := by
            have hpr := hp 1; by_contra! hlt; (interval_cases (p 1) <;> norm_num at hpr) <;> omega
          have h1' := abundancyIndex_prime_le_of_ge (hp 1) (by norm_num) h1_ge7
          have h2' := abundancyIndex_prime_le_of_ge (hp 2) (by norm_num) (h1_ge7.trans h12)
          have hm := mul_three_abundancyIndex_le 2 (p 1) (p 2)
            (by norm_num) (hp 1).ne_zero (hp 2).ne_zero
          rw [hI2] at hm
          have hm' := hm.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1' (by norm_num)) h2'
            (Nat.abundancyIndex_nonneg _) (by norm_num))
          norm_num at hm'; linarith
        rw [hp1_eq5] at h12 h2le hpnd ⊢
        have hp2_eq7 : p 2 = 7 := by
          by_contra hne7
          by_cases h2_eq5 : p 2 = 5
          · rw [h2_eq5] at hpnd; exact hpnd.not_deficient (by decide)
          · have h2_ge11 : 11 ≤ p 2 := by
              have hpr := hp 2; by_contra! hlt
              (interval_cases (p 2) <;> norm_num at hpr) <;> omega
            have hI5 : (5 : ℕ).abundancyIndex = 6 / 5 := by
              rw [Nat.abundancyIndex_eq_sigma_one_div, sigma_one_prime (by norm_num)]; norm_num
            have h2' := abundancyIndex_prime_le_of_ge (hp 2) (by norm_num) h2_ge11
            have hm := mul_three_abundancyIndex_le 2 5 (p 2)
              (by norm_num) (by norm_num) (hp 2).ne_zero
            rw [hI2, hI5] at hm
            have hm' := hm.trans (mul_le_mul_of_nonneg_left h2' (by norm_num))
            norm_num at hm'; linarith
        right; right; rw [hp2_eq7]
    · have hmk : ∀ (q : Fin 3 → ℕ), (∀ i, (q i).Prime) → Monotone q → (∏ i, q i) = n →
          n.PrimitiveNonDeficient →
          ∃ p : Fin 3 → ℕ, (∀ i, (p i).Prime) ∧ Monotone p ∧
            (1 : ℕ).greatestPrimeFactor ≤ p ⟨0, by omega⟩ ∧
            n = 1 * ∏ i, p i ∧ n.PrimitiveNonDeficient := fun q hq hm hpr hpnd ↦
        ⟨q, hq, hm, by simp, by simp [hpr], hpnd⟩
      rintro (rfl | rfl | rfl)
      · exact hmk ![2, 2, 5] (fun i ↦ by fin_cases i <;> norm_num)
          (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
          (by rw [Fin.prod_univ_three]; norm_num) (by rw [Nat.primitiveNonDeficient_iff]; decide)
      · exact hmk ![2, 2, 7] (fun i ↦ by fin_cases i <;> norm_num)
          (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
          (by rw [Fin.prod_univ_three]; norm_num) (by rw [Nat.primitiveNonDeficient_iff]; decide)
      · exact hmk ![2, 5, 7] (fun i ↦ by fin_cases i <;> norm_num)
          (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
          (by rw [Fin.prod_univ_three]; norm_num) (by rw [Nat.primitiveNonDeficient_iff]; decide)
  refine ⟨h1, h2, h3, fun n ↦ ?_⟩
  rw [h3 n]
  exact ⟨fun ⟨h, hab⟩ ↦ h.elim Or.inl fun h' ↦ h'.elim (fun h28 ↦ absurd (h28 ▸ hab) (by decide))
    Or.inr, fun h ↦ h.elim (fun h20 ↦ ⟨Or.inl h20, h20 ▸ by decide⟩)
      fun h70 ↦ ⟨Or.inr (Or.inr h70), h70 ▸ by decide⟩⟩

end PndnAlgorithm

end Papers.arxiv_1802_07178
