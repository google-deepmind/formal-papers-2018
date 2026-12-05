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

public import Papers.arxiv_1802_07178.OddSquareCert

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.ExactDivisor
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Primitive Weird Numbers with Odd Square Factors and `Ω` Lower Bounds

Theorem 4.7 (Section 1 & Section 4.2) and the `Ω₁, Ω₂, Ω₃, Ω_n` lower bounds (Section 5) of Amato,
Hasler, Melfi, and Parton, *Primitive abundant and weird numbers with many prime factors*,
`arXiv:1802.07178v2`, proved under standard Lean axioms.

## Main declarations

- Theorem 4.7: `no_primitiveWeird_odd_sq_of_cardFactors_lt_seven`,
  `no_primitiveWeird_two_odd_sq_of_cardFactors_eq_seven`,
  `no_primitiveWeird_odd_cube_of_cardFactors_eq_seven`.
- Minimal `Ω` bounds (Section 5, Open Question 5.1):
  `seven_le_cardFactors_of_primitiveWeird_one_odd_sq`,
  `eight_le_cardFactors_of_primitiveWeird_two_odd_sq`,
  `eight_le_cardFactors_of_primitiveWeird_odd_cube`,
  `eight_le_cardFactors_of_primitiveWeird_odd_sq_ge_two`,
  `isLeast_cardFactors_primitiveWeird_one_odd_sq`.

## Source correspondence

`main.tex` (`arXiv:1802.07178v2`, Section 1, Section 4.2, Section 5):
- Theorem 4.7 (unnumbered in Section 1, lines 156–159; numbered in Section 4.2, lines 965–968):
  `no_primitiveWeird_odd_sq_of_cardFactors_lt_seven`,
  `no_primitiveWeird_two_odd_sq_of_cardFactors_eq_seven`,
  `no_primitiveWeird_odd_cube_of_cardFactors_eq_seven`.
- Section 5 (Open Question 5.1, lines 980–982):
  `isLeast_cardFactors_primitiveWeird_one_odd_sq` ($\Omega_1 = 7$),
  `eight_le_cardFactors_of_primitiveWeird_two_odd_sq` ($8 \le \Omega_2$),
  `eight_le_cardFactors_of_primitiveWeird_odd_sq_ge_two` ($8 \le \Omega_n$ for $n \ge 2$),
  `eight_le_cardFactors_of_primitiveWeird_odd_cube`.
-/

public section
namespace Papers.arxiv_1802_07178
open Finset Nat
open scoped ArithmeticFunction.Omega ArithmeticFunction.sigma

private theorem oddSqCount_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) : oddSqCount (a * b) = oddSqCount a + oddSqCount b := by
  have hdisj := (Nat.disjoint_primeFactors ha hb).mpr hcop
  have hzb : ∀ p ∈ a.primeFactors, b.factorization p = 0 := fun p hp ↦
    Finsupp.notMem_support_iff.mp (support_factorization b ▸ Finset.disjoint_left.mp hdisj hp)
  have hza : ∀ p ∈ b.primeFactors, a.factorization p = 0 := fun p hp ↦
    Finsupp.notMem_support_iff.mp (support_factorization a ▸ Finset.disjoint_right.mp hdisj hp)
  simp only [oddSqCount_apply, primeFactors_mul ha hb, factorization_mul ha hb,
    Finsupp.add_apply, filter_union]
  rw [card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]; congr 1
  exacts [congrArg card (filter_congr fun p hp ↦ by simp [hzb p hp]),
    congrArg card (filter_congr fun p hp ↦ by simp [hza p hp])]
private theorem hasOddCube_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) : hasOddCube (a * b) ↔ hasOddCube a ∨ hasOddCube b := by
  have hdisj := (Nat.disjoint_primeFactors ha hb).mpr hcop
  have hzb : ∀ p ∈ a.primeFactors, b.factorization p = 0 := fun p hp ↦
    Finsupp.notMem_support_iff.mp (support_factorization b ▸ Finset.disjoint_left.mp hdisj hp)
  have hza : ∀ p ∈ b.primeFactors, a.factorization p = 0 := fun p hp ↦
    Finsupp.notMem_support_iff.mp (support_factorization a ▸ Finset.disjoint_right.mp hdisj hp)
  simp only [hasOddCube_iff, primeFactors_mul ha hb, mem_union, factorization_mul ha hb,
    Finsupp.add_apply]
  exact ⟨fun ⟨p, h, hp2, h3⟩ ↦
      h.elim (fun hpa ↦ Or.inl ⟨p, hpa, hp2, by have := hzb p hpa; omega⟩)
        (fun hpb ↦ Or.inr ⟨p, hpb, hp2, by have := hza p hpb; omega⟩),
    fun h ↦ h.elim (fun ⟨p, hpa, hp2, _⟩ ↦ ⟨p, Or.inl hpa, hp2, by omega⟩)
      (fun ⟨p, hpb, hp2, _⟩ ↦ ⟨p, Or.inr hpb, hp2, by omega⟩)⟩
private theorem two_mul_oddSqCount_le_cardFactors (n : ℕ) : 2 * oddSqCount n ≤ Ω n := by
  rw [oddSqCount_apply, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    support_factorization]
  calc 2 * (n.primeFactors.filter fun p ↦ 2 < p ∧ 2 ≤ n.factorization p).card
    _ = ∑ _p ∈ n.primeFactors.filter (fun p ↦ 2 < p ∧ 2 ≤ n.factorization p), 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ n.primeFactors.filter (fun p ↦ 2 < p ∧ 2 ≤ n.factorization p), n.factorization p :=
        Finset.sum_le_sum fun p hp ↦ (mem_filter.mp hp).2.2
    _ ≤ ∑ p ∈ n.primeFactors, n.factorization p := Finset.sum_le_sum_of_subset (filter_subset _ _)
private theorem three_le_cardFactors_of_hasOddCube {n : ℕ} (h : hasOddCube n) : 3 ≤ Ω n := by
  rcases hasOddCube_iff.mp h with ⟨p, hp, _, h3⟩
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, support_factorization]
  exact h3.trans (Finset.single_le_sum (f := n.factorization) (fun _ _ ↦ Nat.zero_le _) hp)
private theorem oddSqCount_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    oddSqCount (p ^ e) = if 2 < p ∧ 2 ≤ e then 1 else 0 := by
  rw [oddSqCount_apply, primeFactors_prime_pow (by omega) hp, hp.factorization_pow]
  simp only [Finset.filter_singleton, Finsupp.single_eq_same]; split_ifs <;> simp
private theorem hasOddCube_prime_pow_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    hasOddCube (p ^ e) ↔ 2 < p ∧ 3 ≤ e := by
  rw [hasOddCube_iff, primeFactors_prime_pow (by omega) hp, hp.factorization_pow]; simp
private theorem subsetSum_properDivisors_mul_prime {n q delta t : ℕ} (hq : q.Prime)
    (hcop : n.Coprime q) (ht : t ∈ n.properDivisors) (htle : q * t ≤ delta)
    (hsub : Nat.SubsetSum n.divisors (delta - q * t)) :
    Nat.SubsetSum (n * q).properDivisors delta := by
  have hn_pos : 0 < n := by
    have := Nat.pos_of_mem_properDivisors ht; have := (Nat.mem_properDivisors.mp ht).2; omega
  have hdiv_sub : n.divisors ⊆ (n * q).properDivisors := fun x hx ↦
    Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans (dvd_mul_right n q),
      (Nat.le_of_dvd hn_pos (Nat.mem_divisors.mp hx).1).trans_lt
        (lt_mul_of_one_lt_right hn_pos hq.one_lt)⟩
  rcases Nat.mem_properDivisors.mp ht with ⟨htd, htlt⟩
  have hqt_mem : q * t ∈ (n * q).properDivisors := Nat.mem_properDivisors.mpr
    ⟨mul_comm q t ▸ mul_dvd_mul_right htd q,
      mul_comm q t ▸ Nat.mul_lt_mul_of_pos_right htlt hq.pos⟩
  have hqt_not : q * t ∉ n.divisors := fun hm ↦
    (hq.coprime_iff_not_dvd.mp hcop.symm) ((dvd_mul_right q t).trans (Nat.mem_divisors.mp hm).1)
  obtain ⟨S, hS, hsum⟩ := Nat.subsetSum_iff.mp hsub
  exact Nat.subsetSum_iff.mpr ⟨insert (q * t) S, Finset.insert_subset hqt_mem (hS.trans hdiv_sub),
    by rw [Finset.sum_insert (fun hm ↦ hqt_not (hS hm)), hsum]; omega⟩
private theorem boundP_anti_bool {rem n s : ℕ} :
    ∀ {q p : ℕ}, 1 ≤ q → q ≤ p → boundP rem n s p = true → boundP rem n s q = true := by
  intro q p hq1 hqp hp; rw [boundP_def, decide_eq_true_eq] at hp ⊢
  have hpow := Nat.pow_le_pow_left (show p * (q - 1) ≤ q * (p - 1) by
    zify [hq1, show 1 ≤ p by omega]; nlinarith) rem
  rw [mul_pow, mul_pow] at hpow
  exact Nat.lt_of_mul_lt_mul_right ((show 2 * n * (q - 1) ^ rem * p ^ rem ≤
      2 * n * (p - 1) ^ rem * q ^ rem by
    calc 2 * n * (q - 1) ^ rem * p ^ rem = 2 * n * (p ^ rem * (q - 1) ^ rem) := by ring
      _ ≤ 2 * n * (q ^ rem * (p - 1) ^ rem) := Nat.mul_le_mul_left _ hpow
      _ = 2 * n * (p - 1) ^ rem * q ^ rem := by ring).trans_lt
    (by rw [mul_right_comm s]; exact Nat.mul_lt_mul_of_pos_right hp (pow_pos (by omega) rem)))
private theorem checkTree_two : checkTree false 1 1 2 0 false 0 [] = true := by decide
private theorem checkTree_three : checkTree false 1 1 3 0 false 0 [] = true := by decide
private theorem checkTree_four : checkTree false 1 1 4 0 false 0 [] = true := by decide
private theorem checkTree_five : checkTree false 1 1 5 0 false 0 [] = true := by decide +kernel
private theorem checkTree_six : checkTree false 1 1 6 0 false 0 [] = true := by decide +kernel
private theorem ct7_2_1_5_1 :
    checkTreeAux 5 true 10 18 5 0 false 5 [(5, 1), (2, 1)] = true := by decide +kernel
private theorem ct7_2_1_5_2 :
    checkTreeAux 5 true 50 93 4 1 false 5 [(5, 2), (2, 1)] = true := by decide +kernel
private theorem ct7_2_1_5_3 :
    checkTreeAux 5 true 250 468 3 1 true 5 [(5, 3), (2, 1)] = true := by decide +kernel
private theorem ct7_2_1_5_hi :
    (checkTreeAux 5 true 1250 2343 2 1 true 5 [(5, 4), (2, 1)] &&
      checkTreeAux 5 true 6250 11718 1 1 true 5 [(5, 5), (2, 1)]) = true := by decide
private theorem ct7_2_1_ge6 :
    checkTreeSlice (checkTreeAux 5 true) true 2 3 6 0 false [(2, 1)] 51 6 = true := by
  decide +kernel
private theorem ct7_2_1 : checkTreeAux 6 true 2 3 6 0 false 2 [(2, 1)] = true := by
  rw [checkTreeAux_of_two_le 5 true 2 3 6 0 false 2 [(2, 1)] (by omega) (Or.inl (by decide))
    (by decide),
    show max 8 (3 * 6 * 3 / (2 * 2 - 3) + 2) + 1 - (max 2 (3 / (2 * 2 - 3)) + 1) = 53 by omega,
    show max 2 (3 / (2 * 2 - 3)) + 1 = 4 by omega, checkTreeSlice_def]
  refine allWhile_of_forall (by norm_num) fun q hq4 hq57 hcond ↦ ?_
  rw [checkTreeSliceBody_def]
  by_cases h4 : q = 4
  · subst h4; simp only [show isPrimeBool 4 = false by decide, Bool.not_false, ↓reduceIte]
  · by_cases h5 : q = 5
    · subst h5; simp only [show isPrimeBool 5 = true by decide, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, show forceNat 5 = 5 by decide]
      refine (checkExps_eq_true_iff 5).mpr fun e he1 he5 ↦ ?_
      rcases (show e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · simpa [canFinish_def, forceNat_eq] using ct7_2_1_5_1
      · simpa [canFinish_def, forceNat_eq] using ct7_2_1_5_2
      · simpa [canFinish_def, forceNat_eq] using ct7_2_1_5_3
      · simpa [canFinish_def, forceNat_eq] using ((Bool.and_eq_true _ _).mp ct7_2_1_5_hi).1
      · simpa [canFinish_def, forceNat_eq] using ((Bool.and_eq_true _ _).mp ct7_2_1_5_hi).2
    · have hv := allWhile_visit 51 6 q ct7_2_1_ge6 (by omega) (by omega)
        fun r _ hr2 ↦ boundP_anti_bool (by omega) hr2 hcond
      rwa [checkTreeSliceBody_def] at hv
private theorem ct7_2_ge2 :
    (checkTreeAux 6 true 4 7 5 0 false 2 [(2, 2)] &&
      checkTreeAux 6 true 8 15 4 0 false 2 [(2, 3)] &&
      checkTreeAux 6 true 16 31 3 0 false 2 [(2, 4)]) = true := by decide +kernel
private theorem ct7_odd :
    checkTreeSlice (checkTreeAux 6 true) true 1 1 7 0 false [] 21 3 = true := by decide +kernel
private theorem checkTree_seven : checkTree true 1 1 7 0 false 0 [] = true := by
  rw [checkTree_def, checkTreeAux_of_two_le 6 true 1 1 7 0 false 0 [] (by omega)
    (Or.inr (by omega)) (by decide),
    show max 8 (3 * 7 * 1 / (2 * 1 - 1) + 2) + 1 - (max 0 (1 / (2 * 1 - 1)) + 1) = 22 by omega,
    show max 0 (1 / (2 * 1 - 1)) + 1 = 2 by omega, checkTreeSlice_def]
  refine allWhile_of_forall (by norm_num) fun q hq2 hq24 hcond ↦ ?_
  rw [checkTreeSliceBody_def]
  by_cases h2 : q = 2
  · subst h2; simp only [show isPrimeBool 2 = true by decide, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, show forceNat 2 = 2 by decide]
    refine (checkExps_eq_true_iff 6).mpr fun e he1 he6 ↦ ?_
    rcases (show e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [canFinish_def, forceNat_eq] using ct7_2_1
    · simpa [canFinish_def, forceNat_eq] using
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ct7_2_ge2).1).1
    · simpa [canFinish_def, forceNat_eq] using
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ct7_2_ge2).1).2
    · simpa [canFinish_def, forceNat_eq] using ((Bool.and_eq_true _ _).mp ct7_2_ge2).2
    · simp [canFinish_def]
    · simp [canFinish_def]
  · have hv := allWhile_visit 21 3 q ct7_odd (by omega) (by omega)
      fun r _ hr2 ↦ boundP_anti_bool (by omega) hr2 hcond
    rwa [checkTreeSliceBody_def] at hv
private theorem checkCoprimeLeaf_sound {facs : List (ℕ × ℕ)} {n s d lo hi q : ℕ}
    (hpr : ∀ pe ∈ facs, pe.1.Prime) (hnod : (facs.map Prod.fst).Nodup) (hn : facsProd facs = n)
    (hs : σ 1 n = s) (hd : 2 * n - s = d) (hm_def : n.Deficient) (hq : q.Prime)
    (hcop : n.Coprime q) (hlo : lo < q) (hhi : q ≤ hi) (hab : (n * q).Abundant)
    (hleaf : checkCoprimeLeaf facs n s d lo hi = true) : ¬ (n * q).Weird := by
  have hn_pos := hm_def.pos; have hs_lt := hs ▸ deficient_iff_sigma_one_lt_two_mul.mp hm_def
  have hd_pos : 0 < d := by omega
  have hdiv_sub : n.divisors ⊆ (n * q).properDivisors := fun x hx ↦
    Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans (dvd_mul_right n q),
      (Nat.le_of_dvd hn_pos (Nat.mem_divisors.mp hx).1).trans_lt
        (lt_mul_of_one_lt_right hn_pos hq.one_lt)⟩
  have hσ_nq : σ 1 (n * q) = s * (q + 1) := by
    rw [hcop.sigma_one_mul, hs, ArithmeticFunction.sigma_one_apply, hq.divisors,
      Finset.sum_pair hq.ne_one.symm, add_comm]
  have hab_lt := hσ_nq ▸ abundant_iff_two_mul_lt_sigma_one.mp hab
  have hdq_lt : d * q < s := by zify [hs_lt.le] at hd; zify at hab_lt ⊢; nlinarith
  set divs := sortNat (divisorsOfFacs facs)
  have hdivs_nod : divs.Nodup := (sortNat_perm _).nodup_iff.mpr (divisorsOfFacs_nodup hpr hnod)
  have hdivs_fin : divs.toFinset = n.divisors := by
    rw [perm_toFinset (sortNat_perm _), divisorsOfFacs_toFinset hpr hnod, hn]
  have hpdivs_sub : ∀ t ∈ divs.filter (· < n), t ∈ n.properDivisors := fun t ht ↦ by
    rw [List.mem_filter, decide_eq_true_eq] at ht
    exact Nat.mem_properDivisors.mpr
      ⟨(Nat.mem_divisors.mp (hdivs_fin ▸ List.mem_toFinset.mpr ht.1)).1, ht.2⟩
  rw [Nat.abundant_weird_iff_not_subsetSum_abundance hab, not_not,
    show σ 1 (n * q) - 2 * (n * q) = s - d * q by
      rw [hσ_nq]; zify [hab_lt.le, hdq_lt.le, hs_lt.le] at hd ⊢; nlinarith]
  change (if hi < lo + 1 then true else _) = true at hleaf
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hleaf; dsimp only at hleaf
  set directOk := if hi - lo ≤ 200 then
      allRange (fun q' ↦ if !isPrimeBool q' then true else
        let delta := s - d * q'
        hasSubFast 2 divs.reverse divs.reverse.sum delta ||
          (divs.filter (· < n)).any fun t ↦
            q' * t ≤ delta && hasSubFast 2 divs.reverse divs.reverse.sum (delta - q' * t))
        (lo + 1) (hi - lo) else false
  by_cases hdir : directOk = true
  · have hle200 : hi - lo ≤ 200 := by
      by_contra hgt; simp only [directOk, hgt, ↓reduceIte] at hdir; cases hdir
    simp only [directOk, hle200, ↓reduceIte] at hdir
    have hvisit := allRange_visit hdir (x := q) (by omega) (by omega)
    simp only [isPrimeBool_eq_true_iff.mpr hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_true] at hvisit
    have hrev_nod := List.nodup_reverse.mpr hdivs_nod
    have hrev_fin : divs.reverse.toFinset = n.divisors := by
      rw [perm_toFinset (List.reverse_perm _), hdivs_fin]
    rcases hvisit with h1 | h2
    · exact Nat.subsetSum_mono hdiv_sub (hrev_fin ▸ hasSubFast_sound 2 _ _ _ hrev_nod h1)
    · rcases List.any_eq_true.mp h2 with ⟨t, ht_mem, ht_ok⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at ht_ok
      exact subsetSum_properDivisors_mul_prime hq hcop (hpdivs_sub t ht_mem) ht_ok.1
        (hrev_fin ▸ hasSubFast_sound 2 _ _ _ hrev_nod ht_ok.2)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdir), Bool.or_eq_true] at hleaf
    set dmax := forceNat (s - d * (lo + 1)); have hdmax_eq := forceNat_eq (s - d * (lo + 1))
    set ivs := subsetIntervalsCap dmax divs
    have hivs_sound : ∀ x, inIntervals ivs x = true → Nat.SubsetSum n.divisors x := fun x hx ↦ by
      rcases inIntervals_iff.mp hx with ⟨ab, hab_mem, h1, h2⟩
      exact hdivs_fin ▸ subsetIntervalsCap_sound hdivs_nod hab_mem h1 h2
    rcases hleaf with hbulk | hgaps
    · rcases List.any_eq_true.mp hbulk with ⟨ab, hab_mem, hab_ok⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hab_ok
      exact Nat.subsetSum_mono hdiv_sub (hdivs_fin ▸ subsetIntervalsCap_sound hdivs_nod hab_mem
        (by have := Nat.mul_le_mul_left d hhi; omega)
        (by have := Nat.mul_le_mul_left d (show lo + 1 ≤ q by omega); omega))
    · rw [List.all_eq_true] at hgaps
      by_cases hmem_iv : inIntervals ivs (s - d * q) = true
      · exact Nat.subsetSum_mono hdiv_sub (hivs_sound _ hmem_iv)
      · have hle_dmax : s - d * q ≤ dmax := by
          have := Nat.mul_le_mul_left d (show lo + 1 ≤ q by omega); omega
        obtain ⟨g, hg_mem, hg1, hg2⟩ :
            ∃ g ∈ gapsUpTo dmax ivs, g.1 ≤ s - d * q ∧ s - d * q ≤ g.2 := by
          by_contra hno; push Not at hno
          exact hmem_iv (inIntervals_iff.mpr (exists_mem_of_not_in_gapsUpTo
            (subsetIntervalsCap_ne_nil hdivs_nod)
            (by rw [subsetIntervalsCap_head_fst hdivs_nod]; omega) hle_dmax
            fun g hg ⟨h1, h2⟩ ↦ lt_irrefl _ ((hno g hg h1).trans_le h2)))
        have hg_ok := hgaps g hg_mem
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hg_ok
        have hqLo : max (lo + 1) (if g.2 < s then (s - g.2 + d - 1) / d else 0) ≤ q := by
          refine max_le (by omega) ?_; split_ifs with hg2s
          · rw [Nat.div_le_iff_le_mul_add_pred hd_pos]; omega
          · omega
        have hqHi : q ≤ min hi ((s - g.1) / d) :=
          le_min hhi ((Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega))
        have hvisit := allRange_visit hg_ok hqLo (by have := hqLo.trans hqHi; omega)
        simp only [isPrimeBool_eq_true_iff.mpr hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true] at hvisit
        refine hvisit.elim (fun h1 ↦ absurd h1 hmem_iv) fun h2 ↦ ?_
        rcases List.any_eq_true.mp h2 with ⟨t, ht_mem, ht_ok⟩
        rw [Bool.and_eq_true, decide_eq_true_eq] at ht_ok
        exact subsetSum_properDivisors_mul_prime hq hcop (hpdivs_sub t ht_mem) ht_ok.1
          (hivs_sound _ ht_ok.2)
private theorem boundP_of_abundant_mul {rem n s k p : ℕ} (hn : 0 < n) (hs : σ 1 n = s)
    (hk : 1 < k) (hcop : n.Coprime k) (hab : (n * k).Abundant) (hrem : Ω k = rem)
    (hp2 : 2 ≤ p) (hmin : ∀ q ∈ k.primeFactors, p ≤ q) : boundP rem n s p = true := by
  rw [boundP_def, decide_eq_true_eq]
  have hp2_q : (2 : ℚ) ≤ (p : ℚ) := Nat.ofNat_le_cast.mpr hp2
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hk_lt : k.abundancyIndex < ((p : ℚ) / ((p : ℚ) - 1)) ^ rem := by
    rw [abundancyIndex_eq_prod_primeFactors (by omega)]
    have hprod_lt := Finset.prod_lt_prod_of_nonempty₀
      (fun q hq ↦ abundancyIndex_pos (pow_pos (prime_of_mem_primeFactors hq).pos _))
      (fun q hq ↦ by
        have hq_pr := prime_of_mem_primeFactors hq; have hqp : (p : ℚ) ≤ q := mod_cast hmin q hq
        have he := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization k ▸ hq))
        have hsig_lt : (q ^ k.factorization q).abundancyIndex < (q : ℚ) / (q - 1) := by
          rw [abundancyIndex_eq_sigma_one_div, Nat.cast_pow]
          exact sigma_one_prime_pow_div_lt_rat hq_pr _
        have hqp1_le : (q : ℚ) / (q - 1) ≤ (p : ℚ) / (p - 1) := by
          rw [div_le_div_iff₀ (by linarith) hp1_pos]; nlinarith
        exact hsig_lt.trans_le (hqp1_le.trans (by
          simpa using pow_le_pow_right₀ ((le_div_iff₀ hp1_pos).mpr (by linarith)) he)))
      (Nat.nonempty_primeFactors.mpr hk)
    rw [Finset.prod_pow_eq_pow_sum, show ∑ q ∈ k.primeFactors, k.factorization q = rem by
      rw [← hrem, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
        support_factorization]] at hprod_lt
    exact hprod_lt
  have h2_lt := abundant_iff_two_lt_abundancyIndex.mp hab
  rw [hcop.abundancyIndex_mul, abundancyIndex_eq_sigma_one_div n, hs] at h2_lt
  have hn_pos_q : (0 : ℚ) < n := mod_cast hn
  have hs_pos : (0 : ℚ) < s := hs ▸ mod_cast ArithmeticFunction.sigma_pos 1 n hn.ne'
  have hlt_q := h2_lt.trans (mul_lt_mul_of_pos_left hk_lt (div_pos hs_pos hn_pos_q))
  rw [div_pow, _root_.div_mul_div_comm, lt_div_iff₀ (mul_pos hn_pos_q (pow_pos hp1_pos rem))]
    at hlt_q
  exact_mod_cast (show ((2 * n * (p - 1) ^ rem : ℕ) : ℚ) < ((s * p ^ rem : ℕ) : ℚ) by
    push_cast; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith)
private theorem pow_succ_le_three_mul_pow {m k : ℕ} (hm : 7 ≤ m) (hk : k ≤ 6) :
    (m + 1) ^ k ≤ 3 * m ^ k := by
  have h2 := Nat.pow_le_pow_left (show (m + 1) * 7 ≤ 8 * m by omega) k
  rw [mul_pow, mul_pow] at h2
  have h3 : 8 ^ k ≤ 3 * 7 ^ k := by interval_cases k <;> norm_num
  exact Nat.le_of_mul_le_mul_right ((h2.trans (Nat.mul_le_mul_right _ h3)).trans_eq (by ring))
    (by positivity)
private theorem pow_succ_sub_pow_le (m r : ℕ) :
    (m + 1) ^ r - m ^ r ≤ r * (m + 1) ^ (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hle := Nat.pow_le_pow_left (show m ≤ m + 1 by omega) r
    have heq : (m + 1) ^ (r + 1) - m ^ (r + 1) = (m + 1) * ((m + 1) ^ r - m ^ r) + m ^ r := by
      rw [_root_.pow_succ', _root_.pow_succ', Nat.mul_sub_left_distrib]
      have := Nat.mul_le_mul_right (m ^ r) (show m ≤ m + 1 by omega)
      have := Nat.mul_le_mul_left (m + 1) hle
      have : (m + 1) * m ^ r - m * m ^ r = m ^ r := by ring_nf; omega
      omega
    rw [heq, Nat.add_sub_cancel]
    rcases r with _ | r'; · simp
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ ih) hle).trans_eq ?_
    rw [show r' + 1 - 1 = r' by omega, _root_.pow_succ']; ring
private theorem le_pMax_of_boundP {rem n s p : ℕ} (hrem1 : 1 ≤ rem) (hrem7 : rem ≤ 7)
    (hd : 0 < 2 * n - s) (hb : boundP rem n s p = true) :
    p ≤ max 8 (3 * rem * s / (2 * n - s) + 2) := by
  by_contra! hgt
  have hp9 := (le_max_left _ _).trans_lt hgt; have hp_div := (le_max_right _ _).trans_lt hgt
  set m := p - 1
  have hdm : 3 * rem * s < (2 * n - s) * m := by
    have := Nat.div_add_mod (3 * rem * s) (2 * n - s); have := Nat.mod_lt (3 * rem * s) hd
    have := Nat.mul_le_mul_left (2 * n - s) (show 3 * rem * s / (2 * n - s) + 1 ≤ m by omega)
    nlinarith
  have hdiff : p ^ rem - m ^ rem ≤ 3 * rem * m ^ (rem - 1) := by
    rw [← show m + 1 = p by omega]
    exact ((pow_succ_sub_pow_le m rem).trans (Nat.mul_le_mul_left _
      (pow_succ_le_three_mul_pow (by omega) (by omega)))).trans_eq (by ring)
  have hs_diff : s * (p ^ rem - m ^ rem) ≤ (2 * n - s) * m ^ rem := by
    calc s * (p ^ rem - m ^ rem) ≤ (3 * rem * s) * m ^ (rem - 1) :=
          (Nat.mul_le_mul_left _ hdiff).trans_eq (by ring)
      _ ≤ ((2 * n - s) * m) * m ^ (rem - 1) := Nat.mul_le_mul_right _ hdm.le
      _ = (2 * n - s) * m ^ rem := by
          conv_rhs => rw [show rem = (rem - 1) + 1 by omega, _root_.pow_succ']
          ring
  rw [boundP_def, decide_eq_true_eq] at hb
  zify [Nat.pow_le_pow_left (show m ≤ p by omega) rem, show s ≤ 2 * n by omega] at hs_diff
  zify at hb; nlinarith
private theorem foldl_max_lt {α : Type*} (f : α → ℕ) {p : ℕ} :
    ∀ (L : List α) (acc : ℕ), acc < p → (∀ a ∈ L, f a < p) →
      L.foldl (fun b a ↦ max b (f a)) acc < p
  | [], _, hacc, _ => hacc
  | a :: tl, acc, hacc, hall => foldl_max_lt f tl (max acc (f a))
      (max_lt hacc (hall a List.mem_cons_self)) fun b hb ↦ hall b (List.mem_cons_of_mem _ hb)
private theorem canFinish_of_okTarget (isSeven : Bool) {rem oddSq sqR : ℕ} {oddCu cuR : Bool}
    (hok : okTarget isSeven (oddSq + sqR) (oddCu || cuR) = true)
    (hsq : 2 * sqR ≤ rem) (hcu : cuR = true → 3 ≤ rem) :
    canFinish isSeven rem oddSq oddCu = true := by
  rw [okTarget_def] at hok; rw [canFinish_def]
  cases isSeven <;> cases oddCu <;> cases cuR <;>
    simp only [Bool.false_eq_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.or_true,
      ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok ⊢ <;>
    first | omega | (have := hcu rfl; omega)
private theorem outerGuard_of_canFinish (isSeven : Bool) {rem e oddSq sqP : ℕ} {oddCu cuP : Bool}
    (he1 : 1 ≤ e) (he_le : e ≤ rem - 1) (hsqP1 : sqP ≤ 1) (hsqP : sqP = 1 → 2 ≤ e)
    (hcuP : cuP = true → 3 ≤ e)
    (hcan : canFinish isSeven (rem - e) (oddSq + sqP) (oddCu || cuP) = true) :
    (canFinish isSeven (rem - 1) oddSq oddCu || (isSeven && oddSq == 0 && 4 ≤ rem)) = true := by
  rw [canFinish_def] at hcan ⊢
  cases isSeven <;> cases oddCu <;> cases cuP <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.true_or, Bool.false_or,
      Bool.or_true, Bool.true_and, Bool.false_and, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hcan ⊢
  · rcases (show sqP = 0 ∨ sqP = 1 by omega) with rfl | rfl <;> [omega; (have := hsqP rfl; omega)]
  · rcases (show sqP = 0 ∨ sqP = 1 by omega) with rfl | rfl <;> [omega; (have := hsqP rfl; omega)]
  · omega
  · omega
  · rcases (show sqP = 0 ∨ sqP = 1 by omega) with rfl | rfl <;> [omega; (have := hsqP rfl; omega)]
  · have := hcuP rfl; omega

private theorem checkTreeAux_complete (ps : List ℕ) :
    ∀ {fuel rem n s oddSq lastP : ℕ} {isSeven oddCu : Bool} {facs : List (ℕ × ℕ)} {k : ℕ},
      ps.Pairwise (· < ·) → ps.toFinset = k.primeFactors → 1 < k → n.Coprime k →
      (n * k).PrimitiveWeird → n.Deficient → (∀ pe ∈ facs, pe.1.Prime) →
      (facs.map Prod.fst).Nodup → (∀ pe ∈ facs, 1 ≤ pe.2) → (∀ pe ∈ facs, pe.1 ≤ lastP) →
      facsProd facs = n → σ 1 n = s → Ω k = rem → rem ≤ 7 → rem ≤ fuel →
      (∀ p ∈ ps, lastP < p) →
      okTarget isSeven (oddSq + oddSqCount k) (oddCu || decide (hasOddCube k)) = true →
      checkTreeAux fuel isSeven n s rem oddSq oddCu lastP facs = true → False := by
  induction ps with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ k _ hpf hk1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hne := Nat.nonempty_primeFactors.mpr hk1; rw [← hpf] at hne; simp at hne
  | cons p ps' ih =>
    intro fuel rem n s oddSq lastP isSeven oddCu facs k hpair hpf hk1 hcop hpw hm_def
      hpr hnod hexp hle_last hn hs hrem hrem7 hfuel hgt_last hok htree
    have hn_pos := hm_def.pos; have hs_lt := hs ▸ deficient_iff_sigma_one_lt_two_mul.mp hm_def
    set d := 2 * n - s with hd_eq; have hd_pos : 0 < d := by omega
    have hp_mem : p ∈ k.primeFactors := hpf ▸ List.mem_toFinset.mpr List.mem_cons_self
    have hp := prime_of_mem_primeFactors hp_mem; have hp_gt := hgt_last p List.mem_cons_self
    have hp_not_facs : p ∉ facs.map Prod.fst := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨pe, hpe, rfl⟩; exact absurd (hle_last pe hpe) (by omega)
    have hcop_np := hcop.coprime_dvd_right (dvd_of_mem_primeFactors hp_mem)
    set e := k.factorization p
    have he1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization k ▸ hp_mem))
    have hexact := TauCeti.Nat.isExactDivisor_primePow (N := k) (p := p)
    set r := k / p ^ e
    have hk_eq : p ^ e * r = k := Nat.mul_div_cancel' hexact.dvd; have hcop_pr := hexact.coprime
    have hr_pos : 0 < r := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hk_eq; omega
    have hrem_eq : e + Ω r = rem := by
      rw [← hrem, ← hk_eq,
        ArithmeticFunction.cardFactors_mul (pow_ne_zero e hp.ne_zero) hr_pos.ne',
        ArithmeticFunction.cardFactors_pow,
        ArithmeticFunction.cardFactors_apply_prime hp, mul_one]
    have hrem1 : 1 ≤ rem := by omega
    rcases fuel with _ | fuelRem; · omega
    have hpa_nk := primitiveAbundant_iff_primitiveNonDeficient_and_abundant.mpr
      ⟨hpw.primitiveNonDeficient, hpw.abundant⟩
    rw [List.pairwise_cons] at hpair
    have hr_pf : ps'.toFinset = r.primeFactors := by
      ext q; rw [List.mem_toFinset]
      have hq_cons : q ∈ p :: ps' ↔ q ∈ k.primeFactors := by rw [← List.mem_toFinset, hpf]
      rw [← hk_eq, primeFactors_mul (pow_ne_zero e hp.ne_zero) hr_pos.ne',
        primeFactors_prime_pow (by omega) hp, Finset.singleton_union, Finset.mem_insert]
        at hq_cons
      exact ⟨fun hq ↦ (hq_cons.mp (List.mem_cons_of_mem _ hq)).resolve_left (hpair.1 q hq).ne',
        fun hq ↦ (List.mem_cons.mp (hq_cons.mpr (Or.inr hq))).resolve_left fun heq ↦
          (hp.coprime_iff_not_dvd.mp (hcop_pr.coprime_dvd_left (dvd_pow_self p (by omega))))
            (@Eq.subst _ (fun x ↦ x ∣ r) _ _ heq (dvd_of_mem_primeFactors hq))⟩
    cases ps' with
    | nil =>
      have hr1 : r = 1 := by
        by_contra hne1; have hne := Nat.nonempty_primeFactors.mpr (show 1 < r by omega)
        rw [← hr_pf] at hne; simp at hne
      have hk_pe : k = p ^ rem := by
        rw [← hk_eq, hr1, mul_one, show e = rem by
          rw [hr1, ArithmeticFunction.cardFactors_one] at hrem_eq; omega]
      by_cases hrem_one : rem = 1
      · subst hrem_one; rw [pow_one] at hk_pe; rw [hk_pe] at hpw hpa_nk hok
        rw [show oddSqCount p = 0 by rw [← pow_one p, oddSqCount_prime_pow hp le_rfl]; simp,
          add_zero, show decide (hasOddCube p) = false by
            rw [decide_eq_false_iff_not, ← pow_one p, hasOddCube_prime_pow_iff hp le_rfl]; omega,
          Bool.or_false] at hok
        rw [checkTreeAux_one] at htree
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htree
        have hab_np := hpw.abundant
        have hab_lt : 2 * (n * p) < s * (p + 1) := by
          have := abundant_iff_two_mul_lt_sigma_one.mp hab_np
          rwa [hcop_np.sigma_one_mul, hs, ArithmeticFunction.sigma_one_apply, hp.divisors,
            Finset.sum_pair hp.ne_one.symm, add_comm] at this
        have hdp_lt : d * p < s := by zify [hs_lt.le] at hd_eq; zify at hab_lt ⊢; nlinarith
        have hp_lo : forceNat (facs.foldl (fun acc qa ↦
            let u := s / sigmaPrimePow qa.1 qa.2; max acc ((s - u) / (d + u))) lastP) < p := by
          rw [forceNat_eq]; refine foldl_max_lt _ facs lastP hp_gt fun qa hqa ↦ ?_
          obtain ⟨hq_mem, hq_fac⟩ := hn ▸ facs_mem_factorization facs hpr hnod hexp qa hqa
          have hq_pr := hpr qa hqa
          have hc_lt := (deficient_mul_prime_iff
            (deficient_div_of_dvd hm_def (dvd_of_mem_primeFactors hq_mem) hq_pr.pos) hp
            (hcop_np.coprime_dvd_left (Nat.div_dvd_of_dvd (dvd_of_mem_primeFactors hq_mem)))).mp
            (by
              rw [Nat.div_mul_right_comm (dvd_of_mem_primeFactors hq_mem)]
              exact (primitiveAbundant_iff_forall_prime_dvd_deficient.mp hpa_nk).2 qa.1 hq_pr
                ((dvd_of_mem_primeFactors hq_mem).trans (dvd_mul_right n p)))
          rw [center_div_prime_eq_int_form hq_mem, hq_fac, hs, ← sigmaPrimePow_eq hq_pr,
            show deficiency n = (d : ℤ) by rw [deficiency_def, hs]; omega,
            div_lt_iff₀ (by positivity)] at hc_lt
          have hnat_lt : s - s / sigmaPrimePow qa.1 qa.2 <
              p * (d + s / sigmaPrimePow qa.1 qa.2) := by
            exact_mod_cast hc_lt
          exact Nat.div_lt_of_lt_mul (by linarith)
        exact checkCoprimeLeaf_sound hpr hnod hn hs rfl hm_def hp hcop_np hp_lo
          ((Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega)) hab_np htree hpw.weird
      · have hrem2 : 2 ≤ rem := by omega
        rw [hk_pe] at hpw hpa_nk hok
        have hp_gt2 : 2 < p := by
          by_contra hle2; have hp2 : p = 2 := by have := hp.two_le; omega
          subst hp2; cases facs with
          | nil =>
            rw [facsProd_nil] at hn; subst hn; rw [one_mul] at hpw
            exact Nat.not_primitiveWeird_prime_pow prime_two hpw
          | cons pe _ =>
            have := (hpr pe List.mem_cons_self).two_le; have := hle_last pe List.mem_cons_self
            omega
        have hs_lt_dp : s < d * p := by
          have hlt_pow : p ^ (rem - 1) < p ^ rem := Nat.pow_lt_pow_right hp.one_lt (by omega)
          have hc1 := (deficient_mul_prime_pow_iff hm_def (by omega) hp hcop_np).mp
            (hpa_nk.deficient_of_mem_properDivisors (Nat.mem_properDivisors.mpr
              ⟨mul_dvd_mul_left n (pow_dvd_pow p (by omega)),
                Nat.mul_lt_mul_of_pos_left hlt_pow hn_pos⟩))
          have hle_sig : p ^ (rem - 2) ≤ σ 1 (p ^ (rem - 2)) :=
            ArithmeticFunction.sigma_one_apply _ ▸ Finset.single_le_sum (f := id)
              (fun _ _ ↦ Nat.zero_le _)
              (Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero _ hp.ne_zero⟩)
          have hsig_pos : (0 : ℚ) < σ 1 (p ^ (rem - 2)) :=
            mod_cast ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)
          have hpow_le : (p : ℚ) ^ (rem - 1) ≤ (p : ℚ) * (σ 1 (p ^ (rem - 2)) : ℚ) := by
            have hpow_eq : p ^ (rem - 1) = p * p ^ (rem - 2) := by
              conv_lhs => rw [show rem - 1 = (rem - 2) + 1 by omega, _root_.pow_succ']
            exact_mod_cast (hpow_eq ▸ Nat.mul_le_mul_left p hle_sig)
          have hc_lt_p : center n < p := hc1.trans_le ((div_le_iff₀ hsig_pos).mpr hpow_le)
          rw [center_eq_div_deficiency, hs, show deficiency n = (d : ℤ) by
            rw [deficiency_def, hs]; omega, div_lt_iff₀ (by positivity)] at hc_lt_p
          rw [mul_comm]; exact_mod_cast hc_lt_p
        have hdp1_lt : d * (p - 1) < s := by
          have hc2 := (abundant_mul_prime_pow_iff hm_def (by omega) hp hcop_np).mp hpa_nk.abundant
          have hsig_pos : (0 : ℚ) < σ 1 (p ^ (rem - 1)) :=
            mod_cast ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)
          have hmul_pred := Nat.mul_pred_sigma_one_prime_pow hp (rem - 1)
          rw [show rem - 1 + 1 = rem by omega] at hmul_pred
          have hlt_pow : (p - 1) * σ 1 (p ^ (rem - 1)) < p ^ rem := by
            have := pow_pos hp.pos rem; omega
          have hp1_lt_c : ((p - 1 : ℕ) : ℚ) < center n :=
            ((lt_div_iff₀ hsig_pos).mpr (mod_cast hlt_pow)).trans hc2
          rw [center_eq_div_deficiency, hs, show deficiency n = (d : ℤ) by
            rw [deficiency_def, hs]; omega, lt_div_iff₀ (by positivity)] at hp1_lt_c
          exact_mod_cast (show ((d * (p - 1) : ℕ) : ℚ) < ((s : ℕ) : ℚ) by
            push_cast at hp1_lt_c ⊢; linarith)
        have hp_eq_fin : s / d + 1 = p := by
          have := Nat.div_lt_of_lt_mul hs_lt_dp
          have := (Nat.le_div_iff_mul_le hd_pos).mpr (show (p - 1) * d ≤ s by linarith)
          omega
        rw [show oddSqCount (p ^ rem) = 1 by
            rw [oddSqCount_prime_pow hp (by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp_gt2, hrem2⟩ h)],
          decide_eq_decide.mpr ((hasOddCube_prime_pow_iff hp (by omega)).trans
            ⟨fun h ↦ h.2, fun h ↦ ⟨hp_gt2, h⟩⟩)] at hok
        exact checkTreeAux_final_sound hpr hnod hexp hn hs hm_def hrem2 hp hp_gt hp_gt2
          hp_eq_fin hp_not_facs hpa_nk hok htree hpw.weird
    | cons q ps'' =>
      have hq_mem_r : q ∈ r.primeFactors := hr_pf ▸ List.mem_toFinset.mpr List.mem_cons_self
      have hr_gt1 : 1 < r := (prime_of_mem_primeFactors hq_mem_r).one_lt.trans_le
        (Nat.le_of_dvd hr_pos (dvd_of_mem_primeFactors hq_mem_r))
      have homega_r_pos : 1 ≤ Ω r := Nat.pos_of_ne_zero fun h0 ↦ by
        rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h0 with
          h | h <;> omega
      have hrem2 : 2 ≤ rem := by omega
      have he_le : e ≤ rem - 1 := by omega
      have hpe_def : (n * p ^ e).Deficient :=
        hpa_nk.deficient_of_mem_properDivisors (Nat.mem_properDivisors.mpr
          ⟨by rw [← hk_eq, ← mul_assoc]; exact dvd_mul_right _ r,
            by rw [← hk_eq, ← mul_assoc]
               exact lt_mul_of_one_lt_right (mul_pos hn_pos (pow_pos hp.pos e)) hr_gt1⟩)
      have hnp_def : (n * p).Deficient := (show n * p ^ e / p ^ (e - 1) = n * p by
          refine Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _) ?_
          conv_lhs => rw [show e = (e - 1) + 1 by omega, _root_.pow_succ']
          ring) ▸
        deficient_div_of_dvd hpe_def (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) n)
          (pow_pos hp.pos _)
      have hs_lt_dp : s < d * p := by
        have hlt := deficient_iff_sigma_one_lt_two_mul.mp hnp_def
        rw [hcop_np.sigma_one_mul, hs, ArithmeticFunction.sigma_one_apply,
          hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm] at hlt
        zify [hs_lt.le] at hd_eq; zify at hlt ⊢; nlinarith
      have hpStart_le : max lastP (s / d) + 1 ≤ p := by
        have := Nat.div_lt_of_lt_mul hs_lt_dp; omega
      have hbound_k := boundP_of_abundant_mul hn_pos hs hk1 hcop hpw.abundant hrem hp.two_le
        fun x hx ↦ (List.mem_cons.mp (List.mem_toFinset.mp (hpf ▸ hx))).elim
          (fun h ↦ h.ge) fun hx' ↦ (hpair.1 x hx').le
      have hp_le_max : p ≤ max 8 (3 * rem * s / d + 2) := by
        rw [hd_eq]; exact le_pMax_of_boundP hrem1 hrem7 hd_pos hbound_k
      set newSq := oddSq + (if 2 < p && 2 ≤ e then 1 else 0)
      set newCu := oddCu || (2 < p && 3 ≤ e)
      have hok_r : okTarget isSeven (newSq + oddSqCount r)
          (newCu || decide (hasOddCube r)) = true := by
        have hsq_split : oddSqCount k = (if 2 < p && 2 ≤ e then 1 else 0) + oddSqCount r := by
          rw [← hk_eq, oddSqCount_mul_of_coprime (pow_ne_zero e hp.ne_zero) hr_pos.ne' hcop_pr,
            oddSqCount_prime_pow hp he1]; dsimp only [e]; congr 1; simp [Bool.and_eq_true]
        have hcu_split :
            decide (hasOddCube k) = ((2 < p && 3 ≤ e) || decide (hasOddCube r)) := by
          rw [← hk_eq]; refine Bool.eq_iff_iff.mpr ?_
          rw [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            decide_eq_true_eq, decide_eq_true_eq,
            hasOddCube_mul_of_coprime (pow_ne_zero e hp.ne_zero) hr_pos.ne' hcop_pr,
            hasOddCube_prime_pow_iff hp he1]
        rwa [← show oddSq + oddSqCount k = newSq + oddSqCount r by rw [hsq_split]; omega,
          ← show (oddCu || decide (hasOddCube k)) = (newCu || decide (hasOddCube r)) by
            rw [hcu_split]; exact (Bool.or_assoc _ _ _).symm]
      have hcan_r : canFinish isSeven (rem - e) newSq newCu = true := by
        rw [show rem - e = Ω r by omega]
        exact canFinish_of_okTarget isSeven hok_r
          (by have := two_mul_oddSqCount_le_cardFactors r; omega)
          (fun hcu ↦ by have := three_le_cardFactors_of_hasOddCube (of_decide_eq_true hcu); omega)
      have hguard := outerGuard_of_canFinish isSeven he1 he_le (by split_ifs <;> omega)
        (fun h1 ↦ by
          split_ifs at h1 with hc; exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2)
        (fun hcu ↦ of_decide_eq_true ((Bool.and_eq_true _ _).mp hcu).2) hcan_r
      have hslice := checkTreeSlice_of_checkTreeAux hrem2 htree hguard
      rw [checkTreeSlice_def, ← hd_eq] at hslice
      have hp_body := allWhile_visit _ _ p hslice hpStart_le (by omega)
        fun x hx1 hx2 ↦ boundP_anti_bool (by omega) hx2 hbound_k
      rw [checkTreeSliceBody_def] at hp_body
      simp only [isPrimeBool_eq_true_iff.mpr hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        forceNat_eq] at hp_body
      have he_body := (checkExps_eq_true_iff (rem - 1)).mp hp_body e he1 he_le
      have hdef_pe_lt : s * sigmaPrimePow p e < 2 * n * p ^ e := by
        have hlt := deficient_iff_sigma_one_lt_two_mul.mp hpe_def
        rw [(hcop_np.pow_right e).sigma_one_mul, hs, ← sigmaPrimePow_eq hp] at hlt; linarith
      change (if !canFinish isSeven (rem - e) newSq newCu then true
        else if !(s * sigmaPrimePow p e < 2 * n * p ^ e) then true
        else checkTreeAux fuelRem isSeven (n * p ^ e) (s * sigmaPrimePow p e)
          (rem - e) newSq newCu p ((p, e) :: facs)) = true at he_body
      simp only [hcan_r, hdef_pe_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        at he_body
      exact ih hpair.2 hr_pf hr_gt1
        (Nat.Coprime.mul_left (hcop.coprime_dvd_right (hk_eq ▸ dvd_mul_left r (p ^ e))) hcop_pr)
        ((show n * p ^ e * r = n * k by rw [mul_assoc, hk_eq]).symm ▸ hpw) hpe_def
        (fun pe hpe ↦ (List.mem_cons.mp hpe).elim (fun h ↦ h ▸ hp) (hpr pe))
        (List.nodup_cons.mpr ⟨hp_not_facs, hnod⟩)
        (fun pe hpe ↦ (List.mem_cons.mp hpe).elim (fun h ↦ h ▸ Nat.succ_le_of_lt he1) (hexp pe))
        (fun pe hpe ↦ (List.mem_cons.mp hpe).elim (fun h ↦ by rw [h])
          fun h ↦ (hle_last pe h).trans hp_gt.le)
        (by rw [facsProd_cons, hn, mul_comm])
        (by rw [(hcop_np.pow_right e).sigma_one_mul, hs, ← sigmaPrimePow_eq hp])
        (by omega) (by omega) (by omega) hpair.1 hok_r he_body

private theorem not_primitiveWeird_of_checkTree {m w : ℕ} {isSeven : Bool} (hw7 : w ≤ 7)
    (hm_omega : Ω m = w) (hok : okTarget isSeven (oddSqCount m) (decide (hasOddCube m)) = true)
    (htree : checkTree isSeven 1 1 w 0 false 0 [] = true) : ¬ m.PrimitiveWeird := fun hpw ↦ by
  have hm1 : 1 < m := lt_of_le_of_ne hpw.pos fun h ↦ absurd (h ▸ hpw) Nat.not_primitiveWeird_one
  rw [checkTree_def] at htree
  exact checkTreeAux_complete (m.primeFactors.sort (· ≤ ·))
    (m.primeFactors.sortedLT_sort).pairwise (m.primeFactors.sort_toFinset (· ≤ ·))
    hm1 (Nat.coprime_one_left m) (by simpa using hpw) (by decide : (1 : ℕ).Deficient)
    (by simp) (by simp) (by simp) (by simp) facsProd_nil (by simp) hm_omega hw7 le_rfl
    (fun p hp ↦ (prime_of_mem_primeFactors ((m.primeFactors.mem_sort (· ≤ ·)).mp hp)).pos)
    (by simpa using hok) htree

/-- No primitive weird number `m` with `Ω(m) < 7` has an odd prime factor of multiplicity ≥ 2. -/
theorem no_primitiveWeird_odd_sq_of_cardFactors_lt_seven (m : ℕ) (hΩ : Ω m < 7)
    (hsq : 1 ≤ oddSqCount m) : ¬ m.PrimitiveWeird := by
  have h2le := two_mul_oddSqCount_le_cardFactors m
  have hok : okTarget false (oddSqCount m) (decide (hasOddCube m)) = true := by
    rw [okTarget_def]; simpa [decide_eq_true_eq] using hsq
  rcases (show Ω m = 2 ∨ Ω m = 3 ∨ Ω m = 4 ∨ Ω m = 5 ∨ Ω m = 6 by omega) with
    hw | hw | hw | hw | hw
  exacts [not_primitiveWeird_of_checkTree (by omega) hw hok checkTree_two,
    not_primitiveWeird_of_checkTree (by omega) hw hok checkTree_three,
    not_primitiveWeird_of_checkTree (by omega) hw hok checkTree_four,
    not_primitiveWeird_of_checkTree (by omega) hw hok checkTree_five,
    not_primitiveWeird_of_checkTree (by omega) hw hok checkTree_six]

/-- No primitive weird number `m` with `Ω(m) = 7` has two or more odd prime factors of
multiplicity `≥ 2`. -/
theorem no_primitiveWeird_two_odd_sq_of_cardFactors_eq_seven (m : ℕ) (hΩ : Ω m = 7)
    (hsq : 2 ≤ oddSqCount m) : ¬ m.PrimitiveWeird :=
  not_primitiveWeird_of_checkTree le_rfl hΩ
    (by rw [okTarget_def]; simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr hsq) checkTree_seven

/-- No primitive weird number `m` with `Ω(m) = 7` has an odd prime factor of multiplicity ≥ 3. -/
theorem no_primitiveWeird_odd_cube_of_cardFactors_eq_seven (m : ℕ) (hΩ : Ω m = 7)
    (hcu : hasOddCube m) : ¬ m.PrimitiveWeird :=
  not_primitiveWeird_of_checkTree le_rfl hΩ
    (by rw [okTarget_def]; simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl hcu) checkTree_seven

/-- Any primitive weird number with at least one odd prime factor of multiplicity `≥ 2` satisfies
`7 ≤ Ω(m)`. -/
theorem seven_le_cardFactors_of_primitiveWeird_one_odd_sq {m : ℕ} (hm : m.PrimitiveWeird)
    (hsq : 1 ≤ oddSqCount m) : 7 ≤ Ω m := by
  by_contra! hlt; exact no_primitiveWeird_odd_sq_of_cardFactors_lt_seven m hlt hsq hm

/-- Any primitive weird number with at least two odd prime factors of multiplicity `≥ 2` satisfies
`8 ≤ Ω(m)`. -/
theorem eight_le_cardFactors_of_primitiveWeird_two_odd_sq {m : ℕ} (hm : m.PrimitiveWeird)
    (hsq : 2 ≤ oddSqCount m) : 8 ≤ Ω m := by
  have := seven_le_cardFactors_of_primitiveWeird_one_odd_sq hm (by omega)
  by_contra! hlt; exact no_primitiveWeird_two_odd_sq_of_cardFactors_eq_seven m (by omega) hsq hm

/-- Any primitive weird number with an odd prime factor of multiplicity `≥ 3` satisfies
`8 ≤ Ω(m)`. -/
theorem eight_le_cardFactors_of_primitiveWeird_odd_cube {m : ℕ} (hm : m.PrimitiveWeird)
    (hcu : hasOddCube m) : 8 ≤ Ω m := by
  rcases hasOddCube_iff.mp hcu with ⟨p, hp, hp2, h3⟩
  have := seven_le_cardFactors_of_primitiveWeird_one_odd_sq hm
    (oddSqCount_apply m ▸ Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp2, by omega⟩⟩)
  by_contra! hlt; exact no_primitiveWeird_odd_cube_of_cardFactors_eq_seven m (by omega) hcu hm

/-- For every `n ≥ 2`, any primitive weird number with `oddSqCount m = n` satisfies `8 ≤ Ω(m)`. -/
theorem eight_le_cardFactors_of_primitiveWeird_odd_sq_ge_two {n m : ℕ} (hn : 2 ≤ n)
    (hm : m.PrimitiveWeird) (hsq : oddSqCount m = n) : 8 ≤ Ω m :=
  eight_le_cardFactors_of_primitiveWeird_two_odd_sq hm (by omega)

private theorem facsProd_stats :
    ∀ L : List (ℕ × ℕ), (∀ pe ∈ L, pe.1.Prime) → (L.map Prod.fst).Nodup →
      (∀ pe ∈ L, 1 ≤ pe.2) →
      σ 1 (facsProd L) = (L.map fun pe ↦ sigmaPrimePow pe.1 pe.2).prod ∧
        Ω (facsProd L) = (L.map Prod.snd).sum ∧
        oddSqCount (facsProd L) = (L.filter fun pe ↦ 2 < pe.1 && 2 ≤ pe.2).length
  | [], _, _, _ => by simp [oddSqCount_apply]
  | (p, e) :: tl, hpr, hnod, hexp => by
    simp only [List.map_cons, List.nodup_cons] at hnod
    have hp := hpr (p, e) List.mem_cons_self; have he := hexp (p, e) List.mem_cons_self
    have htl_pr : ∀ pe ∈ tl, pe.1.Prime := fun pe hpe ↦ hpr pe (List.mem_cons_of_mem _ hpe)
    have htl_pos := facsProd_pos tl htl_pr
    have hcop := (prime_coprime_facsProd hp tl htl_pr hnod.1).pow_left e
    obtain ⟨hsig, homega, hsq⟩ := facsProd_stats tl htl_pr hnod.2
      fun pe hpe ↦ hexp pe (List.mem_cons_of_mem _ hpe)
    refine ⟨by rw [facsProd_cons, hcop.sigma_one_mul, ← sigmaPrimePow_eq hp, List.map_cons,
        List.prod_cons, hsig],
      by rw [facsProd_cons, ArithmeticFunction.cardFactors_mul (pow_ne_zero e hp.ne_zero)
          htl_pos.ne', ArithmeticFunction.cardFactors_pow,
          ArithmeticFunction.cardFactors_apply_prime hp, mul_one, List.map_cons, List.sum_cons,
          homega], ?_⟩
    rw [facsProd_cons, oddSqCount_mul_of_coprime (pow_ne_zero e hp.ne_zero) htl_pos.ne' hcop,
      oddSqCount_prime_pow hp he, hsq, List.filter_cons]
    by_cases hc : 2 < p ∧ 2 ≤ e <;> simp [hc, add_comm]

private theorem prime_mem_of_dvd_facsProd {p : ℕ} (hp : p.Prime) :
    ∀ L : List (ℕ × ℕ), (∀ pe ∈ L, pe.1.Prime) → p ∣ facsProd L → p ∈ L.map Prod.fst
  | [], _, hdvd => absurd hdvd hp.not_dvd_one
  | (q, e) :: tl, hpr, hdvd => by
    rcases hp.dvd_mul.mp hdvd with hqe | htl
    · exact List.mem_cons.mpr (Or.inl
        ((prime_dvd_prime_iff_eq hp (hpr (q, e) List.mem_cons_self)).mp (hp.dvd_of_dvd_pow hqe)))
    · exact List.mem_cons_of_mem _ (prime_mem_of_dvd_facsProd hp tl
        (fun pe hpe ↦ hpr pe (List.mem_cons_of_mem _ hpe)) htl)

/-- `Ω₁ = 7` is the least `Ω(m)` among primitive weird numbers `m` with `oddSqCount m = 1`
(witnessed by `2² · 13² · 19 · 383 · 23203 = 114141404156`). -/
theorem isLeast_cardFactors_primitiveWeird_one_odd_sq :
    IsLeast {k : ℕ | ∃ m : ℕ, m.PrimitiveWeird ∧ oddSqCount m = 1 ∧ Ω m = k} 7 := by
  set L₀ : List (ℕ × ℕ) := [(23203, 1), (383, 1), (19, 1), (13, 2), (2, 2)]
  have hpr_p : ∀ p ∈ ([23203, 383, 19, 13, 2] : List ℕ), p.Prime := fun p hp ↦
    isPrimeBool_eq_true_iff.mp (by revert p hp; decide)
  have hL₀_pr : ∀ pe ∈ L₀, pe.1.Prime := fun pe hpe ↦ hpr_p pe.1 (by revert pe hpe; decide)
  obtain ⟨hσ₀, hΩ₀, hsq₀⟩ := facsProd_stats L₀ hL₀_pr (by decide) (by decide)
  have hm_eq : (114141404156 : ℕ) = facsProd L₀ := by decide
  have hσm : σ 1 114141404156 = 228282808320 := hm_eq ▸ hσ₀.trans (by decide)
  have hab : (114141404156 : ℕ).Abundant := by rw [abundant_iff_two_mul_lt_sigma_one, hσm]; decide
  have hq (p : ℕ) (L : List (ℕ × ℕ)) (h0 : 114141404156 / p = facsProd L)
      (h1 : ∀ pe ∈ L, pe.1 ∈ ([23203, 383, 19, 13, 2] : List ℕ)) (h2 : (L.map Prod.fst).Nodup)
      (h3 : ∀ pe ∈ L, 1 ≤ pe.2)
      (hlt : (L.map fun pe ↦ sigmaPrimePow pe.1 pe.2).prod < 2 * facsProd L) :
      (114141404156 / p).Deficient :=
    h0 ▸ deficient_iff_sigma_one_lt_two_mul.mpr
      ((facsProd_stats L (fun pe hpe ↦ hpr_p pe.1 (h1 pe hpe)) h2 h3).1 ▸ hlt)
  have hpa : PrimitiveAbundant 114141404156 := by
    refine primitiveAbundant_of_forall_prime_dvd_deficient hab fun p hp hpm ↦ ?_
    have hp_mem := prime_mem_of_dvd_facsProd hp L₀ hL₀_pr (hm_eq ▸ hpm)
    rcases (show p = 23203 ∨ p = 383 ∨ p = 19 ∨ p = 13 ∨ p = 2 by
        simpa [L₀] using hp_mem) with rfl | rfl | rfl | rfl | rfl
    exacts [hq 23203 [(383, 1), (19, 1), (13, 2), (2, 2)] (by decide) (by decide) (by decide)
        (by decide) (by decide),
      hq 383 [(23203, 1), (19, 1), (13, 2), (2, 2)] (by decide) (by decide) (by decide)
        (by decide) (by decide),
      hq 19 [(23203, 1), (383, 1), (13, 2), (2, 2)] (by decide) (by decide) (by decide)
        (by decide) (by decide),
      hq 13 [(23203, 1), (383, 1), (19, 1), (13, 1), (2, 2)] (by decide) (by decide) (by decide)
        (by decide) (by decide),
      hq 2 [(23203, 1), (383, 1), (19, 1), (13, 2), (2, 1)] (by decide) (by decide) (by decide)
        (by decide) (by decide)]
  refine ⟨⟨114141404156, ?_, hm_eq ▸ hsq₀.trans (by decide), hm_eq ▸ hΩ₀.trans (by decide)⟩,
    fun k ⟨m, hm, hsq, hΩ⟩ ↦ hΩ ▸ seven_le_cardFactors_of_primitiveWeird_one_odd_sq hm (by omega)⟩
  refine Nat.primitiveWeird_iff_weird_and_primitiveNonDeficient.mpr
    ⟨(Nat.abundant_weird_iff_not_subsetSum_abundance hab).mpr ?_, hpa.primitiveNonDeficient⟩
  rw [hσm, (by decide : 228282808320 - 2 * 114141404156 = 8)]; rintro hsub
  obtain ⟨S, hS, hsum⟩ := Nat.subsetSum_iff.mp hsub
  have hS_sub : S ⊆ {1, 2, 4} := fun d hd ↦ by
    have hle8 : d ≤ 8 := hsum ▸ Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
    have hd_dvd := (Nat.mem_properDivisors.mp (hS hd)).1
    have hpos := Nat.pos_of_mem_properDivisors (hS hd)
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | exact absurd hd_dvd (by decide)
  have hle7 : ∑ x ∈ S, x ≤ ∑ x ∈ ({1, 2, 4} : Finset ℕ), x := Finset.sum_le_sum_of_subset hS_sub
  have h7 : ∑ x ∈ ({1, 2, 4} : Finset ℕ), x = 7 := by decide
  omega
end Papers.arxiv_1802_07178
