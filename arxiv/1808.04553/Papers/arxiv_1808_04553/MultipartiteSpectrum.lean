module

/- Source paper attribution (adapted work):
Title: Spectral bounds for non-uniform hypergraphs using weighted clique expansion
Authors: Ashwin Guha, Ambedkar Dukkipati
Source: https://arxiv.org/abs/1808.04553 (arXiv:1808.04553v1, 2018-08-14)
Copyright: Copyright © 2018 Ashwin Guha and Ambedkar Dukkipati
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty: Provided without warranties (see CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or licensors is implied. -/

public import Papers.arxiv_1808_04553.MultipartiteBasic

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Complete `k`-Partite Hypergraph Spectrum and `5`-Partition Example

This module completes the formalization of Proposition 2.2 and the accompanying `5`-partition
example from Section 2 (lines 125–141) of Guha and Dukkipati (`arXiv:1808.04553v1`), proving the
full characteristic polynomial factorization, real splitting of `completeMultipartitePoly`, root
multiset, zero-eigenvalue multiplicity `1`, and explicit `5`-partition evaluation.

## Main declarations

- **Spectrum (`Proposition 2.2`)**: `completeMultipartitePoly_splits`,
  `zero_notMem_completeMultipartitePoly_roots`,
  `completeMultipartite_cliqueLapMatrix_charpoly_prod_erase`,
  `completeMultipartite_cliqueLapMatrix_charpoly`, `completeMultipartite_cliqueLapMatrix_roots`,
  `completeMultipartite_cliqueLapMatrix_count_zero`.
- **Section 2, `5`-partition example**: `completeMultipartite_five_poly_eq`,
  `completeMultipartite_five_roots`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 2:
  - Lines 125–131 (Prop. 2.2): `completeMultipartitePoly_splits`,
    `completeMultipartite_cliqueLapMatrix_charpoly`, `completeMultipartite_cliqueLapMatrix_roots`,
    `completeMultipartite_cliqueLapMatrix_count_zero`.
  - Lines 134–141 (`5`-partition example): `completeMultipartite_five_poly_eq`,
    `completeMultipartite_five_roots`.

## Implementation notes

- **Multipartite nonempty-part guard and summation notation**: Proposition 2.2 requires `2 ≤ k` and
  `∀ i, 1 ≤ p i` (nonempty parts), under which `(∏ j, p j) / p i` agrees with `∏ j ≠ i, p j`. In
  the coefficient formula `A_i` (line 130), at `i = k - 2` the exponent `k - 2 - i` is `0`,
  matching the `-4 (∑ abcd) X^3` term in the `5`-partition example.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_1808_04553

section MultipartiteSpectrum

private lemma prod_X_sub_C_eq_powerset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)) =
      ∑ t ∈ s.powerset,
        (-1 : ℝ[X]) ^ t.card * Polynomial.C (∏ i ∈ t, f i) * Polynomial.X ^ (s.card - t.card) := by
  classical
  rw [Finset.prod_congr rfl fun _ _ ↦ sub_eq_neg_add _ _, Finset.prod_add]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hprod_neg : ∏ i ∈ t, (-Polynomial.C (f i)) =
      (-1 : ℝ[X]) ^ t.card * Polynomial.C (∏ i ∈ t, f i) := by
    rw [show (fun i ↦ -Polynomial.C (f i)) = fun i ↦ (-1 : ℝ[X]) * Polynomial.C (f i) from
      funext fun _ ↦ neg_eq_neg_one_mul _, Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  rw [hprod_neg, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]

private lemma prod_erase_prod_eq_pow_mul_compl {k : ℕ} (a : Fin k → ℝ) (t : Finset (Fin k))
    (ht : 1 ≤ t.card) :
    ∏ j ∈ t, (∏ r ∈ Finset.univ.erase j, a r) =
      (∏ r : Fin k, a r) ^ (t.card - 1) * ∏ r ∈ Finset.univ \ t, a r := by
  have h1 : ∀ j : Fin k, ∏ r ∈ Finset.univ.erase j, a r =
      ∏ r : Fin k, (if j = r then 1 else a r) := fun j ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ if j = r then 1 else a r) (Finset.mem_univ j)]
    simp only [↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun r hr ↦ (ite_eq_right_iff.mpr fun h ↦
      absurd h.symm (Finset.mem_erase.mp hr).1).symm
  simp_rw [h1]; rw [Finset.prod_comm]
  have hinner : ∀ r : Fin k, ∏ j ∈ t, (if j = r then 1 else a r) =
      a r ^ (t.card - 1) * (if r ∈ t then 1 else a r) := fun r ↦ by
    by_cases hr : r ∈ t
    · rw [← Finset.mul_prod_erase t (fun j ↦ if j = r then 1 else a r) hr]
      simp only [hr, ↓reduceIte, mul_one, one_mul]
      rw [Finset.prod_congr rfl (fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1),
        Finset.prod_const, Finset.card_erase_of_mem hr]
    · simp only [hr, ↓reduceIte]
      rw [Finset.prod_congr rfl (fun j hj ↦ ite_eq_right fun h ↦ by subst h; exact hr hj),
        Finset.prod_const, ← pow_succ, Nat.sub_add_cancel ht]
  simp_rw [hinner, Finset.prod_mul_distrib, ← Finset.prod_pow]
  congr 1; rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]

private lemma sum_univ_powerset_erase {k : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin k → Finset (Fin k) → M) :
    ∑ i : Fin k, ∑ u ∈ (Finset.univ.erase i).powerset, g i u =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ i ∈ t, g i (t.erase i) := by
  have h1 : ∀ i : Fin k, ∑ u ∈ (Finset.univ.erase i).powerset, g i u =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset, if i ∈ t then g i (t.erase i) else 0 :=
    fun i ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ ↦ insert i u)
        (fun u hu ↦ by rw [Finset.mem_powerset, Finset.subset_erase] at hu; simp [hu.2])
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          rw [Finset.mem_powerset, Finset.subset_erase] at hu₁ hu₂
          simpa [Finset.erase_insert hu₁.2, Finset.erase_insert hu₂.2] using
            congrArg (fun s ↦ s.erase i) h)
        (fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at ht
          exact ⟨t.erase i, Finset.mem_powerset.mpr
            (Finset.subset_erase.mpr ⟨Finset.subset_univ _, Finset.notMem_erase i t⟩),
            Finset.insert_erase ht⟩)
        (fun u hu ↦ by
          rw [Finset.mem_powerset, Finset.subset_erase] at hu; rw [Finset.erase_insert hu.2])
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma sum_powersetCard_compl_eq {k m : ℕ} (hm : m ≤ k) (f : Fin k → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard m, ∏ r ∈ Finset.univ \ t, f r =
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - m), ∏ r ∈ s, f r := by
  refine Finset.sum_bij (fun t _ ↦ Finset.univ \ t)
    (fun t ht ↦ by
      rw [Finset.mem_powersetCard] at ht ⊢
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, ht.2]⟩)
    (fun t₁ _ t₂ _ h ↦ by
      have h' := congrArg (fun u : Finset (Fin k) ↦ Finset.univ \ u) h
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ t₁),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ t₂)] using h')
    (fun s hs ↦ by
      rw [Finset.mem_powersetCard] at hs
      refine ⟨Finset.univ \ s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hs.2]; omega)
    (fun _ _ ↦ rfl)

private lemma det_quotient_term_eq {k : ℕ} (p : Fin k → ℕ) (t : Finset (Fin k)) :
    let P : Fin k → ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (p j : ℝ)
    (-1 : ℝ[X]) ^ t.card * Polynomial.C (∏ i ∈ t, (k : ℝ) * P i) *
        Polynomial.X ^ ((Finset.univ : Finset (Fin k)).card - t.card) +
      ∑ i ∈ t, Polynomial.C (P i) *
        ((-1 : ℝ[X]) ^ (t.erase i).card * Polynomial.C (∏ j ∈ t.erase i, (k : ℝ) * P j) *
          Polynomial.X ^ ((Finset.univ.erase i).card - (t.erase i).card)) =
      if t.card = 0 then Polynomial.X ^ k else if t.card = k then 0
      else (-1 : ℝ[X]) ^ t.card * Polynomial.C (((k - t.card : ℕ) : ℝ) * (k : ℝ) ^ (t.card - 1) *
          (∏ r : Fin k, (p r : ℝ)) ^ (t.card - 1) * ∏ r ∈ Finset.univ \ t, (p r : ℝ)) *
          Polynomial.X ^ (k - t.card) := by
  intro P; rcases Nat.eq_zero_or_pos t.card with ht0 | htpos
  · obtain rfl : t = ∅ := Finset.card_eq_zero.mp ht0; simp
  · have htle : t.card ≤ k := by simpa using Finset.card_le_univ t
    have hsum_erase :
        ∑ i ∈ t, Polynomial.C (P i) *
            ((-1 : ℝ[X]) ^ (t.erase i).card * Polynomial.C (∏ j ∈ t.erase i, (k : ℝ) * P j) *
              Polynomial.X ^ ((Finset.univ.erase i).card - (t.erase i).card)) =
          (t.card : ℝ[X]) * (-1 : ℝ[X]) ^ (t.card - 1) *
            Polynomial.C ((k : ℝ) ^ (t.card - 1) * ∏ j ∈ t, P j) * Polynomial.X ^ (k - t.card) := by
      have hcongr : ∀ i ∈ t, Polynomial.C (P i) *
            ((-1 : ℝ[X]) ^ (t.erase i).card * Polynomial.C (∏ j ∈ t.erase i, (k : ℝ) * P j) *
              Polynomial.X ^ ((Finset.univ.erase i).card - (t.erase i).card)) =
          (-1 : ℝ[X]) ^ (t.card - 1) * Polynomial.C ((k : ℝ) ^ (t.card - 1) * ∏ j ∈ t, P j) *
            Polynomial.X ^ (k - t.card) := fun i hi ↦ by
        rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, show k - 1 - (t.card - 1) = k - t.card by omega,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hi]
        have hP : P i * ∏ j ∈ t.erase i, P j = ∏ j ∈ t, P j := Finset.mul_prod_erase t P hi
        simp only [map_mul]; rw [← hP]; simp only [map_mul]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; ring
    rw [ite_eq_right htpos.ne', hsum_erase, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_const]
    have hpk : (k : ℝ) ^ t.card = (k : ℝ) * (k : ℝ) ^ (t.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel htpos]
    have hpn : (-1 : ℝ[X]) ^ t.card = (-1 : ℝ[X]) * (-1 : ℝ[X]) ^ (t.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel htpos]
    by_cases htk : t.card = k
    · rw [hpk, hpn]; simp only [htk, ↓reduceIte, map_mul, map_natCast]; ring
    · rw [ite_eq_right htk]
      have hP_prod := prod_erase_prod_eq_pow_mul_compl (fun r ↦ (p r : ℝ)) t htpos
      rw [hpk, Nat.cast_sub htle,
        mul_assoc (((k : ℝ) - (t.card : ℝ)) * (k : ℝ) ^ (t.card - 1)), ← hP_prod]
      have hsign : (-1 : ℝ[X]) ^ t.card * ((k : ℝ[X]) - (t.card : ℝ[X])) =
          (-1 : ℝ[X]) ^ t.card * (k : ℝ[X]) + (t.card : ℝ[X]) * (-1 : ℝ[X]) ^ (t.card - 1) := by
        rw [hpn]; ring
      have hfactor : (-1 : ℝ[X]) ^ t.card * Polynomial.C ((k : ℝ) * (k : ℝ) ^ (t.card - 1) *
            ∏ j ∈ t, P j) * Polynomial.X ^ (k - t.card) +
          (t.card : ℝ[X]) * (-1 : ℝ[X]) ^ (t.card - 1) *
            Polynomial.C ((k : ℝ) ^ (t.card - 1) * ∏ j ∈ t, P j) * Polynomial.X ^ (k - t.card) =
          (-1 : ℝ[X]) ^ t.card * ((k : ℝ[X]) - (t.card : ℝ[X])) *
            Polynomial.C ((k : ℝ) ^ (t.card - 1)) * Polynomial.C (∏ j ∈ t, P j) *
            Polynomial.X ^ (k - t.card) := by
        rw [hsign]; simp only [map_mul, map_natCast]; ring
      rw [hfactor]; simp only [map_mul, map_sub, map_natCast]; ring

private lemma det_completeMultipartiteQuotient_eq {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ) :
    let P : Fin k → ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (p j : ℝ)
    (∏ i : Fin k, (Polynomial.X - Polynomial.C ((k : ℝ) * P i))) +
        ∑ i : Fin k, Polynomial.C (P i) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C ((k : ℝ) * P j)) =
      Polynomial.X * completeMultipartitePoly p := by
  intro P
  let T : ℕ → ℝ[X] := fun m ↦
    if m = 0 then Polynomial.X ^ k else if m = k then 0
    else ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard m, (-1 : ℝ[X]) ^ m *
      Polynomial.C (((k - m : ℕ) : ℝ) * (k : ℝ) ^ (m - 1) *
        (∏ r : Fin k, (p r : ℝ)) ^ (m - 1) * ∏ r ∈ Finset.univ \ t, (p r : ℝ)) *
      Polynomial.X ^ (k - m)
  rw [prod_X_sub_C_eq_powerset]; simp_rw [prod_X_sub_C_eq_powerset, Finset.mul_sum]
  rw [sum_univ_powerset_erase (fun i u ↦ Polynomial.C (P i) * ((-1 : ℝ[X]) ^ u.card *
        Polynomial.C (∏ j ∈ u, (k : ℝ) * P j) *
        Polynomial.X ^ ((Finset.univ.erase i).card - u.card))),
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ ↦ det_quotient_term_eq p t,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := Finset.card)
      (fun t _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ t)))]
  have hfib : ∀ m ∈ Finset.range (k + 1),
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun t ↦ t.card = m),
          (if t.card = 0 then Polynomial.X ^ k else if t.card = k then 0
           else (-1 : ℝ[X]) ^ t.card * Polynomial.C (((k - t.card : ℕ) : ℝ) *
             (k : ℝ) ^ (t.card - 1) * (∏ r : Fin k, (p r : ℝ)) ^ (t.card - 1) *
             ∏ r ∈ Finset.univ \ t, (p r : ℝ)) * Polynomial.X ^ (k - t.card)) = T m := fun m _ ↦ by
    rw [← Finset.powersetCard_eq_filter]; dsimp only [T]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hmk : m = k
      · rw [hmk]; simp only [show k ≠ 0 by omega, ↓reduceIte]
        exact Finset.sum_eq_zero fun t ht ↦ by
          simp [(Finset.mem_powersetCard.mp ht).2, show k ≠ 0 by omega]
      · simp only [hm0, hmk, ↓reduceIte]
        exact Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.mem_powersetCard.mp ht).2, hm0, hmk]
  rw [Finset.sum_congr rfl hfib, Finset.sum_range_succ,
    congrArg Finset.range (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm, Finset.sum_range_succ']
  simp only [↓reduceIte, show k ≠ 0 by omega, Nat.succ_ne_zero, add_zero]
  rw [add_comm _ (Polynomial.X ^ k)]
  have hcomp_sum : ∑ m ∈ Finset.range (k - 1), (if m + 1 = k then 0
      else ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard (m + 1),
        (-1 : ℝ[X]) ^ (m + 1) * Polynomial.C (((k - (m + 1) : ℕ) : ℝ) *
          (k : ℝ) ^ (m + 1 - 1) * (∏ r : Fin k, (p r : ℝ)) ^ (m + 1 - 1) *
          ∏ r ∈ Finset.univ \ t, (p r : ℝ)) * Polynomial.X ^ (k - (m + 1))) =
      Polynomial.X * ∑ i : Fin (k - 1),
        (-1 : ℝ) ^ (k - 1 - i.1) • Polynomial.C (completeMultipartiteCoeff p i.1) *
          Polynomial.X ^ i.1 := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Fintype.sum_equiv (Fin.revPerm (n := k - 1)) _ _ fun i ↦ ?_
    have hi_ne : i.1 + 1 ≠ k := by have := i.isLt; omega
    simp only [Fin.revPerm_apply, Fin.val_rev, hi_ne, ↓reduceIte]
    have hrev1 : k - 1 - (i.1 + 1) + 1 = k - (i.1 + 1) := by have := i.isLt; omega
    have hrev2 : k - 1 - (k - 1 - (i.1 + 1)) = i.1 + 1 := by have := i.isLt; omega
    have hrev3 : k - 2 - (k - 1 - (i.1 + 1)) = i.1 := by have := i.isLt; omega
    have hbij := sum_powersetCard_compl_eq (m := i.1 + 1) (by have := i.isLt; omega)
      (fun r ↦ (p r : ℝ))
    rw [← hrev1] at hbij
    rw [completeMultipartiteCoeff_def, ← hbij]
    have hterm : ∀ t ∈ (Finset.univ : Finset (Fin k)).powersetCard (i.1 + 1),
        (-1 : ℝ[X]) ^ (i.1 + 1) * Polynomial.C (((k - (i.1 + 1) : ℕ) : ℝ) *
          (k : ℝ) ^ (i.1 + 1 - 1) * (∏ r : Fin k, (p r : ℝ)) ^ (i.1 + 1 - 1) *
          ∏ r ∈ Finset.univ \ t, (p r : ℝ)) * Polynomial.X ^ (k - (i.1 + 1)) =
        (Polynomial.X * ((-1 : ℝ) ^ (k - 1 - (k - 1 - (i.1 + 1))) •
          Polynomial.C (((k - 1 - (i.1 + 1) + 1 : ℕ) : ℝ) *
            (k : ℝ) ^ (k - 2 - (k - 1 - (i.1 + 1))) *
            (∏ r : Fin k, (p r : ℝ)) ^ (k - 2 - (k - 1 - (i.1 + 1)))) *
          Polynomial.X ^ (k - 1 - (i.1 + 1)))) *
          Polynomial.C (∏ r ∈ Finset.univ \ t, (p r : ℝ)) :=
      fun t _ ↦ by
        rw [hrev1, hrev2, hrev3, show i.1 + 1 - 1 = i.1 from rfl,
          show Polynomial.X ^ (k - (i.1 + 1)) = Polynomial.X * Polynomial.X ^ (k - 1 - (i.1 + 1)) by
            rw [← pow_succ', show k - 1 - (i.1 + 1) + 1 = k - (i.1 + 1) by have := i.isLt; omega],
          Algebra.smul_def, Polynomial.algebraMap_eq]
        simp only [map_mul, map_pow, map_neg, map_one]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum]
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]; ring
  rw [hcomp_sum, show Polynomial.X ^ k = Polynomial.X * Polynomial.X ^ (k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)], ← mul_add, ← completeMultipartitePoly_def]

private def completeMultipartiteQuotient {k : ℕ} (p : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.shiftedBlockEquitableQuotient p
    (fun i : Fin k ↦ ((k - 1 : ℕ) : ℝ) * ∏ j ∈ Finset.univ.erase i, (p j : ℝ))
    0 (Matrix.of fun i j : Fin k ↦ -(∏ r ∈ Finset.univ \ {i, j}, (p r : ℝ)))

private lemma charpoly_completeMultipartiteQuotient_eq {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℕ) :
    (completeMultipartiteQuotient p).charpoly = Polynomial.X * completeMultipartitePoly p := by
  let P : Fin k → ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (p j : ℝ)
  have hQ_apply : ∀ i j : Fin k, completeMultipartiteQuotient p i j =
      if i = j then ((k - 1 : ℕ) : ℝ) * P i else -P i := fun i j ↦ by
    rw [completeMultipartiteQuotient, Matrix.shiftedBlockEquitableQuotient_apply]
    split_ifs with hij
    · simp [P]
    · simp only [Matrix.of_apply, mul_neg, neg_inj, P]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r ↦ (p r : ℝ)) hj]
      congr 2; ext r; simp [Finset.mem_erase, Finset.mem_sdiff, and_comm]
  have hcm : (completeMultipartiteQuotient p).charmatrix =
      Matrix.diagonal (fun i : Fin k ↦ Polynomial.X - Polynomial.C ((k : ℝ) * P i)) +
        Matrix.vecMulVec (fun i : Fin k ↦ Polynomial.C (P i)) (fun _ : Fin k ↦ (1 : ℝ[X])) := by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j
    · subst hij; rw [Matrix.charmatrix_apply_eq, hQ_apply i i, Matrix.add_apply,
        Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, mul_one]
      simp only [↓reduceIte, map_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
        map_sub, map_one, map_natCast]
      ring
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, hQ_apply i j, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply, mul_one, zero_add]
      simp only [hij, ↓reduceIte, map_neg, neg_neg]
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal_add_vecMulVec_prod_erase]
  simp only [mul_one]; exact det_completeMultipartiteQuotient_eq hk p

/-- For `2 ≤ k` and nonempty parts (`∀ i, 1 ≤ p i`), the Laplacian characteristic polynomial of
`completeMultipartite p` factors in product-erase form as
`X * completeMultipartitePoly p * ∏ i, (X - C ((k - 1) * ∏ j ≠ i, p j)) ^ (p i - 1)`. -/
theorem completeMultipartite_cliqueLapMatrix_charpoly_prod_erase {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i) :
    (cliqueLapMatrix (completeMultipartite p) ℝ).charpoly =
      Polynomial.X * completeMultipartitePoly p * ∏ i : Fin k, (Polynomial.X -
        Polynomial.C (((k - 1 : ℕ) : ℝ) * ∏ j ∈ Finset.univ.erase i, (p j : ℝ))) ^ (p i - 1) := by
  rw [completeMultipartite_cliqueLapMatrix_eq_shiftedBlockEquitableMatrix,
    Matrix.charpoly_shiftedBlockEquitableMatrix p hp]
  change (completeMultipartiteQuotient p).charpoly * _ = _
  rw [charpoly_completeMultipartiteQuotient_eq hk p]; simp only [Pi.zero_apply, sub_zero]

/-- For `2 ≤ k` and nonempty parts (`∀ i, 1 ≤ p i`), the Laplacian characteristic polynomial of
`completeMultipartite p` factors as
`X * completeMultipartitePoly p * ∏ i, (X - C ((k - 1) * (∏ j, p j) / p i)) ^ (p i - 1)`. -/
theorem completeMultipartite_cliqueLapMatrix_charpoly {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    (cliqueLapMatrix (completeMultipartite p) ℝ).charpoly =
      Polynomial.X * completeMultipartitePoly p * ∏ i : Fin k, (Polynomial.X -
        Polynomial.C (((k - 1 : ℕ) : ℝ) * (∏ j : Fin k, (p j : ℝ)) / (p i : ℝ))) ^ (p i - 1) := by
  rw [completeMultipartite_cliqueLapMatrix_charpoly_prod_erase hk hp]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpi : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp i; omega)
  have hprod : (∏ j : Fin k, (p j : ℝ)) / (p i : ℝ) = ∏ j ∈ Finset.univ.erase i, (p j : ℝ) := by
    rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ (p j : ℝ)) (Finset.mem_univ i),
      mul_div_cancel_right₀ _ hpi]
  rw [mul_div_assoc, hprod]

/-- For `2 ≤ k` and nonempty parts (`∀ i, 1 ≤ p i`), `completeMultipartitePoly p` splits
completely over `ℝ`. -/
theorem completeMultipartitePoly_splits {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) : (completeMultipartitePoly p).Splits := by
  have hb : (Matrix.of fun i j : Fin k ↦ -(∏ r ∈ Finset.univ \ {i, j}, (p r : ℝ))).IsSymm := by
    ext i j; simp [Finset.pair_comm]
  have hsplits := Matrix.splits_charpoly_shiftedBlockEquitableQuotient p hp
    (fun i : Fin k ↦ ((k - 1 : ℕ) : ℝ) * ∏ j ∈ Finset.univ.erase i, (p j : ℝ)) 0 hb
  change (completeMultipartiteQuotient p).charpoly.Splits at hsplits
  rw [charpoly_completeMultipartiteQuotient_eq hk p] at hsplits
  exact Polynomial.Splits.of_dvd hsplits
    (mul_ne_zero Polynomial.X_ne_zero (completeMultipartitePoly_monic p).ne_zero) (dvd_mul_left _ _)

/-- For `2 ≤ k` and nonempty parts (`∀ i, 1 ≤ p i`), `0` is not a root of
`completeMultipartitePoly p`. -/
theorem zero_notMem_completeMultipartitePoly_roots {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) : (0 : ℝ) ∉ (completeMultipartitePoly p).roots := by
  intro hmem
  have hroot : (completeMultipartitePoly p).eval 0 = 0 :=
    ((Polynomial.mem_roots (completeMultipartitePoly_monic p).ne_zero).mp hmem).eq_zero
  rw [completeMultipartitePoly_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega), zero_add, ← Polynomial.coe_evalRingHom, map_sum] at hroot
  simp only [Polynomial.coe_evalRingHom] at hroot
  have hsum : ∑ i : Fin (k - 1), ((-1 : ℝ) ^ (k - 1 - i.1) •
      Polynomial.C (completeMultipartiteCoeff p i.1) * Polynomial.X ^ i.1).eval 0 =
      (-1 : ℝ) ^ (k - 1) * completeMultipartiteCoeff p 0 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hi; simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at hroot
  have hc0 : completeMultipartiteCoeff p 0 = 0 :=
    (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ (by norm_num))
  have hpos_sum : 0 < ∑ j : Fin k, (p j : ℝ) :=
    Finset.sum_pos (fun j _ ↦ Nat.cast_pos.mpr (hp j)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpos_prod : 0 < ∏ j : Fin k, (p j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hp j)
  have hpos_k : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < completeMultipartiteCoeff p 0 := by
    rw [completeMultipartiteCoeff_def, Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]; positivity
  linarith

/-- For `2 ≤ k` and nonempty parts (`∀ i, 1 ≤ p i`), the Laplacian eigenvalues of
`completeMultipartite p` consist of `0` (multiplicity `1`), the `k - 1` real roots of
`completeMultipartitePoly p`, and `(k - 1) * (∏ j, p j) / p i` (multiplicity `p i - 1`) for each
`i : Fin k`. -/
theorem completeMultipartite_cliqueLapMatrix_roots {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    (cliqueLapMatrix (completeMultipartite p) ℝ).charpoly.roots =
      {0} + (completeMultipartitePoly p).roots + ∑ i : Fin k, Multiset.replicate (p i - 1)
        (((k - 1 : ℕ) : ℝ) * (∏ j : Fin k, (p j : ℝ)) / (p i : ℝ)) := by
  let L : Fin k → ℝ[X] := fun i ↦
    Polynomial.X - Polynomial.C (((k - 1 : ℕ) : ℝ) * (∏ j : Fin k, (p j : ℝ)) / (p i : ℝ))
  have hprod_monic : (∏ i : Fin k, L i ^ (p i - 1)).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _
  have hXpoly : (Polynomial.X * completeMultipartitePoly p) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (completeMultipartitePoly_monic p).ne_zero
  rw [completeMultipartite_cliqueLapMatrix_charpoly hk hp,
    Polynomial.roots_mul (mul_ne_zero hXpoly hprod_monic.ne_zero),
    Polynomial.roots_mul hXpoly, Polynomial.roots_X,
    Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      ((Polynomial.monic_X_sub_C _).pow _).ne_zero)]
  congr 1; simp [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]; rfl

/-- In `completeMultipartite p` (`2 ≤ k`, `∀ i, 1 ≤ p i`), the eigenvalue `0` has algebraic
multiplicity `1`. -/
theorem completeMultipartite_cliqueLapMatrix_count_zero {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    (cliqueLapMatrix (completeMultipartite p) ℝ).charpoly.roots.count 0 = 1 := by
  rw [completeMultipartite_cliqueLapMatrix_roots hk hp, Multiset.count_add, Multiset.count_add,
    Multiset.count_singleton_self,
    Multiset.count_eq_zero.mpr (zero_notMem_completeMultipartitePoly_roots hk hp), add_zero]
  have hsum0 : (∑ i : Fin k, Multiset.replicate (p i - 1)
      (((k - 1 : ℕ) : ℝ) * (∏ j : Fin k, (p j : ℝ)) / (p i : ℝ))).count 0 = 0 := by
    rw [Multiset.count_eq_zero]; rintro hmem
    rcases Multiset.mem_sum.mp hmem with ⟨i, -, hi⟩
    have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod : 0 < ∏ j : Fin k, (p j : ℝ) := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hp j)
    have hpi : (0 : ℝ) < (p i : ℝ) := Nat.cast_pos.mpr (hp i)
    have hval_pos :
        0 < ((k - 1 : ℕ) : ℝ) * (∏ j : Fin k, (p j : ℝ)) / (p i : ℝ) := by positivity
    linarith [(Multiset.mem_replicate.mp hi).2, hval_pos]
  rw [hsum0, add_zero]

private lemma sum_prod_fin_five_powersetCard_one (p : Fin 5 → ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 1, ∏ j ∈ s, p j =
      p 0 + p 1 + p 2 + p 3 + p 4 := by
  rw [Finset.powersetCard_one, Finset.sum_map]; simp [Fin.sum_univ_five]

private lemma sum_powersetCard_eq_list {k m : ℕ} (L : List (List (Fin k)))
    (hsub : ∀ l ∈ L, l.Nodup) (hL : (L.map List.toFinset).Nodup)
    (heq : (Finset.univ : Finset (Fin k)).powersetCard m = (L.map List.toFinset).toFinset)
    (f : Fin k → ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard m, ∏ j ∈ s, f j =
      (L.map fun l ↦ (l.map f).prod).sum := by
  rw [heq, List.sum_toFinset _ hL, List.map_map]
  congr 1
  exact List.map_congr_left fun l hl ↦ List.prod_toFinset f (hsub l hl)

private lemma sum_prod_fin_five_powersetCard_two (p : Fin 5 → ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, ∏ j ∈ s, p j =
      p 0 * p 1 + p 0 * p 2 + p 0 * p 3 + p 0 * p 4 + p 1 * p 2 + p 1 * p 3 +
        p 1 * p 4 + p 2 * p 3 + p 2 * p 4 + p 3 * p 4 := by
  rw [sum_powersetCard_eq_list
    [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]
    (by decide) (by decide) (by decide) p]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil]
  ring

private lemma sum_prod_fin_five_powersetCard_three (p : Fin 5 → ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ j ∈ s, p j =
      p 0 * p 1 * p 2 + p 0 * p 1 * p 3 + p 0 * p 1 * p 4 + p 0 * p 2 * p 3 +
        p 0 * p 2 * p 4 + p 0 * p 3 * p 4 + p 1 * p 2 * p 3 + p 1 * p 2 * p 4 +
        p 1 * p 3 * p 4 + p 2 * p 3 * p 4 := by
  rw [sum_powersetCard_eq_list
    [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 2, 3], [0, 2, 4],
     [0, 3, 4], [1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]]
    (by decide) (by decide) (by decide) p]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil]
  ring

private lemma sum_prod_fin_five_powersetCard_four (p : Fin 5 → ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4, ∏ j ∈ s, p j =
      p 0 * p 1 * p 2 * p 3 + p 0 * p 1 * p 2 * p 4 + p 0 * p 1 * p 3 * p 4 +
        p 0 * p 2 * p 3 * p 4 + p 1 * p 2 * p 3 * p 4 := by
  rw [sum_powersetCard_eq_list
    [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4]]
    (by decide) (by decide) (by decide) p]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil]
  ring

/-- For part sizes `a, b, c, d, e`, `completeMultipartitePoly ![a, b, c, d, e]` evaluates to
`X^4 - 4 (∑ abcd) X^3 + 3 * 5 (abcde)(∑ abc) X^2 - 2 * 5^2 (abcde)^2 (∑ ab) X +
1 * 5^3 (abcde)^3 (∑ a)`. -/
theorem completeMultipartite_five_poly_eq (a b c d e : ℕ) :
    completeMultipartitePoly ![a, b, c, d, e] =
      Polynomial.X ^ 4 -
        Polynomial.C (4 * ((a : ℝ) * b * c * d + a * b * c * e + a * b * d * e +
          a * c * d * e + b * c * d * e)) * Polynomial.X ^ 3 +
        Polynomial.C (3 * 5 * ((a : ℝ) * b * c * d * e) *
          ((a : ℝ) * b * c + a * b * d + a * b * e + a * c * d + a * c * e + a * d * e +
            b * c * d + b * c * e + b * d * e + c * d * e)) * Polynomial.X ^ 2 -
        Polynomial.C (2 * 5 ^ 2 * ((a : ℝ) * b * c * d * e) ^ 2 *
          ((a : ℝ) * b + a * c + a * d + a * e + b * c + b * d + b * e + c * d + c * e +
            d * e)) * Polynomial.X +
        Polynomial.C (1 * 5 ^ 3 * ((a : ℝ) * b * c * d * e) ^ 3 *
          ((a : ℝ) + b + c + d + e)) := by
  let q : Fin 5 → ℝ := fun j ↦ ((![a, b, c, d, e] : Fin 5 → ℕ) j : ℝ)
  have hprod : ∏ j : Fin 5, q j = (a : ℝ) * b * c * d * e := by
    rw [Fin.prod_univ_five]; simp [q]
  rw [completeMultipartitePoly_def, show (5 - 1 : ℕ) = 4 by rfl, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_zero, pow_one, mul_one,
    Algebra.smul_def, Polynomial.algebraMap_eq, map_pow, map_neg, map_one,
    completeMultipartiteCoeff_def]
  change Polynomial.X ^ 4 + _ = _
  rw [show ∏ j : Fin 5, ((![a, b, c, d, e] : Fin 5 → ℕ) j : ℝ) = ∏ j : Fin 5, q j from rfl, hprod,
    show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num only
  rw [sum_prod_fin_five_powersetCard_one q, sum_prod_fin_five_powersetCard_two q,
    sum_prod_fin_five_powersetCard_three q, sum_prod_fin_five_powersetCard_four q]
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

/-- For nonempty part sizes `a, b, c, d, e`, the Laplacian spectrum of
`completeMultipartite ![a, b, c, d, e]` consists of `0` (multiplicity `1`), the four roots of
`completeMultipartitePoly ![a, b, c, d, e]`, `4abcd` (multiplicity `e - 1`), `4abce`
(multiplicity `d - 1`), `4abde` (multiplicity `c - 1`), `4acde` (multiplicity `b - 1`), and
`4bcde` (multiplicity `a - 1`). -/
theorem completeMultipartite_five_roots {a b c d e : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    (cliqueLapMatrix (completeMultipartite ![a, b, c, d, e]) ℝ).charpoly.roots =
      {0} + (completeMultipartitePoly ![a, b, c, d, e]).roots +
        Multiset.replicate (e - 1) (4 * (a : ℝ) * b * c * d) +
        Multiset.replicate (d - 1) (4 * (a : ℝ) * b * c * e) +
        Multiset.replicate (c - 1) (4 * (a : ℝ) * b * d * e) +
        Multiset.replicate (b - 1) (4 * (a : ℝ) * c * d * e) +
        Multiset.replicate (a - 1) (4 * (b : ℝ) * c * d * e) := by
  have hp : ∀ i : Fin 5, 1 ≤ (![a, b, c, d, e] : Fin 5 → ℕ) i := fun i ↦ by
    fin_cases i <;> assumption
  rw [completeMultipartite_cliqueLapMatrix_roots (by omega) hp, Fin.sum_univ_five,
    Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.reduceSub,
    Nat.cast_ofNat]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 4 * ((a : ℝ) * b * c * d * e) / a = 4 * b * c * d * e by field_simp,
    show 4 * ((a : ℝ) * b * c * d * e) / b = 4 * a * c * d * e by field_simp,
    show 4 * ((a : ℝ) * b * c * d * e) / c = 4 * a * b * d * e by field_simp,
    show 4 * ((a : ℝ) * b * c * d * e) / d = 4 * a * b * c * e by field_simp,
    show 4 * ((a : ℝ) * b * c * d * e) / e = 4 * a * b * c * d by field_simp]
  abel

end MultipartiteSpectrum

end Papers.arxiv_1808_04553
