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

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_1802_07178.OddSquarePatterns
public import Papers.arxiv_1802_07178.WeirdWitnesses

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weird Numbers, Index Sequences, and Open Questions

This module formalizes Section 4.1 (characterizations of primitive weird numbers, abundance
subset-sum criterion, and index sequences) and Section 5 (open questions, certified existence
witnesses, and combined `Ω₁`/`Ω₂`/`Ω_n` bounds) of Amato, Hasler, Melfi, and Parton, *Primitive
abundant and weird numbers with many prime factors*, `arXiv:1802.07178v2`.

## Main declarations

- Section 4.1 characterizations:
  `Papers.arxiv_1802_07178.primitiveWeird_iff_weird_and_primitiveAbundant`,
  `Papers.arxiv_1802_07178.abundant_weird_iff_not_subsetSum_abundance_toNat`.
- Index sequences (Definition 4.4): `Papers.arxiv_1802_07178.IndexEntry`,
  `Papers.arxiv_1802_07178.IndexSeq`, `Papers.arxiv_1802_07178.nthPrimeGt`,
  `Papers.arxiv_1802_07178.nthPrimeLt`, `Papers.arxiv_1802_07178.primeAtCenter`,
  `Papers.arxiv_1802_07178.indexPrime`, `Papers.arxiv_1802_07178.evalIndexStep`,
  `Papers.arxiv_1802_07178.evalIndexSeq`, `Papers.arxiv_1802_07178.indexSeq`,
  `Papers.arxiv_1802_07178.evalIndexSeq_indexSeq`, `Papers.arxiv_1802_07178.IsIndexSeqFor`,
  `Papers.arxiv_1802_07178.evalIndexSeq_w_ex6`, `Papers.arxiv_1802_07178.isIndexSeqFor_w_ex6`.
- Conjectures and Section 5 open questions:
  `Papers.arxiv_1802_07178.countOddSquarePrimeFactors`,
  `Papers.arxiv_1802_07178.countOddSquarePrimeFactors_eq_oddSqCount`,
  `Papers.arxiv_1802_07178.HasOddCubeOrHigher`,
  `Papers.arxiv_1802_07178.hasOddCubeOrHigher_iff_hasOddCube`,
  `Papers.arxiv_1802_07178.MinimalOmegaOfOddSquarePWN`,
  `Papers.arxiv_1802_07178.minimalOmegaOfOddSquarePWN_one_w_t5_1`,
  `Papers.arxiv_1802_07178.omega_two_primitiveWeird_bounds`,
  `Papers.arxiv_1802_07178.cardFactors_ge_eight_of_oddSq_ge_two`,
  `Papers.arxiv_1802_07178.ExistsOddCubePWN`,
  `Papers.arxiv_1802_07178.ExistsLargestPrimePowerSqPWN`,
  `Papers.arxiv_1802_07178.ExistsNonPrimitiveWeirdDivGreatestPrimeNotWeird`,
  `Papers.arxiv_1802_07178.not_weird_div_greatestPrimeFactor_of_primitiveWeird`,
  `Papers.arxiv_1802_07178.oeis_A002975_question_iff`,
  `Papers.arxiv_1802_07178.benkoski_erdos_conjecture_iff`,
  `Papers.arxiv_1802_07178.erdos_weird_abundancy_bounded_iff`,
  `Papers.arxiv_1802_07178.erdos_weird_even_iff`,
  `Papers.arxiv_1802_07178.exists_primitiveWeird_omega_seven_one_odd_sq`,
  `Papers.arxiv_1802_07178.exists_primitiveWeird_omega_twelve_two_odd_sq`.

## Source correspondence

`main.tex` (`arXiv:1802.07178v2`, Sections 1, 4, and 5):
- Conjecture 1.1 (Benkoski–Erdős): `benkoski_erdos_conjecture_iff`.
- Section 4 (Propositions 4.1–4.2, Definition 4.4):
  `primitiveWeird_iff_weird_and_primitiveAbundant`,
  `abundant_weird_iff_not_subsetSum_abundance_toNat`, `IndexEntry`, `IndexSeq`, `nthPrimeGt`,
  `nthPrimeLt`, `primeAtCenter`, `indexPrime`, `evalIndexSeq`, `indexSeq`, `IsIndexSeqFor`,
  `isIndexSeqFor_w_ex6`, `evalIndexSeq_w_ex6`.
- Section 5 (Open Questions 5.1–5.6): `MinimalOmegaOfOddSquarePWN`,
  `minimalOmegaOfOddSquarePWN_one_w_t5_1` ($\Omega_1 = 7$),
  `omega_two_primitiveWeird_bounds` ($8 \le \Omega_2 \le 12$),
  `cardFactors_ge_eight_of_oddSq_ge_two` ($8 \le \Omega_n$ for $n \ge 2$),
  `ExistsOddCubePWN`, `ExistsLargestPrimePowerSqPWN`,
  `ExistsNonPrimitiveWeirdDivGreatestPrimeNotWeird`,
  `not_weird_div_greatestPrimeFactor_of_primitiveWeird`, `oeis_A002975_question_iff`,
  `erdos_weird_abundancy_bounded_iff`, `erdos_weird_even_iff`,
  `exists_primitiveWeird_omega_seven_one_odd_sq`,
  `exists_primitiveWeird_omega_twelve_two_odd_sq`.
-/

public section

namespace Papers.arxiv_1802_07178

open Finset Nat
open scoped ArithmeticFunction.Omega ArithmeticFunction.sigma

section Section4Characterizations

/-- A natural number is primitive weird if and only if it is weird and primitive abundant. -/
theorem primitiveWeird_iff_weird_and_primitiveAbundant {n : ℕ} :
    n.PrimitiveWeird ↔ n.Weird ∧ PrimitiveAbundant n := by
  rw [Nat.primitiveWeird_iff_weird_and_primitiveNonDeficient,
    primitiveAbundant_iff_primitiveNonDeficient_and_abundant]
  exact ⟨fun ⟨hw, hpnd⟩ ↦ ⟨hw, hpnd, hw.1⟩, fun ⟨hw, hpnd, _⟩ ↦ ⟨hw, hpnd⟩⟩

/-- Every primitive weird number is primitive abundant. -/
theorem primitiveAbundant_of_primitiveWeird {n : ℕ} (h : n.PrimitiveWeird) :
    PrimitiveAbundant n :=
  (primitiveWeird_iff_weird_and_primitiveAbundant.mp h).2

/-- An abundant number `n` is weird if and only if its abundance `Δ(n)` cannot be expressed as a
sum of distinct proper divisors of `n`. -/
theorem abundant_weird_iff_not_subsetSum_abundance_toNat {n : ℕ} (ha : n.Abundant) :
    n.Weird ↔ ¬ Nat.SubsetSum n.properDivisors (abundance n).toNat := by
  have hlt : 2 * n < σ 1 n := Nat.abundant_iff_two_mul_lt_sigma_one.mp ha
  have htoNat : (abundance n).toNat = σ 1 n - 2 * n := by rw [abundance_def]; omega
  rw [htoNat, Nat.abundant_weird_iff_not_subsetSum_abundance ha]

end Section4Characterizations

section IndexSequences

/-- One entry `(ι, e)` in the index sequence of a factored positive integer. -/
@[ext]
structure IndexEntry where
  /-- Signed prime-offset index relative to the center `c(w_{i-1})`. -/
  index : ℤ
  /-- Prime-power multiplicity `e ≥ 1`. -/
  exp : ℕ
  deriving DecidableEq, Repr

@[simp] theorem IndexEntry.mk_index (idx : ℤ) (e : ℕ) : (IndexEntry.mk idx e).index = idx := rfl
@[simp] theorem IndexEntry.mk_exp (idx : ℤ) (e : ℕ) : (IndexEntry.mk idx e).exp = e := rfl

/-- An index sequence `[(ι₁, e₁), ..., (ιₖ, eₖ)]`. -/
abbrev IndexSeq : Type := List IndexEntry

/-- The `k`-th prime (`1`-indexed) strictly greater than `x : ℚ` (`0` when `k = 0`). -/
noncomputable def nthPrimeGt (x : ℚ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.nth (fun p : ℕ ↦ p.Prime ∧ x < (p : ℚ)) (k - 1)
theorem nthPrimeGt_def (x : ℚ) (k : ℕ) :
    nthPrimeGt x k =
      if k = 0 then 0 else Nat.nth (fun p : ℕ ↦ p.Prime ∧ x < (p : ℚ)) (k - 1) := by rfl
@[simp] theorem nthPrimeGt_zero (x : ℚ) : nthPrimeGt x 0 = 0 := by simp [nthPrimeGt_def]

/-- Finite set of primes strictly smaller than `x : ℚ`. -/
def primesLtFinset (x : ℚ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℚ) < x)
theorem mem_primesLtFinset {x : ℚ} {p : ℕ} :
    p ∈ primesLtFinset x ↔ p.Prime ∧ (p : ℚ) < x := by
  simp only [primesLtFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun ⟨_, hpx⟩ ↦ Nat.lt_succ_of_le (Nat.le_floor hpx.le)

/-- The `k`-th prime (`1`-indexed, in descending order) strictly smaller than `x : ℚ`, or `0` if
fewer than `k` such primes exist. -/
def nthPrimeLt (x : ℚ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else ((primesLtFinset x).sort (· ≥ ·)).getD (k - 1) 0
theorem nthPrimeLt_def (x : ℚ) (k : ℕ) :
    nthPrimeLt x k =
      if k = 0 then 0 else ((primesLtFinset x).sort (· ≥ ·)).getD (k - 1) 0 := by rfl
@[simp] theorem nthPrimeLt_zero (x : ℚ) : nthPrimeLt x 0 = 0 := by simp [nthPrimeLt_def]

/-- Exact prime equal to `x : ℚ` when `x` is a prime integer, and `0` otherwise. -/
def primeAtCenter (x : ℚ) : ℕ :=
  if x.den = 1 ∧ 0 ≤ x.num ∧ x.num.natAbs.Prime then x.num.natAbs else 0
theorem primeAtCenter_def (x : ℚ) :
    primeAtCenter x =
      if x.den = 1 ∧ 0 ≤ x.num ∧ x.num.natAbs.Prime then x.num.natAbs else 0 := by rfl

/-- Prime selected at center `x = c(w)` by signed offset `idx : ℤ`. -/
noncomputable def indexPrime (x : ℚ) (idx : ℤ) : ℕ :=
  if idx = 0 then primeAtCenter x
  else if 0 < idx then nthPrimeGt x idx.natAbs else nthPrimeLt x idx.natAbs
theorem indexPrime_def (x : ℚ) (idx : ℤ) :
    indexPrime x idx =
      if idx = 0 then primeAtCenter x
      else if 0 < idx then nthPrimeGt x idx.natAbs else nthPrimeLt x idx.natAbs := by rfl

/-- Single evaluation step updating accumulator `w` by `(indexPrime (center w) e.index)^e.exp`. -/
noncomputable def evalIndexStep (w : ℕ) (e : IndexEntry) : ℕ :=
  w * (indexPrime (center w) e.index) ^ e.exp
theorem evalIndexStep_def (w : ℕ) (e : IndexEntry) :
    evalIndexStep w e = w * (indexPrime (center w) e.index) ^ e.exp := by rfl

/-- Left-to-right evaluation of an index sequence starting from `w₀ = 1`. -/
noncomputable def evalIndexSeq (s : IndexSeq) : ℕ := s.foldl evalIndexStep 1
theorem evalIndexSeq_def (s : IndexSeq) : evalIndexSeq s = s.foldl evalIndexStep 1 := by rfl
@[simp] theorem evalIndexSeq_nil : evalIndexSeq [] = 1 := by simp [evalIndexSeq_def]

/-- Signed index `ι` of a prime `p` relative to center `x : ℚ`. -/
def primeIndexAt (x : ℚ) (p : ℕ) : ℤ :=
  if (p : ℚ) = x then 0
  else if x < (p : ℚ) then ((Nat.count (fun q : ℕ ↦ q.Prime ∧ x < (q : ℚ)) p + 1 : ℕ) : ℤ)
  else -(((primesLtFinset x).filter (fun q : ℕ ↦ p ≤ q)).card : ℤ)
theorem primeIndexAt_def (x : ℚ) (p : ℕ) :
    primeIndexAt x p =
      if (p : ℚ) = x then 0
      else if x < (p : ℚ) then ((Nat.count (fun q : ℕ ↦ q.Prime ∧ x < (q : ℚ)) p + 1 : ℕ) : ℤ)
      else -(((primesLtFinset x).filter (fun q : ℕ ↦ p ≤ q)).card : ℤ) := by rfl

private theorem getD_sort_ge_card_filter {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    (s.sort (· ≥ ·)).getD ((s.filter (fun q ↦ p ≤ q)).card - 1) 0 = p := by
  set l := s.sort (· ≥ ·)
  have hmem_sort : p ∈ l := (Finset.mem_sort (· ≥ ·)).mpr hp
  have hnd : l.Nodup := Finset.sort_nodup s (· ≥ ·)
  have hpw : l.Pairwise (· ≥ ·) := Finset.pairwise_sort s (· ≥ ·)
  obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hmem_sort
  have htake_eq : (l.take (i + 1)).toFinset = s.filter (fun q ↦ p ≤ q) := by
    ext q; simp only [List.mem_toFinset, List.mem_take_iff_getElem, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj_lt, rfl⟩
      have hji : j ≤ i := by omega
      have hj_len : j < l.length := lt_of_le_of_lt hji hi_lt
      have hmem_j : l[j] ∈ s := (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
      refine ⟨hmem_j, ?_⟩
      rcases lt_or_eq_of_le hji with hj_i | rfl
      · exact hi_eq ▸ List.pairwise_iff_getElem.mp hpw j i hj_len hi_lt hj_i
      · exact hi_eq.ge
    · rintro ⟨hqs, hpq⟩
      obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≥ ·)).mpr hqs)
      refine ⟨j, ?_, hj_eq⟩
      have hji : j ≤ i := by
        by_contra hij_not
        have hij_lt : i < j := by omega
        have hge_ij : l[i] ≥ l[j] := List.pairwise_iff_getElem.mp hpw i j hi_lt hj_len hij_lt
        rw [hi_eq, hj_eq] at hge_ij
        have hpeq : p = q := le_antisymm hpq hge_ij
        subst hpeq
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have heq_fin : (⟨i, hi_lt⟩ : Fin l.length) = ⟨j, hj_len⟩ := hinj (hi_eq.trans hj_eq.symm)
        exact hij_lt.ne (Fin.mk.inj heq_fin)
      omega
  have hcard_eq : (s.filter (fun q ↦ p ≤ q)).card = i + 1 := by
    rw [← htake_eq, List.toFinset_card_of_nodup hnd.take, List.length_take_of_le hi_lt]
  rw [hcard_eq, Nat.add_sub_cancel, List.getD_eq_getElem l 0 hi_lt, hi_eq]

/-- Recovering a prime `p` from its signed offset `primeIndexAt x p` at any `x : ℚ`. -/
theorem indexPrime_primeIndexAt (x : ℚ) {p : ℕ} (hp : p.Prime) :
    indexPrime x (primeIndexAt x p) = p := by
  rw [primeIndexAt_def]
  split_ifs with heq hgt
  · simp [indexPrime_def, primeAtCenter_def, ← heq, hp]
  · set k := Nat.count (fun q : ℕ ↦ q.Prime ∧ x < (q : ℚ)) p + 1
    have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    simp only [indexPrime_def, hk_pos.ne', ↓reduceIte, hk_pos, Int.natAbs_natCast, nthPrimeGt_def,
      Nat.succ_ne_zero, k]
    exact Nat.nth_count ⟨hp, hgt⟩
  · have hlt : (p : ℚ) < x := lt_of_le_of_ne (not_lt.mp hgt) heq
    have hp_mem : p ∈ primesLtFinset x := mem_primesLtFinset.mpr ⟨hp, hlt⟩
    set k := ((primesLtFinset x).filter (fun q : ℕ ↦ p ≤ q)).card
    have hk_pos : 0 < k := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, le_rfl⟩⟩
    have hneg : -(k : ℤ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr hk_pos)
    have hnot_pos : ¬ (0 : ℤ) < -(k : ℤ) := not_lt.mpr hneg.le
    simp only [indexPrime_def, hneg.ne, ↓reduceIte, hnot_pos, Int.natAbs_neg, Int.natAbs_natCast,
      nthPrimeLt_def, hk_pos.ne']
    exact getD_sort_ge_card_filter hp_mem

/-- Recursive builder turning a prime-power list into an index sequence from accumulator `w`. -/
def indexSeqAux : ℕ → List (ℕ × ℕ) → IndexSeq
  | _, [] => []
  | w, (p, e) :: rest =>
    ⟨primeIndexAt (center w) p, e⟩ :: indexSeqAux (w * p ^ e) rest

private theorem foldl_evalIndexStep_indexSeqAux :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → ∀ w : ℕ,
      (indexSeqAux w L).foldl evalIndexStep w = w * primePowProd L
  | [], _, w => by simp [indexSeqAux]
  | (p, e) :: rest, hpr, w => by
    have hp : p.Prime := hpr (p, e) List.mem_cons_self
    simp only [indexSeqAux, List.foldl_cons, evalIndexStep_def,
      indexPrime_primeIndexAt (center w) hp]
    rw [foldl_evalIndexStep_indexSeqAux (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
      (w * p ^ e), primePowProd_cons, mul_assoc]

/-- Canonical index sequence `ι(m)` associated to `m` via its ascending prime factorization. -/
def indexSeq (m : ℕ) : IndexSeq :=
  indexSeqAux 1 ((m.primeFactors.sort (· ≤ ·)).map fun p ↦ (p, m.factorization p))

theorem indexSeq_def (m : ℕ) :
    indexSeq m =
      indexSeqAux 1 ((m.primeFactors.sort (· ≤ ·)).map fun p ↦ (p, m.factorization p)) := by
  rfl

private theorem primePowProd_map_list (f : ℕ → ℕ) :
    ∀ l : List ℕ, primePowProd (l.map fun p ↦ (p, f p)) = (l.map fun p ↦ p ^ f p).prod
  | [] => rfl
  | p :: rest => by
    rw [List.map_cons, primePowProd_cons, List.map_cons, List.prod_cons,
      primePowProd_map_list f rest]

private theorem primePowProd_map_sort {s : Finset ℕ} (f : ℕ → ℕ) :
    primePowProd ((s.sort (· ≤ ·)).map fun p ↦ (p, f p)) = ∏ p ∈ s, p ^ f p := by
  rw [primePowProd_map_list, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq,
    Finset.prod_eq_multiset_prod]

/-- Left-inverse property: evaluating `indexSeq m` recovers `m` for every positive integer `m`. -/
theorem evalIndexSeq_indexSeq {m : ℕ} (hm : 0 < m) : evalIndexSeq (indexSeq m) = m := by
  rw [evalIndexSeq_def, indexSeq_def, foldl_evalIndexStep_indexSeqAux]
  · rw [one_mul, primePowProd_map_sort]
    simpa [Finsupp.prod, support_factorization] using Nat.prod_factorization_pow_eq_self hm.ne'
  · intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)

/-- Relational specification of an index sequence: `s` is a valid index sequence for `m` when
`s` comes from a strictly increasing prime-power factorization of `m` matching `indexPrime`. -/
def IsIndexSeqFor (s : IndexSeq) (m : ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ),
    (L.map Prod.fst).Pairwise (· < ·) ∧
    (∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2) ∧
    primePowProd L = m ∧
    indexSeqAux 1 L = s

/-- Definitional unfolding of `IsIndexSeqFor`. -/
theorem isIndexSeqFor_def (s : IndexSeq) (m : ℕ) :
    IsIndexSeqFor s m =
      ∃ L : List (ℕ × ℕ),
        (L.map Prod.fst).Pairwise (· < ·) ∧
        (∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2) ∧
        primePowProd L = m ∧
        indexSeqAux 1 L = s := by
  rfl

/-- Evaluating a valid index sequence for `m` recovers `m`. -/
theorem IsIndexSeqFor.evalIndexSeq_eq {s : IndexSeq} {m : ℕ} (h : IsIndexSeqFor s m) :
    evalIndexSeq s = m := by
  rcases h with ⟨L, _, hpr, rfl, rfl⟩
  rw [evalIndexSeq_def, foldl_evalIndexStep_indexSeqAux (fun x hx ↦ (hpr x hx).1) 1, one_mul]

/-- Explicit index sequence `[1^2, 2, 1, 1, 1, -2]` for `w_ex6`. -/
def w_ex6_indexSeq : IndexSeq :=
  [⟨1, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨-2, 1⟩]

private theorem primeIndexAt_gt_of_count {x : ℚ} {p k : ℕ} (hx0 : 0 ≤ x) (hp : p.Prime)
    (hpx : x < (p : ℚ))
    (hcnt : ((Finset.Icc (⌊x⌋₊ + 1) (p - 1)).filter Nat.Prime).card = k) :
    primeIndexAt x p = (k + 1 : ℕ) := by
  simp only [primeIndexAt_def, hpx.ne', ↓reduceIte, hpx]
  congr 1; congr 1
  rw [Nat.count_eq_card_filter_range, ← hcnt]
  congr 1; ext q
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  refine ⟨fun ⟨hqp, hqpr, hqx⟩ ↦ ⟨⟨Nat.succ_le_of_lt (Nat.floor_lt hx0 |>.mpr hqx),
    Nat.le_pred_of_lt hqp⟩, hqpr⟩, fun ⟨⟨h1, h2⟩, hqpr⟩ ↦ ⟨?_, hqpr, ?_⟩⟩
  · have hp1 : 1 ≤ p := hp.pos; omega
  · have hcast : (⌊x⌋₊ : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast h1
    exact (Nat.lt_floor_add_one x).trans_le hcast

private theorem primeIndexAt_lt_of_Icc {x : ℚ} {p n k : ℕ} (hxn : x = (n : ℚ))
    (hpn : p < n) (hcnt : ((Finset.Icc p (n - 1)).filter Nat.Prime).card = k) :
    primeIndexAt x p = -(k : ℤ) := by
  have hpx : (p : ℚ) < x := hxn ▸ Nat.cast_lt.mpr hpn
  rw [primeIndexAt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpx.ne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hpx.le))]
  apply congr_arg Neg.neg; apply congr_arg Nat.cast
  rw [← hcnt]; congr 1; ext q
  simp only [Finset.mem_filter, mem_primesLtFinset, Finset.mem_Icc, hxn, Nat.cast_lt]
  exact ⟨fun ⟨⟨hqpr, hqn⟩, hpq⟩ ↦ ⟨⟨hpq, Nat.le_pred_of_lt hqn⟩, hqpr⟩,
    fun ⟨⟨hpq, hqn⟩, hqpr⟩ ↦ ⟨⟨hqpr, by omega⟩, hpq⟩⟩

private theorem not_prime_of_dvd {d n : ℕ} (hd : 1 < d) (hlt : d < n) (hmod : n % d = 0) :
    ¬ n.Prime := fun hn ↦ by
  rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private theorem sigma_one_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

/-- Certified computation `indexSeqAux 1 w_ex6_factors = w_ex6_indexSeq`. -/
theorem indexSeqAux_w_ex6 : indexSeqAux 1 w_ex6_factors = w_ex6_indexSeq := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h13 : Nat.Prime 13 := w_ex6_factors_primes (13, 1) (by rw [w_ex6_factors_def]; simp)
  have h17 : Nat.Prime 17 := w_ex6_factors_primes (17, 1) (by rw [w_ex6_factors_def]; simp)
  have h443 : Nat.Prime 443 := w_ex6_factors_primes (443, 1) (by rw [w_ex6_factors_def]; simp)
  have h97919 : Nat.Prime 97919 := prime_97919
  have h563915507 : Nat.Prime 563915507 := prime_563915507
  have h563915519 : Nat.Prime 563915519 := prime_563915519
  have hc1 : center 1 = 1 := by rw [center_def]; norm_num
  have hc4 : center (1 * 2 ^ 2) = 7 := by rw [one_mul, center_two_pow]; norm_num
  have hσ4 : σ 1 4 = 7 := by simpa using sigma_one_two_pow_eq 2
  have hσ52 : σ 1 52 = 98 := by
    rw [show (52 : ℕ) = 4 * 13 by rfl, (by decide : Nat.Coprime 4 13).sigma_one_mul,
      hσ4, sigma_one_prime_eq h13]
  have hc52 : center (1 * 2 ^ 2 * 13 ^ 1) = 49 / 3 := by
    rw [show 1 * 2 ^ 2 * 13 ^ 1 = 52 by rfl, center_def, hσ52]; norm_num
  have hσ884 : σ 1 884 = 1764 := by
    have hcop : Nat.Coprime 52 17 := by rw [Nat.coprime_comm, h17.coprime_iff_not_dvd]; decide
    rw [show (884 : ℕ) = 52 * 17 by rfl, hcop.sigma_one_mul, hσ52, sigma_one_prime_eq h17]
  have hc884 : center (1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1) = 441 := by
    rw [show 1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1 = 884 by rfl, center_def, hσ884]; norm_num
  have hσ391612 : σ 1 391612 = 783216 := by
    have hcop : Nat.Coprime 884 443 := by rw [Nat.coprime_comm, h443.coprime_iff_not_dvd]; decide
    rw [show (391612 : ℕ) = 884 * 443 by rfl, hcop.sigma_one_mul, hσ884, sigma_one_prime_eq h443]
  have hc391612 : center (1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1 * 443 ^ 1) = 97902 := by
    rw [show 1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1 * 443 ^ 1 = 391612 by rfl, center_def, hσ391612]
    norm_num
  have hc_last :
      center (1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1 * 443 ^ 1 * 97919 ^ 1) = 563915520 := by
    have hcop : Nat.Coprime 391612 97919 := by
      rw [Nat.coprime_comm, h97919.coprime_iff_not_dvd]; decide
    have hσ : σ 1 (391612 * 97919) = 783216 * 97920 := by
      rw [hcop.sigma_one_mul, hσ391612, sigma_one_prime_eq h97919]
    rw [show 1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1 * 443 ^ 1 * 97919 ^ 1 = 391612 * 97919 by rfl,
      center_def, hσ]; norm_num
  have hi1 : primeIndexAt (center 1) 2 = 1 := by
    rw [hc1]; have hfl : ⌊(1 : ℚ)⌋₊ = 1 := by exact_mod_cast Nat.floor_natCast (1 : ℕ)
    exact primeIndexAt_gt_of_count (by norm_num) h2 (by norm_num) (by rw [hfl]; decide)
  have hi2 : primeIndexAt (center (1 * 2 ^ 2)) 13 = 2 := by
    rw [hc4]; have hfl : ⌊(7 : ℚ)⌋₊ = 7 := by exact_mod_cast Nat.floor_natCast (7 : ℕ)
    exact primeIndexAt_gt_of_count (by norm_num) h13 (by norm_num) (by rw [hfl]; decide)
  have hi3 : primeIndexAt (center (1 * 2 ^ 2 * 13 ^ 1)) 17 = 1 := by
    rw [hc52]
    have hfl : ⌊(49 / 3 : ℚ)⌋₊ = 16 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    exact primeIndexAt_gt_of_count (by norm_num) h17 (by norm_num) (by rw [hfl]; decide)
  have hi4 : primeIndexAt (center (1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1)) 443 = 1 := by
    rw [hc884]; have hfl : ⌊(441 : ℚ)⌋₊ = 441 := by exact_mod_cast Nat.floor_natCast (441 : ℕ)
    refine primeIndexAt_gt_of_count (by norm_num) h443 (by norm_num) ?_
    rw [hfl, show Finset.Icc (441 + 1) (443 - 1) = {442} by rfl, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro q hq; rw [Finset.mem_singleton.mp hq]
    exact not_prime_of_dvd (d := 2) (by decide) (by decide) rfl
  have hi5 : primeIndexAt (center (1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1 * 443 ^ 1)) 97919 = 1 := by
    rw [hc391612]
    have hfl : ⌊(97902 : ℚ)⌋₊ = 97902 := by exact_mod_cast Nat.floor_natCast (97902 : ℕ)
    refine primeIndexAt_gt_of_count (by norm_num) h97919 (by norm_num) ?_
    rw [hfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq; rcases Finset.mem_Icc.mp hq with ⟨hlo, hhi⟩
    have hdvd : ∃ d ∈ ([2, 3, 5, 7, 13, 19, 179] : List ℕ), 1 < d ∧ d < q ∧ q % d = 0 := by
      have : 97903 ≤ q := hlo; have : q ≤ 97918 := hhi; interval_cases q <;> decide
    rcases hdvd with ⟨d, _, hd1, hdq, hmod⟩; exact not_prime_of_dvd hd1 hdq hmod
  have hi6 : primeIndexAt
      (center (1 * 2 ^ 2 * 13 ^ 1 * 17 ^ 1 * 443 ^ 1 * 97919 ^ 1)) 563915507 = -2 := by
    rw [hc_last]
    refine primeIndexAt_lt_of_Icc (n := 563915520) (by norm_num) (by decide) ?_
    have heq_set :
        (Finset.Icc 563915507 563915519).filter Nat.Prime = {563915507, 563915519} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hqpr⟩
        have hcases : q = 563915507 ∨ q = 563915519 ∨
            ∃ d ∈ ([2, 3, 5, 7, 79] : List ℕ), 1 < d ∧ d < q ∧ q % d = 0 := by
          interval_cases q <;> decide
        rcases hcases with rfl | rfl | ⟨d, _, hd1, hdq, hmod⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hqpr (not_prime_of_dvd hd1 hdq hmod)
      · rintro (rfl | rfl)
        · exact ⟨⟨le_rfl, by decide⟩, h563915507⟩
        · exact ⟨⟨by decide, le_rfl⟩, h563915519⟩
    rw [heq_set, Finset.card_pair (by decide)]
  rw [w_ex6_factors_def]
  simp only [indexSeqAux, hi1, hi2, hi3, hi4, hi5, hi6, w_ex6_indexSeq]

/-- `[1^2, 2, 1, 1, 1, -2]` is a certified index sequence for `w_ex6`. -/
theorem isIndexSeqFor_w_ex6 : IsIndexSeqFor w_ex6_indexSeq w_ex6 :=
  ⟨w_ex6_factors, by decide,
    fun x hx ↦ ⟨w_ex6_factors_primes x hx, by
      rw [w_ex6_factors_def] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩,
    w_ex6_def.symm, indexSeqAux_w_ex6⟩

/-- Evaluating `[1^2, 2, 1, 1, 1, -2]` yields `w_ex6`. -/
theorem evalIndexSeq_w_ex6 : evalIndexSeq w_ex6_indexSeq = w_ex6 :=
  isIndexSeqFor_w_ex6.evalIndexSeq_eq

end IndexSequences

section OpenProblemsAndWitnesses

/-- Number of odd prime factors of `n` with multiplicity at least `2`. -/
def countOddSquarePrimeFactors (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p : ℕ ↦ 2 < p ∧ 2 ≤ n.factorization p)).card

theorem countOddSquarePrimeFactors_def (n : ℕ) :
    countOddSquarePrimeFactors n =
      (n.primeFactors.filter (fun p : ℕ ↦ 2 < p ∧ 2 ≤ n.factorization p)).card := by rfl

@[simp] theorem countOddSquarePrimeFactors_zero : countOddSquarePrimeFactors 0 = 0 := by
  simp [countOddSquarePrimeFactors_def]

@[simp] theorem countOddSquarePrimeFactors_one : countOddSquarePrimeFactors 1 = 0 := by
  simp [countOddSquarePrimeFactors_def]

/-- `countOddSquarePrimeFactors` agrees with `oddSqCount`. -/
theorem countOddSquarePrimeFactors_eq_oddSqCount (n : ℕ) :
    countOddSquarePrimeFactors n = oddSqCount n := by
  rw [countOddSquarePrimeFactors_def, oddSqCount_apply]

/-- Predicate that `n` has an odd prime factor of multiplicity at least `3`. -/
def HasOddCubeOrHigher (n : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors, 2 < p ∧ 3 ≤ n.factorization p

theorem hasOddCubeOrHigher_def (n : ℕ) :
    HasOddCubeOrHigher n = (∃ p ∈ n.primeFactors, 2 < p ∧ 3 ≤ n.factorization p) := by rfl

@[simp] theorem hasOddCubeOrHigher_iff {n : ℕ} :
    HasOddCubeOrHigher n ↔ ∃ p ∈ n.primeFactors, 2 < p ∧ 3 ≤ n.factorization p := by rfl

/-- `HasOddCubeOrHigher` agrees with `hasOddCube`. -/
theorem hasOddCubeOrHigher_iff_hasOddCube {n : ℕ} :
    HasOddCubeOrHigher n ↔ hasOddCube n := by
  rw [hasOddCubeOrHigher_iff, hasOddCube_iff]

private theorem primePowProd_ne_zero {L : List (ℕ × ℕ)} (hpr : ∀ x ∈ L, x.1.Prime) :
    primePowProd L ≠ 0 := by
  induction L with
  | nil => decide
  | cons x rest ih =>
    rw [primePowProd_cons]
    exact mul_ne_zero (pow_ne_zero x.2 (hpr x List.mem_cons_self).ne_zero)
      (ih fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))

private theorem not_dvd_primePowProd_of_notMem {p : ℕ} (hp : p.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → p ∉ L.map Prod.fst → ¬ p ∣ primePowProd L
  | [], _, _ => Nat.not_dvd_of_pos_of_lt Nat.one_pos hp.one_lt
  | (q, e) :: rest, hpr, hnot => fun hdvd ↦ by
    rcases hp.dvd_mul.mp (primePowProd_cons q e rest ▸ hdvd) with hq_dvd | hrest_dvd
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (hpr _ List.mem_cons_self)).mp
        (hp.dvd_of_dvd_pow hq_dvd)
      exact hnot (by simp [heq])
    · exact not_dvd_primePowProd_of_notMem hp
        (fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy))
        (fun hm ↦ hnot (by simp [hm])) hrest_dvd

/-- Formula for `Ω(primePowProd L)` as the sum of exponents `(L.map Prod.snd).sum`. -/
theorem cardFactors_primePowProd :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → Ω (primePowProd L) = (L.map Prod.snd).sum
  | [], _ => by simp
  | (p, e) :: rest, hpr => by
    have hp : p.Prime := hpr (p, e) List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.1.Prime := fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy)
    rw [primePowProd_cons, List.map_cons, List.sum_cons,
      ArithmeticFunction.cardFactors_mul (pow_ne_zero e hp.ne_zero) (primePowProd_ne_zero hrest),
      ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hp, mul_one,
      cardFactors_primePowProd hrest]

private theorem primeFactors_primePowProd :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → (∀ x ∈ L, 1 ≤ x.2) →
      (primePowProd L).primeFactors = (L.map Prod.fst).toFinset
  | [], _, _ => by simp
  | (p, e) :: rest, hpr, hexp => by
    have hp := hpr (p, e) List.mem_cons_self; have he := hexp (p, e) List.mem_cons_self
    have hrest_pr : ∀ y ∈ rest, y.1.Prime := fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy)
    have hrest_exp : ∀ y ∈ rest, 1 ≤ y.2 := fun y hy ↦ hexp y (List.mem_cons_of_mem _ hy)
    rw [primePowProd_cons,
      Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) (primePowProd_ne_zero hrest_pr),
      Nat.primeFactors_prime_pow (by omega) hp, primeFactors_primePowProd hrest_pr hrest_exp,
      List.map_cons, List.toFinset_cons, Finset.singleton_union]

private theorem factorization_primePowProd_of_mem :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime) → (L.map Prod.fst).Nodup →
      ∀ {p e : ℕ}, (p, e) ∈ L → (primePowProd L).factorization p = e
  | [], _, _, _, _, h => nomatch h
  | (q, f) :: rest, hpr, hnd, p, e, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hq := hpr (q, f) List.mem_cons_self
    have hrest_pr : ∀ y ∈ rest, y.1.Prime := fun y hy ↦ hpr y (List.mem_cons_of_mem _ hy)
    rw [primePowProd_cons,
      Nat.factorization_mul (pow_ne_zero f hq.ne_zero) (primePowProd_ne_zero hrest_pr),
      Finsupp.add_apply, hq.factorization_pow]
    rcases List.mem_cons.mp hmem with heq | hmem_rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_primePowProd_of_notMem hq hrest_pr hnd.1),
        add_zero]
    · have hne : p ≠ q := fun h ↦ hnd.1 (h ▸ List.mem_map.mpr ⟨(p, e), hmem_rest, rfl⟩)
      rw [Finsupp.single_eq_of_ne hne, zero_add,
        factorization_primePowProd_of_mem hrest_pr hnd.2 hmem_rest]

/-- Formula for `countOddSquarePrimeFactors (primePowProd L)` on a prime-power list. -/
theorem countOddSquarePrimeFactors_primePowProd {L : List (ℕ × ℕ)} (hpr : ∀ x ∈ L, x.1.Prime)
    (hexp : ∀ x ∈ L, 1 ≤ x.2) (hnd : (L.map Prod.fst).Nodup) :
    countOddSquarePrimeFactors (primePowProd L) =
      (L.filter (fun x ↦ decide (2 < x.1 ∧ 2 ≤ x.2))).length := by
  rw [countOddSquarePrimeFactors_def, primeFactors_primePowProd hpr hexp]
  have heq : (L.map Prod.fst).toFinset.filter
        (fun p : ℕ ↦ 2 < p ∧ 2 ≤ (primePowProd L).factorization p) =
      ((L.filter (fun x ↦ decide (2 < x.1 ∧ 2 ≤ x.2))).map Prod.fst).toFinset := by
    ext p; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨q, e⟩, hm, rfl⟩, hp2, hf⟩
      exact ⟨(q, e), ⟨hm, hp2, factorization_primePowProd_of_mem hpr hnd hm ▸ hf⟩, rfl⟩
    · rintro ⟨⟨q, e⟩, ⟨hm, hp2, he2⟩, rfl⟩
      exact ⟨⟨(q, e), hm, rfl⟩, hp2, by rwa [factorization_primePowProd_of_mem hpr hnd hm]⟩
  rw [heq, List.toFinset_card_of_nodup (hnd.sublist (List.Sublist.map Prod.fst
    List.filter_sublist)), List.length_map]

/-- Predicate that `w` realizes the minimum `Ω` among primitive weird numbers with `k` odd prime
factors of multiplicity `≥ 2`. -/
def MinimalOmegaOfOddSquarePWN (k w : ℕ) : Prop :=
  w.PrimitiveWeird ∧ countOddSquarePrimeFactors w = k ∧
    ∀ m : ℕ, m.PrimitiveWeird → countOddSquarePrimeFactors m = k → Ω w ≤ Ω m

/-- Definitional unfolding of `MinimalOmegaOfOddSquarePWN`. -/
theorem minimalOmegaOfOddSquarePWN_def (k w : ℕ) :
    MinimalOmegaOfOddSquarePWN k w =
      (w.PrimitiveWeird ∧ countOddSquarePrimeFactors w = k ∧
        ∀ m : ℕ, m.PrimitiveWeird → countOddSquarePrimeFactors m = k → Ω w ≤ Ω m) := by rfl

/-- `w_t5_1` realizes `Ω₁ = 7`, the minimal `Ω` among primitive weird numbers with exactly `1`
odd prime factor of multiplicity `≥ 2`. -/
theorem minimalOmegaOfOddSquarePWN_one_w_t5_1 : MinimalOmegaOfOddSquarePWN 1 w_t5_1 := by
  have hΩ : Ω w_t5_1 = 7 := by
    rw [w_t5_1_def, cardFactors_primePowProd w_t5_1_factors_primes]; rfl
  have hsq : countOddSquarePrimeFactors w_t5_1 = 1 := by
    rw [w_t5_1_def, countOddSquarePrimeFactors_primePowProd w_t5_1_factors_primes
      (by decide) (by decide)]; rfl
  refine ⟨primitiveWeird_w_t5_1, hsq, fun m hm hm_sq ↦ ?_⟩
  rw [hΩ]
  exact seven_le_cardFactors_of_primitiveWeird_one_odd_sq hm
    (countOddSquarePrimeFactors_eq_oddSqCount m ▸ hm_sq.ge)

/-- Bounds `8 ≤ Ω₂ ≤ 12`: every primitive weird number with `2` square odd prime factors has
`8 ≤ Ω(m)`, and `w_two_sq` provides an explicit witness with `Ω = 12`. -/
theorem omega_two_primitiveWeird_bounds :
    (∀ m : ℕ, m.PrimitiveWeird → countOddSquarePrimeFactors m = 2 → 8 ≤ Ω m) ∧
      (∃ w : ℕ, w.PrimitiveWeird ∧ countOddSquarePrimeFactors w = 2 ∧ Ω w = 12) := by
  refine ⟨fun m hm hm_sq ↦ ?_, w_two_sq, primitiveWeird_w_two_sq, ?_, ?_⟩
  · exact eight_le_cardFactors_of_primitiveWeird_two_odd_sq hm
      (countOddSquarePrimeFactors_eq_oddSqCount m ▸ hm_sq.ge)
  · rw [w_two_sq_def, countOddSquarePrimeFactors_primePowProd w_two_sq_factors_primes
      (by decide) (by decide)]; rfl
  · rw [w_two_sq_def, cardFactors_primePowProd w_two_sq_factors_primes]; rfl

/-- For every `n ≥ 2`, any primitive weird number with `n` odd prime factors of multiplicity
`≥ 2` satisfies `8 ≤ Ω(m)` (`Ω_n ≥ 8`). -/
theorem cardFactors_ge_eight_of_oddSq_ge_two {n m : ℕ} (hn : 2 ≤ n) (hm : m.PrimitiveWeird)
    (hsq : countOddSquarePrimeFactors m = n) : 8 ≤ Ω m :=
  eight_le_cardFactors_of_primitiveWeird_odd_sq_ge_two hn hm
    (countOddSquarePrimeFactors_eq_oddSqCount m ▸ hsq)

/-- Existence of a primitive weird number with a cubic or higher odd prime power. -/
def ExistsOddCubePWN : Prop := ∃ w : ℕ, w.PrimitiveWeird ∧ HasOddCubeOrHigher w

/-- Definitional unfolding of `ExistsOddCubePWN`. -/
theorem existsOddCubePWN_def :
    ExistsOddCubePWN = (∃ w : ℕ, w.PrimitiveWeird ∧ HasOddCubeOrHigher w) := by rfl

/-- Existence of a primitive weird number whose greatest prime factor has multiplicity `≥ 2`. -/
def ExistsLargestPrimePowerSqPWN : Prop :=
  ∃ w : ℕ, w.PrimitiveWeird ∧ 2 ≤ w.factorization w.greatestPrimeFactor

/-- Definitional unfolding of `ExistsLargestPrimePowerSqPWN`. -/
theorem existsLargestPrimePowerSqPWN_def :
    ExistsLargestPrimePowerSqPWN =
      (∃ w : ℕ, w.PrimitiveWeird ∧ 2 ≤ w.factorization w.greatestPrimeFactor) := by rfl

/-- Existence of a non-primitive weird `w` with `w / w.greatestPrimeFactor` not weird. -/
def ExistsNonPrimitiveWeirdDivGreatestPrimeNotWeird : Prop :=
  ∃ w : ℕ, w.Weird ∧ ¬ w.PrimitiveWeird ∧ ¬ (w / w.greatestPrimeFactor).Weird

/-- Definitional unfolding of `ExistsNonPrimitiveWeirdDivGreatestPrimeNotWeird`. -/
theorem existsNonPrimitiveWeirdDivGreatestPrimeNotWeird_def :
    ExistsNonPrimitiveWeirdDivGreatestPrimeNotWeird =
      (∃ w : ℕ, w.Weird ∧ ¬ w.PrimitiveWeird ∧ ¬ (w / w.greatestPrimeFactor).Weird) := by rfl

/-- Every primitive weird number divided by its greatest prime factor is not weird. -/
theorem not_weird_div_greatestPrimeFactor_of_primitiveWeird {w : ℕ} (hw : w.PrimitiveWeird) :
    ¬ (w / w.greatestPrimeFactor).Weird := by
  have hw2 : 2 ≤ w := by
    have h0 := hw.pos; by_contra! hlt
    exact Nat.not_primitiveWeird_one ((show w = 1 by omega) ▸ hw)
  have hp_pr := Nat.greatestPrimeFactor_prime hw2
  exact hw.not_weird_of_mem_properDivisors (Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.greatestPrimeFactor_dvd hw2), Nat.div_lt_self hw.pos hp_pr.one_lt⟩)

/-- The OEIS A002975 characterization question ("a weird number is primitive iff divided by its
greatest prime factor it is not weird") holds iff `ExistsNonPrimitiveWeirdDivGreatestPrimeNotWeird`
is false. -/
theorem oeis_A002975_question_iff :
    (∀ w : ℕ, w.Weird → (w.PrimitiveWeird ↔ ¬ (w / w.greatestPrimeFactor).Weird)) ↔
      ¬ ExistsNonPrimitiveWeirdDivGreatestPrimeNotWeird := by
  rw [existsNonPrimitiveWeirdDivGreatestPrimeNotWeird_def]
  constructor
  · rintro h ⟨w, hw, hnpw, hndiv⟩
    exact hnpw ((h w hw).mpr hndiv)
  · intro hnot w hw
    refine ⟨not_weird_div_greatestPrimeFactor_of_primitiveWeird, fun hndiv ↦ ?_⟩
    by_contra hnpw
    exact hnot ⟨w, hw, hnpw, hndiv⟩

/-- **Benkoski–Erdős Conjecture**: there exist infinitely many primitive weird numbers. -/
theorem benkoski_erdos_conjecture_iff :
    Nat.InfinitelyManyPrimitiveWeirdConjecture ↔ {w : ℕ | w.PrimitiveWeird}.Infinite :=
  Nat.infinitelyManyPrimitiveWeirdConjecture_iff

/-- Boundedness of the abundancy index `σ(m) / m` over all weird numbers. -/
theorem erdos_weird_abundancy_bounded_iff :
    Nat.WeirdAbundancyBoundedConjecture ↔ ∃ C : ℚ, ∀ m : ℕ, m.Weird → m.abundancyIndex ≤ C :=
  Nat.weirdAbundancyBoundedConjecture_iff

/-- Every weird number is even, or equivalently no odd weird number exists. -/
theorem erdos_weird_even_iff :
    Nat.WeirdNumbersEvenConjecture ↔ ¬ ∃ w : ℕ, Odd w ∧ w.Weird :=
  Nat.weirdNumbersEvenConjecture_iff_not_exists_odd

/-- Certified existence of a primitive weird number with `Ω = 7` and one odd square factor. -/
theorem exists_primitiveWeird_omega_seven_one_odd_sq :
    ∃ w : ℕ, w.PrimitiveWeird ∧ Ω w = 7 ∧ countOddSquarePrimeFactors w = 1 := by
  refine ⟨w_t5_1, primitiveWeird_w_t5_1, ?_, ?_⟩
  · rw [w_t5_1_def, cardFactors_primePowProd w_t5_1_factors_primes]; rfl
  · rw [w_t5_1_def, countOddSquarePrimeFactors_primePowProd w_t5_1_factors_primes
      (by decide) (by decide)]; rfl

/-- Certified existence of a primitive weird number with `Ω = 12` and `2` square odd prime
factors. -/
theorem exists_primitiveWeird_omega_twelve_two_odd_sq :
    ∃ w : ℕ, w.PrimitiveWeird ∧ Ω w = 12 ∧ countOddSquarePrimeFactors w = 2 := by
  refine ⟨w_two_sq, primitiveWeird_w_two_sq, ?_, ?_⟩
  · rw [w_two_sq_def, cardFactors_primePowProd w_two_sq_factors_primes]; rfl
  · rw [w_two_sq_def, countOddSquarePrimeFactors_primePowProd w_two_sq_factors_primes
      (by decide) (by decide)]; rfl

end OpenProblemsAndWitnesses

end Papers.arxiv_1802_07178
