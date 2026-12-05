module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Sixth Binary Partition Function and Recurrences

Formalization of the sixth binary partition function $b'_k$, its partition-theoretic realization,
and the recurrences for $b'_k$, $b_k = b'_{2k}$ (OEIS A007729), and the zero-prepended sequence
$\hat{b}_k$ from Michael J. Collins and David Wilson, *Equivalence of OEIS A007729 and A174868*
(`EquivSeq.tex`, `arXiv:1812.11174v1`).

## Main declarations

- **Sixth binary representations (`Papers.arxiv_1812_11174`)**: `IsSixthBinaryRepr`,
  `isSixthBinaryRepr_def`, `isSixthBinaryRepr_iff`, `IsSixthBinaryRepr.coeff_le_five`,
  `IsSixthBinaryRepr.coeff_eq_zero_of_two_pow_gt`, `isSixthBinaryRepr_iff_sum_range`,
  `sixthBinaryReprs`, `mem_sixthBinaryReprs_iff`, `finite_sixthBinaryReprs`,
  `sixthBinaryPartitionRaw`, `sixthBinaryPartitionRaw_def`.
- **Bridge to `Nat.Partition`**: `IsPowerOfTwo`, `sixthBinaryPartitions`,
  `sixthBinaryReprsEquivPartitions`, `sixthBinaryPartitionRaw_eq_card_sixthBinaryPartitions`.
- **Explicit bijections and signed-index recurrences for $b'_k$**: `shiftRepr`, `consRepr`,
  `IsSixthBinaryRepr.even_zero_cases`, `sixthBinaryReprsEvenFiberEquiv`,
  `sixthBinaryReprsOddEquiv`, `sixthBinaryPartitionRawInt`, `sixthBinaryPartitionRawInt_natCast`,
  `sixthBinaryPartitionRawInt_of_neg`, `sixthBinaryPartitionRaw_zero`,
  `sixthBinaryPartitionRaw_one`, `sixthBinaryPartitionRaw_two`, `sixthBinaryPartitionRaw_three`,
  `sixthBinaryPartitionRaw_pos`, `sixthBinaryPartitionRaw_two_mul_add_one`,
  `sixthBinaryPartitionRawInt_two_mul_add_one`, `sixthBinaryPartitionRawInt_two_mul`,
  `sixthBinaryPartitionRaw_two_mul`, `sixthBinaryPartitionRaw_two_mul_add_four`,
  `sixthBinaryPartitionRaw_sub_one_eq_sub_two_of_even`,
  `sixthBinaryPartitionRaw_sub_one_eq_self_of_odd`, `sixthBinaryPartitionRaw_sub_one_eq_or`,
  `sixthBinaryPartitionRawInt_two_mul_of_even`, `sixthBinaryPartitionRawInt_two_mul_of_odd`,
  `sixthBinaryPartitionRaw_two_mul_of_even`, `sixthBinaryPartitionRaw_two_mul_of_odd`.
- **Sequence $b_k = b'_{2k}$ and zero-prepended sequence $\hat{b}_k$**: `sixthBinaryPartition`,
  `sixthBinaryPartition_zero`, `sixthBinaryPartition_one`, `sixthBinaryPartitionRaw_eq_div_two`,
  `sixthBinaryPartition_two_mul_eq_raw`, `sixthBinaryPartition_two_mul`,
  `sixthBinaryPartition_two_mul_succ`, `sixthBinaryPartition_two_mul_add_one_eq_raw`,
  `sixthBinaryPartition_two_mul_add_one`, `sixthBinaryPartition_two_mul_succ_add_one`,
  `sixthBinaryPartitionPrepended`, `sixthBinaryPartitionPrepended_zero`,
  `sixthBinaryPartitionPrepended_succ`, `sixthBinaryPartitionPrepended_one`,
  `sixthBinaryPartitionPrepended_of_pos`, `sixthBinaryPartitionPrepended_two_mul`,
  `sixthBinaryPartitionPrepended_two_mul_succ`, `sixthBinaryPartitionPrepended_two_mul_add_one`.

## Implementation notes

In `EquivSeq.tex` (lines 31–49), recurrences involving $k - 1$ or $k - 2$ follow the standard
combinatorial convention that partition counts at negative indices vanish ($b'_m = 0$ for $m < 0$).
We provide both the signed-index extension `sixthBinaryPartitionRawInt : ℤ → ℕ` (on which
$b'_{2k} = b'_k + b'_{k-1} + b'_{k-2}$ and its parity specializations hold for all
$k \in \mathbb{Z}$) and natural-number recurrences on `ℕ` with explicit index-bound hypotheses
(`2 ≤ k` or `1 ≤ k`) plus shifted-index forms (`k + 2` or `k + 1`).

## Source correspondence

Corresponds to `EquivSeq.tex` (`lines 24–49`):
- `lines 24–28`: `IsSixthBinaryRepr`, `sixthBinaryReprs`, `sixthBinaryPartitionRaw`,
  `sixthBinaryPartitions`, `sixthBinaryReprsEquivPartitions`,
  `sixthBinaryPartitionRaw_eq_card_sixthBinaryPartitions`.
- `lines 30–33`: `sixthBinaryReprsEvenFiberEquiv`, `sixthBinaryReprsOddEquiv`,
  `sixthBinaryPartitionRaw_two_mul_add_one`, `sixthBinaryPartitionRawInt_two_mul_add_one`,
  `sixthBinaryPartitionRawInt_two_mul`, `sixthBinaryPartitionRaw_two_mul`,
  `sixthBinaryPartitionRaw_two_mul_add_four`.
- `lines 34–38`: `sixthBinaryPartitionRaw_sub_one_eq_sub_two_of_even`,
  `sixthBinaryPartitionRaw_sub_one_eq_self_of_odd`, `sixthBinaryPartitionRaw_sub_one_eq_or`,
  `sixthBinaryPartitionRawInt_two_mul_of_even`, `sixthBinaryPartitionRawInt_two_mul_of_odd`,
  `sixthBinaryPartitionRaw_two_mul_of_even`, `sixthBinaryPartitionRaw_two_mul_of_odd`.
- `lines 40–44`: `sixthBinaryPartition`, `sixthBinaryPartition_zero`,
  `sixthBinaryPartition_one`, `sixthBinaryPartition_two_mul_eq_raw`,
  `sixthBinaryPartition_two_mul`, `sixthBinaryPartition_two_mul_succ`,
  `sixthBinaryPartition_two_mul_add_one_eq_raw`, `sixthBinaryPartition_two_mul_add_one`,
  `sixthBinaryPartition_two_mul_succ_add_one`.
- `lines 45–49`: `sixthBinaryPartitionPrepended`, `sixthBinaryPartitionPrepended_zero`,
  `sixthBinaryPartitionPrepended_succ`, `sixthBinaryPartitionPrepended_one`,
  `sixthBinaryPartitionPrepended_of_pos`, `sixthBinaryPartitionPrepended_two_mul`,
  `sixthBinaryPartitionPrepended_two_mul_succ`, `sixthBinaryPartitionPrepended_two_mul_add_one`.
-/

public section

open scoped Finset

namespace Papers.arxiv_1812_11174

/-! ### Private Helpers for Infinite Sums over Discrete `ℕ` and `ℤ` -/

private theorem hasSum_natCast_iff {f : ℕ → ℕ} {k : ℕ} :
    HasSum (fun i ↦ (f i : ℤ)) (k : ℤ) ↔ HasSum f k := by
  simp only [HasSum, nhds_discrete, Filter.tendsto_pure]
  constructor <;> intro h <;> filter_upwards [h] with s hs
  · exact_mod_cast hs
  · exact_mod_cast hs

private theorem coeff_mul_two_pow_le_of_hasSum {f : ℕ → ℕ} {k : ℕ} (h : HasSum f k) (i : ℕ) :
    f i ≤ k := by
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop, ∑ j ∈ s, f j = k := by
    simpa [HasSum, nhds_discrete, Filter.tendsto_pure] using h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s, hs⟩ := hev
  calc
    f i ≤ ∑ j ∈ insert i s, f j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_insert_self i s)
    _ = k := hs (insert i s) (Finset.subset_insert i s)

private theorem hasSum_int_nonneg {f : ℕ → ℤ} {m : ℤ} (hf : ∀ i, 0 ≤ f i) (h : HasSum f m) :
    0 ≤ m := by
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop, ∑ j ∈ s, f j = m := by
    simpa [HasSum, nhds_discrete, Filter.tendsto_pure] using h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s, hs⟩ := hev
  rw [← hs s le_rfl]
  exact Finset.sum_nonneg fun i _ ↦ hf i

private theorem sum_range_succ_shift (N : ℕ) (ε : ℕ → ℕ) :
    ∑ i ∈ Finset.range (N + 1), ε i * 2 ^ i =
      ε 0 + 2 * ∑ i ∈ Finset.range N, ε (i + 1) * 2 ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem sum_replicate_count_two_pow (N : ℕ) (ε : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ Finset.range N, Multiset.replicate (ε j) (2 ^ j)).count (2 ^ i) =
      if i < N then ε i else 0 := by
  have hcount : ∀ s : Finset ℕ,
      (∑ j ∈ s, Multiset.replicate (ε j) (2 ^ j)).count (2 ^ i) =
        ∑ j ∈ s, if j = i then ε j else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha,
        Multiset.count_replicate]
      have hinj : (2 ^ a : ℕ) = 2 ^ i ↔ a = i :=
        (Nat.pow_right_injective (by decide : 1 < 2)).eq_iff
      simp [hinj, eq_comm]
  rw [hcount (Finset.range N)]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hi))
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < N := Finset.mem_range.mp hj
    have hne : j ≠ i := fun h ↦ hi (h ▸ hjlt)
    simp [hne]

private theorem sum_replicate_count_not_pow (N : ℕ) (ε : ℕ → ℕ) {m : ℕ}
    (hm : ∀ j, m ≠ 2 ^ j) :
    (∑ j ∈ Finset.range N, Multiset.replicate (ε j) (2 ^ j)).count m = 0 := by
  have hcount : ∀ s : Finset ℕ,
      (∑ j ∈ s, Multiset.replicate (ε j) (2 ^ j)).count m = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate,
        ite_eq_right (hm a).symm]
  exact hcount (Finset.range N)

private theorem sum_replicate_sum (N : ℕ) (ε : ℕ → ℕ) :
    (∑ j ∈ Finset.range N, Multiset.replicate (ε j) (2 ^ j)).sum =
      ∑ j ∈ Finset.range N, ε j * 2 ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Multiset.sum_add, ih, Multiset.sum_replicate, smul_eq_mul,
      Finset.sum_range_succ]

/-! ### Sixth Binary Representations (`EquivSeq.tex` lines 24–28) -/

/-- A sequence `ε : ℕ → ℕ` is a sixth binary representation of `k` if every coefficient lies in
`{0, 1, 2, 3, 4, 5}` and `HasSum (fun i ↦ ε i * 2 ^ i) k`. -/
@[expose] def IsSixthBinaryRepr (k : ℕ) (ε : ℕ → ℕ) : Prop :=
  (∀ i, ε i ∈ ({0, 1, 2, 3, 4, 5} : Set ℕ)) ∧ HasSum (fun i ↦ ε i * 2 ^ i) k

/-- Definitional unfolding of `Papers.arxiv_1812_11174.IsSixthBinaryRepr`. -/
theorem isSixthBinaryRepr_def (k : ℕ) (ε : ℕ → ℕ) :
    IsSixthBinaryRepr k ε ↔
      (∀ i, ε i ∈ ({0, 1, 2, 3, 4, 5} : Set ℕ)) ∧ HasSum (fun i ↦ ε i * 2 ^ i) k := Iff.rfl

@[simp, grind =]
theorem isSixthBinaryRepr_iff {k : ℕ} {ε : ℕ → ℕ} :
    IsSixthBinaryRepr k ε ↔ (∀ i, ε i ≤ 5) ∧ HasSum (fun i ↦ ε i * 2 ^ i) k := by
  rw [isSixthBinaryRepr_def]
  refine and_congr_left' (forall_congr' fun i ↦ ?_)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Every coefficient of a sixth binary representation is at most `5`. -/
theorem IsSixthBinaryRepr.coeff_le_five {k : ℕ} {ε : ℕ → ℕ} (h : IsSixthBinaryRepr k ε)
    (i : ℕ) : ε i ≤ 5 :=
  (isSixthBinaryRepr_iff.mp h).1 i

/-- Any coefficient at index `i` with `k < 2 ^ i` in a sixth binary representation of `k` must
vanish. -/
theorem IsSixthBinaryRepr.coeff_eq_zero_of_two_pow_gt {k : ℕ} {ε : ℕ → ℕ}
    (h : IsSixthBinaryRepr k ε) {i : ℕ} (hi : k < 2 ^ i) : ε i = 0 := by
  have hle : ε i * 2 ^ i ≤ k := coeff_mul_two_pow_le_of_hasSum (isSixthBinaryRepr_iff.mp h).2 i
  by_contra hne
  have h1 : 1 ≤ ε i := Nat.one_le_iff_ne_zero.mpr hne
  have h2 : 2 ^ i ≤ ε i * 2 ^ i := Nat.le_mul_of_pos_left (2 ^ i) h1
  omega

/-- Characterization of `IsSixthBinaryRepr k ε` via a finite sum over `Finset.range N` whenever
`k < 2 ^ N`. -/
theorem isSixthBinaryRepr_iff_sum_range {k N : ℕ} (hN : k < 2 ^ N) {ε : ℕ → ℕ} :
    IsSixthBinaryRepr k ε ↔
      (∀ i, ε i ≤ 5) ∧ (∀ i ≥ N, ε i = 0) ∧ ∑ i ∈ Finset.range N, ε i * 2 ^ i = k := by
  constructor
  · intro h
    have h1 := (isSixthBinaryRepr_iff.mp h).1
    have h2 := (isSixthBinaryRepr_iff.mp h).2
    have hvan : ∀ i ≥ N, ε i = 0 := fun i hi ↦
      h.coeff_eq_zero_of_two_pow_gt (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) hi))
    refine ⟨h1, hvan, ?_⟩
    have hsum : HasSum (fun i ↦ ε i * 2 ^ i) (∑ i ∈ Finset.range N, ε i * 2 ^ i) := by
      refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      rw [hvan i hi, zero_mul]
    exact hsum.unique h2
  · rintro ⟨h1, hvan, hsum⟩
    rw [isSixthBinaryRepr_iff]
    refine ⟨h1, ?_⟩
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [hvan i hi, zero_mul]

/-- The set of all sixth binary representations of `k`. -/
@[expose] def sixthBinaryReprs (k : ℕ) : Set (ℕ → ℕ) :=
  {ε | IsSixthBinaryRepr k ε}

@[simp, grind =]
theorem mem_sixthBinaryReprs_iff {k : ℕ} {ε : ℕ → ℕ} :
    ε ∈ sixthBinaryReprs k ↔ IsSixthBinaryRepr k ε :=
  Iff.rfl

/-- There are only finitely many sixth binary representations of any natural number `k`. -/
theorem finite_sixthBinaryReprs (k : ℕ) : (sixthBinaryReprs k).Finite := by
  let f : sixthBinaryReprs k → (Fin k → Fin 6) := fun ε i ↦
    ⟨ε.1 i, Nat.lt_succ_of_le (ε.2.coeff_le_five i)⟩
  have hinj : Function.Injective f := by
    rintro ⟨ε₁, hε₁⟩ ⟨ε₂, hε₂⟩ hfeq
    apply Subtype.ext
    funext i
    dsimp
    by_cases hi : i < k
    · exact congrArg Fin.val (congrFun hfeq ⟨i, hi⟩)
    · have hk : k < 2 ^ i :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))
      rw [hε₁.coeff_eq_zero_of_two_pow_gt hk, hε₂.coeff_eq_zero_of_two_pow_gt hk]
  have : Finite (sixthBinaryReprs k) := Finite.of_injective f hinj
  exact Set.toFinite (sixthBinaryReprs k)

/-- The raw sixth binary partition count `b'_k`, defined as the cardinality of
`sixthBinaryReprs k`. -/
@[expose] noncomputable def sixthBinaryPartitionRaw (k : ℕ) : ℕ :=
  (sixthBinaryReprs k).ncard

/-- Definitional unfolding of `Papers.arxiv_1812_11174.sixthBinaryPartitionRaw`. -/
theorem sixthBinaryPartitionRaw_def (k : ℕ) :
    sixthBinaryPartitionRaw k = (sixthBinaryReprs k).ncard :=
  rfl

/-! ### Bridge to `Nat.Partition` -/

/-- Predicate asserting that `p : ℕ` is a power of two (`p = 2 ^ i` for some `i : ℕ`). -/
@[expose] def IsPowerOfTwo (p : ℕ) : Prop :=
  ∃ i : ℕ, p = 2 ^ i

/-- Definitional unfolding of `Papers.arxiv_1812_11174.IsPowerOfTwo`. -/
theorem isPowerOfTwo_def (p : ℕ) : IsPowerOfTwo p ↔ ∃ i : ℕ, p = 2 ^ i :=
  Iff.rfl

/-- Decidability of `Papers.arxiv_1812_11174.IsPowerOfTwo`. -/
instance instDecidablePredIsPowerOfTwo : DecidablePred IsPowerOfTwo := fun p ↦
  decidable_of_iff (∃ i ≤ p, p = 2 ^ i)
    ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ Nat.lt_two_pow_self.le, hi⟩⟩

/-- The finite set of partitions of `k` into powers of two where each part appears at most five
times. -/
@[expose] noncomputable def sixthBinaryPartitions (k : ℕ) : Finset k.Partition :=
  Nat.Partition.restricted k IsPowerOfTwo ∩ Nat.Partition.countRestricted k 6

/-- Definitional unfolding of `Papers.arxiv_1812_11174.sixthBinaryPartitions`. -/
theorem sixthBinaryPartitions_def (k : ℕ) :
    sixthBinaryPartitions k =
      Nat.Partition.restricted k IsPowerOfTwo ∩ Nat.Partition.countRestricted k 6 :=
  rfl

@[simp, grind =]
theorem mem_sixthBinaryPartitions_iff {k : ℕ} {p : k.Partition} :
    p ∈ sixthBinaryPartitions k ↔
      (∀ m ∈ p.parts, IsPowerOfTwo m) ∧ (∀ m ∈ p.parts, p.parts.count m ≤ 5) := by
  rw [sixthBinaryPartitions_def, Finset.mem_inter, Nat.Partition.restricted,
    Nat.Partition.countRestricted]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ forall₂_congr fun m _ ↦ Nat.lt_succ_iff

/-- Explicit bundled bijection between sixth binary representations of `k` and partitions of `k`
into powers of two with multiplicity at most `5`. -/
noncomputable def sixthBinaryReprsEquivPartitions (k : ℕ) :
    sixthBinaryReprs k ≃ sixthBinaryPartitions k where
  toFun ε := by
    have hε := (isSixthBinaryRepr_iff_sum_range Nat.lt_two_pow_self).mp ε.2
    let parts : Multiset ℕ := ∑ i ∈ Finset.range k, Multiset.replicate (ε.1 i) (2 ^ i)
    have hparts_mem : ∀ m ∈ parts, ∃ i ∈ Finset.range k, m = 2 ^ i := by
      have aux : ∀ s : Finset ℕ, ∀ m ∈ ∑ i ∈ s, Multiset.replicate (ε.1 i) (2 ^ i),
          ∃ i ∈ s, m = 2 ^ i := by
        intro s m hm
        induction s using Finset.induction_on with
        | empty => simp at hm
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.mem_add] at hm
          rcases hm with hm | hm
          · exact ⟨a, Finset.mem_insert_self a s, Multiset.eq_of_mem_replicate hm⟩
          · obtain ⟨i, his, rfl⟩ := ih hm
            exact ⟨i, Finset.mem_insert_of_mem his, rfl⟩
      exact aux (Finset.range k)
    let p : k.Partition :=
      { parts := parts
        parts_pos := fun {m} hm ↦ by
          obtain ⟨i, _, rfl⟩ := hparts_mem m hm
          exact pow_pos (by decide) i
        parts_sum := by
          rw [sum_replicate_sum, hε.2.2] }
    refine ⟨p, ?_⟩
    rw [mem_sixthBinaryPartitions_iff]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := hparts_mem m hm
      exact ⟨i, rfl⟩
    · obtain ⟨i, _, rfl⟩ := hparts_mem m hm
      change parts.count (2 ^ i) ≤ 5
      rw [sum_replicate_count_two_pow]
      split_ifs
      · exact hε.1 i
      · exact Nat.zero_le 5
  invFun p := by
    have hp := mem_sixthBinaryPartitions_iff.mp p.2
    refine ⟨fun i ↦ p.1.parts.count (2 ^ i), ?_⟩
    rw [mem_sixthBinaryReprs_iff, isSixthBinaryRepr_iff_sum_range Nat.lt_two_pow_self]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · by_cases hmem : 2 ^ i ∈ p.1.parts
      · exact hp.2 (2 ^ i) hmem
      · rw [Multiset.count_eq_zero.mpr hmem]
        exact Nat.zero_le 5
    · refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
      have hle : 2 ^ i ≤ k := Nat.Partition.le_of_mem_parts hmem
      have hlt : k < 2 ^ i :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hi)
      omega
    · have hsub : p.1.parts.toFinset ⊆ (Finset.range k).image (2 ^ ·) := by
        intro m hm
        rw [Multiset.mem_toFinset] at hm
        obtain ⟨i, rfl⟩ := hp.1 m hm
        have hle : 2 ^ i ≤ k := Nat.Partition.le_of_mem_parts hm
        have hik : i < k := by
          by_contra hge
          have hlt : k < 2 ^ i :=
            lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (not_lt.mp hge))
          omega
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩
      calc
        ∑ i ∈ Finset.range k, p.1.parts.count (2 ^ i) * 2 ^ i =
            ∑ m ∈ (Finset.range k).image (2 ^ ·), p.1.parts.count m * m := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Nat.pow_right_injective (by decide : 1 < 2) hab
        _ = ∑ m ∈ p.1.parts.toFinset, p.1.parts.count m * m := by
          symm
          refine Finset.sum_subset hsub fun m _ hm ↦ ?_
          rw [Multiset.mem_toFinset] at hm
          rw [Multiset.count_eq_zero.mpr hm, zero_mul]
        _ = p.1.parts.sum := (Finset.sum_multiset_count p.1.parts).symm
        _ = k := p.1.parts_sum
  left_inv ε := by
    have hε := (isSixthBinaryRepr_iff_sum_range Nat.lt_two_pow_self).mp ε.2
    apply Subtype.ext
    funext i
    dsimp
    rw [sum_replicate_count_two_pow]
    split_ifs with hi
    · rfl
    · exact (hε.2.1 i (not_lt.mp hi)).symm
  right_inv p := by
    have hp := mem_sixthBinaryPartitions_iff.mp p.2
    apply Subtype.ext
    apply Nat.Partition.ext
    rw [Multiset.ext]
    intro m
    dsimp
    by_cases hm : IsPowerOfTwo m
    · obtain ⟨i, rfl⟩ := hm
      rw [sum_replicate_count_two_pow]
      split_ifs with hi
      · rfl
      · symm
        refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
        have hle : 2 ^ i ≤ k := Nat.Partition.le_of_mem_parts hmem
        have hlt : k < 2 ^ i :=
          lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))
        omega
    · rw [sum_replicate_count_not_pow k (fun j ↦ p.1.parts.count (2 ^ j))
        (fun j h ↦ hm ⟨j, h⟩)]
      symm
      exact Multiset.count_eq_zero.mpr fun hmem ↦ hm (hp.1 m hmem)

@[simp]
theorem sixthBinaryReprsEquivPartitions_apply_parts_count (k : ℕ) (ε : sixthBinaryReprs k)
    (i : ℕ) : (sixthBinaryReprsEquivPartitions k ε).1.parts.count (2 ^ i) = ε.1 i := by
  have hε := (isSixthBinaryRepr_iff_sum_range Nat.lt_two_pow_self).mp ε.2
  change (∑ j ∈ Finset.range k, Multiset.replicate (ε.1 j) (2 ^ j)).count (2 ^ i) = ε.1 i
  rw [sum_replicate_count_two_pow]
  split_ifs with hi
  · rfl
  · exact (hε.2.1 i (not_lt.mp hi)).symm

@[simp]
theorem sixthBinaryReprsEquivPartitions_symm_apply (k : ℕ) (p : sixthBinaryPartitions k)
    (i : ℕ) : ((sixthBinaryReprsEquivPartitions k).symm p).1 i = p.1.parts.count (2 ^ i) := by
  dsimp [sixthBinaryReprsEquivPartitions]

/-- The raw sixth binary partition count `sixthBinaryPartitionRaw k` equals the cardinality of the
partition finset `sixthBinaryPartitions k`. -/
theorem sixthBinaryPartitionRaw_eq_card_sixthBinaryPartitions (k : ℕ) :
    sixthBinaryPartitionRaw k = #(sixthBinaryPartitions k) := by
  rw [sixthBinaryPartitionRaw_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (sixthBinaryReprsEquivPartitions k), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-! ### Shift/Prepend Operations and Explicit Bijections (`EquivSeq.tex` lines 29–34) -/

/-- Drop the index-`0` coefficient of a sequence `ε : ℕ → ℕ`. -/
@[expose] def shiftRepr (ε : ℕ → ℕ) : ℕ → ℕ :=
  fun i ↦ ε (i + 1)

/-- Prepend `c : ℕ` at index `0` before a sequence `ε : ℕ → ℕ`. -/
@[expose] def consRepr (c : ℕ) (ε : ℕ → ℕ) : ℕ → ℕ := fun i ↦
  match i with
  | 0 => c
  | i + 1 => ε i

@[simp] theorem shiftRepr_apply (ε : ℕ → ℕ) (i : ℕ) : shiftRepr ε i = ε (i + 1) := rfl
@[simp] theorem consRepr_zero (c : ℕ) (ε : ℕ → ℕ) : consRepr c ε 0 = c := rfl
@[simp] theorem consRepr_succ (c : ℕ) (ε : ℕ → ℕ) (i : ℕ) : consRepr c ε (i + 1) = ε i := rfl
@[simp] theorem shiftRepr_consRepr (c : ℕ) (ε : ℕ → ℕ) : shiftRepr (consRepr c ε) = ε := rfl

@[simp]
theorem consRepr_shiftRepr (ε : ℕ → ℕ) : consRepr (ε 0) (shiftRepr ε) = ε := by
  funext i; cases i <;> rfl

private theorem hasSum_consRepr_int_iff (c : ℕ) (ε : ℕ → ℕ) (k : ℤ) :
    HasSum (fun i : ℕ ↦ (consRepr c ε i : ℤ) * 2 ^ i) (2 * k + c) ↔
      HasSum (fun i : ℕ ↦ (ε i : ℤ) * 2 ^ i) k := by
  have h1 : HasSum (fun i : ℕ ↦ (consRepr c ε (i + 1) : ℤ) * 2 ^ (i + 1)) (2 * k) ↔
      HasSum (fun i : ℕ ↦ (consRepr c ε i : ℤ) * 2 ^ i) (2 * k + c) := by
    convert hasSum_nat_add_iff' (f := fun i : ℕ ↦ (consRepr c ε i : ℤ) * 2 ^ i)
      (g := 2 * k + c) 1 using 2
    simp
  rw [← h1]
  have hmul : (fun i : ℕ ↦ (consRepr c ε (i + 1) : ℤ) * 2 ^ (i + 1)) =
      fun i : ℕ ↦ 2 * ((ε i : ℤ) * 2 ^ i) := by
    funext i; simp only [consRepr_succ, pow_succ]; ring
  rw [hmul]
  simp only [HasSum, nhds_discrete, Filter.tendsto_pure]
  constructor <;> intro h <;> filter_upwards [h] with s hs
  · rw [← Finset.mul_sum] at hs; omega
  · rw [← Finset.mul_sum, hs]

private theorem hasSum_consRepr_nat_iff (c : ℕ) (ε : ℕ → ℕ) (k : ℕ) :
    HasSum (fun i ↦ consRepr c ε i * 2 ^ i) (2 * k + c) ↔ HasSum (fun i ↦ ε i * 2 ^ i) k := by
  rw [← hasSum_natCast_iff, ← hasSum_natCast_iff]; push_cast
  exact hasSum_consRepr_int_iff c ε k

private theorem hasSum_update_zero_int_iff (ε : ℕ → ℕ) (c : ℕ) (m : ℤ) :
    HasSum (fun i : ℕ ↦ (Function.update ε 0 c i : ℤ) * 2 ^ i) (m + c - ε 0) ↔
      HasSum (fun i : ℕ ↦ (ε i : ℤ) * 2 ^ i) m := by
  have hdiff : (fun i : ℕ ↦ (Function.update ε 0 c i : ℤ) * 2 ^ i) =
      fun i : ℕ ↦ (ε i : ℤ) * 2 ^ i + if i = 0 then (c : ℤ) - ε 0 else 0 := by
    funext i; by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  have hdelta : HasSum (fun i : ℕ ↦ if i = 0 then (c : ℤ) - ε 0 else 0) ((c : ℤ) - ε 0) :=
    hasSum_ite_eq (0 : ℕ) ((c : ℤ) - ε 0)
  rw [hdiff]
  exact ⟨fun h ↦ by simpa [add_sub_assoc] using h.sub hdelta,
    fun h ↦ by simpa [add_sub_assoc] using h.add hdelta⟩

/-- In any sixth binary representation of an even number `2 * k`, the index-`0` coefficient is
`0`, `2`, or `4`. -/
theorem IsSixthBinaryRepr.even_zero_cases {k : ℕ} {ε : ℕ → ℕ} (h : IsSixthBinaryRepr (2 * k) ε) :
    ε 0 = 0 ∨ ε 0 = 2 ∨ ε 0 = 4 := by
  have hlt : 2 * k < 2 ^ (2 * k + 1) := lt_trans (Nat.lt_succ_self (2 * k)) Nat.lt_two_pow_self
  have hshift := ((isSixthBinaryRepr_iff_sum_range hlt).mp h).2.2
  rw [sum_range_succ_shift] at hshift
  have h0 : ε 0 ≤ 5 := h.coeff_le_five 0
  omega

private theorem odd_zero_cases {k : ℕ} {ε : ℕ → ℕ} (h : IsSixthBinaryRepr (2 * k + 1) ε) :
    ε 0 = 1 ∨ ε 0 = 3 ∨ ε 0 = 5 := by
  have hlt : 2 * k + 1 < 2 ^ (2 * k + 2) :=
    lt_trans (Nat.lt_succ_self (2 * k + 1)) Nat.lt_two_pow_self
  have hshift := ((isSixthBinaryRepr_iff_sum_range hlt).mp h).2.2
  rw [sum_range_succ_shift] at hshift
  have h0 : ε 0 ≤ 5 := h.coeff_le_five 0
  omega

/-- Explicit fiber bijection between sixth binary representations of `2 * k` with `ε 0 = 2 * j`
(`j ≤ 2`, `j ≤ k`) and sixth binary representations of `k - j`. -/
def sixthBinaryReprsEvenFiberEquiv (k j : ℕ) (hj : j ≤ 2) (hjk : j ≤ k) :
    {ε : ℕ → ℕ // IsSixthBinaryRepr (2 * k) ε ∧ ε 0 = 2 * j} ≃ sixthBinaryReprs (k - j) where
  toFun ε := by
    refine ⟨shiftRepr ε.1, ?_⟩
    rw [mem_sixthBinaryReprs_iff, isSixthBinaryRepr_iff]
    refine ⟨fun i ↦ ε.2.1.coeff_le_five (i + 1), ?_⟩
    have hcons : consRepr (2 * j) (shiftRepr ε.1) = ε.1 := by
      funext i; cases i with | zero => exact ε.2.2.symm | succ i => rfl
    have h2k : 2 * (k - j) + 2 * j = 2 * k := by omega
    rw [← hasSum_consRepr_nat_iff (2 * j), hcons, h2k]
    exact (isSixthBinaryRepr_iff.mp ε.2.1).2
  invFun η := by
    refine ⟨consRepr (2 * j) η.1, ⟨?_, rfl⟩⟩
    rw [isSixthBinaryRepr_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · cases i with | zero => simp; omega | succ i => exact η.2.coeff_le_five i
    · have h2k : 2 * k = 2 * (k - j) + 2 * j := by omega
      rw [h2k, hasSum_consRepr_nat_iff]; exact (isSixthBinaryRepr_iff.mp η.2).2
  left_inv ε := by
    apply Subtype.ext; funext i; cases i with | zero => exact ε.2.2.symm | succ i => rfl
  right_inv η := Subtype.ext rfl

@[simp]
theorem sixthBinaryReprsEvenFiberEquiv_apply (k j : ℕ) (hj : j ≤ 2) (hjk : j ≤ k)
    (ε : {ε : ℕ → ℕ // IsSixthBinaryRepr (2 * k) ε ∧ ε 0 = 2 * j}) :
    (sixthBinaryReprsEvenFiberEquiv k j hj hjk ε).1 = shiftRepr ε.1 := by
  dsimp [sixthBinaryReprsEvenFiberEquiv]

@[simp]
theorem sixthBinaryReprsEvenFiberEquiv_symm_apply (k j : ℕ) (hj : j ≤ 2) (hjk : j ≤ k)
    (η : sixthBinaryReprs (k - j)) :
    ((sixthBinaryReprsEvenFiberEquiv k j hj hjk).symm η).1 = consRepr (2 * j) η.1 := by
  dsimp [sixthBinaryReprsEvenFiberEquiv]

/-- Explicit bijection between sixth binary representations of `2 * k` and `2 * k + 1`, obtained
by adding `1` to `ε 0`. -/
def sixthBinaryReprsOddEquiv (k : ℕ) :
    sixthBinaryReprs (2 * k) ≃ sixthBinaryReprs (2 * k + 1) where
  toFun ε := by
    refine ⟨Function.update ε.1 0 (ε.1 0 + 1), ?_⟩
    have heven := ε.2.even_zero_cases
    rw [mem_sixthBinaryReprs_iff, isSixthBinaryRepr_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp; omega
      · simp [hi, ε.2.coeff_le_five i]
    · rw [← hasSum_natCast_iff]
      have hhas : HasSum (fun i : ℕ ↦ (ε.1 i : ℤ) * 2 ^ i) (2 * k : ℕ) :=
        hasSum_natCast_iff.mpr (isSixthBinaryRepr_iff.mp ε.2).2
      have hupd := (hasSum_update_zero_int_iff ε.1 (ε.1 0 + 1) ((2 * k : ℕ) : ℤ)).mpr hhas
      have heq : ((2 * k + 1 : ℕ) : ℤ) =
          ((2 * k : ℕ) : ℤ) + ((ε.1 0 + 1 : ℕ) : ℤ) - (ε.1 0 : ℤ) := by push_cast; ring
      rwa [heq]
  invFun η := by
    refine ⟨Function.update η.1 0 (η.1 0 - 1), ?_⟩
    have hodd := odd_zero_cases η.2
    rw [mem_sixthBinaryReprs_iff, isSixthBinaryRepr_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp; omega
      · simp [hi, η.2.coeff_le_five i]
    · rw [← hasSum_natCast_iff]
      have hhas : HasSum (fun i : ℕ ↦ (η.1 i : ℤ) * 2 ^ i) (2 * k + 1 : ℕ) :=
        hasSum_natCast_iff.mpr (isSixthBinaryRepr_iff.mp η.2).2
      have hupd := (hasSum_update_zero_int_iff η.1 (η.1 0 - 1) ((2 * k + 1 : ℕ) : ℤ)).mpr hhas
      have h1 : 1 ≤ η.1 0 := by omega
      have heq : ((2 * k : ℕ) : ℤ) =
          ((2 * k + 1 : ℕ) : ℤ) + ((η.1 0 - 1 : ℕ) : ℤ) - (η.1 0 : ℤ) := by push_cast [h1]; ring
      rwa [heq]
  left_inv ε := by apply Subtype.ext; simp [Function.update_idem]
  right_inv η := by
    have hodd := odd_zero_cases η.2
    have h1 : 1 ≤ η.1 0 := by omega
    apply Subtype.ext; simp [Function.update_idem, h1]

@[simp]
theorem sixthBinaryReprsOddEquiv_apply (k : ℕ) (ε : sixthBinaryReprs (2 * k)) :
    (sixthBinaryReprsOddEquiv k ε).1 = Function.update ε.1 0 (ε.1 0 + 1) := by
  dsimp [sixthBinaryReprsOddEquiv]

@[simp]
theorem sixthBinaryReprsOddEquiv_symm_apply (k : ℕ) (η : sixthBinaryReprs (2 * k + 1)) :
    ((sixthBinaryReprsOddEquiv k).symm η).1 = Function.update η.1 0 (η.1 0 - 1) := by
  dsimp [sixthBinaryReprsOddEquiv]

/-! ### Signed-Index Extension and Recurrences for `b'_k` (`EquivSeq.tex` lines 30–38) -/

/-- Signed-index extension of `sixthBinaryPartitionRaw` to `ℤ`, vanishing for negative indices
and agreeing with `sixthBinaryPartitionRaw k` on `k : ℕ`. -/
@[expose] noncomputable def sixthBinaryPartitionRawInt (m : ℤ) : ℕ :=
  {ε : ℕ → ℕ | (∀ i, ε i ∈ ({0, 1, 2, 3, 4, 5} : Set ℕ)) ∧
    HasSum (fun i : ℕ ↦ (ε i : ℤ) * 2 ^ i) m}.ncard

/-- Definitional unfolding of `Papers.arxiv_1812_11174.sixthBinaryPartitionRawInt`. -/
theorem sixthBinaryPartitionRawInt_def (m : ℤ) :
    sixthBinaryPartitionRawInt m =
      {ε : ℕ → ℕ | (∀ i, ε i ∈ ({0, 1, 2, 3, 4, 5} : Set ℕ)) ∧
        HasSum (fun i : ℕ ↦ (ε i : ℤ) * 2 ^ i) m}.ncard := rfl

@[simp]
theorem sixthBinaryPartitionRawInt_natCast (k : ℕ) :
    sixthBinaryPartitionRawInt (k : ℤ) = sixthBinaryPartitionRaw k := by
  rw [sixthBinaryPartitionRawInt_def, sixthBinaryPartitionRaw_def]
  congr 1; ext ε
  simp only [Set.mem_ofPred_eq, mem_sixthBinaryReprs_iff, isSixthBinaryRepr_def]
  exact and_congr_right fun _ ↦ hasSum_natCast_iff

/-- For every negative integer `m`, `sixthBinaryPartitionRawInt m = 0`. -/
theorem sixthBinaryPartitionRawInt_of_neg {m : ℤ} (hm : m < 0) :
    sixthBinaryPartitionRawInt m = 0 := by
  rw [sixthBinaryPartitionRawInt_def]
  have hempty : {ε : ℕ → ℕ | (∀ i, ε i ∈ ({0, 1, 2, 3, 4, 5} : Set ℕ)) ∧
      HasSum (fun i : ℕ ↦ (ε i : ℤ) * 2 ^ i) m} = ∅ := by
    ext ε; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hsum
    have := hasSum_int_nonneg (fun i ↦ mul_nonneg (Int.natCast_nonneg _) (by positivity)) hsum
    omega
  rw [hempty, Set.ncard_empty]

/-- Base value `b'_0 = 1`. -/
@[simp, grind =]
theorem sixthBinaryPartitionRaw_zero : sixthBinaryPartitionRaw 0 = 1 := by
  rw [sixthBinaryPartitionRaw_def]
  have hset : sixthBinaryReprs 0 = {fun _ ↦ 0} := by
    ext ε; simp only [mem_sixthBinaryReprs_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ funext fun i ↦ h.coeff_eq_zero_of_two_pow_gt (pow_pos (by decide) i), ?_⟩
    rintro rfl; rw [isSixthBinaryRepr_iff]; exact ⟨fun _ ↦ Nat.zero_le 5, by simp⟩
  rw [hset, Set.ncard_singleton]

/-- Odd repetition recurrence `b'_{2k+1} = b'_{2k}` on `ℕ`. -/
theorem sixthBinaryPartitionRaw_two_mul_add_one (k : ℕ) :
    sixthBinaryPartitionRaw (2 * k + 1) = sixthBinaryPartitionRaw (2 * k) := by
  rw [sixthBinaryPartitionRaw_def, sixthBinaryPartitionRaw_def]
  exact (Set.ncard_congr' (sixthBinaryReprsOddEquiv k)).symm

/-- Base value `b'_1 = 1`. -/
@[simp, grind =]
theorem sixthBinaryPartitionRaw_one : sixthBinaryPartitionRaw 1 = 1 := by
  simpa using (sixthBinaryPartitionRaw_two_mul_add_one 0).trans sixthBinaryPartitionRaw_zero

/-- Odd repetition recurrence `b'_{2k+1} = b'_{2k}` extended to `ℤ`. -/
theorem sixthBinaryPartitionRawInt_two_mul_add_one (k : ℤ) :
    sixthBinaryPartitionRawInt (2 * k + 1) = sixthBinaryPartitionRawInt (2 * k) := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    have h1 : (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, sixthBinaryPartitionRawInt_natCast, sixthBinaryPartitionRawInt_natCast]
    exact sixthBinaryPartitionRaw_two_mul_add_one k
  · rw [sixthBinaryPartitionRawInt_of_neg (by omega), sixthBinaryPartitionRawInt_of_neg (by omega)]

private theorem ncard_even_fiber (k j : ℕ) (hj : j ≤ 2) :
    {ε : ℕ → ℕ | IsSixthBinaryRepr (2 * k) ε ∧ ε 0 = 2 * j}.ncard =
      sixthBinaryPartitionRawInt ((k : ℤ) - j) := by
  by_cases hjk : j ≤ k
  · have hksub : ((k : ℤ) - j) = ((k - j : ℕ) : ℤ) := by omega
    rw [hksub, sixthBinaryPartitionRawInt_natCast, sixthBinaryPartitionRaw_def]
    exact Set.ncard_congr' (sixthBinaryReprsEvenFiberEquiv k j hj hjk)
  · rw [sixthBinaryPartitionRawInt_of_neg (by omega)]
    have hempty : {ε : ℕ → ℕ | IsSixthBinaryRepr (2 * k) ε ∧ ε 0 = 2 * j} = ∅ := by
      ext ε; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h h0
      have := coeff_mul_two_pow_le_of_hasSum (isSixthBinaryRepr_iff.mp h).2 0
      omega
    rw [hempty, Set.ncard_empty]

/-- Signed-index recurrence `b'_{2k} = b'_k + b'_{k-1} + b'_{k-2}` for all `k : ℤ`. -/
theorem sixthBinaryPartitionRawInt_two_mul (k : ℤ) :
    sixthBinaryPartitionRawInt (2 * k) =
      sixthBinaryPartitionRawInt k + sixthBinaryPartitionRawInt (k - 1) +
        sixthBinaryPartitionRawInt (k - 2) := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    have h2k : 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [h2k, sixthBinaryPartitionRawInt_natCast, sixthBinaryPartitionRaw_def]
    let S0 : Set (ℕ → ℕ) := {ε | IsSixthBinaryRepr (2 * k) ε ∧ ε 0 = 0}
    let S1 : Set (ℕ → ℕ) := {ε | IsSixthBinaryRepr (2 * k) ε ∧ ε 0 = 2}
    let S2 : Set (ℕ → ℕ) := {ε | IsSixthBinaryRepr (2 * k) ε ∧ ε 0 = 4}
    have hunion : sixthBinaryReprs (2 * k) = S0 ∪ S1 ∪ S2 := by
      ext ε; simp only [S0, S1, S2, mem_sixthBinaryReprs_iff, Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, ?_⟩
      · rcases h.even_zero_cases with h0 | h0 | h0
        · exact Or.inl (Or.inl ⟨h, h0⟩)
        · exact Or.inl (Or.inr ⟨h, h0⟩)
        · exact Or.inr ⟨h, h0⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hfin : (sixthBinaryReprs (2 * k)).Finite := finite_sixthBinaryReprs (2 * k)
    have hfin0 : S0.Finite := hfin.subset fun _ h ↦ h.1
    have hfin1 : S1.Finite := hfin.subset fun _ h ↦ h.1
    have hfin2 : S2.Finite := hfin.subset fun _ h ↦ h.1
    have hd01 : Disjoint S0 S1 := Set.disjoint_left.mpr fun _ h0 h1 ↦ by
      simp only [S0, S1, Set.mem_ofPred_eq] at h0 h1; omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := Set.disjoint_left.mpr fun _ h01 h2 ↦ by
      simp only [S0, S1, S2, Set.mem_union, Set.mem_ofPred_eq] at h01 h2
      rcases h01 with h0 | h1 <;> omega
    rw [hunion, Set.ncard_union_eq hd012 (hfin0.union hfin1) hfin2,
      Set.ncard_union_eq hd01 hfin0 hfin1]
    have hc0 : S0.ncard = sixthBinaryPartitionRawInt k := by
      simpa [S0] using ncard_even_fiber k 0 (by decide)
    have hc1 : S1.ncard = sixthBinaryPartitionRawInt ((k : ℤ) - 1) := by
      simpa [S1] using ncard_even_fiber k 1 (by decide)
    have hc2 : S2.ncard = sixthBinaryPartitionRawInt ((k : ℤ) - 2) := by
      simpa [S2] using ncard_even_fiber k 2 (by decide)
    rw [hc0, hc1, hc2]
  · rw [sixthBinaryPartitionRawInt_of_neg (by omega), sixthBinaryPartitionRawInt_of_neg hk,
      sixthBinaryPartitionRawInt_of_neg (by omega), sixthBinaryPartitionRawInt_of_neg (by omega)]

/-- Recurrence `b'_{2k} = b'_k + b'_{k-1} + b'_{k-2}` for `k ≥ 2`. -/
theorem sixthBinaryPartitionRaw_two_mul {k : ℕ} (hk : 2 ≤ k) :
    sixthBinaryPartitionRaw (2 * k) =
      sixthBinaryPartitionRaw k + sixthBinaryPartitionRaw (k - 1) +
        sixthBinaryPartitionRaw (k - 2) := by
  have h := sixthBinaryPartitionRawInt_two_mul (k : ℤ)
  have h2k : 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  have hk1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hk2 : (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) := by omega
  rw [h2k, hk1, hk2] at h
  simpa only [sixthBinaryPartitionRawInt_natCast] using h

/-- Shifted recurrence `b'_{2(k+2)} = b'_{k+2} + b'_{k+1} + b'_k` for all `k : ℕ`. -/
theorem sixthBinaryPartitionRaw_two_mul_add_four (k : ℕ) :
    sixthBinaryPartitionRaw (2 * (k + 2)) =
      sixthBinaryPartitionRaw (k + 2) + sixthBinaryPartitionRaw (k + 1) +
        sixthBinaryPartitionRaw k :=
  sixthBinaryPartitionRaw_two_mul (by omega : 2 ≤ k + 2)

/-- Small value `b'_2 = 2`. -/
theorem sixthBinaryPartitionRaw_two : sixthBinaryPartitionRaw 2 = 2 := by
  have h := sixthBinaryPartitionRawInt_two_mul ((1 : ℕ) : ℤ)
  rw [show 2 * ((1 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) from rfl,
    show ((1 : ℕ) : ℤ) - 2 = -1 from rfl,
    sixthBinaryPartitionRawInt_of_neg (by decide : (-1 : ℤ) < 0)] at h
  simpa only [sixthBinaryPartitionRawInt_natCast, sixthBinaryPartitionRaw_one,
    sixthBinaryPartitionRaw_zero, add_zero] using h

/-- Small value `b'_3 = 2`. -/
theorem sixthBinaryPartitionRaw_three : sixthBinaryPartitionRaw 3 = 2 := by
  simpa using (sixthBinaryPartitionRaw_two_mul_add_one 1).trans sixthBinaryPartitionRaw_two

/-- Every natural number `k` has at least one sixth binary representation, so
`0 < sixthBinaryPartitionRaw k`. -/
theorem sixthBinaryPartitionRaw_pos (k : ℕ) : 0 < sixthBinaryPartitionRaw k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · rw [sixthBinaryPartitionRaw_two]; decide
    · rcases Nat.even_or_odd (k + 3) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have heq : k + 3 = 2 * m := by omega
        rw [heq, sixthBinaryPartitionRaw_two_mul (by omega)]
        have := ih m (by omega); omega
      · rw [hm, sixthBinaryPartitionRaw_two_mul_add_one]
        exact ih (2 * m) (by omega)

/-- For even `k ≥ 2`, `b'_{k-1} = b'_{k-2}`. -/
theorem sixthBinaryPartitionRaw_sub_one_eq_sub_two_of_even {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    sixthBinaryPartitionRaw (k - 1) = sixthBinaryPartitionRaw (k - 2) := by
  obtain ⟨m, rfl⟩ := hk
  have hsub1 : m + m - 1 = 2 * (m - 1) + 1 := by omega
  have hsub2 : m + m - 2 = 2 * (m - 1) := by omega
  rw [hsub1, hsub2]; exact sixthBinaryPartitionRaw_two_mul_add_one (m - 1)

/-- For odd `k`, `b'_{k-1} = b'_k`. -/
theorem sixthBinaryPartitionRaw_sub_one_eq_self_of_odd {k : ℕ} (hk : Odd k) :
    sixthBinaryPartitionRaw (k - 1) = sixthBinaryPartitionRaw k := by
  obtain ⟨m, rfl⟩ := hk
  rw [Nat.add_sub_cancel]; exact (sixthBinaryPartitionRaw_two_mul_add_one m).symm

/-- For every `k ≥ 2`, `b'_{k-1}` equals either `b'_k` or `b'_{k-2}`. -/
theorem sixthBinaryPartitionRaw_sub_one_eq_or {k : ℕ} (hk : 2 ≤ k) :
    sixthBinaryPartitionRaw (k - 1) = sixthBinaryPartitionRaw k ∨
      sixthBinaryPartitionRaw (k - 1) = sixthBinaryPartitionRaw (k - 2) := by
  rcases Nat.even_or_odd k with hke | hko
  · exact Or.inr (sixthBinaryPartitionRaw_sub_one_eq_sub_two_of_even hke hk)
  · exact Or.inl (sixthBinaryPartitionRaw_sub_one_eq_self_of_odd hko)

/-- Signed-index even recurrence `b'_{2k} = 2 b'_{k-1} + b'_k` for even `k : ℤ`. -/
theorem sixthBinaryPartitionRawInt_two_mul_of_even {k : ℤ} (hk : Even k) :
    sixthBinaryPartitionRawInt (2 * k) =
      2 * sixthBinaryPartitionRawInt (k - 1) + sixthBinaryPartitionRawInt k := by
  obtain ⟨m, rfl⟩ := hk
  have h := sixthBinaryPartitionRawInt_two_mul (m + m)
  have h1 : m + m - 1 = 2 * (m - 1) + 1 := by ring
  have h2 : m + m - 2 = 2 * (m - 1) := by ring
  rw [h1, h2] at h; rw [h1]; rw [sixthBinaryPartitionRawInt_two_mul_add_one (m - 1)] at h ⊢; omega

/-- Signed-index odd recurrence `b'_{2k} = 2 b'_{k-1} + b'_{k-2}` for odd `k : ℤ`. -/
theorem sixthBinaryPartitionRawInt_two_mul_of_odd {k : ℤ} (hk : Odd k) :
    sixthBinaryPartitionRawInt (2 * k) =
      2 * sixthBinaryPartitionRawInt (k - 1) + sixthBinaryPartitionRawInt (k - 2) := by
  obtain ⟨m, rfl⟩ := hk
  have h := sixthBinaryPartitionRawInt_two_mul (2 * m + 1)
  have h1 : 2 * m + 1 - 1 = 2 * m := by ring
  rw [sixthBinaryPartitionRawInt_two_mul_add_one m, h1] at h; rw [h1]; omega

/-- Even recurrence `b'_{2k} = 2 b'_{k-1} + b'_k` on `ℕ` for even `k ≥ 1`. -/
theorem sixthBinaryPartitionRaw_two_mul_of_even {k : ℕ} (hk : Even k) (hk1 : 1 ≤ k) :
    sixthBinaryPartitionRaw (2 * k) =
      2 * sixthBinaryPartitionRaw (k - 1) + sixthBinaryPartitionRaw k := by
  have hk_int : Even (k : ℤ) := by obtain ⟨m, rfl⟩ := hk; exact ⟨m, by push_cast; ring⟩
  have h := sixthBinaryPartitionRawInt_two_mul_of_even hk_int
  have h2k : 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  have hsub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [h2k, hsub] at h; simpa only [sixthBinaryPartitionRawInt_natCast] using h

/-- Odd recurrence `b'_{2k} = 2 b'_{k-1} + b'_{k-2}` on `ℕ` for odd `k ≥ 2`. -/
theorem sixthBinaryPartitionRaw_two_mul_of_odd {k : ℕ} (hk : Odd k) (hk2 : 2 ≤ k) :
    sixthBinaryPartitionRaw (2 * k) =
      2 * sixthBinaryPartitionRaw (k - 1) + sixthBinaryPartitionRaw (k - 2) := by
  have hk_int : Odd (k : ℤ) := by obtain ⟨m, rfl⟩ := hk; exact ⟨m, by push_cast; ring⟩
  have h := sixthBinaryPartitionRawInt_two_mul_of_odd hk_int
  have h2k : 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  have hsub1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hsub2 : (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) := by omega
  rw [h2k, hsub1, hsub2] at h; simpa only [sixthBinaryPartitionRawInt_natCast] using h

/-! ### Sequence `b_k = b'_{2k}`, OEIS A007729 (`EquivSeq.tex` lines 40–45) -/

/-- The sixth binary partition sequence `b_k = b'_{2k}` (OEIS A007729), eliminating the
even/odd repetition of `b'_n`. -/
@[expose] noncomputable def sixthBinaryPartition (k : ℕ) : ℕ := sixthBinaryPartitionRaw (2 * k)

/-- Definitional unfolding of `Papers.arxiv_1812_11174.sixthBinaryPartition`. -/
theorem sixthBinaryPartition_def (k : ℕ) :
    sixthBinaryPartition k = sixthBinaryPartitionRaw (2 * k) := rfl

/-- Base value `b_0 = 1`. -/
@[simp, grind =]
theorem sixthBinaryPartition_zero : sixthBinaryPartition 0 = 1 := by
  rw [sixthBinaryPartition_def, mul_zero, sixthBinaryPartitionRaw_zero]

/-- Base value `b_1 = 2`. -/
@[simp, grind =]
theorem sixthBinaryPartition_one : sixthBinaryPartition 1 = 2 := by
  rw [sixthBinaryPartition_def, mul_one, sixthBinaryPartitionRaw_two]

/-- Every raw count `b'_n` equals `b_{n / 2}`. -/
theorem sixthBinaryPartitionRaw_eq_div_two (n : ℕ) :
    sixthBinaryPartitionRaw n = sixthBinaryPartition (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [sixthBinaryPartition_def, Nat.mul_div_right k (by decide)]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [sixthBinaryPartitionRaw_two_mul_add_one, sixthBinaryPartition_def, hdiv]

/-- Intermediate even recurrence `b_{2k} = 2 b'_{2k-1} + b'_{2k}` for `k ≥ 1`. -/
theorem sixthBinaryPartition_two_mul_eq_raw {k : ℕ} (hk : 1 ≤ k) :
    sixthBinaryPartition (2 * k) =
      2 * sixthBinaryPartitionRaw (2 * k - 1) + sixthBinaryPartitionRaw (2 * k) := by
  rw [sixthBinaryPartition_def]
  exact sixthBinaryPartitionRaw_two_mul_of_even (even_two_mul k) (by omega : 1 ≤ 2 * k)

/-- Even recurrence `b_{2k} = 2 b_{k-1} + b_k` for `k ≥ 1`. -/
theorem sixthBinaryPartition_two_mul {k : ℕ} (hk : 1 ≤ k) :
    sixthBinaryPartition (2 * k) =
      2 * sixthBinaryPartition (k - 1) + sixthBinaryPartition k := by
  rw [sixthBinaryPartition_two_mul_eq_raw hk]
  have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [h1, sixthBinaryPartitionRaw_two_mul_add_one, sixthBinaryPartition_def,
    sixthBinaryPartition_def]

/-- Shifted even recurrence `b_{2(k+1)} = 2 b_k + b_{k+1}` for all `k : ℕ`. -/
theorem sixthBinaryPartition_two_mul_succ (k : ℕ) :
    sixthBinaryPartition (2 * (k + 1)) =
      2 * sixthBinaryPartition k + sixthBinaryPartition (k + 1) :=
  sixthBinaryPartition_two_mul (by omega : 1 ≤ k + 1)

/-- Intermediate odd recurrence `b_{2k+1} = 2 b'_{2k} + b'_{2k-1}` for `k ≥ 1`. -/
theorem sixthBinaryPartition_two_mul_add_one_eq_raw {k : ℕ} (hk : 1 ≤ k) :
    sixthBinaryPartition (2 * k + 1) =
      2 * sixthBinaryPartitionRaw (2 * k) + sixthBinaryPartitionRaw (2 * k - 1) := by
  rw [sixthBinaryPartition_def]
  have h := sixthBinaryPartitionRaw_two_mul_of_odd ⟨k, rfl⟩ (by omega : 2 ≤ 2 * k + 1)
  have h1 : 2 * k + 1 - 1 = 2 * k := by omega
  have h2 : 2 * k + 1 - 2 = 2 * k - 1 := by omega
  rwa [h1, h2] at h

/-- Odd recurrence `b_{2k+1} = 2 b_k + b_{k-1}` for `k ≥ 1`. -/
theorem sixthBinaryPartition_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    sixthBinaryPartition (2 * k + 1) =
      2 * sixthBinaryPartition k + sixthBinaryPartition (k - 1) := by
  rw [sixthBinaryPartition_two_mul_add_one_eq_raw hk]
  have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [h1, sixthBinaryPartitionRaw_two_mul_add_one, sixthBinaryPartition_def,
    sixthBinaryPartition_def]

/-- Shifted odd recurrence `b_{2(k+1)+1} = 2 b_{k+1} + b_k` for all `k : ℕ`. -/
theorem sixthBinaryPartition_two_mul_succ_add_one (k : ℕ) :
    sixthBinaryPartition (2 * (k + 1) + 1) =
      2 * sixthBinaryPartition (k + 1) + sixthBinaryPartition k :=
  sixthBinaryPartition_two_mul_add_one (by omega : 1 ≤ k + 1)

/-! ### Zero-Prepended Sequence `\hat{b}_k` (`EquivSeq.tex` lines 45–49) -/

/-- The zero-prepended sixth binary partition sequence `\hat{b}_k`, defined by `\hat{b}_0 = 0`
and `\hat{b}_{k+1} = b_k`. -/
@[expose] noncomputable def sixthBinaryPartitionPrepended (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | k + 1 => sixthBinaryPartition k

/-- Definitional unfolding of `Papers.arxiv_1812_11174.sixthBinaryPartitionPrepended`. -/
theorem sixthBinaryPartitionPrepended_def (k : ℕ) :
    sixthBinaryPartitionPrepended k =
      match k with | 0 => 0 | k + 1 => sixthBinaryPartition k := rfl

@[simp, grind =] theorem sixthBinaryPartitionPrepended_zero : sixthBinaryPartitionPrepended 0 = 0 :=
  rfl

@[simp, grind =]
theorem sixthBinaryPartitionPrepended_succ (k : ℕ) :
    sixthBinaryPartitionPrepended (k + 1) = sixthBinaryPartition k := rfl

/-- Value `\hat{b}_1 = 1`. -/
theorem sixthBinaryPartitionPrepended_one : sixthBinaryPartitionPrepended 1 = 1 := by
  rw [sixthBinaryPartitionPrepended_succ, sixthBinaryPartition_zero]

/-- For `k ≥ 1`, `\hat{b}_k = b_{k-1}`. -/
theorem sixthBinaryPartitionPrepended_of_pos {k : ℕ} (hk : 1 ≤ k) :
    sixthBinaryPartitionPrepended k = sixthBinaryPartition (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk]
  exact sixthBinaryPartitionPrepended_succ (k - 1)

/-- Shifted even recurrence `\hat{b}_{2(k+1)} = 2\hat{b}_{k+1} + \hat{b}_k` for all `k : ℕ`. -/
theorem sixthBinaryPartitionPrepended_two_mul_succ (k : ℕ) :
    sixthBinaryPartitionPrepended (2 * (k + 1)) =
      2 * sixthBinaryPartitionPrepended (k + 1) + sixthBinaryPartitionPrepended k := by
  cases k with
  | zero => simp [sixthBinaryPartitionPrepended_succ]
  | succ k =>
    have hidx : 2 * (k + 2) = (2 * (k + 1) + 1) + 1 := by ring
    rw [hidx, sixthBinaryPartitionPrepended_succ, sixthBinaryPartitionPrepended_succ,
      sixthBinaryPartitionPrepended_succ]
    exact sixthBinaryPartition_two_mul_add_one (by omega : 1 ≤ k + 1)

/-- Even recurrence `\hat{b}_{2k} = 2\hat{b}_k + \hat{b}_{k-1}` for `k ≥ 1`. -/
theorem sixthBinaryPartitionPrepended_two_mul {k : ℕ} (hk : 1 ≤ k) :
    sixthBinaryPartitionPrepended (2 * k) =
      2 * sixthBinaryPartitionPrepended k + sixthBinaryPartitionPrepended (k - 1) := by
  rw [← Nat.sub_add_cancel hk]
  simpa only [Nat.add_sub_cancel] using sixthBinaryPartitionPrepended_two_mul_succ (k - 1)

/-- Odd recurrence `\hat{b}_{2k+1} = 2\hat{b}_k + \hat{b}_{k+1}` for all `k : ℕ`. -/
theorem sixthBinaryPartitionPrepended_two_mul_add_one (k : ℕ) :
    sixthBinaryPartitionPrepended (2 * k + 1) =
      2 * sixthBinaryPartitionPrepended k + sixthBinaryPartitionPrepended (k + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sixthBinaryPartitionPrepended_succ, sixthBinaryPartitionPrepended_succ,
      sixthBinaryPartitionPrepended_succ]
    exact sixthBinaryPartition_two_mul_succ k

end Papers.arxiv_1812_11174
