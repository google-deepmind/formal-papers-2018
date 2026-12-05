module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomek Bartoszynski, Saharon Shelah, "A note
   on small sets of reals", arXiv:1805.02703v1, https://arxiv.org/abs/1805.02703v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_02703.PartitionRefinement
public import Papers.arxiv_1805_02703.ProbabilisticHitting

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth

/-!
# Existence of a Measure-Zero Set That Is Not Small ($\mathcal{S} \subsetneq \mathcal{N}$)

Constructs an explicit `cantorUniformMeasure`-null subset of Cantor space `ℕ → Bool`
that is not small, establishing $\mathcal{S} \subsetneq \mathcal{N}$ and showing that the family
$\mathcal{S}$ of small sets is not closed under binary unions, formalizing Theorem 11
of Bartoszyński and Shelah, *"A note on small sets of reals"* (`arXiv:1805.02703v1`).

## Main declarations

- `Papers.arxiv_1805_02703.kZero`, `Papers.arxiv_1805_02703.kOne`: the interleaved interval
  endpoint sequences $k^0_n = n(n + 1)$ and $k^1_n = n^2$.
- `Papers.arxiv_1805_02703.blockZero`, `Papers.arxiv_1805_02703.blockOne`: the finite
  coordinate intervals $I^0_n = [n(n+1), (n+1)(n+2))$ and $I^1_n = [n^2, (n+1)^2)$, together with
  their cardinalities, covering inclusions, and exact intersection sizes.
- `Papers.arxiv_1805_02703.hitZero`, `Papers.arxiv_1805_02703.hitOne`: selected balanced-split
  hitting families $J^0_n \subseteq 2^{I^0_n}$ and $J^1_n \subseteq 2^{I^1_n}$ for $n \ge 140$
  with relative density $< 1 / n^2$ and split ratio $[1/5, 4/5]$.
- `Papers.arxiv_1805_02703.isSmallStar_limsup_hitZero`,
  `Papers.arxiv_1805_02703.isSmallStar_limsup_hitOne`,
  `Papers.arxiv_1805_02703.isSmallBlockSeq_blockZero_hitZero`,
  `Papers.arxiv_1805_02703.isSmallBlockSeq_blockOne_hitOne`: each half of the construction is
  individually small$^\star$.
- `Papers.arxiv_1805_02703.nonSmallNullWitness`,
  `Papers.arxiv_1805_02703.nonSmallNullWitness_mem_cantorNullSets`,
  `Papers.arxiv_1805_02703.not_isSmall_nonSmallNullWitness`: the union
  $(I^0_n, J^0_n)_{n \in \omega} \cup (I^1_n, J^1_n)_{n \in \omega}$ is measure-zero yet not
  small.
- `Papers.arxiv_1805_02703.exists_balanced_block_of_overshoot_zero`,
  `Papers.arxiv_1805_02703.exists_balanced_block_of_overshoot_one`: finite-termination walk
  locating a balanced intersection in $[1/4, 3/4]$ whenever a finite set meets $I^i_m$ in more
  than three quarters (or at least one quarter) of its coordinates.
- `Papers.arxiv_1805_02703.exists_null_not_isSmall`,
  `Papers.arxiv_1805_02703.smallSets_ssubset_cantorNullSets`,
  `Papers.arxiv_1805_02703.smallSets_ne_cantorNullSets`,
  `Papers.arxiv_1805_02703.not_isSmall_union_closed`: strictness of
  $\mathcal{S} \subsetneq \mathcal{N}$ and non-closure of $\mathcal{S}$ under binary unions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.02703v1`, Section 3, lines 533–536 and 590–748):
- Interleaved interval sequences and properties (1)–(5) (`main.tex:590-604`): `kZero`, `kOne`,
  `blockZero`, `blockOne`, `card_blockZero`, `card_blockOne`, `blockZero_subset_union`,
  `blockOne_subset_union`, `card_blockZero_inter_blockOne`, `card_blockOne_inter_blockZero_pred`,
  `card_blockZero_inter_blockOne_succ`.
- Probabilistic selection of $J^0_n, J^1_n$ for $\varepsilon_n = 1/n^2$ and $n \ge 140$
  (`main.tex:606-610`): `hitZero`, `hitOne`, `isSmallStar_limsup_hitZero`,
  `isSmallStar_limsup_hitOne`, `nonSmallNullWitness`, `nonSmallNullWitness_mem_cantorNullSets`.
- Case 1 and Case 2 block-grouping contradiction (`main.tex:611-723`) and case exhaustiveness
  (`main.tex:726-744`): `exists_balanced_block_of_overshoot_zero`,
  `exists_balanced_block_of_overshoot_one`, `not_isSmall_nonSmallNullWitness`.
- Theorem 11 (`main.tex:533-536`): `exists_null_not_isSmall`,
  `smallSets_ssubset_cantorNullSets`, `smallSets_ne_cantorNullSets`, `not_isSmall_union_closed`.

## Implementation notes

In the proof of Theorem 11 (`arXiv:1805.02703v1`), two local arithmetic/indexing details are
adjusted without altering the theorem statement:
1. Setting $k^1_0 = 0 = 0^2$ makes $|I^1_0| = 1 = 2 \cdot 0 + 1$ hold for all $n \in \mathbb{N}$;
   the exact intersection sizes are $|I^0_n \cap I^1_n| = |I^0_n \cap I^1_{n+1}| = n + 1$ and
   $|I^1_n \cap I^0_{n-1}| = n$ for $n \ge 1$ (`main.tex:601-602`).
2. Because $I^1_m = [m^2, (m+1)^2)$ and $I^0_{m+1} = [(m+1)(m+2), (m+2)(m+3))$ are disjoint, the
   upward case-exhaustiveness walk (`main.tex:728-742`) steps along the overlapping chain
   $(0, m) \to (1, m + 1) \to (0, m + 1) \to (1, m + 2) \to \dots$, terminating in finitely many
   steps at a block split in $[1/4, 3/4]$. See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Set
open scoped Function

namespace Papers.arxiv_1805_02703

/-! ### Interleaved coordinate interval sequences $I^0_n$ and $I^1_n$ -/

/-- Endpoint sequence $k^0_n = n(n + 1)$ for the first coordinate interval partition. -/
@[expose] def kZero (n : ℕ) : ℕ := n * (n + 1)

lemma kZero_def (n : ℕ) : kZero n = n * (n + 1) := rfl

@[simp] theorem kZero_zero : kZero 0 = 0 := rfl

@[simp] theorem kZero_one : kZero 1 = 2 := rfl

/-- The endpoint sequence `kZero` is strictly increasing on `ℕ`. -/
theorem strictMono_kZero : StrictMono kZero :=
  strictMono_nat_of_lt_succ fun n ↦ by simp only [kZero_def]; nlinarith

/-- Endpoint sequence $k^1_n = n^2$ for the second coordinate interval partition. -/
@[expose] def kOne (n : ℕ) : ℕ := n ^ 2

lemma kOne_def (n : ℕ) : kOne n = n ^ 2 := rfl

@[simp] theorem kOne_zero : kOne 0 = 0 := rfl

@[simp] theorem kOne_one : kOne 1 = 1 := rfl

/-- The endpoint sequence `kOne` is strictly increasing on `ℕ`. -/
theorem strictMono_kOne : StrictMono kOne :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simp only [kOne_def]
    have h : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega

/-- First coordinate block $I^0_n = [k^0_n, k^0_{n+1}) = [n(n+1), (n+1)(n+2))$. -/
@[expose] def blockZero (n : ℕ) : Finset ℕ := Finset.Ico (kZero n) (kZero (n + 1))

lemma blockZero_def (n : ℕ) : blockZero n = Finset.Ico (kZero n) (kZero (n + 1)) := rfl

@[simp, grind =]
theorem mem_blockZero_iff {n x : ℕ} :
    x ∈ blockZero n ↔ kZero n ≤ x ∧ x < kZero (n + 1) := Finset.mem_Ico

/-- Second coordinate block $I^1_n = [k^1_n, k^1_{n+1}) = [n^2, (n+1)^2)$. -/
@[expose] def blockOne (n : ℕ) : Finset ℕ := Finset.Ico (kOne n) (kOne (n + 1))

lemma blockOne_def (n : ℕ) : blockOne n = Finset.Ico (kOne n) (kOne (n + 1)) := rfl

@[simp, grind =]
theorem mem_blockOne_iff {n x : ℕ} :
    x ∈ blockOne n ↔ kOne n ≤ x ∧ x < kOne (n + 1) := Finset.mem_Ico

private lemma isPartition_Ico_of_zero_of_strictMono {k : ℕ → ℕ}
    (hk0 : k 0 = 0) (hk : StrictMono k) :
    IsPartition (fun n ↦ Finset.Ico (k n) (k (n + 1))) := by
  have hlt_disj : ∀ ⦃a b : ℕ⦄, a < b →
      Disjoint (Finset.Ico (k a) (k (a + 1))) (Finset.Ico (k b) (k (b + 1))) :=
    fun a b hab ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      rw [Finset.mem_Ico] at hy₁ hy₂
      have := hk.monotone (by omega : a + 1 ≤ b)
      omega
  rw [isPartition_iff]
  refine ⟨fun n m hnm ↦ (lt_or_gt_of_ne hnm).elim (fun h ↦ hlt_disj h) fun h ↦ (hlt_disj h).symm,
    fun n ↦ Finset.nonempty_Ico.mpr (hk (Nat.lt_succ_self n)), fun x ↦ ?_⟩
  induction x with
  | zero =>
    have h01 : k 0 < k 1 := hk Nat.zero_lt_one
    rw [hk0] at h01
    exact ⟨0, Finset.mem_Ico.mpr ⟨by omega, h01⟩⟩
  | succ x ih =>
    obtain ⟨n, hn⟩ := ih
    rw [Finset.mem_Ico] at hn
    by_cases hlt : x + 1 < k (n + 1)
    · exact ⟨n, Finset.mem_Ico.mpr ⟨by omega, hlt⟩⟩
    · exact ⟨n + 1, Finset.mem_Ico.mpr
        ⟨by omega, by have := hk (by omega : n + 1 < n + 1 + 1); omega⟩⟩

/-- The intervals `blockZero` form a partition of `ℕ` into nonempty finite sets. -/
theorem isPartition_blockZero : IsPartition blockZero :=
  isPartition_Ico_of_zero_of_strictMono kZero_zero strictMono_kZero

/-- The intervals `blockOne` form a partition of `ℕ` into nonempty finite sets. -/
theorem isPartition_blockOne : IsPartition blockOne :=
  isPartition_Ico_of_zero_of_strictMono kOne_zero strictMono_kOne

/-! ### Cardinality, covering, and intersection identities for `blockZero` and `blockOne` -/

/-- Each block $I^0_n = [n(n+1), (n+1)(n+2))$ has cardinality $2n + 2$. -/
@[simp]
theorem card_blockZero (n : ℕ) : (blockZero n).card = 2 * n + 2 := by
  rw [blockZero_def, Nat.card_Ico, kZero_def, kZero_def]
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + (2 * n + 2) := by ring
  omega

/-- Each block $I^1_n = [n^2, (n+1)^2)$ has cardinality $2n + 1$. -/
@[simp]
theorem card_blockOne (n : ℕ) : (blockOne n).card = 2 * n + 1 := by
  rw [blockOne_def, Nat.card_Ico, kOne_def, kOne_def]
  have h : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  omega

/-- Every block $I^0_n$ is covered by $I^1_n \cup I^1_{n+1}$. -/
theorem blockZero_subset_union (n : ℕ) :
    blockZero n ⊆ blockOne n ∪ blockOne (n + 1) := by
  intro x hx
  simp only [mem_blockZero_iff, kZero_def] at hx
  simp only [Finset.mem_union, mem_blockOne_iff, kOne_def]
  by_cases hlt : x < (n + 1) ^ 2
  · exact Or.inl ⟨by nlinarith, hlt⟩
  · exact Or.inr ⟨by omega, by nlinarith⟩

/-- For every $n \ge 1$, the block $I^1_n$ is covered by $I^0_{n-1} \cup I^0_n$. -/
theorem blockOne_subset_union {n : ℕ} (hn : 1 ≤ n) :
    blockOne n ⊆ blockZero (n - 1) ∪ blockZero n := by
  intro x hx
  simp only [mem_blockOne_iff, kOne_def] at hx
  simp only [Finset.mem_union, mem_blockZero_iff, kZero_def]
  rw [show n - 1 + 1 = n by omega]
  have hle : (n - 1) * n ≤ n ^ 2 := by
    simpa only [sq] using Nat.mul_le_mul_right n (Nat.sub_le n 1)
  by_cases hlt : x < n * (n + 1)
  · exact Or.inl ⟨le_trans hle hx.1, hlt⟩
  · exact Or.inr ⟨by omega, by nlinarith⟩

/-- Explicit interval representation $I^0_n \cap I^1_n = [k^0_n, k^1_{n+1})$. -/
theorem blockZero_inter_blockOne_eq (n : ℕ) :
    blockZero n ∩ blockOne n = Finset.Ico (kZero n) (kOne (n + 1)) := by
  ext x
  simp only [Finset.mem_inter, mem_blockZero_iff, mem_blockOne_iff, Finset.mem_Ico,
    kZero_def, kOne_def]
  exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨h1, h4⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by nlinarith⟩, ⟨by nlinarith, h2⟩⟩⟩

/-- Explicit interval representation $I^0_n \cap I^1_{n+1} = [k^1_{n+1}, k^0_{n+1})$. -/
theorem blockZero_inter_blockOne_succ_eq (n : ℕ) :
    blockZero n ∩ blockOne (n + 1) = Finset.Ico (kOne (n + 1)) (kZero (n + 1)) := by
  ext x
  simp only [Finset.mem_inter, mem_blockZero_iff, mem_blockOne_iff, Finset.mem_Ico,
    kZero_def, kOne_def]
  exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ ↦ ⟨h3, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨by nlinarith, h2⟩, ⟨h1, by nlinarith⟩⟩⟩

/-- Explicit interval representation $I^1_n \cap I^0_{n-1} = [k^1_n, k^0_n)$ for $n \ge 1$. -/
theorem blockOne_inter_blockZero_pred_eq {n : ℕ} (hn : 1 ≤ n) :
    blockOne n ∩ blockZero (n - 1) = Finset.Ico (kOne n) (kZero n) := by
  ext x
  simp only [Finset.mem_inter, mem_blockOne_iff, mem_blockZero_iff, Finset.mem_Ico,
    kZero_def, kOne_def]
  rw [show n - 1 + 1 = n by omega]
  have hle : (n - 1) * n ≤ n ^ 2 := by
    simpa only [sq] using Nat.mul_le_mul_right n (Nat.sub_le n 1)
  exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨h1, h4⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by nlinarith⟩, ⟨le_trans hle h1, h2⟩⟩⟩

/-- The intersection $I^0_n \cap I^1_n = [n(n+1), (n+1)^2)$ has cardinality $n + 1$. -/
@[simp]
theorem card_blockZero_inter_blockOne (n : ℕ) :
    (blockZero n ∩ blockOne n).card = n + 1 := by
  rw [blockZero_inter_blockOne_eq, Nat.card_Ico, kZero_def, kOne_def]
  have h : (n + 1) ^ 2 = n * (n + 1) + (n + 1) := by ring
  omega

/-- Commuted form of `card_blockZero_inter_blockOne`: $|I^1_n \cap I^0_n| = n + 1$. -/
@[simp]
theorem card_blockOne_inter_blockZero (n : ℕ) :
    (blockOne n ∩ blockZero n).card = n + 1 := by
  rw [Finset.inter_comm, card_blockZero_inter_blockOne]

/-- For every $n \ge 1$, the intersection $I^1_n \cap I^0_{n-1} = [n^2, n(n+1))$ has cardinality
$n$. -/
theorem card_blockOne_inter_blockZero_pred {n : ℕ} (hn : 1 ≤ n) :
    (blockOne n ∩ blockZero (n - 1)).card = n := by
  rw [blockOne_inter_blockZero_pred_eq hn, Nat.card_Ico, kOne_def, kZero_def]
  have h : n * (n + 1) = n ^ 2 + n := by ring
  omega

/-- The intersection $I^0_n \cap I^1_{n+1} = [(n+1)^2, (n+1)(n+2))$ has cardinality $n + 1$. -/
@[simp]
theorem card_blockZero_inter_blockOne_succ (n : ℕ) :
    (blockZero n ∩ blockOne (n + 1)).card = n + 1 := by
  rw [blockZero_inter_blockOne_succ_eq, Nat.card_Ico, kOne_def, kZero_def]
  have h : (n + 1) * (n + 1 + 1) = (n + 1) ^ 2 + (n + 1) := by ring
  omega

/-! ### Hitting families `hitZero` and `hitOne` and the measure-zero witness -/

/-- Selected hitting family $J^0_n \subseteq 2^{I^0_n}$ on `blockZero n`: empty for $n < 140$,
and for $n \ge 140$ chosen with relative density $< 1 / n^2$ and balanced-split hitting in ratio
$[1/5, 4/5]$. -/
noncomputable def hitZero (n : ℕ) : Finset (∀ _ : blockZero n, Bool) :=
  if hn : 140 ≤ n then
    (exists_hitting_finset_inv_sq_one_fifth_of_ge hn (blockZero n) (by simp)).choose
  else
    ∅

lemma hitZero_def (n : ℕ) :
    hitZero n =
      if hn : 140 ≤ n then
        (exists_hitting_finset_inv_sq_one_fifth_of_ge hn (blockZero n) (by simp)).choose
      else
        ∅ := by
  unfold hitZero
  rfl

/-- For $n < 140$, `hitZero n` is empty. -/
theorem hitZero_of_lt {n : ℕ} (hn : n < 140) : hitZero n = ∅ := by
  rw [hitZero_def, dite_eq_right (not_le.mpr hn)]

/-- For $n \ge 140$, `hitZero n` has relative density strictly below $1 / n^2$. -/
theorem card_hitZero_div_lt {n : ℕ} (hn : 140 ≤ n) :
    ((hitZero n).card : ℝ) / (2 : ℝ) ^ (blockZero n).card < 1 / (n : ℝ) ^ 2 := by
  rw [hitZero_def, dite_eq_left hn]
  exact (exists_hitting_finset_inv_sq_one_fifth_of_ge hn (blockZero n) (by simp)).choose_spec.1

/-- For every $n \in \mathbb{N}$, the relative density of `hitZero n` is at most $1 / n^2$. -/
theorem card_hitZero_div_le (n : ℕ) :
    ((hitZero n).card : ℝ) / (2 : ℝ) ^ (blockZero n).card ≤ 1 / (n : ℝ) ^ 2 := by
  by_cases hn : 140 ≤ n
  · exact (card_hitZero_div_lt hn).le
  · rw [hitZero_of_lt (lt_of_not_ge hn)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- For $n \ge 140$, `hitZero n` hits all half-dense product sets across coordinate splits of
`blockZero n` in ratio $[1/5, 4/5]$. -/
theorem hitsSplitsInRatio_hitZero {n : ℕ} (hn : 140 ≤ n) :
    HitsSplitsInRatio (1 / 5) (blockZero n) (hitZero n) := by
  rw [hitZero_def, dite_eq_left hn]
  exact (exists_hitting_finset_inv_sq_one_fifth_of_ge hn (blockZero n) (by simp)).choose_spec.2

/-- For $n \ge 140$, `hitZero n` hits all half-dense product sets across coordinate splits of
`blockZero n` in ratio $[1/4, 3/4]$. -/
theorem hitsSplitsInRatio_one_fourth_hitZero {n : ℕ} (hn : 140 ≤ n) :
    HitsSplitsInRatio (1 / 4) (blockZero n) (hitZero n) :=
  (hitsSplitsInRatio_hitZero hn).mono_ratio (by norm_num)

/-- Selected hitting family $J^1_n \subseteq 2^{I^1_n}$ on `blockOne n`: empty for $n < 140$,
and for $n \ge 140$ chosen with relative density $< 1 / n^2$ and balanced-split hitting in ratio
$[1/5, 4/5]$. -/
noncomputable def hitOne (n : ℕ) : Finset (∀ _ : blockOne n, Bool) :=
  if hn : 140 ≤ n then
    (exists_hitting_finset_inv_sq_one_fifth_of_ge hn (blockOne n) (by simp)).choose
  else
    ∅

lemma hitOne_def (n : ℕ) :
    hitOne n =
      if hn : 140 ≤ n then
        (exists_hitting_finset_inv_sq_one_fifth_of_ge hn (blockOne n) (by simp)).choose
      else
        ∅ := by
  unfold hitOne
  rfl

/-- For $n < 140$, `hitOne n` is empty. -/
theorem hitOne_of_lt {n : ℕ} (hn : n < 140) : hitOne n = ∅ := by
  rw [hitOne_def, dite_eq_right (not_le.mpr hn)]

/-- For $n \ge 140$, `hitOne n` has relative density strictly below $1 / n^2$. -/
theorem card_hitOne_div_lt {n : ℕ} (hn : 140 ≤ n) :
    ((hitOne n).card : ℝ) / (2 : ℝ) ^ (blockOne n).card < 1 / (n : ℝ) ^ 2 := by
  rw [hitOne_def, dite_eq_left hn]
  exact (exists_hitting_finset_inv_sq_one_fifth_of_ge hn (blockOne n) (by simp)).choose_spec.1

/-- For every $n \in \mathbb{N}$, the relative density of `hitOne n` is at most $1 / n^2$. -/
theorem card_hitOne_div_le (n : ℕ) :
    ((hitOne n).card : ℝ) / (2 : ℝ) ^ (blockOne n).card ≤ 1 / (n : ℝ) ^ 2 := by
  by_cases hn : 140 ≤ n
  · exact (card_hitOne_div_lt hn).le
  · rw [hitOne_of_lt (lt_of_not_ge hn)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- For $n \ge 140$, `hitOne n` hits all half-dense product sets across coordinate splits of
`blockOne n` in ratio $[1/5, 4/5]$. -/
theorem hitsSplitsInRatio_hitOne {n : ℕ} (hn : 140 ≤ n) :
    HitsSplitsInRatio (1 / 5) (blockOne n) (hitOne n) := by
  rw [hitOne_def, dite_eq_left hn]
  exact (exists_hitting_finset_inv_sq_one_fifth_of_ge hn (blockOne n) (by simp)).choose_spec.2

/-- For $n \ge 140$, `hitOne n` hits all half-dense product sets across coordinate splits of
`blockOne n` in ratio $[1/4, 3/4]$. -/
theorem hitsSplitsInRatio_one_fourth_hitOne {n : ℕ} (hn : 140 ≤ n) :
    HitsSplitsInRatio (1 / 4) (blockOne n) (hitOne n) :=
  (hitsSplitsInRatio_hitOne hn).mono_ratio (by norm_num)

/-- The relative densities $|J^0_n| / 2^{|I^0_n|}$ form a summable series. -/
theorem summable_hitZero :
    Summable (fun n ↦ ((hitZero n).card : ℝ) / (2 : ℝ) ^ (blockZero n).card) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) card_hitZero_div_le
    (Real.summable_one_div_nat_pow.mpr (by omega))

/-- The relative densities $|J^1_n| / 2^{|I^1_n|}$ form a summable series. -/
theorem summable_hitOne :
    Summable (fun n ↦ ((hitOne n).card : ℝ) / (2 : ℝ) ^ (blockOne n).card) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) card_hitOne_div_le
    (Real.summable_one_div_nat_pow.mpr (by omega))

/-- The pair `(blockZero, hitZero)` is a small block sequence. -/
theorem isSmallBlockSeq_blockZero_hitZero : IsSmallBlockSeq blockZero hitZero :=
  ⟨isPartition_blockZero.pairwise_disjoint, summable_hitZero⟩

/-- The pair `(blockOne, hitOne)` is a small block sequence. -/
theorem isSmallBlockSeq_blockOne_hitOne : IsSmallBlockSeq blockOne hitOne :=
  ⟨isPartition_blockOne.pairwise_disjoint, summable_hitOne⟩

/-- The first component `limsupBlockSet blockZero hitZero` is small$^\star$. -/
theorem isSmallStar_limsup_hitZero : IsSmallStar (limsupBlockSet blockZero hitZero) :=
  ⟨kZero, hitZero, strictMono_kZero, summable_hitZero, Subset.rfl⟩

/-- The second component `limsupBlockSet blockOne hitOne` is small$^\star$. -/
theorem isSmallStar_limsup_hitOne : IsSmallStar (limsupBlockSet blockOne hitOne) :=
  ⟨kOne, hitOne, strictMono_kOne, summable_hitOne, Subset.rfl⟩

/-- The union $(I^0_n, J^0_n)_{n \in \omega} \cup (I^1_n, J^1_n)_{n \in \omega}$ witnessing a
measure-zero subset of Cantor space that is not small. -/
@[expose] noncomputable def nonSmallNullWitness : Set (ℕ → Bool) :=
  limsupBlockSet blockZero hitZero ∪ limsupBlockSet blockOne hitOne

lemma nonSmallNullWitness_def :
    nonSmallNullWitness = limsupBlockSet blockZero hitZero ∪ limsupBlockSet blockOne hitOne := rfl

@[simp, grind =]
theorem mem_nonSmallNullWitness_iff {x : ℕ → Bool} :
    x ∈ nonSmallNullWitness ↔
      x ∈ limsupBlockSet blockZero hitZero ∨ x ∈ limsupBlockSet blockOne hitOne := Iff.rfl

/-- The set `nonSmallNullWitness` has `cantorUniformMeasure` zero. -/
theorem nonSmallNullWitness_mem_cantorNullSets : nonSmallNullWitness ∈ cantorNullSets :=
  mem_cantorNullSets_union
    isSmallStar_limsup_hitZero.isSmall.mem_cantorNullSets
    isSmallStar_limsup_hitOne.isSmall.mem_cantorNullSets

/-! ### Overshoot walk and case exhaustiveness -/

private lemma overshoot_step_zero_to_one_succ {F : Finset ℕ} {m : ℕ}
    (hgt : 3 * (blockZero m).card < 4 * (blockZero m ∩ F).card) :
    (blockOne (m + 1)).card ≤ 4 * (blockOne (m + 1) ∩ F).card := by
  have hsub : blockZero m ∩ F ⊆ (blockZero m ∩ blockOne m) ∪ (blockOne (m + 1) ∩ F) :=
    fun x hx ↦ by
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_union.mp (blockZero_subset_union m hx.1) with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, hx.2⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [card_blockZero] at hgt; rw [card_blockZero_inter_blockOne] at hle; rw [card_blockOne]
  omega

private lemma overshoot_step_one_to_zero {F : Finset ℕ} {m : ℕ}
    (hgt : 3 * (blockOne m).card < 4 * (blockOne m ∩ F).card) :
    (blockZero m).card ≤ 4 * (blockZero m ∩ F).card := by
  have hsub : blockOne m ∩ F ⊆ Finset.Ico (m ^ 2) (m * (m + 1)) ∪ (blockZero m ∩ F) :=
    fun x hx ↦ by
      rw [Finset.mem_inter, mem_blockOne_iff, kOne_def, kOne_def] at hx
      by_cases hlt : x < m * (m + 1)
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hx.1.1, hlt⟩)
      · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hx.2⟩)
        rw [mem_blockZero_iff, kZero_def, kZero_def]; exact ⟨by omega, by nlinarith⟩
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard_ico : (Finset.Ico (m ^ 2) (m * (m + 1))).card = m := by
    rw [Nat.card_Ico]; have : m * (m + 1) = m ^ 2 + m := by ring
    omega
  rw [card_blockOne] at hgt; rw [hcard_ico] at hle; rw [card_blockZero]; omega

private lemma blockZero_inter_eq_empty_of_gt_sup {F : Finset ℕ} {m : ℕ} (hm : F.sup id < m) :
    blockZero m ∩ F = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Finset.mem_inter, mem_blockZero_iff, kZero_def] at hx
  have hxF : x ≤ F.sup id := Finset.le_sup (f := id) hx.2
  have hmx : m ≤ m * (m + 1) := Nat.le_mul_of_pos_right m (by omega)
  omega

/-- If a finite set `F` meets `blockZero m` in at least one quarter of its elements, then the
alternating walk along `blockZero` and `blockOne` terminates at some index `k ≥ m` where `F`
meets either `blockZero k` or `blockOne k` in ratio `[1/4, 3/4]`. -/
theorem exists_balanced_block_of_overshoot_zero {F : Finset ℕ} {m : ℕ}
    (hlo : (blockZero m).card ≤ 4 * (blockZero m ∩ F).card) :
    ∃ k ≥ m,
      ((blockZero k).card ≤ 4 * (blockZero k ∩ F).card ∧
        4 * (blockZero k ∩ F).card ≤ 3 * (blockZero k).card) ∨
      ((blockOne k).card ≤ 4 * (blockOne k ∩ F).card ∧
        4 * (blockOne k ∩ F).card ≤ 3 * (blockOne k).card) := by
  let Bal (k : ℕ) : Prop :=
    ((blockZero k).card ≤ 4 * (blockZero k ∩ F).card ∧
      4 * (blockZero k ∩ F).card ≤ 3 * (blockZero k).card) ∨
    ((blockOne k).card ≤ 4 * (blockOne k ∩ F).card ∧
      4 * (blockOne k ∩ F).card ≤ 3 * (blockOne k).card)
  have hwalk : ∀ d m : ℕ, F.sup id + 1 - m ≤ d →
      (blockZero m).card ≤ 4 * (blockZero m ∩ F).card → ∃ k ≥ m, Bal k := by
    intro d
    induction d with
    | zero =>
      intro m hd hlo_m
      rw [blockZero_inter_eq_empty_of_gt_sup (by omega), Finset.card_empty, card_blockZero]
        at hlo_m
      omega
    | succ d ih =>
      intro m hd hlo_m
      by_cases hhi₀ : 4 * (blockZero m ∩ F).card ≤ 3 * (blockZero m).card
      · exact ⟨m, le_rfl, Or.inl ⟨hlo_m, hhi₀⟩⟩
      · have hlo₁ := overshoot_step_zero_to_one_succ (lt_of_not_ge hhi₀)
        by_cases hhi₁ : 4 * (blockOne (m + 1) ∩ F).card ≤ 3 * (blockOne (m + 1)).card
        · exact ⟨m + 1, Nat.le_succ m, Or.inr ⟨hlo₁, hhi₁⟩⟩
        · have hm_le : m ≤ F.sup id := by
            by_contra hnot
            rw [blockZero_inter_eq_empty_of_gt_sup (lt_of_not_ge hnot), Finset.card_empty,
              card_blockZero] at hlo_m
            omega
          obtain ⟨k, hk, hbal⟩ :=
            ih (m + 1) (by omega) (overshoot_step_one_to_zero (lt_of_not_ge hhi₁))
          exact ⟨k, le_trans (Nat.le_succ m) hk, hbal⟩
  exact hwalk (F.sup id + 1 - m) m le_rfl hlo

/-- If a finite set `F` meets `blockOne m` in at least one quarter of its elements, then the
alternating walk along `blockOne` and `blockZero` terminates at some index `k ≥ m` where `F`
meets either `blockZero k` or `blockOne k` in ratio `[1/4, 3/4]`. -/
theorem exists_balanced_block_of_overshoot_one {F : Finset ℕ} {m : ℕ}
    (hlo : (blockOne m).card ≤ 4 * (blockOne m ∩ F).card) :
    ∃ k ≥ m,
      ((blockZero k).card ≤ 4 * (blockZero k ∩ F).card ∧
        4 * (blockZero k ∩ F).card ≤ 3 * (blockZero k).card) ∨
      ((blockOne k).card ≤ 4 * (blockOne k ∩ F).card ∧
        4 * (blockOne k ∩ F).card ≤ 3 * (blockOne k).card) := by
  by_cases hhi : 4 * (blockOne m ∩ F).card ≤ 3 * (blockOne m).card
  · exact ⟨m, le_rfl, Or.inr ⟨hlo, hhi⟩⟩
  · exact exists_balanced_block_of_overshoot_zero (overshoot_step_one_to_zero (lt_of_not_ge hhi))

/-! ### Partition extension, greedy subset splitting, and main non-smallness proof -/

private lemma finite_inter_nonempty {I : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on I))
    (B : Finset ℕ) : {u : ℕ | (B ∩ I u).Nonempty}.Finite := by
  let f : {u : ℕ | (B ∩ I u).Nonempty} → B := fun u ↦
    ⟨u.2.choose, (Finset.mem_inter.mp u.2.choose_spec).1⟩
  have hf_inj : Function.Injective f := fun u₁ u₂ heq ↦ Subtype.ext <| by
    by_contra hne
    have hval : u₁.2.choose = u₂.2.choose := congr_arg Subtype.val heq
    exact Finset.disjoint_left.mp (hdisj hne) (Finset.mem_inter.mp u₁.2.choose_spec).2
      (hval ▸ (Finset.mem_inter.mp u₂.2.choose_spec).2)
  have : Finite {u : ℕ | (B ∩ I u).Nonempty} := Finite.of_injective f hf_inj
  exact Set.toFinite _

private lemma exists_partition_extending_disjoint_seq {g : ℕ → Finset ℕ}
    (hg_disj : Pairwise (Disjoint on g)) (hg_ne : ∀ k, (g k).Nonempty) :
    ∃ (a : ℕ → Finset ℕ) (e : ℕ → ℕ),
      IsPartition a ∧ StrictMono e ∧ ∀ k ≥ 1, a (e k) = g k := by
  classical
  let R : Set ℕ := {u : ℕ | ∀ k, u ∉ g k}
  by_cases hR : R.Finite
  · let a : ℕ → Finset ℕ := fun k ↦ if k = 0 then g 0 ∪ hR.toFinset else g k
    refine ⟨a, id, ⟨?_, ?_, ?_⟩, strictMono_id, fun k hk ↦ by simp [a, show k ≠ 0 by omega]⟩
    · intro i j hij
      have h0 : ∀ m ≠ 0, Disjoint (g 0 ∪ hR.toFinset) (g m) := fun m hm ↦
        Finset.disjoint_union_left.mpr ⟨hg_disj hm.symm,
          Finset.disjoint_left.mpr fun u huR hum ↦ (hR.mem_toFinset.mp huR) m hum⟩
      by_cases hi : i = 0
      · subst hi; simp [Function.onFun, a, hij.symm, h0 j hij.symm]
      · by_cases hj : j = 0
        · subst hj; simp [Function.onFun, a, hi, (h0 i hi).symm]
        · simp [Function.onFun, a, hi, hj, hg_disj hij]
    · intro k; by_cases hk : k = 0 <;> simp [a, hk, hg_ne, (hg_ne 0).inl]
    · intro u
      by_cases hu : u ∈ R
      · exact ⟨0, by simp [a, hR.mem_toFinset.mpr hu]⟩
      · simp only [R, Set.mem_ofPred_eq, not_forall, not_not] at hu
        obtain ⟨k, hk⟩ := hu
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨0, by simp [a, hk]⟩
        · exact ⟨k, by simp [a, hk0, hk]⟩
  · have hR_inf : R.Infinite := hR
    let r : ℕ → ℕ := Nat.nth (· ∈ R)
    have hr_inj : Function.Injective r := Nat.nth_injective hR_inf
    have hr_mem : ∀ k, r k ∈ R := fun k ↦ Nat.nth_mem_of_infinite hR_inf k
    let a : ℕ → Finset ℕ := fun k ↦ if k % 2 = 0 then g (k / 2) else {r (k / 2)}
    refine ⟨a, fun k ↦ 2 * k, ⟨?_, ?_, ?_⟩, fun i j hij ↦ by dsimp; omega, fun k _ ↦ by simp [a]⟩
    · intro i j hij
      rw [Function.onFun]
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j with hj | hj
      · simp only [a, hi, hj, ↓reduceIte]; exact hg_disj fun hdiv ↦ hij (by omega)
      · simp only [a, hi, hj, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte,
          Finset.disjoint_singleton_right]
        exact hr_mem (j / 2) (i / 2)
      · simp only [a, hi, hj, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte,
          Finset.disjoint_singleton_left]
        exact hr_mem (i / 2) (j / 2)
      · simp only [a, hi, hj, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte, Finset.disjoint_singleton]
        exact fun heq ↦ hij (by have := hr_inj heq; omega)
    · intro k; rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [a, hk, hg_ne]
    · intro u
      by_cases hu : u ∈ R
      · refine ⟨2 * Nat.count (· ∈ R) u + 1, ?_⟩
        have hmod : (2 * Nat.count (· ∈ R) u + 1) % 2 = 1 := by omega
        have hdiv : (2 * Nat.count (· ∈ R) u + 1) / 2 = Nat.count (· ∈ R) u := by omega
        simp [a, hmod, hdiv, r, Nat.nth_count hu]
      · simp only [R, Set.mem_ofPred_eq, not_forall, not_not] at hu
        obtain ⟨k, hk⟩ := hu; exact ⟨2 * k, by simp [a, hk]⟩

private lemma exists_balanced_subset_sum {S : Finset ℕ} {w : ℕ → ℕ} {D : ℕ}
    (hD : 1 ≤ D) (hsum : ∑ u ∈ S, w u = D) (hle : ∀ u ∈ S, 4 * w u ≤ D) :
    ∃ A : Finset ℕ, A ⊆ S ∧ A.Nonempty ∧ (S \ A).Nonempty ∧
      D ≤ 4 * (∑ u ∈ A, w u) ∧ 4 * (∑ u ∈ A, w u) ≤ 2 * D := by
  classical
  have haux : ∀ T : Finset ℕ, (∀ u ∈ T, 4 * w u ≤ D) →
      4 * (∑ u ∈ T, w u) < D ∨
        ∃ A ⊆ T, D ≤ 4 * (∑ u ∈ A, w u) ∧ 4 * (∑ u ∈ A, w u) ≤ 2 * D := by
    intro T
    induction T using Finset.induction with
    | empty => exact fun _ ↦ Or.inl (by simp; omega)
    | @insert a T' ha ih =>
      intro hT
      rcases ih (fun u hu ↦ hT u (Finset.mem_insert_of_mem hu)) with hlt | ⟨A, hAT', hlo, hhi⟩
      · by_cases hlt' : 4 * (∑ u ∈ insert a T', w u) < D
        · exact Or.inl hlt'
        · refine Or.inr ⟨insert a T', Finset.Subset.rfl, by omega, ?_⟩
          have ha_le : 4 * w a ≤ D := hT a (Finset.mem_insert_self a T')
          rw [Finset.sum_insert ha]; omega
      · exact Or.inr ⟨A, hAT'.trans (Finset.subset_insert a T'), hlo, hhi⟩
  rcases haux S hle with hlt | ⟨A, hAS, hlo, hhi⟩
  · omega
  · have hAne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hlo; omega
    have hCne : (S \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hempty
      have hSA : S = A := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hAS
      rw [← hSA, hsum] at hhi; omega
    exact ⟨A, hAS, hAne, hCne, hlo, hhi⟩

private def HasBalancedGroupSplit (B I₂ : ℕ → Finset ℕ)
    (hdisj₂ : Pairwise (Disjoint on I₂)) (m : ℕ) : Prop :=
  140 ≤ m ∧
    ∃ A C : Finset ℕ,
      A.Nonempty ∧ C.Nonempty ∧ Disjoint A C ∧
      A ∪ C = (finite_inter_nonempty hdisj₂ (B m)).toFinset ∧
      (B m).card ≤ 4 * (B m ∩ A.biUnion I₂).card ∧
      4 * (B m ∩ A.biUnion I₂).card ≤ 3 * (B m).card

private lemma not_limsupBlockSet_subset_of_infinite_splits
    {B I₂ : ℕ → Finset ℕ} {H : ∀ m, Finset (∀ _ : B m, Bool)}
    {J₂ : ∀ n, Finset (∀ _ : I₂ n, Bool)}
    (hBH : IsSmallBlockSeq B H) (hpart₂ : IsPartition I₂) (hIJ₂ : IsSmallBlockSeq I₂ J₂)
    (hHit : ∀ m ≥ 140, HitsSplitsInRatio (1 / 5) (B m) (H m))
    (hinf : {m : ℕ | HasBalancedGroupSplit B I₂ hpart₂.pairwise_disjoint m}.Infinite) :
    ¬ (limsupBlockSet B H ⊆ limsupBlockSet I₂ J₂) := by
  classical
  let S_of : ℕ → Finset ℕ :=
    fun m ↦ (finite_inter_nonempty hpart₂.pairwise_disjoint (B m)).toFinset
  let F : Set ℕ := {m : ℕ | HasBalancedGroupSplit B I₂ hpart₂.pairwise_disjoint m}
  have hstep : ∀ (N : ℕ) (U : Finset ℕ), ∃ m ∈ F, N < m ∧ Disjoint (S_of m) U := fun N U ↦ by
    have hfin_inter : {m : ℕ | (B m ∩ U.biUnion I₂).Nonempty}.Finite := by
      simpa only [Finset.inter_comm] using
        finite_inter_nonempty hBH.pairwise_disjoint (U.biUnion I₂)
    obtain ⟨m, hmF, hm_not⟩ := (hinf.sdiff ((Set.finite_Iic N).union hfin_inter)).nonempty
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_ofPred_eq, not_or,
      Finset.not_nonempty_iff_eq_empty] at hm_not
    refine ⟨m, hmF, Nat.lt_of_not_ge hm_not.1, Finset.disjoint_left.mpr fun u huS huU ↦ ?_⟩
    obtain ⟨x, hx⟩ := (Set.Finite.mem_toFinset _).mp huS
    rw [Finset.mem_inter] at hx
    have hxU : x ∈ B m ∩ U.biUnion I₂ :=
      Finset.mem_inter.mpr ⟨hx.1, Finset.mem_biUnion.mpr ⟨u, huU, hx.2⟩⟩
    rw [hm_not.2] at hxU; exact Finset.notMem_empty x hxU
  let m₀_init := hinf.nonempty.choose
  let build : ℕ → {p : ℕ × Finset ℕ // p.1 ∈ F ∧ S_of p.1 ⊆ p.2} :=
    Nat.rec ⟨(m₀_init, S_of m₀_init), hinf.nonempty.choose_spec, Finset.Subset.rfl⟩
      fun _ prev ↦ ⟨((hstep prev.1.1 prev.1.2).choose,
        prev.1.2 ∪ S_of (hstep prev.1.1 prev.1.2).choose),
        (hstep prev.1.1 prev.1.2).choose_spec.1, Finset.subset_union_right⟩
  let z : ℕ → ℕ := fun t ↦ (build t).1.1
  have hz_strict : StrictMono z := strictMono_nat_of_lt_succ fun t ↦
    (hstep (build t).1.1 (build t).1.2).choose_spec.2.1
  have hS_sub : ∀ ⦃i j : ℕ⦄, i ≤ j → S_of (z i) ⊆ (build j).1.2 := fun i j hij ↦ by
    induction hij with
    | refl => exact (build i).2.2
    | @step j _ ih => exact ih.trans Finset.subset_union_left
  have hS_disj : Pairwise (Disjoint on fun t ↦ S_of (z t)) := by
    have hlt_disj : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (S_of (z i)) (S_of (z j)) := by
      intro i j hlt; cases j with
      | zero => omega
      | succ j' =>
        exact ((hstep (build j').1.1 (build j').1.2).choose_spec.2.2.mono_right
          (hS_sub (Nat.le_of_lt_succ hlt))).symm
    exact fun i j hij ↦
      (lt_or_gt_of_ne hij).elim (fun h ↦ hlt_disj h) fun h ↦ (hlt_disj h).symm
  have hz_F : ∀ t, HasBalancedGroupSplit B I₂ hpart₂.pairwise_disjoint (z t) :=
    fun t ↦ (build t).2.1
  choose A C hA_ne hC_ne hAC_disj hAC_eq hcard_lo hcard_hi using fun t ↦ (hz_F t).2
  let g : ℕ → Finset ℕ := fun k ↦ if k % 2 = 0 then A (k / 2) else C (k / 2)
  have hg_ne : ∀ k, (g k).Nonempty := fun k ↦ by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [g, hk, hA_ne, hC_ne]
  have hg_sub : ∀ k, g k ⊆ S_of (z (k / 2)) := fun k ↦ by
    change g k ⊆ (finite_inter_nonempty hpart₂.pairwise_disjoint (B (z (k / 2)))).toFinset
    rw [← hAC_eq (k / 2)]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp only [g, hk, ↓reduceIte]; exact Finset.subset_union_left
    · simp only [g, hk, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte]; exact Finset.subset_union_right
  have hg_disj : Pairwise (Disjoint on g) := fun k₁ k₂ hne ↦ by
    rw [Function.onFun]
    by_cases hdiv : k₁ / 2 = k₂ / 2
    · rcases Nat.mod_two_eq_zero_or_one k₁ with h₁ | h₁ <;>
        rcases Nat.mod_two_eq_zero_or_one k₂ with h₂ | h₂
      · exact absurd (by omega) hne
      · simp only [g, h₁, h₂, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte, hdiv]
        exact hAC_disj (k₂ / 2)
      · simp only [g, h₁, h₂, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte, hdiv]
        exact (hAC_disj (k₂ / 2)).symm
      · exact absurd (by omega) hne
    · exact (hS_disj hdiv).mono (hg_sub k₁) (hg_sub k₂)
  obtain ⟨a, e, ha, he_strict, ha_eq⟩ := exists_partition_extending_disjoint_seq hg_disj hg_ne
  let I' := groupedBlock I₂ a
  rw [← limsupBlockSet_grouped_eq (I := I₂) (J := J₂) ha]
  let idx : ℕ → ℕ := fun t ↦ z (t + 1)
  let m₀ : ℕ → ℕ := fun t ↦ e (2 * (t + 1))
  let m₁ : ℕ → ℕ := fun t ↦ e (2 * (t + 1) + 1)
  have hidx_strict : StrictMono idx := fun i j hij ↦ hz_strict (Nat.add_lt_add_right hij 1)
  have hm₀_strict : StrictMono m₀ := fun i j hij ↦ he_strict (by omega)
  have hm₁_strict : StrictMono m₁ := fun i j hij ↦ he_strict (by omega)
  have hm_ne : ∀ t, m₀ t ≠ m₁ t := fun t ↦ he_strict.injective.ne (by omega)
  have hI'_m₀ : ∀ t, I' (m₀ t) = (A (t + 1)).biUnion I₂ := fun t ↦ by
    simp [I', groupedBlock_def, m₀, ha_eq (2 * (t + 1)) (by omega), g]
  have hI'_m₁ : ∀ t, I' (m₁ t) = (C (t + 1)).biUnion I₂ := fun t ↦ by
    have hmod : (2 * (t + 1) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (t + 1) + 1) / 2 = t + 1 := by omega
    simp [I', groupedBlock_def, m₁, ha_eq (2 * (t + 1) + 1) (by omega), g, hmod, hdiv]
  have hcov : ∀ t, B (idx t) ⊆ I' (m₀ t) ∪ I' (m₁ t) := fun t x hx ↦ by
    obtain ⟨u, hxu⟩ := hpart₂.exists_mem x
    have huS : u ∈ A (t + 1) ∪ C (t + 1) := by
      rw [hAC_eq (t + 1)]
      exact (Set.Finite.mem_toFinset _).mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxu⟩⟩
    rw [hI'_m₀ t, hI'_m₁ t]
    rcases Finset.mem_union.mp huS with huA | huC
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, huA, hxu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huC, hxu⟩)
  refine not_limsupBlockSet_subset_of_split_blocks_sdiff hBH (isSmallBlockSeq_grouped hIJ₂ ha)
    hidx_strict hm_ne hm₀_strict.tendsto_atTop hm₁_strict.tendsto_atTop hcov
    fun t B₀ B₁ hB₀ hB₁ ↦ ?_
  have hlo_r : 1 / 5 * ((B (idx t)).card : ℝ) ≤ ((B (idx t) ∩ I' (m₀ t)).card : ℝ) := by
    have hcast : ((B (idx t)).card : ℝ) ≤ 4 * ((B (idx t) ∩ I' (m₀ t)).card : ℝ) := by
      exact_mod_cast (hI'_m₀ t).symm ▸ hcard_lo (t + 1)
    linarith
  have hhi_r : ((B (idx t) ∩ I' (m₀ t)).card : ℝ) ≤
      (1 - 1 / 5) * ((B (idx t)).card : ℝ) := by
    have hcast : 4 * ((B (idx t) ∩ I' (m₀ t)).card : ℝ) ≤ 3 * ((B (idx t)).card : ℝ) := by
      exact_mod_cast (hI'_m₀ t).symm ▸ hcard_hi (t + 1)
    linarith
  exact hHit (idx t) (hz_F (t + 1)).1 (B (idx t) ∩ I' (m₀ t)) Finset.inter_subset_left
    B₀ B₁ hlo_r hhi_r hB₀ hB₁

private lemma card_biUnion_inter_partition {I₂ : ℕ → Finset ℕ} (hpart₂ : IsPartition I₂)
    (D : Finset ℕ) :
    ∑ u ∈ (finite_inter_nonempty hpart₂.pairwise_disjoint D).toFinset, (D ∩ I₂ u).card =
      D.card := by
  let S := (finite_inter_nonempty hpart₂.pairwise_disjoint D).toFinset
  have hcov : S.biUnion (fun u ↦ D ∩ I₂ u) = D := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    refine ⟨fun ⟨_, _, hxD, _⟩ ↦ hxD, fun hxD ↦ ?_⟩
    obtain ⟨u, hxu⟩ := hpart₂.exists_mem x
    exact ⟨u, (Set.Finite.mem_toFinset _).mpr ⟨x, Finset.mem_inter.mpr ⟨hxD, hxu⟩⟩, hxD, hxu⟩
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun u ↦ D ∩ I₂ u) := fun _ _ _ _ hne ↦
    (hpart₂.pairwise_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj, hcov]

private lemma hasBalancedGroupSplit_of_single {B I₂ : ℕ → Finset ℕ}
    (hpart₂ : IsPartition I₂) {m n : ℕ} (hm : 140 ≤ m) (hcard_pos : 1 ≤ (B m).card)
    (hlo : (B m).card ≤ 4 * (B m ∩ I₂ n).card)
    (hhi : 4 * (B m ∩ I₂ n).card ≤ 3 * (B m).card) :
    HasBalancedGroupSplit B I₂ hpart₂.pairwise_disjoint m := by
  classical
  let S := (finite_inter_nonempty hpart₂.pairwise_disjoint (B m)).toFinset
  have hnS : n ∈ S := (Set.Finite.mem_toFinset _).mpr (Finset.card_pos.mp (by omega))
  let A : Finset ℕ := {n}
  let C : Finset ℕ := S.erase n
  have hAC_eq : A ∪ C = S := by ext u; by_cases hu : u = n <;> simp [A, C, hu, hnS]
  have hC_ne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hempty
    have hSn : S = {n} := by simpa [A, C, hempty] using hAC_eq.symm
    have hsum := card_biUnion_inter_partition hpart₂ (B m)
    change ∑ u ∈ S, (B m ∩ I₂ u).card = (B m).card at hsum
    rw [hSn, Finset.sum_singleton] at hsum; omega
  exact ⟨hm, A, C, Finset.singleton_nonempty n, hC_ne,
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase n S), hAC_eq,
    by simpa [A] using hlo, by simpa [A] using hhi⟩

private lemma hasBalancedGroupSplit_of_small_pieces {I₂ : ℕ → Finset ℕ}
    (hpart₂ : IsPartition I₂) {m : ℕ} (hm : 140 ≤ m)
    (hsmall : ∀ u : ℕ, (blockZero m ∩ I₂ u).Nonempty →
      4 * (blockZero m ∩ I₂ u).card ≤ (blockZero m).card) :
    HasBalancedGroupSplit blockZero I₂ hpart₂.pairwise_disjoint m := by
  classical
  let S := (finite_inter_nonempty hpart₂.pairwise_disjoint (blockZero m)).toFinset
  have hsum : ∑ u ∈ S, (blockZero m ∩ I₂ u).card = (blockZero m).card :=
    card_biUnion_inter_partition hpart₂ (blockZero m)
  obtain ⟨A, hAS, hAne, hCne, hlo, hhi⟩ := exists_balanced_subset_sum (by simp) hsum
    fun u hu ↦ hsmall u ((Set.Finite.mem_toFinset _).mp hu)
  have hcard_A : (blockZero m ∩ A.biUnion I₂).card = ∑ u ∈ A, (blockZero m ∩ I₂ u).card := by
    rw [Finset.inter_biUnion, Finset.card_biUnion]
    exact fun _ _ _ _ hne ↦
      (hpart₂.pairwise_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  exact ⟨hm, A, S \ A, hAne, hCne, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS,
    by rw [hcard_A]; exact hlo, by rw [hcard_A]; omega⟩

/-! ### Main theorem: $\mathcal{S} \subsetneq \mathcal{N}$ -/

/-- The measure-zero set `nonSmallNullWitness` is not small. -/
theorem not_isSmall_nonSmallNullWitness : ¬ IsSmall nonSmallNullWitness := by
  classical
  intro hSmall
  obtain ⟨I₂, J₂, hpart₂, hIJ₂, hsub⟩ := isSmall_iff_exists_isPartition.mp hSmall
  have hsub₀ : limsupBlockSet blockZero hitZero ⊆ limsupBlockSet I₂ J₂ :=
    Set.subset_union_left.trans hsub
  have hsub₁ : limsupBlockSet blockOne hitOne ⊆ limsupBlockSet I₂ J₂ :=
    Set.subset_union_right.trans hsub
  let M₀ : Set ℕ := {m : ℕ | ∃ n : ℕ,
    (blockZero m).card ≤ 4 * (blockZero m ∩ I₂ n).card ∧
      4 * (blockZero m ∩ I₂ n).card ≤ 3 * (blockZero m).card}
  let M₁ : Set ℕ := {m : ℕ | ∃ n : ℕ,
    (blockOne m).card ≤ 4 * (blockOne m ∩ I₂ n).card ∧
      4 * (blockOne m ∩ I₂ n).card ≤ 3 * (blockOne m).card}
  by_cases hM₀_inf : M₀.Infinite
  · have hsplit₀ :
        {m : ℕ | HasBalancedGroupSplit blockZero I₂ hpart₂.pairwise_disjoint m}.Infinite := by
      refine (hM₀_inf.sdiff (Set.finite_lt_nat 140)).mono fun m hm ↦ ?_
      obtain ⟨⟨n, hlo, hhi⟩, hm_ge⟩ := hm
      exact hasBalancedGroupSplit_of_single hpart₂ (not_lt.mp hm_ge) (by simp) hlo hhi
    exact not_limsupBlockSet_subset_of_infinite_splits isSmallBlockSeq_blockZero_hitZero
      hpart₂ hIJ₂ (fun _ hm ↦ hitsSplitsInRatio_hitZero hm) hsplit₀ hsub₀
  · by_cases hM₁_inf : M₁.Infinite
    · have hsplit₁ :
          {m : ℕ | HasBalancedGroupSplit blockOne I₂ hpart₂.pairwise_disjoint m}.Infinite := by
        refine (hM₁_inf.sdiff (Set.finite_lt_nat 140)).mono fun m hm ↦ ?_
        obtain ⟨⟨n, hlo, hhi⟩, hm_ge⟩ := hm
        exact hasBalancedGroupSplit_of_single hpart₂ (not_lt.mp hm_ge) (by simp) hlo hhi
      exact not_limsupBlockSet_subset_of_infinite_splits isSmallBlockSeq_blockOne_hitOne
        hpart₂ hIJ₂ (fun _ hm ↦ hitsSplitsInRatio_hitOne hm) hsplit₁ hsub₁
    · have hM₀_fin : M₀.Finite := Set.not_infinite.mp hM₀_inf
      have hM₁_fin : M₁.Finite := Set.not_infinite.mp hM₁_inf
      let badCoords : Finset ℕ :=
        hM₀_fin.toFinset.biUnion blockZero ∪ hM₁_fin.toFinset.biUnion blockOne
      let badN : Finset ℕ := (finite_inter_nonempty hpart₂.pairwise_disjoint badCoords).toFinset
      let N₀ : ℕ := badN.sup id + 1
      have hcase2 : ∀ n ≥ N₀, ∀ m : ℕ, 4 * (blockZero m ∩ I₂ n).card ≤ (blockZero m).card := by
        intro n hn m; by_contra hnot
        obtain ⟨k, _, hbal⟩ := exists_balanced_block_of_overshoot_zero (F := I₂ n) (m := m)
          (by omega)
        have hn_bad : n ∈ badN := by
          rcases hbal with ⟨hlo₀, hhi₀⟩ | ⟨hlo₁, hhi₁⟩
          · have hk_M₀ : k ∈ hM₀_fin.toFinset := hM₀_fin.mem_toFinset.mpr ⟨n, hlo₀, hhi₀⟩
            have hpos : 0 < (blockZero k ∩ I₂ n).card := by rw [card_blockZero] at hlo₀; omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            rw [Finset.mem_inter] at hx
            exact (Set.Finite.mem_toFinset _).mpr ⟨x, Finset.mem_inter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk_M₀, hx.1⟩), hx.2⟩⟩
          · have hk_M₁ : k ∈ hM₁_fin.toFinset := hM₁_fin.mem_toFinset.mpr ⟨n, hlo₁, hhi₁⟩
            have hpos : 0 < (blockOne k ∩ I₂ n).card := by rw [card_blockOne] at hlo₁; omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            rw [Finset.mem_inter] at hx
            exact (Set.Finite.mem_toFinset _).mpr ⟨x, Finset.mem_inter.mpr
              ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk_M₁, hx.1⟩), hx.2⟩⟩
        have hn_le : n ≤ badN.sup id := Finset.le_sup (f := id) hn_bad
        omega
      let initCoords : Finset ℕ := (Finset.range N₀).biUnion I₂
      let M_start : ℕ := max 140 (initCoords.sup id + 1)
      have hsplit_case2 :
          {m : ℕ | HasBalancedGroupSplit blockZero I₂ hpart₂.pairwise_disjoint m}.Infinite := by
        refine (Set.Ici_infinite M_start).mono fun m hm ↦ ?_
        rw [Set.mem_Ici] at hm
        have hm140 : 140 ≤ m := le_trans (le_max_left _ _) hm
        have hm_sup : initCoords.sup id < m := Nat.lt_of_succ_le (le_trans (le_max_right _ _) hm)
        refine hasBalancedGroupSplit_of_small_pieces hpart₂ hm140 fun u hne ↦ ?_
        have hu_ge : N₀ ≤ u := by
          by_contra hlt
          obtain ⟨x, hx⟩ := hne
          rw [Finset.mem_inter] at hx
          have hx_init : x ∈ initCoords :=
            Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr (lt_of_not_ge hlt), hx.2⟩
          have hx_le : x ≤ initCoords.sup id := Finset.le_sup (f := id) hx_init
          rw [mem_blockZero_iff, kZero_def] at hx
          have hmx : m ≤ m * (m + 1) := Nat.le_mul_of_pos_right m (by omega)
          omega
        exact hcase2 u hu_ge m
      exact not_limsupBlockSet_subset_of_infinite_splits isSmallBlockSeq_blockZero_hitZero
        hpart₂ hIJ₂ (fun _ hm ↦ hitsSplitsInRatio_hitZero hm) hsplit_case2 hsub₀

/-- Equivalent set-membership form of `not_isSmall_nonSmallNullWitness`:
`nonSmallNullWitness ∉ smallSets`. -/
theorem nonSmallNullWitness_notMem_smallSets : nonSmallNullWitness ∉ smallSets :=
  not_isSmall_nonSmallNullWitness

/-- There exists a `cantorUniformMeasure`-null subset of Cantor space `ℕ → Bool` that is not
small. -/
theorem exists_null_not_isSmall :
    ∃ X : Set (ℕ → Bool), X ∈ cantorNullSets ∧ ¬ IsSmall X :=
  ⟨nonSmallNullWitness, nonSmallNullWitness_mem_cantorNullSets, not_isSmall_nonSmallNullWitness⟩

/-- The family $\mathcal{S}$ of small sets is a strict subset of the measure-zero ideal
$\mathcal{N}$ ($\mathcal{S} \subsetneq \mathcal{N}$). -/
theorem smallSets_ssubset_cantorNullSets : smallSets ⊂ cantorNullSets :=
  Set.ssubset_iff_of_subset smallSets_subset_cantorNullSets |>.mpr
    ⟨nonSmallNullWitness, nonSmallNullWitness_mem_cantorNullSets,
      nonSmallNullWitness_notMem_smallSets⟩

/-- The family $\mathcal{S}$ of small sets is distinct from the measure-zero ideal
$\mathcal{N}$. -/
theorem smallSets_ne_cantorNullSets : smallSets ≠ cantorNullSets :=
  smallSets_ssubset_cantorNullSets.ne

/-- The family of small sets is not closed under binary unions: `limsupBlockSet blockZero hitZero`
and `limsupBlockSet blockOne hitOne` are both small (in fact small$^\star$), yet their union is
not small. -/
theorem not_isSmall_union_closed :
    ¬ ∀ X Y : Set (ℕ → Bool), IsSmall X → IsSmall Y → IsSmall (X ∪ Y) := by
  intro hall
  exact not_isSmall_nonSmallNullWitness
    (hall _ _ isSmallStar_limsup_hitZero.isSmall isSmallStar_limsup_hitOne.isSmall)

/-- The family $\mathcal{S}^\star$ of small$^\star$ sets is a strict subset of the measure-zero
ideal $\mathcal{N}$ ($\mathcal{S}^\star \subsetneq \mathcal{N}$). -/
theorem smallStarSets_ssubset_cantorNullSets : smallStarSets ⊂ cantorNullSets :=
  smallStarSets_subset_smallSets.trans_ssubset smallSets_ssubset_cantorNullSets

end Papers.arxiv_1805_02703
